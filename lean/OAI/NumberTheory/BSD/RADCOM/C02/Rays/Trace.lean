module
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowAPI

/-!
# Stencils and trace

The trace predicate will express a piece approximating a
model lattice, at each particular radius in the shell, in terms
of an ideal list of rows. No measurability requirement on the ideal
list. They encode the kernel of the model lattice exactly there,
and shifting depths slightly yields the actual rows of the piece.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Witt

variable {p : Nat.Primes} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- One-way discrepancy bound by t. -/
def Allow (l k : Witt.Rows p G) (t : ℝ) : Prop :=
  ∀ r ∈ k, ∃ b : ℝ, (r.1,b) ∈ l ∧ r.2 ≤ b + t

namespace Allow
variable {l k : Witt.Rows p G} {t : ℝ}

lemma mono (h : Allow l k t) {u} (hu : t ≤ u) : Allow l k u := by
  intro r hr
  obtain ⟨b,hb,h⟩ := h r hr
  exact ⟨b,hb,h.trans (by gcongr)⟩

lemma append {l' k'} (h : Allow l k t) (h' : Allow l' k' t) :
    Allow (l ++ l') (k ++ k') t := by
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨b,hb,hb'⟩ := h r hr
    exact ⟨b,List.mem_append_left _ hb,hb'⟩
  · obtain ⟨b,hb,hb'⟩ := h' r hr
    exact ⟨b,List.mem_append_right _ hb,hb'⟩

lemma comp (h : Allow l k t) (f : G' →+ G) : Allow (l.comp f) (k.comp f) t := by
  intro _ hr
  obtain ⟨r,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,hb,hb'⟩ := h r hx
  exact ⟨b, List.mem_map.mpr ⟨_,hb,rfl⟩, hb'⟩

lemma uniform (rs : List (Row p G)) {a b} (h : b ≤ a + t) :
    Allow (Witt.Rows.uniform rs a) (Witt.Rows.uniform rs b) t := by
  intro _ hr
  obtain ⟨r,hx,rfl⟩ := List.mem_map.mp hr
  exact ⟨a, List.mem_map.mpr ⟨_,hx,rfl⟩, h⟩

lemma shift (h : Allow l k t) (ht : 0 ≤ t) {a b d} (hb : b ≤ a + d) :
    Allow (l.shift a) (k.shift b) (t+d) := by
  refine append ?_ (uniform _ (by linarith))
  intro _ hr
  obtain ⟨r,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨s,hs,hs'⟩ := h r hx
  exact ⟨s+a, List.mem_map.mpr ⟨_,hs,rfl⟩, by dsimp only; linarith⟩

lemma len [RowAPI] [Finite G] (hG : Primary p G) (h : Allow l k t) (ht : 0 ≤ t) :
    k.len ≤ l.len + weight p G * t := by
  refine Witt.Rows.len_le_of_covers_shift hG _ _ ht ?_
  intro r hr
  obtain ⟨b,hb,e⟩ := h r hr
  exact Or.inr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_,hb,rfl⟩),e⟩

end Allow

/-- Trace a lattice with depth tolerance t. -/
def Trace (l : Witt.Rows p G) (L : Lat p G) (t : ℝ) : Prop :=
  ∃ k : Witt.Rows p G, k.ker = L ∧ Allow l k t ∧ Allow k l t

namespace Trace
variable {l m : Witt.Rows p G} {L M : Lat p G} {t : ℝ}

lemma nil : Trace ([] : Witt.Rows p G) ⊤ t :=
  ⟨[], Witt.Rows.ker_nil, by simp [Allow], by simp [Allow]⟩

lemma uniform {rs : List (Row p G)} {a b}
    (e : |a-b| ≤ t) (hk : (Witt.Rows.uniform rs b).ker = L) :
    Trace (Witt.Rows.uniform rs a) L t :=
  ⟨_,hk, .uniform _ (by linarith [abs_le.mp e]), .uniform _ (by linarith [abs_le.mp e])⟩

lemma mono (h : Trace l L t) {u} (hb : t ≤ u) : Trace l L u := by
  obtain ⟨k,hk,a,b⟩ := h
  exact ⟨k,hk,a.mono hb,b.mono hb⟩

lemma append (h : Trace l L t) (j : Trace m M t) : Trace (l ++ m) (L ⊓ M) t := by
  obtain ⟨k,rfl,a,b⟩ := h
  obtain ⟨k',rfl,c,d⟩ := j
  exact ⟨_, Witt.Rows.ker_append .., a.append c, b.append d⟩

variable [RowAPI]

lemma comp (h : Trace l L t) (f : G' →+ G) :
    Trace (l.comp f) (L.comap (ambMap p f)) t := by
  obtain ⟨k,rfl,a,b⟩ := h
  exact ⟨_, RowAPI.ker_comp .., a.comp _, b.comp _⟩

variable [Finite G] (hG : Primary p G)
include hG

lemma dir {u} (h : Trace l L t) (j : Trace m M u) (ht : 0 ≤ t) (hu : 0 ≤ u)
    {a b d} (hb : Attain p b) (he : |a-b| ≤ d) :
    |l.dir m a - (colength L - colength (L ⊔ shift M b))| ≤
      2 * weight p G * (t+u+d) := by
  obtain ⟨k,rfl,x,x'⟩ := h
  obtain ⟨n,rfl,y,y'⟩ := j
  have x₁ : t ≤ t+u+d := by linarith [abs_nonneg (a-b)]
  have y₁ : u+d ≤ t+u+d := by linarith
  have f := (y.shift hu (show b ≤ a+d by linarith [abs_le.mp he])).mono y₁
  have g := (y'.shift hu (show a ≤ b+d by linarith [abs_le.mp he])).mono y₁
  rw [← RowAPI.ker_shift hG _ hb, ← Witt.Rows.len, ← Witt.Rows.dir_eq,
    Witt.Rows.dir, Witt.Rows.dir, abs_sub_le_iff]
  have ne := ht.trans x₁
  exact ⟨by linarith [((x'.mono x₁).append g).len hG ne, f.len hG ne],
    by linarith [((x.mono x₁).append f).len hG ne, g.len hG ne]⟩

lemma full {a b} (hb : Attain p b) (e : |a-b| ≤ t) :
    Trace (Witt.Rows.full p G a) (shift ⊤ b) t := by
  apply uniform e
  rw [← Witt.Rows.ker_nil (D:=G), ← RowAPI.ker_shift hG _ hb]
  rfl

end Trace
end OAI.NumberTheory.BSD.RADCOM.Rays
