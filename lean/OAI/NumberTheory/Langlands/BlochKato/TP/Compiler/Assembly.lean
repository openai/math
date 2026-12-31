module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Plan
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.StencilTools

/-!
# Assembling the stencils
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
open Spec
noncomputable section

variable {α R T : Type}

namespace Stencil

/-- Extend exponents by zero. -/
def stretch (β : Type) : (α → ℤ) ↪ (α ⊕ β → ℤ) :=
  ⟨fun z => Sum.elim z 0,
    fun _ _ h => funext fun i => congrFun h (.inl i)⟩

variable [Ring R]

def grow (β : Type) (s : Stencil α R) : Stencil (α ⊕ β) R :=
  Finsupp.embDomain (stretch β) s

variable {β : Type} {s : Stencil α R}

lemma grow_coeff (z : α → ℤ) :
    s.grow β (stretch β z) = s z := by simp [grow]

lemma grow_used {v : α ⊕ β → ℤ} (hv : s.grow β v ≠ 0) :
    ∃ z, s z ≠ 0 ∧ stretch β z = v := by
  rw [← Finsupp.mem_support_iff, grow, Finsupp.support_embDomain] at hv
  simpa [Finsupp.mem_support_iff] using hv

lemma total_grow : (s.grow β).total = s.total := by
  rw [total, grow, Finsupp.sum_embDomain]
  rfl

lemma slice_grow (i : α) (k : ℤ) :
    (s.grow β).slice (.inl i) k = s.slice i k := by
  rw [slice, grow, Finsupp.sum_embDomain]
  rfl

lemma On.grow {i : α} (h : s.On i) :
    (s.grow β).On (.inl i) := by
  intro v hv
  obtain ⟨z,hz,rfl⟩ := grow_used hv
  rintro (k|k) hk
  · exact h z hz k (mt (congrArg _) hk)
  · rfl

lemma OnPair.grow {i j : α} (h : s.OnPair i j) :
    (s.grow β).OnPair (.inl i) (.inl j) := by
  intro v hv
  obtain ⟨z,hz,rfl⟩ := grow_used hv
  rintro (k|k) hi hj
  · exact h z hz k (mt (congrArg _) hi) (mt (congrArg _) hj)
  · rfl

lemma Thin.grow (h : s.Thin) : (s.grow β).Thin := by
  obtain ⟨i,a,h⟩ := h
  refine ⟨.inl i, stretch β a, fun v hv => ?_⟩
  obtain ⟨z,hz,rfl⟩ := grow_used hv
  rintro (k|k) hk
  · exact h z hz k (mt (congrArg _) hk)
  · rfl

lemma Narrow.grow (h : s.Narrow) : (s.grow β).Narrow := by
  obtain ⟨i,j,a,h⟩ := h
  refine ⟨.inl i, .inl j, stretch β a, fun v hv => ?_⟩
  obtain ⟨z,hz,rfl⟩ := grow_used hv
  rintro (k|k) hi hj
  · exact h z hz k (mt (congrArg _) hi) (mt (congrArg _) hj)
  · rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma post_stretch (N : ℕ) (z : α → ℤ) (k : β) :
    post N (stretch β z) (.inr k) = 0 := by
  simp [post, point, stretch]

lemma Fits.grow {N : ℕ} {D : ℝ} {b : Box (α ⊕ β)}
    {shift : R → Box (α ⊕ β) → Prop} (h : Laws shift) (hD : 0 ≤ D)
    (hs : s.Fits (fun x c => shift x (Sum.elim c 0)) N D (fun i => b (.inl i)))
    (hb : ∀ k, 0 ≤ b (.inr k)) :
    (s.grow β).Fits shift N D b := by
  have hp : 0 ≤ pad (ι := α ⊕ β) (D/N) := pad_nonneg (by positivity)
  constructor
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := grow_used hv
    rintro (k|k)
    · exact hs.price z hz k
    · rw [post_stretch]
      exact add_nonneg (hb k) (hp _)
  · intro v
    by_cases hv : s.grow β v = 0
    · rw [hv]; exact h.zero _
    obtain ⟨z,hz,rfl⟩ := grow_used hv
    rw [grow_coeff]
    apply h.mono (hs.piece z)
    rintro (k|k)
    · exact le_rfl
    · rw [Pi.add_apply, post_stretch, zero_add]
      exact hp _

end Stencil

lemma Checked.grow [Ring R] {s : T → Stencil α R} {q : Word T}
    (h : Checked s q) (β : Type) :
    Checked (fun t => (s t).grow β) q := by
  cases h with
  | exact _ ht eq =>
    exact .exact _ (fun t h => (ht t h).grow) (by simpa only [Stencil.total_grow] using eq)
  | fold l i j hne hd hx eq =>
    exact .fold _ (.inl i) (.inl j) (mt Sum.inl.inj hne)
      (fun p h => (hd p h).grow) (fun p h => (hx p h).grow)
      (by simpa only [Stencil.total_grow, Stencil.slice_grow] using eq)

open Stencil

lemma parked [Nonempty α] [Ring R]
    {shift : R → Box α → Prop} (h : Laws shift)
    {N : ℕ} {D : ℝ} (hN : 0 < N) (hD : 1 ≤ D)
    {v : α → ℝ} {x : R} (hx : shift x (point v)) {b : Box α} (hb : point v ≤ b) :
    ∃ s : Stencil α R, s.total = x ∧ s.Thin ∧ s.Fits shift N D b := by
  let z (i : α) := ⌊v i * N⌋
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpad : 0 ≤ D / N := div_nonneg (zero_le_one.trans hD) hpos.le
  have hl (i : α) : (z i : ℝ) / N ≤ v i :=
    (div_le_iff₀ hpos).mpr (Int.floor_le _)
  have hu (i : α) : v i ≤ (z i : ℝ) / N + D / N := by
    rw [← add_div, le_div_iff₀ hpos]
    exact (Int.lt_floor_add_one _).le.trans (add_le_add le_rfl hD)
  refine ⟨single z x, total_single .., thin_single .., fits_single h ?_ ?_⟩
  · apply le_trans _ (add_le_add hb le_rfl)
    exact fun i => ⟨(hl i).trans (le_add_of_nonneg_right hpad),
      show -((z i : ℝ) / N) ≤ -(v i) + D/N by linarith [hu i]⟩
  · exact h.mono hx fun i =>
      ⟨hu i, (neg_le_neg (hl i)).trans (le_add_of_nonneg_right hpad)⟩

namespace Mount.Plan

open Binomial MPoly

public theorem assembly
    {n : ℕ} [NeZero n] {p : Plan n T}
    {B : T → Box (Axes n)} {E : Set (Word T)}
    (hp : p.Valid B) {D : ℝ} (hD : 1 ≤ D) {N : ℕ} (hN : 0 < N)
    [Ring R] {yshift : R → Box (Fin n) → Prop} {s : T → Stencil (Fin n) R}
    (ha : p.Arithmetic yshift s B E N D)
    {S : Type} [CommRing S]
    {shift : S → Box (Axes n) → Prop} (h : Laws shift)
    (φ : R →+* S) (hφ : ∀ x c, yshift x c → shift (φ x) (Sum.elim c 0))
    (move : Fin n → Fin n → ℝ → S)
    (hm : ∀ i j r, shift (move i j r) (spot i j r))
    (hmul : ∀ i j r, move i j r * move i j (-r) = 1)
    (hink : ∀ i, ∃ ink : Ink (Fin n) S, ink.Raw ∧
      (∀ x h w, ink.ok x h w → shift x (envelope (read i) h w)) ∧
      ink.Anchored (fun a r => φ (s ((p.contact i).scalar a r)).total)
        (fun j r => move i j r)) :
    ∃ s', p.layout.Stage shift s' B E N D := by
  have make (t : T) :
      ∃ u : Stencil (Axes n) S,
        u.Fits shift N D (B t) ∧ u.Narrow ∧
        (p.Y t → u = ((s t).along φ).grow _) ∧
        (∀ i j r, t = p.mark i j r → u.total = move i j r ∧ u.Thin) := by
    by_cases hy : p.Y t
    · refine ⟨_, ?_, ((ha.narrow t hy).along φ).grow, fun _ => rfl, ?_⟩
      · exact Fits.grow h (zero_le_one.trans hD)
          ((ha.fits t hy).along φ hφ) (hp.y t hy).2
      · rintro i j r rfl; exact ((hp.mark i j r).1 hy).elim
    by_cases hm' : ∃ i j r, t = p.mark i j r
    · obtain ⟨i,j,r,rfl⟩ := hm'
      obtain ⟨u,hu,ht,hf⟩ := parked h hN hD (hm i j r) (hp.mark i j r).2.2
      refine ⟨u,hf,ht.narrow,fun e => (hy e).elim,?_⟩
      intro i' j' r' he
      obtain ⟨rfl,rfl,rfl⟩ := hp.unique _ _ _ _ _ _ he
      exact ⟨hu,ht⟩
    · exact ⟨0, fits_zero h, thin_zero.narrow, fun e => (hy e).elim,
        fun i j r e => (hm' ⟨i,j,r,e⟩).elim⟩
  choose s' hf hn hy hu using make
  have hm' i j r := hu _ i j r rfl
  refine ⟨s',h,fun t _ => hf t,fun t _ => hn t,?_,?_,?_,?_⟩
  · intro i a hai han r hr
    change (s' ((p.contact i).scalar a r)).Thin
    rw [hy _ (hp.scalar i a hai han r hr)]
    exact ((ha.scalar i a hai han r hr).along φ).grow
  · intro i j r hr
    change (s' ((p.contact i).marker j r)).Thin
    rw [hp.marker i j r hr]
    exact (hm' i j r).2
  · intro i
    obtain ⟨ink,hr,hs,hanc⟩ := hink i
    refine ⟨ink,hr,hs,⟨?_,?_⟩⟩
    · intro a hai han r hr
      change ink.Twin _ (s' ((p.contact i).scalar a r)).total
      rw [hy _ (hp.scalar i a hai han r hr), total_grow, total_along]
      exact hanc.scalar a hai han r hr
    · intro j r hr
      change ink.Twin _ (s' ((p.contact i).marker j r)).total
      rw [hp.marker i j r hr, (hm' i j r).1]
      exact hanc.marker j r hr
  · intro q hq
    rcases ha.check q hq with ⟨hv,hc⟩ | ⟨i,j,r,rfl⟩ | hb
    · exact .inl ⟨fun t ht => (hp.y t (hv t ht)).1,
        ((hc.along φ).grow _).congr fun t ht => (hy t (hv t ht)).symm⟩
    · refine .inl ⟨?_,.exact _ ?_ ?_⟩
      · simpa [inverse, Word.vars_diff] using
          And.intro (hp.mark i j r).2.1 (hp.mark i j (-r)).2.1
      · simpa [inverse, Word.vars_diff] using
          And.intro (hm' i j r).2 (hm' i j (-r)).2
      · simp [inverse, Word.eval_diff_zero, (hm' i j r).1, (hm' i j (-r)).1, hmul]
    · exact .inr hb

end Mount.Plan
end
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
