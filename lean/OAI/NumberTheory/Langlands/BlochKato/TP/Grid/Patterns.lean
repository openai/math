module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Setup
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory

/-!
# Substitution pattern for a contact pair
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


structure Cut (P S : Type) where
  edge : S
  vert : P
  horiz : P

instance {P S : Type} [Zero P] [Zero S] : Nonempty (Cut P S) :=
  ⟨⟨0,0,0⟩⟩

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {x y : ℕ} {d e f b : Twist P S} {m r : P}
variable {l k : Cut P S}

def Cut.delta (l : Cut P S) (x y : ℕ) : Twist P S :=
  seam x y l.edge + mark y l.vert + mark x l.horiz

def Cut.Seen (l : Cut P S) (t : Request P S) : Prop :=
  l.edge ∈ t.tests ∧ l.vert ∈ t.avoid

namespace Space

structure Pattern (s : Space P S) (x y : ℕ) (d e f b : Twist P S)
    (r : P) (l k : Cut P S) : Prop where
  left : e = d - l.delta x y
  right : f = d - k.delta x y
  bottom : b = d - l.delta x y - k.delta x y
  eff₁ : s.Effective l.edge
  eff₂ : s.Effective k.edge
  sep : s.sep l.edge k.edge
  off : Off l.vert k.vert
  off₁ : Off l.vert r
  off₂ : Off k.vert r

variable {s : Space P S}
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

def Matches (s : Space P S) (x y : ℕ) (d e f b : Twist P S) : Prop :=
  s.Contact x y (d - e) (d - f) ∧ b = e + f - d

theorem Matches.order (h : s.Matches x y d e f b) :
    e ≤ d ∧ f ≤ d ∧ b ≤ e ∧ b ≤ f := by
  obtain ⟨⟨p,q,m,n,hp,hq,-,hm,hn,-,hl,hr⟩,rfl⟩ := h
  have he : e ≤ d := sub_nonneg.mp (hl.ge.trans' (add_nonneg
    (seam_nonneg hp.1) (mark_nonneg.mpr hm)))
  have hf : f ≤ d := sub_nonneg.mp (hr.ge.trans' (add_nonneg
    (seam_nonneg hq.1) (mark_nonneg.mpr hn)))
  exact ⟨he,hf,sub_le_iff_le_add.mpr (add_le_add le_rfl hf),
    by rw [add_comm]; exact sub_le_iff_le_add.mpr (add_le_add le_rfl he)⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem Matches.direct (h : s.Matches x y d e f b) :
    ∃ l k, s.Pattern x y d e f b 0 l k := by
  obtain ⟨⟨p,q,m,n,hp,hq,h,hm,hn,ho,hl,hr⟩,rfl⟩ := h
  refine ⟨⟨p,m,0⟩,⟨q,n,0⟩,?_,?_,?_,hp,hq,h,ho,(Off.zero hm).symm,(Off.zero hn).symm⟩
  · simp [Cut.delta, ← hl]
  · simp [Cut.delta, ← hr]
  simp [Cut.delta, ← hl, ← hr]
  abel

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem Matches.reverse (h : s.Matches x y d e f b) (ok : s.OK) (hr : 0 ≤ r) :
    ∃ l k, s.Pattern y x d e f b r l k := by
  obtain ⟨⟨p,q,m,n,hp,hq,h,-,-,-,hl,hf⟩,rfl⟩ := h
  refine ⟨⟨turn p,0,m⟩,⟨turn q,0,n⟩,?_,?_,?_,
    ⟨turn_nonneg.mpr hp.1, ok.turn_mem hp.2⟩, ⟨turn_nonneg.mpr hq.1, ok.turn_mem hq.2⟩,
    ok.sep_turn h, .zero le_rfl, .zero hr, .zero hr⟩
  · simp [Cut.delta,seam_turn, ← hl]
  · simp [Cut.delta,seam_turn, ← hf]
  simp [Cut.delta,seam_turn, ← hl, ← hf]
  abel

def vert (s : Space P S) (t : Request P S) (m : P) (l : Cut P S) : P :=
  l.vert + s.bite t m l.edge

variable {t : Request P S}

omit [IsOrderedAddMonoid S] in
theorem Pattern.verts (h : s.Pattern x y d e f b r l k) (hl : l.Seen t) (hk : k.Seen t)
    (hr : r ∈ t.avoid) (hm : s.Ready t m) :
    Off (s.vert t m l) (s.vert t m k) ∧ Off (s.vert t m l + s.vert t m k) r := by
  have h₁ := hm.avoids hl.1 h.eff₁ hk.2
  have h₂ := hm.avoids hk.1 h.eff₂ hl.2
  have h₃ := hm.avoids hl.1 h.eff₁ hr
  have h₄ := hm.avoids hk.1 h.eff₂ hr
  have h₅ := hm.apart hl.1 h.eff₁ hk.1 h.eff₂ h.sep
  rw [abs_of_nonneg h.off.right] at h₁
  rw [abs_of_nonneg h.off.left] at h₂
  rw [abs_of_nonneg h.off₁.right] at h₃ h₄
  exact ⟨(h.off.symm.add h₂.symm).symm.add ((h₁.add h₅.symm).symm),
    (h.off₁.add h₃.symm).add (h.off₂.add h₄.symm)⟩

end Space

namespace Model.OK

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {s : Space P S} {E : Point} {M : Model s E}
variable {t : Request P S}
variable (ok : M.OK)
include ok

theorem replace (hxy : x ≠ y) (hm : s.Ready t m)
    (hl : l.Seen t) (he : s.Effective l.edge) (d : Twist P S) :
    M.Bridge x y m (d - l.delta x y) (d - mark y (s.vert t m l)) t.ε := by
  have h := ok.bridge_jaw (d := d - mark y l.vert) hxy hm.nonneg t.pos.le he (hm.jaw hl.1 he)
  rw [Space.vert, map_add, ← sub_sub]
  rw [Cut.delta,add_comm (seam x y l.edge), ← sub_sub, ← sub_sub]
  exact h.left .cut

theorem replace_both (hxy : x ≠ y) (hm : s.Ready t m) (h : s.Pattern x y d e f b r l k)
    (hl : l.Seen t) (hk : k.Seen t) :
    M.Bridge x y m b (d - mark y (s.vert t m l + s.vert t m k)) (t.ε + t.ε) := by
  rw [h.bottom, map_add, ← sub_sub]
  apply (ok.replace hxy hm hk h.eff₂ _).trans
  rw [sub_right_comm, sub_right_comm d (mark y (s.vert t m l))]
  exact ok.replace hxy hm hl h.eff₁ _

end Model.OK

omit [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S] in
theorem fresh_seen {I : ℕ → Type} (hI : ∀ n, Finite (I n)) (l : RowsOf I (Cut P S)) :
    ∀ᶠ a in fresh P S, ∀ n i, (l n i).Seen (a n) := by
  filter_upwards [fresh_tests P hI (fun n i ↦ (l n i).edge),
    fresh_avoid S hI (fun n i ↦ (l n i).vert)]
  exact fun _ ht ha n i ↦ ⟨ht n i,ha n i⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
