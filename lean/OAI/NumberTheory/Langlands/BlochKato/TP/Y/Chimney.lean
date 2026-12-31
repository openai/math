module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Cofinal

/-!
# Seam geometry via vertical slots
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

section

variable {U : Type} [AddCommGroup U] [PartialOrder U] [Module ℝ U]

def chimney (d a : U) : Set U := {e | ∃ t : ℝ, e ≤ d + t • a}

lemma chimney_self (d a : U) : d ∈ chimney d a := ⟨0, by simp⟩

lemma chimney_directed [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
    (d : U) {a : U} (ha : 0 ≤ a) : DirectedOn (· ≤ ·) (chimney d a) := by
  rintro _ ⟨s, hs⟩ _ ⟨t, ht⟩
  exact ⟨d + max s t • a, ⟨_,le_rfl⟩,
    hs.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right (le_max_left ..) ha)),
    ht.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right (le_max_right ..) ha))⟩

end

open Pad Mark Triangle

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- Geometry of a seam, with unit auxiliary pole. -/
structure Lintel (P : Type) where
  x : ℕ
  y : ℕ
  p : P
  a : P
  height : ℝ

namespace Lintel

variable (X : Lintel P) (A : Chart P) (w : Widths) (d : Cost P)

def aux : Cost P := poi X.x X.a + poi X.y X.a

def lot : Lot P := ⟨d, X.x, X.y, X.p, A.width X.p • X.a, X.height • X.a⟩

structure Proper : Prop where
  ne : X.x ≠ X.y
  pa : Apart X.p X.a
  unit : A.width X.a = 1
  nn : 0 ≤ X.height
  wx : A.wide w (.inl X.x) d = A.width X.p
  wy : A.wide w (.inl X.y) d = X.height

namespace Proper

variable {X A w d} (h : X.Proper A w d)
include h

lemma widen {z : ℕ} (hx : X.x ≠ z) (hy : X.y ≠ z) (l : P) :
    X.Proper A w (d + poi z l) where
  ne := h.ne
  pa := h.pa
  unit := h.unit
  nn := h.nn
  wx := by rw [wide_add_ne _ _ _ hx, h.wx]
  wy := by rw [wide_add_ne _ _ _ hy, h.wy]

lemma width_a : A.width (X.lot A d).a = A.width X.p := by
  simp [lot, h.unit]

lemma width_b : A.width (X.lot A d).b = X.height := by
  simp [lot, h.unit]

variable [IsOrderedAddMonoid P]

lemma aux_nonneg : 0 ≤ X.aux :=
  add_nonneg (poi_nonneg.mpr h.pa.snd) (poi_nonneg.mpr h.pa.snd)

variable [PosSMulMono ℝ P]

lemma proper : (X.lot A d).Proper A w where
  ne := h.ne
  pa := h.pa.smul (width_nonneg _ h.pa.fst)
  nn := smul_nonneg h.nn h.pa.snd
  wx := h.wx.trans h.width_a.symm
  wy := h.wy.trans h.width_b.symm
  match_x := h.width_a.symm

lemma reach (s t : I) {e} (he : e ∈ chimney d X.aux) :
    e ∈ chimney ((X.lot A d).box s t) X.aux := by
  obtain ⟨r, hr⟩ := he
  let u := (1 - (s : ℝ)) * A.width X.p
  let v := (1 - (t : ℝ)) * X.height
  refine ⟨max u v + r, hr.trans ?_⟩
  rw [add_smul, ← add_assoc]
  apply add_le_add _ le_rfl
  simp only [Lot.box, lot, smul_smul]
  rw [sub_sub, ← sub_le_iff_le_add', sub_sub_cancel, aux, smul_add, ← map_smul, ← map_smul]
  exact add_le_add
    (poi_le_poi.mpr (smul_le_smul_of_nonneg_right (le_max_left u v) h.pa.snd))
    (poi_le_poi.mpr (smul_le_smul_of_nonneg_right (le_max_right u v) h.pa.snd))

lemma square {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
    {W : Cost P → Submodule E.R G} {Y : Mark (Cost P) (Submodule E.R G)}
    (hy : Valid W Y)
    (hv : Vertical A w X.x X.y X.p X.a X.height
      (fun d => (W d).toAddSubgroup) (fun d s => (Y d s).toAddSubgroup)) :
    (X.lot A d).Square (chimney d X.aux) W Y := by
  refine Lot.square_of_cofinal hy (chimney_self d X.aux) (chimney_directed d h.aux_nonneg) ?_
  intro s t e he
  obtain ⟨r, hr⟩ := h.reach s t he
  obtain ⟨m, hm, span, disj⟩ := hv s t (lo s) (hi s) (lo t) (hi t)
    ((X.lot A d).box s t) (h.proper.wide_x s t)
    ((h.proper.wide_y s t).trans (by rw [h.width_b])) r
  refine ⟨(X.lot A d).box s t + m • X.aux, ⟨m, add_le_add (h.proper.bound _ _) le_rfl⟩,
    hr.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right hm h.aux_nonneg)), ?_, ?_⟩
  · apply (Submodule.toAddSubgroup_le _ _).mp
    rw [Submodule.sup_toAddSubgroup, Submodule.sup_toAddSubgroup]
    exact span
  · rw [disjoint_iff]
    apply Submodule.toAddSubgroup_injective
    have meet (a b : Submodule E.R G) :
        (a ⊓ b).toAddSubgroup = a.toAddSubgroup ⊓ b.toAddSubgroup := rfl
    rw [meet, Submodule.sup_toAddSubgroup]
    exact disj

end Proper
end Lintel
end OAI.NumberTheory.Langlands.BlochKato.TP.Y
