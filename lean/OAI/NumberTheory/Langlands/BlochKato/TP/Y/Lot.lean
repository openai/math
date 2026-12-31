module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Nick
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Breadth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Triangle

/-!
# Geometry of left boxes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Triangle

/-- Geometry parameters for a triangular interpolation.
`a`, `b` are auxiliary decrements. -/
structure Lot (P : Type) [AddCommGroup P] where
  d : Cost P
  x : ℕ
  y : ℕ
  p : P
  a : P
  b : P

namespace Lot

variable {P : Type} [AddCommGroup P] [Module ℝ P]
variable (L : Lot P)

/-- Box with fractional widths `s,t`. -/
def box (s t : I) : Cost P :=
  L.d - poi L.x ((1 - (s : ℝ)) • L.a) - poi L.y ((1 - (t : ℝ)) • L.b)

lemma box_x (s : I) : L.box s 1 = L.d - poi L.x ((1 - (s : ℝ)) • L.a) := by simp [box]
lemma box_y (t : I) : L.box 1 t = L.d - poi L.y ((1 - (t : ℝ)) • L.b) := by simp [box]
lemma box_one : L.box 1 1 = L.d := by simp [box]

lemma box_add_x (s t : I) :
    L.box s t + poi L.x ((1 - (s : ℝ)) • L.a) = L.box 1 t := by
  rw [box_y, box, sub_right_comm, sub_add_cancel]

lemma box_add_y (s t : I) :
    L.box s t + poi L.y ((1 - (t : ℝ)) • L.b) = L.box s 1 := by
  rw [box_x, box, sub_add_cancel]

variable [Lattice P]

variable (A : Chart P) (w : Widths)

structure Proper : Prop where
  ne : L.x ≠ L.y
  pa : Apart L.p L.a
  nn : 0 ≤ L.b
  wx : A.wide w (.inl L.x) L.d = A.width L.a
  wy : A.wide w (.inl L.y) L.d = A.width L.b
  match_x : A.width L.p = A.width L.a

namespace Proper

variable {L A w} (h : L.Proper A w)

include h

lemma wide_x (s t : I) :
    A.wide w (.inl L.x) (L.box s t) = s * A.width L.p := by
  rw [box, wide_sub_ne _ _ _ h.ne, wide_sub, h.wx, h.match_x, map_smul, smul_eq_mul,
    sub_mul, one_mul, sub_sub_cancel]

lemma wide_y (s t : I) :
    A.wide w (.inl L.y) (L.box s t) = t * A.width L.b := by
  rw [box, wide_sub, wide_sub_ne _ _ _ h.ne.symm, h.wy, map_smul, smul_eq_mul,
    sub_mul, one_mul, sub_sub_cancel]

lemma vol (s t : I) :
    A.vol w (L.box s t) = (s : ℝ) * t * A.vol w L.d := by
  rw [box, vol_sub_scale (lo t), vol_sub_scale (lo s), ← mul_assoc, mul_comm (t : ℝ)]
  · rw [h.wx, map_smul, smul_eq_mul]
  · rw [wide_sub_ne _ _ _ h.ne.symm, h.wy, map_smul, smul_eq_mul]

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

lemma grow {s t s' t' : I} (hs : s ≤ s') (ht : t ≤ t') : L.box s t ≤ L.box s' t' :=
  sub_le_sub
    (sub_le_sub le_rfl (poi_le_poi.mpr
      (smul_le_smul_of_nonneg_right (sub_le_sub_left (show (s : ℝ) ≤ _ from hs) _) h.pa.snd)))
    (poi_le_poi.mpr (smul_le_smul_of_nonneg_right (sub_le_sub_left (show (t : ℝ) ≤ _ from ht) _) h.nn))

lemma bound (s t : I) : L.box s t ≤ L.d :=
  (h.grow (top s) (top t)).trans L.box_one.le

end Proper

end Lot

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
