module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonGauge
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-! Gauge operations. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {p q r : V → Prop}
variable {i j k l : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]
variable [Fintype l] [DecidableEq l]
variable {D D' D'' : GL i K} {E E' : GL j K} {F : GL k K} {G : GL l K}
variable {f : Matrix j i K} {g : Matrix k j K} {h : Matrix l k K}

lemma Inherit.tens [MulTo p q r] (a : Inherit p D E f) (b : Inherit q F G h) :
    Inherit r (glTens (D,F)) (glTens (E,G)) (f ⊗ₖ h) := by
  obtain ⟨_,ha,u⟩ := a.split
  obtain ⟨_,hb,v⟩ := b.split
  refine ⟨a.gaze.tens b.gaze, _, ?_, u.tens v⟩
  rw [← mul_kronecker_mul,ha,hb,one_kronecker_one]

lemma Inherit.sum [AddCut p] (a : Inherit p D E f) (b : Inherit p F G h) :
    Inherit p (glSum (D,F)) (glSum (E,G)) (fromBlocks f 0 0 h) := by
  obtain ⟨_,ha,u⟩ := a.split
  obtain ⟨_,hb,v⟩ := b.split
  refine ⟨a.gaze.sum b.gaze, _, ?_, u.sum v⟩
  simp [fromBlocks_multiply, ha,hb,fromBlocks_one]

lemma Descend.tens [MulTo p q r] (a : Descend p D E f) (b : Descend q F G h) :
    Descend r (glTens (D,F)) (glTens (E,G)) (f ⊗ₖ h) := by
  obtain ⟨_,ha,u⟩ := a.split
  obtain ⟨_,hb,v⟩ := b.split
  refine ⟨a.gaze.tens b.gaze, _, ?_, u.tens v⟩
  rw [← mul_kronecker_mul,ha,hb,one_kronecker_one]

lemma Descend.sum [AddCut p] (a : Descend p D E f) (b : Descend p F G h) :
    Descend p (glSum (D,F)) (glSum (E,G)) (fromBlocks f 0 0 h) := by
  obtain ⟨_,ha,u⟩ := a.split
  obtain ⟨_,hb,v⟩ := b.split
  refine ⟨a.gaze.sum b.gaze, _, ?_, u.sum v⟩
  simp [fromBlocks_multiply, ha,hb,fromBlocks_one]

lemma Inherit.mk' {m : Matrix j i K} (hf : f * D.val = E.val * m) (hm : MaxEntry p m)
    {w : Matrix i j K} (h : w * m = 1) (hw : MaxEntry p w) :
    Inherit p D E f := by
  let r := D.val * w * E⁻¹.val
  have hr : r * E.val = D.val * w := by
    unfold r
    rw [Matrix.mul_assoc, E.inv_mul, Matrix.mul_one]
  refine ⟨ComparisonGauge.iff.mpr ⟨_,hm,hf⟩,r,?_,ComparisonGauge.iff.mpr ⟨_,hw,hr⟩⟩
  have := msq_comp hr hf
  apply D.isUnit.mul_right_cancel
  rw [this,h,mul_one,one_mul]

lemma Descend.mk' {m : Matrix j i K} (hf : f * D.val = E.val * m) (hm : MaxEntry p m)
    {w : Matrix i j K} (h : m * w = 1) (hw : MaxEntry p w) :
    Descend p D E f := by
  have : Inherit p (glDual E) (glDual D) fᵀ :=
    Inherit.mk' (msq_dual hf) hm.transpose
      (by rw [← transpose_mul, h, transpose_one]) hw.transpose
  exact this.dual

variable [AddCut p] [OneCut p]

open MatrixApprox

omit [Fintype i] [Fintype j] [DecidableEq i] in
lemma max_basisMap (e : i → j) : MaxEntry p (basisMap K e) := by
  intro a b
  rw [basisMap_apply]
  split
  · exact Holds.one
  · exact Holds.zero

lemma inherit_reindex (D : GL i K) (e : i ≃ j) :
    Inherit p D (glReindex e D) (basisMap K e) :=
  Inherit.mk' (msq_glReindex e D) (max_basisMap _)
    (basisMap_symm_mul e) (max_basisMap _)

lemma descend_reindex (D : GL i K) (e : i ≃ j) :
    Descend p D (glReindex e D) (basisMap K e) :=
  Descend.mk' (msq_glReindex e D) (max_basisMap _)
    (basisMap_symm_mul e.symm) (max_basisMap _)

end OAI.AlgebraicGeometry.ZilberPink.Availability
