module

public import OAI.NumberTheory.BSD.C04.ColSq
public import OAI.NumberTheory.BSD.C04.Face.Tangent

/-!
# Capacity of a face

Here we define both `cap` (capacity, from the positive definite
truncation) and `val` (ordinary determinant version). The effective
width `F.eff A` is computed with the chosen, not necessarily orthonormal,
basis `F.tangent`, so we include the Gram correction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Face

open Matrix

variable {ι κ R K : Type*}

section Measures
variable [Field R] [LinearOrder R]

/-- Product of thicknesses. -/
def prodThick (F : Face ι R) : R := ∏ w ∈ F.support, F.thick w

lemma prodThick_pos [IsStrictOrderedRing R] (F : Face ι R) : 0 < F.prodThick :=
  Finset.prod_pos fun _ hw => thick_pos hw

@[simp] lemma prodThick_bot : (⊥ : Face ι R).prodThick = 1 := by simp [prodThick]

lemma Free.prodThick_add {F : Face ι R} {w} (hw : F.Free w) {s} (hs : 0 < s) :
    (F.add w s).prodThick = s * F.prodThick := by
  classical
  rw [prodThick, hw.support_add hs, Finset.prod_insert hw.notMem, hw.add_self hs.le]
  rw [prodThick, Finset.prod_congr rfl (F.subset_add w s)]

variable [StarRing R] [TrivialStar R]

/-- Total width of the walls in the face. -/
def cost (F : Face ι R) : Herm ι R :=
  ∑ w ∈ F.support, F.thick w • w.sq R

@[simp] lemma cost_bot : (⊥ : Face ι R).cost = 0 := by simp [cost]

lemma Free.cost_add {F : Face ι R} {w} (hw : F.Free w) {s} (hs : 0 ≤ s) :
    (F.add w s).cost = F.cost + s • w.sq R := by
  classical
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rw [cost, hw.support_add hs, Finset.sum_insert hw.notMem, hw.add_self hs.le, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun v hv => by rw [F.subset_add w s v hv]

end Measures

section Eff
variable [Finite ι] [Zero R] [LE R] [Field K] [StarRing K] [CharZero K]

/-- Effective width on chosen tangent coordinates. -/
def eff (F : Face ι R) (A : Herm ι K) : Herm (Fin F.dim) K :=
  A.push (F.tangent K)

/-- Positivity on the tangent space. -/
def PD [PartialOrder K] (F : Face ι R) (A : Herm ι K) : Prop :=
  (F.eff A).PD

end Eff

section GramDet
variable [Field R] [StarRing R]

/-- Gram determinant of rows. -/
def gramDet [Finite ι] [Finite κ] (T : Matrix κ ι R) : R := ((1 : Herm ι R).push T).det

lemma gramDet_eq [TrivialStar R] [Fintype ι] [Fintype κ] [DecidableEq κ] (T : Matrix κ ι R) :
    gramDet T = (T * Tᵀ).det := by
  classical
  simp [gramDet, Herm.det_eq]

end GramDet

variable [Finite ι] [Field R] [StarRing R] [LinearOrder R]

/-- Gram weight. -/
def b (F : Face ι R) : R :=
  F.prodThick * gramDet (F.normals R)

variable [IsStrictOrderedRing R]

/-- Raw capacity: Gram weight times tangent determinant. -/
def val (F : Face ι R) (A : Herm ι R) : R :=
  F.b / gramDet (F.tangent R) * (F.eff A).det

def cap (F : Face ι R) (A : Herm ι R) : R :=
  F.b / gramDet (F.tangent R) * (F.eff A).delta

lemma PD.cap_eq_val {F : Face ι R} {A : Herm ι R} (h : F.PD A) :
    F.cap A = F.val A := by rw [cap, val, Herm.PD.delta h]

lemma cap_of_not {F : Face ι R} {A : Herm ι R} (h : ¬ F.PD A) :
    F.cap A = 0 := by rw [cap, Herm.delta_of_not h, mul_zero]

end OAI.NumberTheory.BSD.Face
