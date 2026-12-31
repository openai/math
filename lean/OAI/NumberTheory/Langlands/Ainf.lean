module

public import OAI.NumberTheory.Langlands.PerfectoidBasic
public import OAI.NumberTheory.Langlands.BallMap
public import OAI.NumberTheory.Langlands.WittFrobenius

import OAI.NumberTheory.Langlands.Witt.ThetaLift
import OAI.ArithmeticGeometry.Langlands.PadicAlg.PadicBall

/-!
# Ainf and Fontaine theta
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ_[p] B]
  [IsUltrametricDist B] [NormOneClass B] [NormPowClass B] [CompleteSpace B]

@[expose] public section

variable (A)

/-- Fontaine's ring of Witt vectors of the integral tilt. -/
abbrev Ainf := WittVector p (unitBall (Tilt p A))

/-- The rational version of Ainf. -/
abbrev AinfQ := Witt.Laurent p (unitBall (Tilt p A))

variable {p A}

/-- Integral version of untilt map. -/
def Tilt.sharpInt : unitBall (Tilt p A) →*₀ unitBall A where
  toFun x := ⟨Tilt.sharp x.val, by rw [mem_unitBall, Tilt.norm_sharp]; exact x.2⟩
  map_zero' := Subtype.ext (map_zero (Tilt.sharp (p := p)))
  map_one' := Subtype.ext (map_one (Tilt.sharp (p := p)))
  map_mul' x y := Subtype.ext (map_mul Tilt.sharp x.val y.val)

@[simp] lemma Tilt.coe_sharpInt (x : unitBall (Tilt p A)) :
    (sharpInt x : A) = sharp x.val := rfl

end

namespace Ainf

open ArithmeticGeometry.Langlands

private theorem exists_theta :
    ∃ f : Ainf p A →+* unitBall A, ∀ x, f (WittVector.teichmuller p x) = Tilt.sharpInt x := by
  let := PadicAlg.isAdicComplete_ball p A
  let : Fact ¬IsUnit (p : unitBall A) := ⟨PadicAlg.not_isUnit_p_ball p A⟩
  refine Witt.exists_theta_of_sharp p (R := unitBall (Tilt p A)) (O := unitBall A)
    (Tilt.sharpInt (p := p) (A := A)) (fun x y => (PadicAlg.p_dvd _).mpr ?_)
  exact (Tilt.norm_sharp_add_sub_le x.val y.val).trans
    (mul_le_of_le_one_right (PadicAlg.inv_pos_real p).le (max_le x.2 y.2))

variable (A) in
/-- Fontaine's theta homomorphism. -/
public def theta : Ainf p A →+* unitBall A :=
  (exists_theta p).choose

@[expose] public section

variable {p}

@[simp] lemma theta_teichmuller (x : unitBall (Tilt p A)) :
    theta p A (WittVector.teichmuller p x) = Tilt.sharpInt x :=
  (exists_theta p).choose_spec x

variable (p A)

/-- Twist theta by an integral power of Frobenius (both signs allowed). -/
def thetaIterate (i : ℤ) : Ainf p A →+* unitBall A :=
  (theta p A).comp (Witt.frob ^ i).toRingHom

@[simp] lemma thetaIterate_zero : thetaIterate p A 0 = theta p A := by
  unfold thetaIterate
  rw [zpow_zero]
  rfl

variable {p A}
@[simp] lemma thetaIterate_teichmuller (i : ℤ) (x : unitBall (Tilt p A)) :
    thetaIterate p A i (WittVector.teichmuller p x) =
      Tilt.sharpInt ((AG.pfrobEquiv _ p ^ i) x) := by
  change theta p A ((Witt.frob ^ i) _) = _
  rw [Witt.frob_zpow_teichmuller, theta_teichmuller]

end

private lemma unit :
    IsUnit (((unitBall A).subtype.comp (theta p A)) p) := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] A)]
  exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).map _

variable (A) in
/-- Fontaine theta with `p` inverted. -/
public def thetaQ : AinfQ p A →+* A :=
  IsLocalization.Away.lift _ (unit p)

variable {p}

@[simp] public lemma thetaQ_of (x : Ainf p A) :
    thetaQ p A (Witt.Laurent.of x) = theta p A x :=
  IsLocalization.Away.lift_eq _ (unit p) _

@[simp] public lemma thetaQ_teich (x : unitBall (Tilt p A)) :
    thetaQ p A (Witt.Laurent.teich p x) = Tilt.sharp x.val := by
  simp [Witt.Laurent.teich_def]

end Ainf
end OAI.NumberTheory.Langlands
