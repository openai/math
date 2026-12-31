module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ring
public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ring
import OAI.NumberTheory.Langlands.Ainf.Kernel

/-!
# Digit algebras: kernel and lifting through theta
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement

open ArithmeticGeometry.Langlands

open DigitRing

attribute [local instance 1] digitQp

variable (p : ℕ) [Fact p.Prime]

/-- The ξ chosen in measurements W. (Not the cyclotomic convention.) -/
@[expose] public def kernelXi : AinfC p := p - boxBracket p 1

private lemma generator : Ainf.Generator (kernelXi p) := by
  have ez : boxTilt p 1 = Tilt.pFlat p :=
    Subtype.ext ((boxTilt_val p zero_le_one).trans (Tilt.scale_one p))
  rw [kernelXi, boxBracket_eq, ez]
  apply Ainf.generator_of_norm
  · rw [map_sub, map_natCast, Ainf.theta_teichmuller, sub_eq_zero]
    apply Subtype.ext
    rw [Tilt.coe_sharpInt, Tilt.sharp_pFlat]
    exact map_natCast (unitBall (Cp p)).subtype p
  · change ‖WittVector.constantCoeff ((p : AinfC p) - WittVector.teichmuller p (Tilt.pFlat p))‖ = _
    rw [map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, norm_neg]
    rw [show WittVector.constantCoeff (WittVector.teichmuller p (Tilt.pFlat p)) = _
      from WittVector.teichmuller_coeff_zero p (Tilt.pFlat p), Tilt.norm_pFlat]

variable {p}
variable {A : Type 1} [NormedCommRing A] [NormedAlgebra (Cp p) A]
  [NormPowClass A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A]
variable {B : Type 1} [NormedCommRing B] [NormedAlgebra (Cp p) B]
  [NormPowClass B] [NormOneClass B] [CompleteSpace B] [IsUltrametricDist B]

public lemma theta_eq_zero (x : DigitRing p A) :
    theta x = 0 ↔ ∃ y : DigitRing p A, kernelXi p • y = x := by
  have e : theta x = 0 ↔ Ainf.theta p A x = 0 :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  erw [e, (generator p).map_algebra.theta_eq_zero, dvd_def]
  exact exists_congr fun _ => by erw [Algebra.smul_def]; exact eq_comm

variable (p)

public lemma lift_roots (u : ℕ → A) (hu : ∀ i, u (i+1) ^ p = u i) (h : ‖u 0‖ ≤ 1) :
    ∃ x : DigitRing p A, theta x = u 0 := by
  let z : unitBall (Tilt p A) := ⟨⟨u,hu⟩, by
    rw [mem_unitBall, ← Tilt.norm_sharp]
    exact h⟩
  refine ⟨WittVector.teichmuller p z, ?_⟩
  exact congrArg Subtype.val (Ainf.theta_teichmuller z)

variable (f : A →+* B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)

/-- Digit map along a world extension (or any contractive ring map). -/
public def along : DigitRing p A →+* DigitRing p B :=
  Ainf.map p f hf

private lemma frob (x : DigitRing p A) :
    phi (along p f hf x) = along p f hf (phi x) := by
  change Witt.frob (Ainf.map _ _ _ _) = Ainf.map p f hf (Witt.frob x)
  ext i : 1
  erw [Witt.coeff_frob, Ainf.coeff_map, Ainf.coeff_map, Witt.coeff_frob, map_pow]

private lemma next_phi (i : ℤ) (x : DigitRing p A) :
    (phi ^ (i+1)) x = phi ((phi ^ i) x) := by
  rw [add_comm, zpow_one_add]; rfl

private lemma frob_pow (x : DigitRing p A) (i : ℤ) :
    (phi ^ i) (along p f hf x) = along p f hf ((phi ^ i) x) := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero]; rfl
  | succ n ih => rw [next_phi, next_phi, ih, frob]
  | pred n ih =>
    apply phi.injective
    rw [frob, ← next_phi, ← next_phi, sub_add_cancel]
    exact ih

public lemma ghost_along (x : DigitRing p A) (i : ℤ) :
    ghost i (along p f hf x) = f (ghost i x) := by
  change theta ((phi ^ i) _) = _
  rw [frob_pow]
  exact congrArg Subtype.val (Ainf.theta_map f hf ((phi ^ i) x))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitSupplement
