module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Absolute
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Derivatives
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Integrability
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Localization

/-!
# Pairing equation on the strip
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

namespace Stage

variable {s : P.Strip} {V : Coeff s.total.H n}
  {h : P.A[X]} {δ : n → ℤ} (t : Stage V h δ)

namespace Logarithmic

variable {t} {num : Option ι → Matrix n n P.A[X]} {M : Matrix n n P.A[X]}

private lemma back {A : Type} [CommRing A] [Algebra ℚ A] (J : GL n A)
    {D : Derivation ℚ A A} {L : Matrix n n A}
    (e : J.val.map D = Lᵀ * J.val + J.val * L) :
    (J⁻¹).val.map D = -(L * (J⁻¹).val + (J⁻¹).val * Lᵀ) := by
  -- As OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Inf
  have prod (a b : Matrix n n A) : (a * b).map D = a.map D * b + a * b.map D := by
    ext
    simp [Matrix.mul_apply,D.leibniz,mul_comm,Finset.sum_add_distrib,add_comm]
  have one : (1 : Matrix n n A).map D = 0 := by
    ext; simp [one_apply,apply_ite D]
  have eq := prod J.val (J⁻¹).val
  rw [Units.mul_inv,one,e,add_mul,mul_assoc,Units.mul_inv,mul_one,mul_assoc] at eq
  apply J.mul_right_inj.mp
  rw [mul_neg,mul_add, ← mul_assoc J.val (J⁻¹).val,Units.mul_inv,one_mul]
  rw [add_comm Lᵀ] at eq
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm,← eq])

lemma pos_rate (y : t.Logarithmic num M)
    {k : ℕ} {T : Matrix n n P.A[X]}
    (e : T.map s.ringMap = s.ringMap s.poly ^ k • V.J.val) :
    rate (P.lineD none) s.poly k T = (num none)ᵀ * T + T * num none := by
  have v : V.J.val.map (s.total.partialD none) =
      (conn V none)ᵀ * V.J.val + V.J.val * conn V none :=
    t.sound.pair_omega none
  apply act_inj s.ringMap_injective
  dsimp only
  rw [act_add,Matrix.map_mul,Matrix.map_mul, transpose_map,e,y.conn_eq,
    rate_map_cancel (s.partial_ringMap _) e,v]
  simp only [transpose_smul,smul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [pow_succ,mul_comm (s.ringMap s.poly)]

lemma inv_rate (y : t.Logarithmic num M)
    {k : ℕ} {T : Matrix n n P.A[X]}
    (e : T.map s.ringMap = s.ringMap s.poly ^ k • (V.J⁻¹).val) :
    num none * T + T * (num none)ᵀ + rate (P.lineD none) s.poly k T = 0 := by
  have v : (V.J⁻¹).val.map (s.total.partialD none) =
      -(conn V none * (V.J⁻¹).val + (V.J⁻¹).val * (conn V none)ᵀ) :=
    back _ (t.sound.pair_omega none)
  apply act_inj s.ringMap_injective
  dsimp only
  rw [act_add,act_add,Matrix.map_mul,Matrix.map_mul, transpose_map,e,y.conn_eq,
    rate_map_cancel (s.partial_ringMap _) e,v]
  simp only [transpose_smul,smul_neg,smul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [pow_succ,mul_comm (s.ringMap s.poly),add_neg_cancel]
  simp
