module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameFamily
public import Mathlib.RingTheory.Nilpotent.Exp
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Exponential solution for formal transport
-/

open PowerSeries Matrix
open scoped LaurentSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

variable {K : Type} [Field K] [CharZero K] {n : Type} [DecidableEq n] [Fintype n]

variable (N : Sq n K)

private lemma d_pow (b : K⟦X⟧) (i : ℕ) :
    ((b • castA N)^(i+1)).map (derivative (R := K)) =
      (i+1 : ℚ) • ((b • castA N)^i * (derivative (R := K) b • castA N)) := by
  have c (k : ℕ) : castA N ^ k = castA (N^k) :=
    (_root_.map_pow ((algebraMap K K⟦X⟧).mapMatrix) _ _).symm
  rw [smul_pow, smul_pow, mul_smul_comm, smul_mul_assoc, ← pow_succ, c]
  ext j k : 1
  change derivative (R := K) (b ^ (i+1) * C ((N ^ (i+1)) j k)) =
    (i+1 : ℚ) • (derivative (R := K) b * (b ^ i * C ((N ^ (i+1)) j k)))
  rw [Derivation.leibniz, derivative_C, Derivation.leibniz_pow,
    Nat.add_sub_cancel,Algebra.smul_def (i+1 : ℚ)]
  simp
  ring

open IsNilpotent

private lemma d_exp (b : K⟦X⟧) (h : IsNilpotent (b • castA N)) :
    (IsNilpotent.exp (b • castA N)).map (derivative (R := K)) =
      IsNilpotent.exp (b • castA N) * (derivative (R := K) b • castA N) := by
  let D : Sq n K⟦X⟧ →ₗ[ℚ] Sq n K⟦X⟧ :=
    (derivative (R := K)).toLinearMap.mapMatrix.restrictScalars ℚ
  have dz : D 1 = 0 := by
    ext i j : 1
    change derivative (R := K) ((1 : Matrix n n K⟦X⟧) i j) = 0
    simp [one_apply, apply_ite (derivative (R := K))]
  change D _ = _
  obtain ⟨k,hk⟩ := h
  conv_rhs => rw [exp_eq_sum hk, Finset.sum_mul]
  have hn : (b • castA N) ^ (k + 1) = 0 := by rw [_root_.pow_succ,hk,zero_mul]
  rw [exp_eq_sum hn, Finset.sum_range_succ',map_add,pow_zero,map_smul,dz,smul_zero,
    add_zero,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have pow := d_pow N b i
  change D _ = _ at pow
  rw [map_smul,pow,smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by positivity : (i+1 : ℚ) ≠ 0),mul_one,
    smul_mul_assoc]

lemma FormalTransport.exp_P (W : FormalTransport K n) (hN : IsNilpotent N) (b : K⟦X⟧)
    (hb : constantCoeff b = 0) (hw : W.ω = derivative (R := K) b • castA N) :
    W.P.map (algebraMap _ _) = IsNilpotent.exp ((b : K⸨X⸩) • castL N) := by
  have n : IsNilpotent (castA N) := hN.map ((algebraMap K K⟦X⟧).mapMatrix)
  have t : IsNilpotent (b • castA N) := n.smul b
  have e : W.P = IsNilpotent.exp (b • castA N) := by
    refine IVP.unique W.ode ?_ ?_
    · rw [hw,d_exp _ _ t]
    · rw [W.init, ← RingHom.mapMatrix_apply,t.map_exp]
      have z : constantCoeff.mapMatrix (b • castA N) = 0 := by
        ext
        simp [hb]
      rw [z,exp_zero]
  rw [e, ← RingHom.mapMatrix_apply,t.map_exp]
  congr 1
  rw [← mapCastA_L]
  ext i j : 1
  exact _root_.map_mul (algebraMap K⟦X⟧ K⸨X⸩) _ _
