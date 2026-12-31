module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.AinfMap
public import OAI.NumberTheory.Langlands.BallField

import OAI.NumberTheory.Langlands.Tilt.Residue
import OAI.NumberTheory.Langlands.ConstantLift
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Unramified constants in Cp
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "k" => resField K

/-- Rational Witt vectors of the residue field of the tilt. -/
public abbrev CpUnram := Witt.Laurent p k

namespace CpUnram

open IntermediateField

private lemma close_powers (x : QpBar p) (hx : ‖x‖ ≤ 1) :
    ∃ i j : ℕ, i < j ∧ ‖x^p^i - x^p^j‖ < 1 := by
  let E := ℚ_[p]⟮x⟯
  have : FiniteDimensional ℚ_[p] E :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  let z : E := ⟨x, mem_adjoin_simple_self _ _⟩
  have h (i : ℕ) : z ^ p ^ i ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  obtain ⟨a, _, φ, hφ, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq h
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq 1 zero_lt_one
  have hclose := hN N le_rfl (N+1) (Nat.le_succ _)
  rw [dist_eq_norm] at hclose
  exact ⟨_, _, hφ (Nat.lt_succ_self N), hclose⟩

private lemma powers (y : resField (Cp p)) : ∃ i j : ℕ, i < j ∧ y^p^i = y^p^j := by
  obtain ⟨a,rfl⟩ := unitBall.residue_surjective (Cp p) y
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp (Cp.denseRange p) a.val 1 zero_lt_one
  let f := algebraMap (QpBar p) (Cp p)
  have hnorm (z) : ‖f z‖ = ‖z‖ := norm_algebraMap' _ _
  have hfx : ‖f x‖ ≤ 1 := by
    rw [← dist_zero_right]
    exact (dist_triangle_max _ a.val _).trans
      (max_le ((dist_comm _ _).trans_le hx.le) ((dist_zero_right _).trans_le a.2))
  let b : unitBall (Cp p) := ⟨f x, hfx⟩
  rw [dist_eq_norm] at hx
  have he : unitBall.residue (Cp p) a = unitBall.residue (Cp p) b := by
    rw [← sub_eq_zero, ← map_sub, unitBall.residue_eq_zero]
    exact hx
  obtain ⟨i,j,hij,h⟩ := close_powers p x ((hnorm x).symm.trans_le hfx)
  refine ⟨i,j,hij,?_⟩
  rw [he, ← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, unitBall.residue_eq_zero]
  change ‖f x ^ p ^ i - f x ^ p ^ j‖ < 1
  rwa [← map_pow, ← map_pow, ← map_sub, hnorm]

public lemma periodic (x : k) : ∃ n : ℕ, 0 < n ∧ x ^ p ^ n = x := by
  obtain ⟨i,j,hij,h⟩ := powers p (Tilt.resSharp p (Cp p) x)
  rw [← map_pow, ← map_pow] at h
  refine ⟨j-i, by omega, (powMulEquiv k (p^i)).injective ?_⟩
  rw [powMulEquiv_apply, powMulEquiv_apply, ← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le]
  exact (Tilt.resSharp p (Cp p)).injective h.symm

open Polynomial in
public lemma isAlgebraic [Algebra (ZMod p) k] (x : k) : IsAlgebraic (ZMod p) x := by
  obtain ⟨n,hn,h⟩ := periodic p x
  refine ⟨X^(p^n) - X, (monic_X_pow_sub ?_).ne_zero, ?_⟩
  · rw [degree_X]
    exact_mod_cast (one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne')
  · rw [map_sub, map_pow, aeval_X, h, sub_self]

private theorem exists_lift :
    ∃ s : k →+* unitBall K, ∀ x, unitBall.residue K (s x) = x :=
  unitBall.exists_section_of_periodic (periodic p)

/-- The canonical section on the residue field. -/
public def resLift : k →+* unitBall K := (exists_lift p).choose

@[expose] public section

@[simp] lemma residue_resLift (x : k) : unitBall.residue K (resLift p x) = x :=
  (exists_lift p).choose_spec x

lemma norm_resLift {x : k} (hx : x ≠ 0) : ‖resLift p x‖ = 1 := by
  apply ((unitBall.norm_le_one _).eq_or_lt).resolve_right
  rwa [← unitBall.residue_eq_zero, residue_resLift]

lemma resLift_unique_periodic (x : unitBall K) (n : ℕ) (hn : 0 < n)
    (hx : x ^ p ^ n = x) :
    resLift p (unitBall.residue K x) = x :=
  unitBall.section_unique_periodic _ (residue_resLift p) x n hn hx

open NumberTheory.Langlands.Witt

/-- Inclusion into rational Ainf. -/
def toAinfQ : CpUnram p →ₐ[ℚ_[p]] AinfQ p (Cp p) :=
  ⟨Laurent.map (resLift p), Laurent.map_algebraMap _⟩

@[simp] lemma digit_toAinfQ (x : CpUnram p) (i : ℤ) :
    (toAinfQ p x).digit i = resLift p (x.digit i) :=
  Laurent.digit_map _ _ _

@[simp] lemma toAinfQ_teich (x : k) :
    toAinfQ p (Laurent.teich p x) = Laurent.teich p (resLift p x) :=
  Laurent.map_teich _ _

@[simp] lemma toAinfQ_frob (x : CpUnram p) :
    toAinfQ p (Laurent.frob x) = Laurent.frob (toAinfQ p x) :=
  Laurent.ext_digit (by simp)

@[simp] lemma map_toAinfQ (x : CpUnram p) :
    Laurent.map (unitBall.residue K) (toAinfQ p x) = x :=
  Laurent.ext_digit (by simp)

/-- Inclusion into Cp via theta. -/
def theta : CpUnram p →ₐ[ℚ_[p]] Cp p :=
  (show AinfQ p (Cp p) →ₐ[ℚ_[p]] Cp p from
    ⟨Ainf.thetaQ _ _, Ainf.thetaQ_algebraMap⟩).comp (toAinfQ p)

lemma theta_def (x : CpUnram p) :
    theta p x = Ainf.thetaQ p (Cp p) (toAinfQ p x) := rfl

@[simp] lemma theta_teich (x : k) :
    theta p (Laurent.teich p x) = Tilt.sharp (resLift p x).val := by
  rw [theta_def, toAinfQ_teich, Ainf.thetaQ_teich]

end
end CpUnram
end OAI.ArithmeticGeometry.Langlands
