module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Ray
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Pressure
import OAI.Analysis.Langlands.Growth.Tactic

/-! # Choice of PG parameters -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor
open scoped RealInnerProductSpace

namespace Drum

variable {S F I : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Fintype I]

def crumb (H : ℝ) : ℝ := H⁻¹ ^ 8


private lemma thin_large : ∀ᶠ H in atTop, Thin H (crumb H) := by
  filter_upwards [eventually_ge_atTop (10^80:ℝ)] with H h t ht
  have ht0 := ht.1
  have hH : 0 < H := by linarith
  calc
    _ ≤ 2*Real.exp (-(H/8) + -(1/(2*t))) := by
      gcongr
      rw [show 1/(2*t) = 1/t/2 by ring]
      linarith
    _ ≤ _ := by
      unfold toll crumb
      rw [Real.exp_add,Real.exp_neg,Real.exp_neg]
      have b := Real.pow_div_factorial_le_exp (H/8) (by positivity) 17
      have c := Real.pow_div_factorial_le_exp (1/(2*t)) (by positivity) 4
      norm_num [Nat.factorial] at b c
      growth [ht0,hH,h,b,c]

def depth (n : ℕ) : ℝ := root (2*n)

lemma depth_pos (n : ℕ) : 0 < depth n := root_pos _

lemma depth_tend : Tendsto depth atTop atTop :=
  root_tend.comp (tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id)

lemma lg_letter (n : ℕ) : lg (Letter n) ≤ depth n ^ 2 :=
  (lg_tape (4^n)).trans (by rw [depth,root_sq,pow_mul]; norm_num)

section
omit [InnerProductSpace ℝ S]

def cap (y : I → S) (n : ℕ) : ℝ := (2*radius y + 1) * depth n

lemma cap_tend (y : I → S) : Tendsto (cap y) atTop atTop :=
  depth_tend.const_mul_atTop (by have := radius_nn y; positivity)

lemma depth_range (y : I → S) :
    ∀ᶠ H in atTop, ∀ᶠ n in atTop, Range y n (depth n) H (crumb H) (cap y n) := by
  have hb : ∀ᶠ H in atTop, ∀ σ : Equiv.Perm I,
      travel y σ ^ 2 ≤ H/2 - 2 * lg (Equiv.Perm I) := by
    refine eventually_all.mpr fun σ ↦ ?_
    filter_upwards [eventually_ge_atTop (2*(travel y σ ^ 2 + 2 * lg (Equiv.Perm I)))]
      with H hH using by linarith
  filter_upwards [hb,thin_large,eventually_gt_atTop 0] with H hb ht hH
  have hd : 0 < crumb H := by unfold crumb; positivity
  have h := depth_tend
  have hn := radius_nn y
  let R := 2*radius y + 1
  have rp : 0 < R := by unfold R; positivity

  filter_upwards [h.eventually (eventually_ge_atTop (radius y ^ 2 * R)),
    (h.atTop_mul_const (half_pos hd)).eventually (eventually_ge_atTop (2*radius y)),
    h.eventually (eventually_ge_atTop (2*radius y)), h.eventually (eventually_ge_atTop (H/2))]
    with n h1 h2 h3 h4
  have hp := depth_pos n
  have cp : 0 < cap y n := mul_pos rp hp
  have hl := lg_letter n
  refine ⟨ht,hp,hH,hd,cp.le,?_,h2,by linarith,?_,fun σ ↦ ?_⟩
  · rw [le_div_iff₀ (by positivity),
      ← sq_le_sq₀ (by positivity) hp.le,mul_pow,Real.sq_sqrt cp.le]
    calc
      _ = radius y^2 * R * depth n := (mul_assoc ..).symm
      _ ≤ _ := by rw [sq (depth n)]; gcongr
  · refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    unfold cap
    nlinarith
  · calc
      _ ≤ travel y σ ^ 2 / depth n * depth n ^ 2 := by gcongr
      _ = depth n * travel y σ ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb σ) hp.le

end


lemma travel_smul {r : ℝ} (hr : 0 < r) (y : I → S) (σ : Equiv.Perm I) :
    travel (r • y) σ = r * travel y σ := by
  simp only [travel,finsum_eq_sum_of_fintype,Pi.smul_apply,← smul_sub,norm_smul,
    Real.norm_of_nonneg hr.le,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]

lemma Range.smul {y : I → S} {n : ℕ} {s H δ M r : ℝ}
    (b : Range y n s H δ M) (hr : 0 < r) :
    Range (r • y) n (r*s) H δ M := by
  have he : radius (r • y) = r * radius y := by
    simp [radius,norm_smul,Real.norm_of_nonneg hr.le,Finset.mul_sum]
  refine ⟨b.thin,mul_pos hr b.scale,b.hp,b.dp,b.cap,?_,?_,?_,?_,fun σ ↦ ?_⟩
  · rw [he,mul_div_assoc]
    gcongr 1
    exact b.reserve
  · rw [he,mul_left_comm,mul_assoc r]
    gcongr 1
    exact b.gate
  · rw [he,mul_left_comm 2 r,← mul_add,mul_left_comm 2 r]
    gcongr 1
    exact b.plate
  · rw [he,mul_left_comm 2 r,mul_assoc r,mul_assoc r]
    gcongr 1
    exact b.base
  · rw [travel_smul hr,show (r * travel y σ)^2/(r*s) = r*(travel y σ^2/s) by field_simp,
      mul_assoc r,mul_assoc r]
    gcongr 1
    exact b.orbit σ

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
