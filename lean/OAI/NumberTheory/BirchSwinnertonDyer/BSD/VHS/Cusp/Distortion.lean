module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.CuspTools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Travel

/-!
Metric distortion at cusps. Quasi-unipotence: conjugate many powers
of monodromy into a fixed bounded set. Two powers then have difference of
norm <1. Powers of this difference tend to zero, hence are eventually zero
since entries in the original coordinates are integers.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B M : Matrix ι ι ℂ} {F : ℂ → Fil ι}


namespace Cusp
variable (h : Cusp w B M F)
include h

lemma distortion_result (a : ℝ) :
    ∃ C : ℝ, ∀ᶠ z in high, ∀ z' : ℂ, z.im / 2 ≤ z'.im → ‖z' - z‖ ≤ a * z.im →
      ∀ g, Ortho w B (F z) g → ∀ g', Ortho w B (F z') g' →
        ‖g⁻¹ * g'‖ ≤ C := by
  obtain ⟨Y,hY⟩ := high_iff.mp h.regular
  obtain ⟨n,C,_,hn⟩ := travel_any (8*a) hY
  refine ⟨2 ^ n * C, ?_⟩
  filter_upwards [high_im.eventually (eventually_ge_atTop (4*Y)),
    high_im.eventually (eventually_gt_atTop 0)] with z hz hp
  intro z' hz' hd g hg g' hg'
  have p : 0 < z.im / 8 := by positivity
  have e : (z.im/8 + z.im/8) / (z.im/8) = 2 := (div_eq_iff p.ne').mpr (by ring)
  rw [← e]
  apply hn p p (by linarith) (by linarith) _ hg hg'
  exact hd.trans (le_of_eq (by ring))

/-- Small relative frame change on a sufficiently small proportional disk. -/
lemma close_frame (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ z in high, ∀ z' : ℂ, ‖z' - z‖ ≤ a * z.im →
      ∀ g, Ortho w B (F z) g →
        ∃ A, Ortho w B (F z') (g * A) ∧ ‖A - 1‖ < ε := by
  obtain ⟨Y,hY⟩ := high_iff.mp h.regular
  obtain ⟨n,hn⟩ := travel 1 hY
  have small : ∀ᶠ a : ℝ in 𝓝 0, (1 + 4*a)^n < 1 + ε :=
    (show Continuous (fun a : ℝ => (1 + 4*a)^n) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨a,ha,ha₁,ha₂⟩ : ∃ a : ℝ, 0 < a ∧ a < 1/4 ∧ (1 + 4*a)^n < 1 + ε := by
    refine (show ∀ᶠ a : ℝ in 𝓝[>] 0, _ from ?_).exists
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4),
      small.filter_mono nhdsWithin_le_nhds] with a h b
    exact ⟨h.1,h.2,b⟩
  refine ⟨a,ha,?_⟩
  filter_upwards [high_im.eventually (eventually_ge_atTop (4*Y)),
    high_im.eventually (eventually_gt_atTop 0)] with z hz hp
  intro z' hd g hg
  have p : 0 < z.im / 4 := by positivity
  have im : -(a*z.im) ≤ z'.im - z.im :=
    (neg_le_neg hd).trans (by simpa using (abs_le.mp (Complex.abs_im_le_norm (z'-z))).1)
  obtain ⟨A,oa,hA⟩ := hn p (mul_pos ha hp) (by linarith) (by nlinarith)
    (show ‖z'-z‖ ≤ _ by rwa [one_mul]) hg
  rw [show (z.im/4+a*z.im)/(z.im/4) = 1 + 4*a from (div_eq_iff p.ne').mpr (by ring)] at hA
  exact ⟨A,oa,by linarith⟩

lemma growth_result (a : ℝ) :
    ∃ N : ℕ, ∀ᶠ z in sector a, ∀ g, Ortho w B (F z) g → ‖g‖ + ‖g⁻¹‖ ≤ z.im ^ N := by
  obtain ⟨Y,hY⟩ := high_iff.mp h.regular
  let z₀ := Complex.I * ((Y+1 : ℝ):ℂ)
  have hz₀ : Y+1 ≤ z₀.im := by simp [z₀]
  obtain ⟨g₀,hg₀⟩ := (hY z₀ (by linarith)).polar
  obtain ⟨n,C,hC,hn⟩ := travel_any (2*(a+2)) hY
  obtain ⟨D,hD,bD⟩ := inverse_bound w B
  refine ⟨n+1,?_⟩
  have hi := sector_im a
  filter_upwards [sector_norm a,
    hi.eventually (eventually_ge_atTop ‖z₀‖),
    hi.eventually (eventually_ge_atTop (2*(Y+1))),
    hi.eventually (eventually_ge_atTop 2),
    hi.eventually (eventually_ge_atTop ((1+D)*‖g₀‖*C))] with z hz h0 h1 h2 hc
  intro g hg
  have hd : ‖z-z₀‖ ≤ 2*(a+2)*(z.im/2) := (norm_sub_le ..).trans (by linarith)
  have hp : 0 < z.im/2 := by linarith
  have b := hn zero_lt_one hp hz₀ (by linarith) hd hg₀ hg
  rw [div_one] at b
  calc
    _ ≤ (1+D) * ‖g‖ := by linarith [bD hg]
    _ ≤ (1+D) * (‖g₀‖ * ‖g₀⁻¹ * g‖) := by
      have u := norm_mul_le g₀ (g₀⁻¹ * g)
      rw [mat_mul_cancel hg₀.isUnit] at u
      gcongr
    _ ≤ (1+D) * (‖g₀‖ * ((1+z.im/2)^n * C)) := by gcongr
    _ = (1+z.im/2)^n * ((1+D)*‖g₀‖*C) := by ring
    _ ≤ z.im ^ n * z.im := by
      have : 1 + z.im/2 ≤ z.im := by linarith
      gcongr
    _ = _ := (pow_succ ..).symm

lemma unit : IsUnit M := by
  have := high_neBot
  obtain ⟨z,hz⟩ := h.regular.exists
  apply IsUnit.of_mul_eq_one_right (B⁻¹ * (Mᴴ * B))
  rw [mul_assoc,h.invariant,mat_inv_mul hz.polar.isUnit]

lemma ortho_pow :
    ∀ᶠ z in high, ∀ g, Ortho w B (F z) g →
      ∀ n : ℕ, Ortho w B (F (z + n)) (M^n * g) := by
  obtain ⟨Y,hY⟩ := high_iff.mp h.equivariant
  refine high_iff.mpr ⟨Y, fun z hz g hg n => ?_⟩
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,hY _ (by simpa),pow_succ',mul_assoc]
    exact ih.push h.unit h.invariant

lemma powers_bound (a : ℝ) :
    ∃ C : ℝ, ∀ᶠ z in high, ∀ g, Ortho w B (F z) g →
      ∀ n : ℕ, n ≤ a * z.im → ‖g⁻¹ * (M^n * g)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.distortion_result a
  refine ⟨C,?_⟩
  filter_upwards [hC,h.ortho_pow,high_im.eventually (eventually_ge_atTop 0)]
    with z bd ho hp
  intro g hg n hn
  exact bd (z+n) (by simp; linarith) (by simpa) g hg _ (ho g hg n)

omit h

local notation "Sq" => Matrix ι ι ℂ

private lemma nil_of_small (A : Sq) (m : Matrix ι ι ℤ) (e : extendMat ℂ m = A)
    (g : Sq) (hg : IsUnit g) (small : ‖g⁻¹ * (A * g)‖ < 1) : IsNilpotent A := by
  let B := g⁻¹ * (A * g)
  have c : SemiconjBy g B A := mat_mul_cancel hg _
  have tb : Tendsto (fun n : ℕ => B^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one small
  have ta : Tendsto (fun n : ℕ => A^n) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => g * B^n * g⁻¹) atTop (𝓝 (g * 0 * g⁻¹)) :=
      (tendsto_const_nhds.mul tb).mul tendsto_const_nhds
    rw [mul_zero,zero_mul] at t
    apply t.congr
    intro n
    rw [c.pow_right,mul_assoc,mat_mul_inv hg,mul_one]
  have : ∀ᶠ n : ℕ in atTop, ∀ i j, (A ^ n) i j = 0 := by
    simp only [eventually_all]
    intro i j
    have t : Tendsto (fun n : ℕ => (A^n) i j) atTop (𝓝 0) :=
      ((continuous_id.matrix_elem i j).tendsto (0 : Sq)).comp ta
    filter_upwards [t.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))]
      with n (hn : ‖(A ^ n) i j‖ < 1)
    rw [← e,← map_pow] at hn ⊢
    change ‖algebraMap ℤ ℂ ((m^n) i j)‖ < 1 at hn
    simp at hn
    change algebraMap ℤ ℂ _ = 0
    have ez : (m^n) i j = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hn)
    rw [ez,map_zero]
  obtain ⟨n,hn⟩ := this.exists
  exact ⟨n,ext hn⟩

include h

private lemma quasi_small {g : Sq} (hg : IsUnit g)
    {i j : ℕ} (lt : i < j)
    (d : dist (g⁻¹ * (M^j * g)) (g⁻¹ * (M^i * g)) < 1) :
    Quasi M := by
  obtain ⟨m,e⟩ := h.integral
  rw [dist_eq_norm,← mul_sub,← sub_mul] at d
  obtain ⟨n,hn⟩ := nil_of_small _ (m^j - m^i) (by rw [map_sub,map_pow,map_pow,e]) _ hg d
  refine ⟨j-i,Nat.sub_pos_of_lt lt,n,?_⟩
  apply ((h.unit.pow i).pow n).mul_left_cancel
  have c : Commute (M^i) (M^(j-i) - 1) :=
    ((Commute.refl M).pow_pow ..).sub_right (Commute.one_right _)
  rw [mul_zero,← c.mul_pow,mul_sub,mul_one,← pow_add,
      Nat.add_sub_of_le lt.le,hn]

open Metric

theorem quasi_result : Quasi M := by
  obtain ⟨C,hC⟩ := h.powers_bound 1
  obtain ⟨t,_,fin,cov⟩ :=
    (isCompact_closedBall (0 : Sq) C).finite_cover_balls (by norm_num : (0:ℝ)<1/2)
  let := fin.fintype
  let N := Fintype.card t
  have := high_neBot
  obtain ⟨z,b,hz,hN⟩ := (hC.and (h.regular.and
    (high_im.eventually (eventually_ge_atTop (N : ℝ))))).exists
  obtain ⟨g,hg⟩ := hz.polar
  let f := fun i : Fin (N+1) => g⁻¹ * (M ^ i.val * g)
  have hit (i) : ∃ a : t, dist (f i) a.val < 1/2 := by
    have hi : f i ∈ closedBall 0 C := by
      apply mem_closedBall_zero_iff.mpr
      apply b g hg
      rw [one_mul]
      exact le_trans (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hN
    obtain ⟨a,ha,d⟩ := mem_iUnion₂.mp (cov hi)
    exact ⟨⟨a,ha⟩,d⟩
  choose c dc using hit
  by_contra nq
  suffices hc : Function.Injective c by
    simpa [N] using Fintype.card_le_of_injective c hc
  intro i j e
  have d : dist (f i) (f j) < 1 := calc
    _ ≤ dist (f i) (c i).val + dist (f j) (c j).val := by
      rw [e]; exact dist_triangle_right ..
    _ < _ := by linarith [dc i,dc j]
  apply Fin.ext
  by_contra ne
  apply nq
  rcases Ne.lt_or_gt ne with lt|lt
  · exact h.quasi_small hg.isUnit lt (by rwa [dist_comm])
  · exact h.quasi_small hg.isUnit lt d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp
