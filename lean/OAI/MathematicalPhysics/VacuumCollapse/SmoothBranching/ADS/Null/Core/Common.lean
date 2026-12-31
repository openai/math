module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Spectral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIWideRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathTCook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra

/-!
# Profiles and model interaction calculus in the core

Common groundwork for analysis of frozen interactions and for
the reduction of core estimates to these. Compare ADS Xflat.

* Scales and budgets in the core
* Spacetime vector and lattice inequalities
* Frequency geometry and symbol support
  (`Head.Spherical`, `Head.Symbolic`)
* Profile cost (fare)
* Elementary lemmas on tags and shards
* Multilinearity throughout the model
* The spacetime torus as a product
* Tones (single harmonics), series and kernels.
  We compute the frozen response before the final band cutoff,
  on single-tone inputs (`Head.Spherical.preTerm_tone`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

public section

open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra RM Years Action
open scoped Real Matrix
open scoped FastInstances FastInstances.Normed

/-!
## Scales

Some elementary inequalities and shortcuts for the exponents
and budgets in the core argument.

* `BasicScale` contains the context on radius and gear.
* `High` is the further assumption on an individual frequency.

We give short lists of consequences (e.g. `BasicScale.fast`) intended
especially for arithmetic via `ugrow` (avoiding unfolding rates).
-/

section
namespace SessionPrice
open scoped Ultra.Auction

attribute [scoped price_def]
  Bcore dFlat thicken cross₁ cross₂ nullGain pitch

end SessionPrice

open scoped Years.TimePrice RM.BudgetPrice SessionPrice

variable [Request] [Design] [Scene]

/-- The two budgets. -/
theorem faint_coarse : faint ≤ coarse :=
  Budget.subpow_le_poly ..

/-- `pitch` is small but not negligible. -/
theorem pitch_scale :
    Ev (0 < pitch) ∧
    (pitch ≺[faint] 1) ∧
    (pitch ≐[coarse] 1) := by
  price []

section

variable {C : Hy Cell} {p : Hy ℝ}

/-- Gear range and radius. -/
theorem BasicScale.fast (hc : BasicScale C) :
    Ev (0 < C.R ∧ 0 < C.P) ∧
    (1 ≺[faint] C.R * C.P) ∧
    (C.R * C.P ≲[faint] C.P ^ (0.000001 : ℝ)) ∧
    (C.P ≐[coarse] 1) := by
  refine ⟨(hc.radius.mono fun h => h.1).and hc.pos, ?_, ?_, ?_⟩
  · price [hc.lower]
  · price [hc.pos, hc.lo, hc.upper]
  · price [hc.lo, hc.hi]

theorem High.pitch_sep (hp : High C p) :
    pitch⁻¹ ^ 80 ≺[faint] C.R * p := by
  price [hp.low]

/-- Frequency relative to radius and gear. -/
theorem High.fast (hp : High C p) :
    Ev (1 ≤ p) ∧
    (1 ≺[faint] C.R * p) ∧
    (p ≲[faint] C.P) :=
  ⟨hp.one_le, by ugrow [hp.pitch_sep, pitch_scale], hp.high⟩

/-- The gear itself meets both requirements. -/
theorem BasicScale.high (hc : BasicScale C) : High C C.P where
  one_le := by ugrow [hc.fast, hc.radius]
  low := by price [hc.lower]
  high := by ugrow []

end

section

variable [Pace] [Timing] [Span] [GoodSpan]

theorem Valid.scale {i : HPane} {C : Hy Cell} (h : Valid i C) : BasicScale C where
  radius := h.visit.radius
  pos := h.pos
  lo := by
    price [h.gear, Timing.P_lower (mark i)]
  hi := by
    price [h.gear, Timing.P_upper (mark i)]
  lower := by
    have h₁ : N ≲[faint] C.R * P (mark i) := h.visit.low
    ugrow [h.gear, h₁]
  upper := h.high

end

end

/-! ## Spacetime vectors -/

theorem coord_le_rad {n : ℕ} (x : V n) (i : Fin n) : |x i| ≤ rad x :=
  (norm_le_pi_norm x i).trans (norm_le_rad x)

theorem rad_split (x : V 4) : rad x ^ 2 = x 0 ^ 2 + rad (space x) ^ 2 := by
  rw [rad_sq, rad_sq, sq]
  exact Fin.sum_univ_succ (fun i => x i * x i)

theorem space_rad_le (x : V 4) : rad (space x) ≤ rad x :=
  le_of_sq_le_sq (by rw [rad_split]; exact le_add_of_nonneg_left (sq_nonneg _)) (rad_nonneg x)

theorem space_norm_le (x : V 4) : ‖space x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x i.succ

theorem rad_le_split (x : V 4) : rad x ≤ |x 0| + rad (space x) := by
  refine le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg _) (rad_nonneg _))
  rw [rad_split, add_sq, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (rad_nonneg _))) _

theorem space_block (a : ℝ) (M : Mat 3 3) (x : V 4) :
    space (Patch.block a M *ᵥ x) = M *ᵥ space x := by
  ext i
  unfold space Matrix.mulVec dotProduct
  rw [Fin.sum_univ_succ]
  simp [Patch.block, vecT_succ]

theorem time_block (a : ℝ) (M : Mat 3 3) (x : V 4) :
    (Patch.block a M *ᵥ x) 0 = a * x 0 := by
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_succ]
  simp [Patch.block, vecT_succ]

/-! ## Heads -/

/-- Exact geometric conditions on frozen data. -/
structure Head.Spherical (H : Head) : Prop where
  spatial (ξ : V 3) : rad (H.M *ᵥ ξ) = rad ξ / 16
  conformal : ∃ a : ℝ, H.metric = a • ESU.eta
  root (s : Sense) (ξ : V 3) : hroot H.metric s ξ = rad ξ

theorem Round.spherical {H : Hy Head} (h : Round H) : Ev H.Spherical :=
  (h.spatial.and (h.conformal.and h.root)).mono fun v => ⟨v.1, v.2.1, v.2.2⟩

theorem Head.zeta_time (H : Head) (j : Λ 4) :
    H.zeta j 0 = freq j 0 / 8 := by
  rw [zeta, matrix, time_block, div_eq_inv_mul]

theorem Head.zeta_space (H : Head) (j : Λ 4) :
    space (H.zeta j) = H.M *ᵥ space (freq j) :=
  space_block _ _ _

namespace Head.Spherical

variable {H : Head} (h : H.Spherical)

include h

theorem rad_space (j : Λ 4) :
    rad (space (H.zeta j)) = rad (space (freq j)) / 16 := by
  rw [zeta_space, h.spatial]

theorem matrix_rad_le (ξ : V 4) :
    rad (H.matrix *ᵥ ξ) ≤ rad ξ / 8 := by
  refine le_of_sq_le_sq ?_ (div_nonneg (rad_nonneg ξ) (by norm_num))
  rw [rad_split, div_pow, rad_split ξ, matrix, space_block, h.spatial, time_block]
  linarith only [sq_nonneg (rad (space ξ))]

theorem le_matrix_rad (ξ : V 4) :
    rad ξ ≤ 16 * rad (H.matrix *ᵥ ξ) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (rad_nonneg _))
  rw [mul_pow, rad_split, rad_split (H.matrix *ᵥ ξ), matrix, space_block, h.spatial, time_block]
  linarith only [sq_nonneg (ξ 0)]

theorem zeta_rad_le (j : Λ 4) : rad (H.zeta j) ≤ rad (freq j) / 8 :=
  h.matrix_rad_le _

theorem le_zeta_rad (j : Λ 4) : rad (freq j) ≤ 16 * rad (H.zeta j) :=
  h.le_matrix_rad _

theorem zeta_defect (s : Sense) (j : Λ 4) :
    H.zeta j 0 + s.val * rad (space (H.zeta j)) = defect s (freq j) / 8 := by
  rw [h.rad_space, zeta_time, defect]
  ring

end Head.Spherical

/-! ## Finite lattice -/

theorem mem_modes {p : ℝ} {j : Λ 4} :
    j ∈ modes p ↔ ∀ i, |(j i : ℝ)| ≤ 16 * p := by
  simp only [modes, Fintype.mem_piFinset, Finset.mem_Icc,
    neg_le, Int.le_floor, Int.cast_neg, abs_le]

theorem Head.Spherical.to_modes {H : Head} (h : H.Spherical) {p : ℝ} {j : Λ 4}
    (hz : rad (H.zeta j) ≤ 6 * p) : j ∈ modes p := by
  rw [mem_modes]
  intro i
  have h₁ : 2 * π * |(j i : ℝ)| ≤ rad (freq j) := by
    simpa only [freq, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
      using coord_le_rad (freq j) i
  linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (j i : ℝ)),
    h₁, h.le_zeta_rad j, hz]

theorem modes_rad_bound {p : ℝ} {j : Λ 4} (hj : j ∈ modes p) :
    rad (freq j) ≤ 256 * p := by
  have hp := le_trans (abs_nonneg _) (mem_modes.mp hj 0)
  have hn : ‖freq j‖ ≤ 128 * p := by
    rw [pi_norm_le_iff_of_nonneg (by linarith only [hp])]
    intro i
    change ‖2 * π * (j i : ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 2 * π > 0)]
    linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (j i : ℝ)),
      mem_modes.mp hj i]
  have := rad_le (freq j)
  norm_num at this
  have h₂ : √(4 : ℝ) = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [h₂] at this
  linarith only [hn, this]

theorem modes_card_le {p : ℝ} (hp : 1 ≤ p) :
    ((modes p).card : ℝ) ≤ (33 * p) ^ 4 := by
  rw [modes, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  let z := ⌊16 * p⌋
  have hn : 0 ≤ z := Int.floor_nonneg.mpr (by linarith only [hp])
  rw [← Int.cast_natCast, Int.card_Icc_of_le (-z) z (by omega)]
  push_cast
  linarith only [hp, show (z : ℝ) ≤ _ from Int.floor_le (16 * p)]

theorem notes_card_le (p : ℝ) :
    (notes p).card ≤ (modes p).card * Fintype.card LeafIx := by
  classical
  rw [notes]
  exact (Finset.card_filter_le ..).trans (by rw [Finset.card_product, Finset.card_univ])

section
variable [Request] [Design] [Scene] {C : Hy Cell} {p : Hy ℝ}

theorem High.card_modes (h : High C p) :
    ↑(modes p).card ≲ p ^ 4 := by
  have h₁ : Ev (((modes p).card : ℝ) ≤ (33 * p) ^ 4) :=
    h.one_le.mono fun hp => modes_card_le hp
  have h0 : Ev (0 ≤ ((modes p).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [h₁, h0]

theorem High.card_notes (h : High C p) :
    ↑(notes p).card ≲ p ^ 4 := by
  have h₁ : Ev (((notes p).card : ℝ) ≤ (modes p).card * (Fintype.card LeafIx : ℝ)) := by
    apply Ev.of_forall
    intro _
    exact_mod_cast notes_card_le p
  have h0 : Ev (0 ≤ ((notes p).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [h.card_modes, h₁, h0]

end

/-! ## Root sum of squares -/

section
variable {ι : Type*}

/-- Root sum of squares over a finite set. -/
@[expose] noncomputable def rss (s : Finset ι) (x : ι → ℝ) : ℝ :=
  √(∑ i ∈ s, x i ^ 2)

theorem rss_nonneg (s : Finset ι) (x : ι → ℝ) : 0 ≤ rss s x :=
  Real.sqrt_nonneg _

theorem rss_sq (s : Finset ι) (x : ι → ℝ) : rss s x ^ 2 = ∑ i ∈ s, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

theorem le_rss {s : Finset ι} {i : ι} (x : ι → ℝ) (hi : i ∈ s) :
    x i ≤ rss s x :=
  le_of_sq_le_sq
    (by rw [rss_sq]; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) hi)
    (rss_nonneg ..)

theorem rss_mono {s : Finset ι} {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (h : ∀ i ∈ s, x i ≤ y i) :
    rss s x ≤ rss s y :=
  Real.sqrt_le_sqrt <| Finset.sum_le_sum fun _ hi =>
    pow_le_pow_left₀ (hx _ hi) (h _ hi) _

theorem rss_subset {s t : Finset ι} (h : s ⊆ t) (x : ι → ℝ) :
    rss s x ≤ rss t x :=
  Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

theorem rss_mul {a : ℝ} (ha : 0 ≤ a) (s : Finset ι) (x : ι → ℝ) :
    rss s (fun i => a * x i) = a * rss s x := by
  simp only [rss, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sum_mul_le_rss (s : Finset ι) (x y : ι → ℝ) :
    ∑ i ∈ s, x i * y i ≤ rss s x * rss s y :=
  Real.sum_mul_le_sqrt_mul_sqrt ..

theorem rss_add_le (s : Finset ι) (x y : ι → ℝ) :
    rss s (fun i => x i + y i) ≤ rss s x + rss s y := by
  refine le_of_sq_le_sq ?_ (add_nonneg (rss_nonneg ..) (rss_nonneg ..))
  simp only [rss_sq, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (sum_mul_le_rss ..) (by norm_num)) _) _

end

/-! ## Fare -/

section
variable {R p : ℝ}

theorem massWeight_nonneg (hR : 0 ≤ R) (n : Note) : 0 ≤ massWeight R n := by
  unfold massWeight
  split <;> positivity

theorem massWeight_one_le (hR : 0 < R) (h : R ≤ 1) (n : Note) : 1 ≤ massWeight R n := by
  unfold massWeight
  split
  · exact le_rfl
  · exact (one_le_inv₀ hR |>.mpr h).trans (le_add_of_nonneg_right (abs_nonneg _))

/-- Contribution to fare per note, before square summation. -/
@[expose] noncomputable def credit (R : ℝ) (x : Clip) (n : Note) : ℝ :=
  √(massWeight R n) * ‖x n‖

theorem credit_nonneg (R : ℝ) (x : Clip) (n : Note) : 0 ≤ credit R x n :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem norm_le_credit (hR : 0 < R) (h : R ≤ 1) (x : Clip) (n : Note) :
    ‖x n‖ ≤ credit R x n :=
  le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (massWeight_one_le hR h _))

theorem credit_add_le (R : ℝ) (x y : Clip) (n : Note) :
    credit R (x + y) n ≤ credit R x n + credit R y n := by
  rw [credit, credit, credit, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.sqrt_nonneg _)

theorem credit_sq (hR : 0 ≤ R) (x : Clip) (n : Note) :
    credit R x n ^ 2 = massWeight R n * ‖x n‖ ^ 2 := by
  rw [credit, mul_pow, Real.sq_sqrt (massWeight_nonneg hR n)]

theorem fare_rss (hR : 0 ≤ R) (p : ℝ) (x : Clip) :
    fare R p x = rss (notes p) (credit R x) := by
  simp only [fare, rss, credit_sq hR]

theorem fare_sq (hR : 0 ≤ R) (p : ℝ) (x : Clip) :
    fare R p x ^ 2 = ∑ n ∈ notes p, massWeight R n * ‖x n‖ ^ 2 := by
  simp only [fare_rss hR, rss_sq, credit_sq hR]

theorem credit_le_fare (hR : 0 ≤ R) (x : Clip) {n : Note} (hn : n ∈ notes p) :
    credit R x n ≤ fare R p x := by
  rw [fare_rss hR]
  exact le_rss _ hn

theorem norm_le_fare (hR : 0 < R) (h : R ≤ 1) (x : Clip) {n : Note} (hn : n ∈ notes p) :
    ‖x n‖ ≤ fare R p x :=
  (norm_le_credit hR h ..).trans (credit_le_fare hR.le x hn)

theorem fare_zero (R p : ℝ) : fare R p 0 = 0 := by simp [fare]

theorem fare_add_le (hR : 0 ≤ R) (p : ℝ) (x y : Clip) :
    fare R p (x + y) ≤ fare R p x + fare R p y := by
  simp only [fare_rss hR]
  apply le_trans _ (rss_add_le ..)
  exact rss_mono (fun _ _ => credit_nonneg ..) (fun _ _ => credit_add_le ..)

theorem fare_mono (hR : 0 ≤ R) {x y : Clip}
    (h : ∀ n ∈ notes p, ‖x n‖ ≤ ‖y n‖) : fare R p x ≤ fare R p y :=
  Real.sqrt_le_sqrt <| Finset.sum_le_sum fun n hn =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h n hn) 2)
      (massWeight_nonneg hR _)

end

/-! ## Velocity and defect -/

theorem velocity_dir (s : Sense) (η : V 3) :
    velocity s η = (s.val / 2) • dir η := by
  rw [dir, smul_smul, velocity, div_eq_mul_inv, mul_inv, ← mul_assoc, div_eq_mul_inv]

theorem velocity_rad (s : Sense) {η : V 3} (hη : η ≠ 0) :
    rad (velocity s η) = 1 / 2 := by
  rw [velocity_dir, rad_smul, rad_dir hη, abs_div, s.abs_val]
  norm_num

theorem velocity_rad_le (s : Sense) (η : V 3) :
    rad (velocity s η) ≤ 1 / 2 := by
  by_cases h : η = 0
  · simp [h, velocity]
  · exact (velocity_rad s h).le

theorem defect_le (s : Sense) (ξ : V 4) : |defect s ξ| ≤ 2 * rad ξ := by
  unfold defect
  apply (abs_add_le ..).trans
  rw [abs_div, abs_mul, s.abs_val, abs_of_nonneg (rad_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [coord_le_rad ξ 0, space_rad_le ξ, rad_nonneg ξ]

theorem rad_smul_velocity (s : Sense) (η : V 3) :
    rad η • velocity s η = (s.val / 2) • η := by
  rw [velocity_dir, smul_comm, rad_smul_dir]

theorem velocity_sub_le (s : Sense) (η ξ : V 3) :
    rad η * rad (velocity s η - velocity s ξ) ≤ rad (η - ξ) := by
  have h : rad η • (velocity s η - velocity s ξ) =
      (s.val / 2) • (η - ξ) - (rad η - rad ξ) • velocity s ξ := by
    rw [sub_smul, smul_sub, rad_smul_velocity, rad_smul_velocity, smul_sub]
    abel
  rw [← abs_of_nonneg (rad_nonneg η), ← rad_smul, h]
  apply (rad_sub_le ..).trans
  rw [rad_smul, rad_smul, abs_div, s.abs_val, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [mul_le_mul (abs_rad_sub_rad_le η ξ) (velocity_rad_le s ξ)
    (rad_nonneg _) (rad_nonneg _)]

theorem massWeight_le {R p : ℝ} (hR : R⁻¹ ≤ p) (hp : 1 ≤ p)
    {n : Note} (hn : n ∈ notes p) : massWeight R n ≤ 513 * p := by
  unfold massWeight
  split
  · linarith only [hp]
  · rename_i s _
    linarith only [hR, defect_le s (freq n.1), modes_rad_bound (mem_notes.mp hn).1]

/-! ## Symbol support

For nonzero wave seed in the frozen annulus we have spatial
frequency bounded below; also the time frequency is big, so
the temporal cutoff can be transparent.
-/

open scoped Topology

open scoped Matrix.Norms.Elementwise in
theorem Round.near {H : Hy Head} (h : Round H) :
    Ultra.Near (𝓝 1) H.e := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : Ev (0 < ε) := Ev.of_forall hε
  have h₁ : Ev (‖H.e - 1‖ < ε) := by ugrow [h.small, hε']
  exact h₁.mono fun ht => by rw [dist_eq_norm]; exact ht

section

variable [KitSym]

structure Head.Symbolic (H : Head) : Prop extends Head.Spherical H where
  fiber {ζ : V 4} (h : ζ ≠ 0) : SymbolFiber H.q H.e ζ

theorem Round.symbolic [KitSymOK] {H : Hy Head} (h : Round H) : Ev H.Symbolic :=
  (h.spherical.and (h.near.ev KitSymOK.fiber)).mono fun v => ⟨v.1, fun hζ => v.2 _ _ hζ⟩

namespace Head.Symbolic

variable {H : Head}

theorem seed_cone (h : H.Symbolic) {ζ : V 4} (hζ : ζ ≠ 0) {k : WaveIx}
    (hk : seed H ζ (.inl k) ≠ 0) :
    |k.1.val * -ζ 0 - rad (space ζ)| < 0.01 * rad (space ζ) := by
  by_contra! hi
  apply hk
  funext i
  change symU H.q H.e ζ i k = 0
  rw [← (h.fiber hζ).u_cone, coneDiag, Matrix.mul_diagonal,
    coneSwitch_zero (by norm_num) hi, Complex.ofReal_zero, mul_zero]

theorem seed_lower (h : H.Symbolic) {ζ : V 4} (hζ : ζ ≠ 0) {k : WaveIx}
    (hk : seed H ζ (.inl k) ≠ 0) :
    rad ζ ≤ 3 * |ζ 0| ∧ rad ζ ≤ 3 * rad (space ζ) := by
  have h₁ := abs_abs_sub_abs_le_abs_sub (k.1.val * -ζ 0) (rad (space ζ))
  have h₂ := h₁.trans (h.seed_cone hζ hk).le
  simp only [abs_mul, Sense.abs_val, abs_neg, one_mul, abs_of_nonneg (rad_nonneg _)] at h₂
  rcases abs_le.mp h₂ with ⟨ha, hb⟩
  constructor <;> linarith only [ha, hb, rad_le_split ζ]

theorem seed_note (h : H.Symbolic) {p : ℝ} (hp : 0 < p) (j : Λ 4)
    (hj : rad (H.zeta j) ∈ Set.Icc (p / 2) (2 * p))
    {i : LeafIx} (hne : seed H (H.zeta j) i ≠ 0) :
    (j, i) ∈ notes p := by
  have hlo := hj.1
  refine mem_notes.mpr ⟨h.to_modes (j := j) (by linarith only [hp, hj.2]), fun hi => ?_⟩
  cases i with
  | inl k =>
    have hζ : H.zeta j ≠ 0 := rad_pos_iff.mp (by linarith only [hp, hlo])
    change p ≤ rad (space (freq j))
    have hs := (h.seed_lower hζ hne).2
    rw [h.toSpherical.rad_space] at hs
    linarith only [hp, hlo, hs]
  | inr _ => cases hi

end Head.Symbolic

end

/-! ## Tags and shards -/

theorem Tag.time_lip {a : Tag} (ha : a.sound) (t u : ℝ) :
    dist (a.atTime t) (a.atTime u) ≤ |t - u| := by
  have hv : ‖a.v‖ ≤ 1 := (norm_le_rad _).trans (ha.trans (by norm_num))
  rw [atTime, atTime, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) hv

theorem Tag.nonneg (a : Tag) (x : V 4) : 0 ≤ a.gap x := by
  unfold gap
  split <;> positivity

theorem Tag.gap_lip {a : Tag} (ha : a.sound) (x y : V 4) :
    a.gap y ≤ a.gap x + 3 * dist y x := by
  have ht : |y 0 - x 0| ≤ dist y x := by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (y - x) 0
  have hsp : dist (space x) (space y) ≤ dist y x := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm]
    exact space_norm_le (y - x)
  have h₁ := (time_lip ha _ _).trans ht
  have h₂ := dist_triangle4 (a.atTime (y 0)) (a.atTime (x 0)) (space x) (space y)
  have h₃ := abs_sub_le (y 0) (x 0) a.t
  unfold gap
  split <;> linarith only [ht, hsp, h₁, h₂, h₃, dist_nonneg (x := y) (y := x)]

section
variable [Request] [Design] [Scene]
variable {C : Hy Cell} {p : Hy ℝ} {x : Hy Clip} {S : Hy Shards}

theorem Painted.sound (h : Painted C p x S) : Ev (∀ i ∈ S.ids, (S.tag i).sound) := by
  let : [UIdx] → Nonempty S.ι := ⟨S.inh.default⟩
  rw [ev_forall']
  intro i
  rw [ev_imp]
  exact fun hi => (h.pin i hi).sound

theorem Painted.massOn_nonneg (h : Painted C p x S)
    (s : Shards.Portion S) (hs : Ev (s ⊆ S.ids)) :
    Ev (0 ≤ S.massOn s) :=
  (h.nonneg.and hs).mono fun v => Finset.sum_nonneg fun _ hi => v.1 _ (v.2 hi)

theorem Painted.massOn_bound (h : Painted C p x S)
    (s : Shards.Portion S) (hs : Ev (s ⊆ S.ids)) :
    S.massOn s ≲[faint] 1 := by
  have h₁ : Ev (S.massOn s ≤ S.massOn S.ids) :=
    (h.nonneg.and hs).mono fun v =>
      Finset.sum_le_sum_of_subset_of_nonneg v.2 fun _ hi _ => v.1 _ hi
  ugrow [h.mass, h.massOn_nonneg s hs, h₁]

theorem Painted.fare_bound (h : Painted C p x S) :
    fare C.R p x ≲[faint] 1 := by
  have h₁ : Ev (fare C.R p x = fare C.R p (S.batch S.ids)) :=
    h.total.mono fun v => congrArg _ v
  ugrow [h₁, h.price S.ids (.of_forall id), h.mass]

theorem Issued.fare_bound {g : Prop} (h : Issued C p x g) :
    fare C.R p x ≲[faint] 1 := by
  obtain ⟨_, h₁, _⟩ := h
  exact h₁.fare_bound

theorem Issued.weaken {g g' : Prop} (h : Issued C p x g) (hg : g' → g) :
    Issued C p x g' := by
  obtain ⟨S, h₁, h₂⟩ := h
  exact ⟨S, h₁, fun v => h₂ (hg v)⟩

end

/-!
## Algebra of the model

We give linearity in each slot. We use an unbundled predicate here to
work directly with the functions and additivity or linearity in different
subsets of slots.
-/

section
variable {ι κ A B D : Type} [AddCommMonoid A] [Module ℂ A]
  [AddCommMonoid B] [Module ℂ B] [AddCommMonoid D] [Module ℂ D]

/-- ℂ-linearity. -/
abbrev Lin (f : A → B) := IsLinearMap ℂ f

namespace Lin

theorem map_sum {f : A → B} (hf : Lin f) (s : Finset ι) (g : ι → A) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  _root_.map_sum (IsLinearMap.mk' _ hf) g s

theorem comp {g : B → D} {f : A → B} (hg : Lin g) (hf : Lin f) :
    Lin fun x => g (f x) :=
  ⟨fun x y => by rw [hf.map_add, hg.map_add],
   fun c x => by rw [hf.map_smul, hg.map_smul]⟩

theorem lift (g : B →ₗ[ℂ] D) {f : A → B} (hf : Lin f) :
    Lin fun x => g (f x) :=
  comp g.isLinear hf

theorem id : Lin fun x : A => x :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem zero : Lin fun _ : A => (0 : B) :=
  ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩

theorem lam {f : A → ι → B} (h : ∀ i, Lin fun x => f x i) : Lin f :=
  ⟨fun x y => funext fun i => (h i).map_add x y, fun c x => funext fun i => (h i).map_smul c x⟩

theorem eval {f : A → ι → B} (hf : Lin f) (i : ι) : Lin fun x => f x i :=
  ⟨fun x y => congrFun (hf.map_add x y) i, fun c x => congrFun (hf.map_smul c x) i⟩

theorem add {f g : A → B} (hf : Lin f) (hg : Lin g) : Lin fun x => f x + g x :=
  ⟨fun _ _ => by rw [hf.map_add, hg.map_add, add_add_add_comm],
   fun _ _ => by rw [hf.map_smul, hg.map_smul, smul_add]⟩

theorem sum {f : A → ι → B} {s : Finset ι}
    (h : ∀ i ∈ s, Lin fun x => f x i) : Lin fun x => ∑ i ∈ s, f x i := by
  constructor
  · intro x y
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).map_add x y
  · intro c x
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).map_smul c x

theorem smul {R : Type} [Monoid R] [DistribMulAction R B] [SMulCommClass R ℂ B]
    (r : R) {f : A → B} (hf : Lin f) : Lin fun x => r • f x :=
  ⟨fun _ _ => by rw [hf.map_add, smul_add],
   fun _ _ => by rw [hf.map_smul, smul_comm]⟩

theorem smul_const {f : A → ℂ} (hf : Lin f) (b : B) : Lin fun x => f x • b :=
  ⟨fun _ _ => by rw [hf.map_add, add_smul],
   fun _ _ => by rw [hf.map_smul, smul_eq_mul, mul_smul]⟩

theorem mul_const {f : A → ℂ} (hf : Lin f) (b : ℂ) : Lin fun x => f x * b :=
  hf.smul_const b

theorem mul (b : ℂ) {f : A → ℂ} (hf : Lin f) : Lin fun x => b * f x :=
  hf.smul b

theorem div {f : A → ℂ} (hf : Lin f) (b : ℂ) : Lin fun x => f x / b := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

theorem dot_const [Fintype ι] {f : A → ι → ℂ} (hf : Lin f) (v : ι → ℂ) :
    Lin fun x => f x ⬝ᵥ v :=
  sum fun i _ => (hf.eval i).mul_const _

theorem dot [Fintype ι] (v : ι → ℂ) {f : A → ι → ℂ} (hf : Lin f) :
    Lin fun x => v ⬝ᵥ f x :=
  sum fun i _ => (hf.eval i).mul _

theorem vec [Fintype κ] (M : Matrix ι κ ℂ) {f : A → κ → ℂ} (hf : Lin f) :
    Lin fun x => M *ᵥ f x :=
  lam fun i => hf.dot (M i)

end Lin
end

theorem state_lin : Lin state :=
  .lam fun i => Lin.id.eval (Sum.inl i)

theorem conn_lin : Lin conn :=
  .lam fun i => Lin.id.eval (Sum.inr i)

theorem Lin.display {A : Type} [AddCommMonoid A] [Module ℂ A]
    {f : A → Signal} {g : A → V 4 → Ix.a → ℂ}
    (hf : Lin f) (hg : Lin g) : Lin fun x => Core.display (f x) (g x) :=
  .lam fun X => .lam fun
    | .inl i => (hf.eval X).eval i
    | .inr i => (hg.eval X).eval i

section

variable {J : Type} (H : Head)

theorem sound_lin [KitSym] (p a) : Lin (sound H p a (J := J)) := by
  unfold sound
  exact .lam fun _ => .sum fun n _ => .smul _ ((Lin.id.eval n).smul_const _)

theorem plain_lin [KitSym] (p) : Lin (plain H p) := by
  unfold plain
  exact .display (sound_lin ..) (sound_lin ..)

theorem listen_lin (p a) : Lin (listen H p a (J := J)) := by
  unfold listen
  exact .lam fun _ => .sum fun j _ => .smul _ (.vec _ (.lam fun i =>
    .eval (.lift analyze (.lam fun Y => (Lin.id.eval Y).eval i)) j))

theorem leg_lin₁ (q e u v) : Lin fun x => legTest q e x u v :=
  .sum fun a _ => (Lin.id.eval a).mul_const _

theorem leg_lin₂ (q e x v) : Lin fun u => legTest q e x u v :=
  .sum fun _ _ => .mul _ (Lin.id.dot_const _)

theorem leg_lin₃ (q e x u) : Lin fun v => legTest q e x u v :=
  .sum fun _ _ => .mul _ (.dot _ (Lin.id.vec _))

theorem turn_lin₁ (p y z) : Lin fun x => turn H p x y z :=
  (leg_lin₁ ..).comp (conn_lin.smul _)

theorem turn_lin₂ (p x z) : Lin fun y => turn H p x y z :=
  (leg_lin₂ ..).comp state_lin

theorem turn_lin₃ (p x y) : Lin fun z => turn H p x y z :=
  (leg_lin₃ ..).comp state_lin

theorem wheel_lin₁ (p q r y z) : Lin fun x => wheel H p q r x y z :=
  .div (.add (.add (turn_lin₁ ..) (turn_lin₃ ..)) (turn_lin₂ ..)) _

theorem wheel_lin₂ (p q r x z) : Lin fun y => wheel H p q r x y z :=
  .div (.add (.add (turn_lin₂ ..) (turn_lin₁ ..)) (turn_lin₃ ..)) _

theorem wheel_lin₃ (p q r x y) : Lin fun z => wheel H p q r x y z :=
  .div (.add (.add (turn_lin₃ ..) (turn_lin₂ ..)) (turn_lin₁ ..)) _

theorem cubic_linw (p q r x y z) : Lin fun w => cubic H w p q r x y z := by
  unfold cubic
  exact .lift _ (.lam fun X => (Lin.id.eval X).mul_const _)

theorem cubic_lin₁ (w p q r y z) : Lin fun x => cubic H w p q r x y z := by
  unfold cubic
  exact .lift _ (.lam fun X => .mul _ ((wheel_lin₁ ..).comp (Lin.id.eval X)))

theorem cubic_lin₂ (w p q r x z) : Lin fun y => cubic H w p q r x y z := by
  unfold cubic
  exact .lift _ (.lam fun X => .mul _ ((wheel_lin₂ ..).comp (Lin.id.eval X)))

theorem cubic_lin₃ (w p q r x y) : Lin fun z => cubic H w p q r x y z := by
  unfold cubic
  exact .lift _ (.lam fun X => .mul _ ((wheel_lin₃ ..).comp (Lin.id.eval X)))

theorem hears_lin₁ (y) : Lin fun x => hears x y :=
  .lift _ (.lam fun X => (Lin.id.eval X).dot_const _)

theorem hears_lin₂ (x) : Lin fun y => hears x y :=
  .lift _ (.lam fun X => (Lin.id.eval X).dot _)

variable [KitSym] [TieSym]

theorem preTerm_linw (e p q x y) : Lin fun w => preTerm H e w p q x y :=
  .lam fun _ => .lam fun _ => .lift _ (.lam fun Y => .lift _ (.lam fun _ =>
    (Lin.id.eval Y).mul_const _))

theorem preTerm_lin₁ (e w p q y) : Lin fun x => preTerm H e w p q x y :=
  .lam fun _ => .lam fun _ => .lift _ (.lam fun _ => .lift _ (.lam fun Z =>
    .mul _ (.dot _ (.vec _ ((sound_lin ..).eval Z)))))

theorem preTerm_lin₂ (e w p q x) : Lin fun y => preTerm H e w p q x y :=
  .lam fun _ => .lam fun _ => .lift _ (.lam fun Y => .lift _ (.lam fun _ =>
    .mul _ (.dot_const ((sound_lin ..).eval Y) _)))

variable [Request] [Design] [Moment]

theorem pre_linw (e p q x y) : Lin fun w => pre H e w p q x y := by
  unfold pre
  by_cases h : e.tile.Ties e.k p q
  · simp only [ite_eq_left h]
    exact .smul _ (.add (preTerm_linw ..) (preTerm_linw ..))
  · simp only [ite_eq_right h]
    exact .zero

theorem pre_lin₁ (e w p q y) : Lin fun x => pre H e w p q x y := by
  unfold pre
  by_cases h : e.tile.Ties e.k p q
  · simp only [ite_eq_left h]
    exact .smul _ (.add (preTerm_lin₁ ..) (preTerm_lin₂ ..))
  · simp only [ite_eq_right h]
    exact .zero

theorem pre_lin₂ (e w p q x) : Lin fun y => pre H e w p q x y := by
  unfold pre
  by_cases h : e.tile.Ties e.k p q
  · simp only [ite_eq_left h]
    exact .smul _ (.add (preTerm_lin₂ ..) (preTerm_lin₁ ..))
  · simp only [ite_eq_right h]
    exact .zero

theorem tied_linw (e p q x y) : Lin fun w => tied H e w p q x y := by
  unfold tied
  exact .display ((listen_lin ..).comp (pre_linw ..)) ((listen_lin ..).comp (pre_linw ..))

theorem tied_lin₁ (e w p q y) : Lin fun x => tied H e w p q x y := by
  unfold tied
  exact .display ((listen_lin ..).comp (pre_lin₁ ..)) ((listen_lin ..).comp (pre_lin₁ ..))

theorem tied_lin₂ (e w p q x) : Lin fun y => tied H e w p q x y := by
  unfold tied
  exact .display ((listen_lin ..).comp (pre_lin₂ ..)) ((listen_lin ..).comp (pre_lin₂ ..))

theorem formA_linw (e p q x y z) : Lin fun w => formA H e w p q x y z :=
  .add (.smul _ (cubic_linw ..))
    ((hears_lin₁ ..).comp (pre_linw ..))

theorem formA_lin₁ (e w p q y z) : Lin fun x => formA H e w p q x y z :=
  .add (.smul _ ((cubic_lin₁ ..).comp (plain_lin ..)))
    ((hears_lin₂ ..).comp (sound_lin ..))

theorem formA_lin₂ (e w p q x z) : Lin fun y => formA H e w p q x y z :=
  .add (.smul _ ((cubic_lin₂ ..).comp (plain_lin ..)))
    ((hears_lin₁ ..).comp (pre_lin₁ ..))

theorem formA_lin₃ (e w p q x y) : Lin fun z => formA H e w p q x y z :=
  .add (.smul _ ((cubic_lin₃ ..).comp (plain_lin ..)))
    ((hears_lin₁ ..).comp (pre_lin₂ ..))

theorem formB_linw (p q f u r s x y z t) : Lin fun w => formB H w p q f u r s x y z t :=
  cubic_linw ..

theorem formB_linu (w p q f r s x y z t) : Lin fun u => formB H w p q f u r s x y z t :=
  (cubic_lin₁ ..).comp (tied_linw ..)

theorem formB_lin₁ (w p q f u r s y z t) : Lin fun x => formB H w p q f u r s x y z t :=
  (cubic_lin₂ ..).comp (plain_lin ..)

theorem formB_lin₂ (w p q f u r s x z t) : Lin fun y => formB H w p q f u r s x y z t :=
  (cubic_lin₃ ..).comp (plain_lin ..)

theorem formB_lin₃ (w p q f u r s x y t) : Lin fun z => formB H w p q f u r s x y z t :=
  (cubic_lin₁ ..).comp (tied_lin₁ ..)

theorem formB_lin₄ (w p q f u r s x y z) : Lin fun t => formB H w p q f u r s x y z t :=
  (cubic_lin₁ ..).comp (tied_lin₂ ..)

theorem formC_linw (e p q f u r s x y z t) : Lin fun w => formC H e w p q f u r s x y z t :=
  (hears_lin₂ ..).comp ((listen_lin ..).comp (pre_linw ..))

theorem formC_linu (e w p q f r s x y z t) : Lin fun u => formC H e w p q f u r s x y z t :=
  (hears_lin₁ ..).comp (pre_linw ..)

theorem formC_lin₁ (e w p q f u r s y z t) : Lin fun x => formC H e w p q f u r s x y z t :=
  (hears_lin₂ ..).comp ((listen_lin ..).comp (pre_lin₁ ..))

theorem formC_lin₂ (e w p q f u r s x z t) : Lin fun y => formC H e w p q f u r s x y z t :=
  (hears_lin₂ ..).comp ((listen_lin ..).comp (pre_lin₂ ..))

theorem formC_lin₃ (e w p q f u r s x y t) : Lin fun z => formC H e w p q f u r s x y z t :=
  (hears_lin₁ ..).comp (pre_lin₁ ..)

theorem formC_lin₄ (e w p q f u r s x y z) : Lin fun t => formC H e w p q f u r s x y z t :=
  (hears_lin₁ ..).comp (pre_lin₂ ..)

theorem add_formA (e w p q) : Add3 (formA H e w p q) where
  one _ _ _ _ := (formA_lin₁ ..).map_add ..
  two _ _ _ _ := (formA_lin₂ ..).map_add ..
  three _ _ _ _ := (formA_lin₃ ..).map_add ..

theorem add_formB (w p q f u r s) : Add4 (formB H w p q f u r s) where
  one _ _ _ _ _ := (formB_lin₁ ..).map_add ..
  two _ _ _ _ _ := (formB_lin₂ ..).map_add ..
  three _ _ _ _ _ := (formB_lin₃ ..).map_add ..
  four _ _ _ _ _ := (formB_lin₄ ..).map_add ..

theorem add_formC (e w p q f u r s) : Add4 (formC H e w p q f u r s) where
  one _ _ _ _ _ := (formC_lin₁ ..).map_add ..
  two _ _ _ _ _ := (formC_lin₂ ..).map_add ..
  three _ _ _ _ _ := (formC_lin₃ ..).map_add ..
  four _ _ _ _ _ := (formC_lin₄ ..).map_add ..

end

/-! ## The spacetime torus -/

open MeasureTheory

/-- Time volume corresponding to one period, in the `tvol` convention. -/
@[expose] noncomputable def clockVol : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure clockVol where
  measure_univ := by simp [clockVol]

theorem tvol_pi {n : ℕ} :
    (tvol : Measure (V n)) = Measure.pi (fun _ => clockVol) := by
  simp only [clockVol, tvol, ← Measure.restrict_pi_pi, Set.pi_univ_Icc, volume_pi]
  rfl

private abbrev stitch : ℝ × V 3 ≃ᵐ V 4 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3 + 1) => ℝ) 0).symm

private theorem stitch_eq :
    (stitch : ℝ × V 3 → V 4) = fun z => vecT z.1 z.2 := by
  funext z
  apply stitch.symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  refine Prod.ext rfl ?_
  funext i
  change z.2 i = vecT z.1 z.2 (Fin.succAbove 0 i)
  rw [Fin.succAbove_zero, vecT_succ]

theorem vecT_measurableEmbedding :
    MeasurableEmbedding (fun z : ℝ × V 3 => vecT z.1 z.2) := by
  rw [← stitch_eq]
  exact stitch.measurableEmbedding

theorem vecT_tvol :
    MeasurePreserving (fun z : ℝ × V 3 => vecT z.1 z.2)
      (clockVol.prod tvol) tvol := by
  rw [tvol_pi, tvol_pi, ← stitch_eq]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (3 + 1) => clockVol) 0).symm _

theorem vecT_volume :
    MeasurePreserving (fun z : ℝ × V 3 => vecT z.1 z.2)
      (volume.prod volume) volume := by
  rw [volume_pi, volume_pi, ← stitch_eq]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (3 + 1) => (volume : Measure ℝ)) 0).symm _

theorem integral_tvol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : Integrable f tvol) :
    ∫ X, f X ∂tvol = ∫ t, ∫ x, f (vecT t x) ∂tvol ∂clockVol := by
  rw [← vecT_tvol.integral_comp vecT_measurableEmbedding]
  exact integral_prod _ ((vecT_tvol.integrable_comp hf.aestronglyMeasurable).mpr hf)

theorem vecT_continuous :
    Continuous (fun z : ℝ × V 3 => vecT z.1 z.2) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact continuous_fst
  | succ i =>
    simp only [vecT_succ]
    exact (continuous_apply i).comp continuous_snd

theorem TPer_slice {E : Type*} {f : V 4 → E} (hf : TPer f) (t : ℝ) :
    TPer fun x => f (vecT t x) := by
  intro x k
  have he : vecT t (x + grid k) = vecT t x + grid (vecT 0 k) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [grid_apply]
    | succ i => simp [grid_apply, vecT_succ]
  exact (congrArg f he).trans (hf _ _)

theorem freq_space (j : Λ 4) : space (freq j) = freq (space j) := rfl

theorem osc_vecT (j : Λ 4) (t : ℝ) (x : V 3) :
    osc j (vecT t x) = cis (freq j 0 * t) * osc (space j) x := by
  simp only [osc, dotProduct]
  rw [Fin.sum_univ_succ, cis_add]
  simp only [vecT_zero, vecT_succ]
  rfl

open Front.Tcook

theorem lp_slice_sq {E : Type*} [NormedAddCommGroup E]
    {f : V 4 → E} (hf : MemLp f 2 tvol)
    (hmeas : ∀ t, AEStronglyMeasurable (fun x => f (vecT t x)) tvol) :
    lpNorm f 2 tvol ^ 2 =
      ∫ t, lpNorm (fun x => f (vecT t x)) 2 tvol ^ 2 ∂clockVol := by
  rw [lp_two_sq hf.aestronglyMeasurable, integral_tvol (lp_sq_int hf)]
  simp_rw [lp_two_sq (hmeas _)]

section
variable {n : ℕ} {f : V n → ℂ}

theorem rss_analyze_le (hf : MemLp f 2 tvol) (s : Finset (Λ n)) :
    rss s (fun j => ‖analyze f j‖) ≤ lpNorm f 2 tvol := by
  refine le_of_sq_le_sq ?_ lpNorm_nonneg
  rw [lp_two_sq hf.aestronglyMeasurable, rss_sq]
  exact sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_analyze_sq hf)

theorem rss_analyze_eq (hf : MemLp f 2 tvol) {s : Finset (Λ n)}
    (hs : ∀ j ∉ s, analyze f j = 0) :
    rss s (fun j => ‖analyze f j‖) = lpNorm f 2 tvol := by
  rw [lp_two hf.aestronglyMeasurable, rss]
  congr 1
  exact (hasSum_sum_of_ne_finset_zero (fun j hj => by simp [hs j hj])).unique
    (hasSum_analyze_sq hf)

end

section

variable {n : ℕ}

theorem analyze_tone (a : ℂ) (j k : Λ n) :
    analyze (fun X => osc j X * a) k = if j = k then a else 0 := by
  have he : (fun X => osc j X * a) = a • osc j := funext fun _ => mul_comm ..
  rw [he, map_smul, analyze_osc, Pi.smul_apply, smul_eq_mul, unit_apply]
  simp only [@eq_comm _ k j]
  split
  · exact mul_one a
  · exact mul_zero _

theorem analyze_series (s : Finset (Λ n)) (a : Λ n → ℂ) (j : Λ n) :
    analyze (fun X => ∑ k ∈ s, osc k X * a k) j = if j ∈ s then a j else 0 := by
  have he : (fun X => ∑ k ∈ s, osc k X * a k) =
      ∑ k ∈ s, (fun X => osc k X * a k) := by ext; rw [Finset.sum_apply]
  rw [he, map_sum, Finset.sum_apply]
  simp only [analyze_tone, Finset.sum_ite_eq']

theorem hintegral_tone (j : Λ n) (a : ℂ) :
    hintegral tvol (fun X => osc j X * a) = if j = 0 then a else 0 := by
  rw [← analyze_tone, analyze_def]
  simp

variable {ι B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem continuous_series (s : Finset ι) (j : ι → Λ n) (a : ι → B) :
    Continuous fun X => ∑ i ∈ s, osc (j i) X • a i :=
  continuous_finsetSum _ fun _ _ => (continuous_osc _).smul continuous_const

theorem per_series (s : Finset ι) (j : ι → Λ n) (a : ι → B) :
    TPer fun X => ∑ i ∈ s, osc (j i) X • a i :=
  fun X k => Finset.sum_congr rfl fun i _ =>
    congrArg (· • a i) (tper_osc (j i) X k)

end

section

variable {J : Type} (H : Head)

theorem continuous_sound [KitSym] [Fintype J] (p) (a : TorSel J) (x) :
    Continuous (sound H p a x) := by
  unfold sound
  exact continuous_series ..

theorem continuous_listen [Fintype J] (p) (a : TorSel J) (f) :
    Continuous (listen H p a f) := by
  unfold listen
  exact continuous_series ..

theorem per_sound [KitSym] [Fintype J] (p) (a : TorSel J) (x) :
    TPer (sound H p a x) := by
  unfold sound
  exact per_series _ _ _

theorem per_listen [Fintype J] (p) (a : TorSel J) (f) :
    TPer (listen H p a f) := by
  unfold listen
  exact per_series _ _ _

variable {H} {p : ℝ} {f : PaneView}

theorem Color.continuous (h : Color H p f) : Continuous f := by
  obtain ⟨a, hf, _⟩ := h
  rw [funext hf]
  exact continuous_series ..

theorem Color.per (h : Color H p f) : TPer f := by
  obtain ⟨a, hf, _⟩ := h
  rw [funext hf]
  exact per_series _ _ _

end

section

variable [Request] [Design] [Scene] {C : Hy Cell} {w : Hy Shade}

theorem Window.continuous (hw : Window C w) : Ev (Continuous w) := by
  obtain ⟨s, a, h, _⟩ := hw
  refine h.mono fun v => ?_
  dsimp only at v
  rw [funext v]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_osc _)

theorem Window.per (hw : Window C w) : Ev (TPer w) := by
  obtain ⟨s, a, h, _⟩ := hw
  refine h.mono fun v X k => ?_
  dsimp only at v
  rw [v, v]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (tper_osc i X k)

theorem Window.bound (hw : Window C w) (X : Hy (V 4)) : ‖w X‖ ≲[faint] 1 := by
  obtain ⟨s, a, h, ha, _⟩ := hw
  have he : Ev (‖w X‖ ≤ ∑ j ∈ s, ‖a j‖) := by
    refine h.mono fun v => ?_
    dsimp only at v
    rw [v]
    exact (norm_sum_le ..).trans (by simp only [norm_mul, norm_osc, mul_one, le_refl])
  ugrow [he, ha]

end

/-! ## Kernel and response to a single tone

Each layer of the beam kernel is a finite Fourier sum. Against
a tone, it selects the corresponding coefficient.
-/

section
variable {B : Type} [AddCommMonoid B] [Module ℂ B]

theorem kernel_tone (s : Finset (Λ 4)) {b : Λ 4 → B} (hb : ∀ j ∉ s, b j = 0)
    {L : B → ℂ} (hL : Lin L) (j : Λ 4) (X : V 4) :
    (hintegral tvol fun Y => osc j Y * L (∑ k ∈ s, osc k (X - Y) • b k)) =
      osc j X * L (b j) := by
  let F (k : Λ 4) (Y : V 4) := osc (j - k) Y * (osc k X * L (b k))
  have hF : (fun Y => osc j Y * L (∑ k ∈ s, osc k (X - Y) • b k)) =
      ∑ k ∈ s, F k := by
    funext Y
    rw [hL.map_sum, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [F]
    rw [hL.map_smul, smul_eq_mul, sub_eq_add_neg, sub_eq_add_neg,
      osc_add, osc_at_add, osc_at_neg]
    ring
  rw [hF, map_sum]
  simp only [F, hintegral_tone, sub_eq_zero, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    rw [hb j h, hL.map_zero, mul_zero]

end

section
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

theorem Head.Spherical.wide_zero {H : Head} (h : H.Spherical)
    {p : ℝ} (hp : 0 < p) {j : Λ 4} (hj : j ∉ modes p) :
    wideRing (p⁻¹ • H.zeta j) = 0 :=
  by_contra fun hne => hj (h.to_modes (wideRing_support_scale hp hne).2.le)

variable [TieSym]

/-- Coefficient of the low kernel, including its cutoff. -/
@[expose] noncomputable def lowCoef (H : Head) (a k : ℝ) (ξ : V 4) (l : Λ 4) : Body :=
  wideRing (k⁻¹ • H.zeta l) • response H.q H.e a (H.zeta l) ξ

/-- Coefficient of the high kernel at fixed low displacement. -/
@[expose] noncomputable def highCoef (H : Head) (a k p : ℝ) (d : V 4)
    (i : Ix.State) (j : Λ 4) : Matrix Ix.State Ix.State ℂ :=
  wideRing (p⁻¹ • H.zeta j) •
    tieBeamLow H.q H.e a H.matrix k (H.zeta j) d i • rayGram H.q H.e (H.zeta j)

namespace Head.Spherical

variable {H : Head} (h : H.Spherical) {k p : ℝ}

include h

theorem low_support (hk : 0 < k) (a ξ l) (hl : l ∉ modes k) :
    lowCoef H a k ξ l = 0 := by
  rw [lowCoef, h.wide_zero hk hl, zero_smul]

theorem low_sum (hk : 0 < k) (a ξ d) :
    tieBeamLow H.q H.e a H.matrix k ξ d =
      ∑ l ∈ modes k, osc l d • lowCoef H a k ξ l :=
  tsum_eq_sum (fun l hl => by
    change osc l d • lowCoef H a k ξ l = 0
    rw [h.low_support hk a ξ l hl, smul_zero])

theorem high_support (hp : 0 < p) (a k d i j) (hj : j ∉ modes p) :
    highCoef H a k p d i j = 0 := by
  rw [highCoef, h.wide_zero hp hj, zero_smul]

theorem high_sum (hp : 0 < p) (a k d d' i) :
    tieBeam H.q H.e a H.matrix k p d d' i =
      ∑ j ∈ modes p, osc j d' • highCoef H a k p d i j :=
  tsum_eq_sum (fun j hj => by
    change osc j d' • highCoef H a k p d i j = 0
    rw [h.high_support hp a k d i j hj, smul_zero])

theorem low_cont (hk : 0 < k) (a ξ) :
    Continuous (tieBeamLow H.q H.e a H.matrix k ξ) := by
  rw [funext (h.low_sum hk a ξ)]
  exact continuous_series ..

theorem beam_cont (hk : 0 < k) (hp : 0 < p) (a i) :
    Continuous fun z : V 4 × V 4 => tieBeam H.q H.e a H.matrix k p z.1 z.2 i := by
  simp only [h.high_sum hp, highCoef]
  refine continuous_finsetSum _ fun j _ => ?_
  apply ((continuous_osc _).comp continuous_snd).smul
  refine continuous_const.smul (M := ℝ) ?_
  exact ((continuous_apply i).comp ((h.low_cont hk a (H.zeta j)).comp continuous_fst)).smul
    continuous_const

theorem beam_grid (hk : 0 < k) (hp : 0 < p) (a d d') (l l' : Λ 4) (i) :
    tieBeam H.q H.e a H.matrix k p (d + grid l) (d' + grid l') i =
      tieBeam H.q H.e a H.matrix k p d d' i := by
  simp only [h.high_sum hp, highCoef, h.low_sum hk, (tper_osc _).add_grid]

variable {e : Event}

theorem kernel_cont (hk : 0 < e.k) (hp : 0 < p) (i) :
    Continuous fun z : (V 4 × V 4) × V 4 => preKernel H e p z.1.1 z.1.2 z.2 i :=
  (h.beam_cont hk hp _ i).comp
    ((continuous_fst.fst.sub continuous_fst.snd).prodMk (continuous_fst.snd.sub continuous_snd))

theorem kernel_per (hk : 0 < e.k) (hp : 0 < p) (Y Z i) :
    TPer fun X => preKernel H e p X Y Z i := by
  intro X l
  simp only [preKernel, add_sub_right_comm X (grid l)]
  simpa only [grid_zero, add_zero] using
    h.beam_grid hk hp (e.tile.aperture e.k) (X - Y) (Y - Z) l 0 i

end Head.Spherical

end

theorem continuous_hintegral {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    [LocallyCompactSpace A] {n : ℕ} {f : A → V n → ℂ}
    (h : Continuous (Function.uncurry f)) : Continuous fun a => hintegral tvol (f a) := by
  have hi (a : A) := integrable_tvol (f := f a)
    (h.comp (continuous_const.prodMk continuous_id))
  simp_rw [hintegral_eq _ (hi _)]
  exact continuous_parametric_integral_of_continuous h isCompact_Icc

namespace Head.Spherical

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

variable [KitSym] [TieSym]
variable {H : Head} (h : H.Spherical) {p q : ℝ} {e : Event} {w : Shade}

include h

theorem preTerm_cont (hk : 0 < e.k) (hp : 0 < p) (hw : Continuous w) (q x y) :
    Continuous (preTerm H e w p q x y) := by
  refine continuous_pi fun i => continuous_hintegral ?_
  unfold Function.uncurry
  exact continuous_hintegral
    ((hw.comp continuous_fst.snd).mul
      (((continuous_sound ..).comp continuous_fst.snd).dotProduct
        ((h.kernel_cont hk hp i).matrix_mulVec ((continuous_sound ..).comp continuous_snd))))

theorem preTerm_per (hk : 0 < e.k) (hp : 0 < p) (w q x y) :
    TPer (preTerm H e w p q x y) := by
  intro X l
  have hr (Y Z i) : preKernel H e p (X + grid l) Y Z i = preKernel H e p X Y Z i :=
    h.kernel_per hk hp Y Z i X l
  funext i
  simp only [preTerm, hr]

section
variable [Request] [Design] [Moment]

theorem pre_cont (hk : 0 < e.k) (hp : 0 < p) (hq : 0 < q)
    (hw : Continuous w) (x y) : Continuous (pre H e w p q x y) := by
  rw [pre]
  split
  · exact ((h.preTerm_cont hk hp hw ..).add
      (h.preTerm_cont hk hq hw ..)).const_smul _
  · exact continuous_const

theorem pre_per (hk : 0 < e.k) (hp : 0 < p) (hq : 0 < q) (w x y) :
    TPer (pre H e w p q x y) := by
  rw [pre]
  split
  · intro X l
    rw [Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.add_apply,
      h.preTerm_per hk hp w q x y X l, h.preTerm_per hk hq w p y x X l]
  · exact fun _ _ => rfl

end

/-- Response to single tones.
The first (transported) tone is at frequency `j`. -/
theorem preTerm_tone (hk : 0 < e.k) (hp : 0 < p) {x y : Clip}
    {l j j' : Λ 4} {c : ℂ} {u v : Body}
    (hw : ∀ Y, w Y = osc l Y * c)
    (hx : ∀ Z, sound H p (fastSel p) x Z = osc j Z • u)
    (hy : ∀ Y, sound H q (fastSel q) y Y = osc j' Y • v)
    (X : V 4) :
    preTerm H e w p q x y X =
      osc (l + j + j') X • c •
      wideRing (p⁻¹ • H.zeta j) • (v ⬝ᵥ (rayGram H.q H.e (H.zeta j) *ᵥ u)) •
      lowCoef H (e.tile.aperture e.k) e.k (H.zeta j) (l + j + j') := by
  funext i
  let a := e.tile.aperture e.k
  let b := wideRing (p⁻¹ • H.zeta j)
  let g := v ⬝ᵥ (rayGram H.q H.e (H.zeta j) *ᵥ u)
  let L : Body → ℂ := fun z => c * (b • (g * z i))
  have hL : Lin L := .mul _ (.smul _ (.mul _ (Lin.id.eval i)))
  change _ = osc (l + j + j') X * L (lowCoef H a e.k (H.zeta j) (l + j + j'))
  rw [← kernel_tone _ (h.low_support hk _ _) hL, preTerm]
  refine congrArg (hintegral _) (funext fun Y => ?_)
  rw [← h.low_sum hk, hw, hy]
  -- Inner integral selects the transported frequency.
  let M (A : Matrix Ix.State Ix.State ℂ) : ℂ :=
    osc l Y * c * ((osc j' Y • v) ⬝ᵥ (A *ᵥ u))
  have hM : Lin M := by
    have hm : Lin fun (A : Matrix Ix.State Ix.State ℂ) => A *ᵥ u :=
      ⟨fun _ _ => Matrix.add_mulVec .., fun _ _ => Matrix.smul_mulVec ..⟩
    exact .mul _ (.dot _ hm)
  trans osc j Y * M (highCoef H a e.k p (X - Y) i j)
  · rw [← kernel_tone _ (h.high_support hp _ _ _ _) hM]
    refine congrArg (hintegral _) (funext fun Z => ?_)
    rw [hx, ← h.high_sum hp, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      mul_left_comm]
    rfl
  · dsimp only [M, L, highCoef, a, b, g]
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, osc_add, osc_add]
    simp only [Complex.real_smul, smul_eq_mul]
    ring

end Head.Spherical

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
