module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.SpatialWeight
import OAI.Analysis.PotentialTheory.BiotSavart.ProofBiot
import OAI.Analysis.PotentialTheory.BiotSavart.ProofSingular
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.Analysis.Volterra.Duhamel
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical

/-!
# Physical estimates (Paper IV GH)

The weighted kernel bounds and their consequences for the physical velocity.

* A radial integral test; application to velocity recovery from curl.
* Probes and localized estimates for the heat and Stokes kernels.
* Derivative bounds from the mild equation.
-/

open OAI.Analysis.Calculus.JetBounds

open OAI.Analysis AsymptoticField.Tropical Calculus.JetBounds
open HeatKernel PotentialTheory.BiotSavart VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Real ContDiff Topology

namespace StableCascade.PhysicalRecovery

open scoped FastVector

/-!
## PDE tools for physical envelopes

A general form of the interior estimates. Radius is distance plus an
offset, possibly capped; it is fixed across the whole time interval.
Global in space. These also apply to comparisons with clocks offset
(one slab compared with another one, **not** a reparametrisation).
The final estimate will pay two derivatives to get a full power of
the time gap.
-/

@[expose] public section

namespace Parabolic

/-- Radius-weighted velocity bound. Jet length is relative to that radius. -/
def Bound (k : ℕ) (r : Radius) (β M : ℝ) (f : R3 → R3) : Prop :=
  ∀ y, JetBoundAt k 1 (β * r y) f y (M / r y)

/-- At a relative probe scale `β`, stress can cost `ν/β` more than velocity. -/
structure Subject (k : ℕ) (r : Radius) (ν : ℝ) (v : ℝ → R3 → R3)
    (F : ℝ → R3 → Mat 3 3) (a b β M : ℝ) : Prop extends Forced ν v F a b where
  visc : 0 < ν
  pos : 0 < β
  le : β ≤ 1
  nonneg : 0 ≤ M
  stress : ∀ t ∈ Icc a b, ∀ y,
    JetBoundAt k 1 (β / 2 * r y) (F t) y (M * ν / β / r y ^ 2)

/-- Interior estimates: recover jets from velocity, and temporal
regularity from jets. -/
structure Estimates (k : ℕ) (C : ℝ) : Prop where
  gain {r ν v F a b β M} (h : Subject k r ν v F a b β M)
      (start : Bound k r β M (v a))
      (speed : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ M / r x) :
    ∀ t ∈ Icc a b, Bound k r β (C * M) (v t)
  lip {r ν v F a b β M} (h : Subject k r ν v F a b β M)
      (jet : ∀ t ∈ Icc a b, Bound k r β M (v t))
      {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : R3) :
    JetBoundAt (k - 2) 1 (β * r x) (v t - v s) x
      (C * M / r x * (ν * |t - s| / (β * r x) ^ 2))

end Parabolic
end

section

/-! ### Estimates with general spatial weights

We prove these once for all weights satisfying the integral test.
The restriction to a single center gives the radial API above.
-/

namespace WeightedParabolic

def Bound (k : ℕ) (r : SpatialWeight) (β M : ℝ) (f : R3 → R3) : Prop :=
  ∀ y, JetBoundAt k 1 (β * r y) f y (M / r y)

structure Subject (k : ℕ) (r : SpatialWeight) (ν : ℝ) (v : ℝ → R3 → R3)
    (F : ℝ → R3 → Mat 3 3) (a b β M : ℝ) : Prop extends Forced ν v F a b where
  visc : 0 < ν
  pos : 0 < β
  le : β ≤ 1
  nonneg : 0 ≤ M
  stress : ∀ t ∈ Icc a b, ∀ y,
    JetBoundAt k 1 (β / 2 * r y) (F t) y (M * ν / β / r y ^ 2)

structure Estimates (k : ℕ) (C : ℝ) : Prop where
  gain {r ν v F a b β M} (h : Subject k r ν v F a b β M)
      (start : Bound k r β M (v a))
      (speed : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ M / r x) :
    ∀ t ∈ Icc a b, Bound k r β (C * M) (v t)
  lip {r ν v F a b β M} (h : Subject k r ν v F a b β M)
      (jet : ∀ t ∈ Icc a b, Bound k r β M (v t))
      {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : R3) :
    JetBoundAt (k - 2) 1 (β * r x) (v t - v s) x
      (C * M / r x * (ν * |t - s| / (β * r x) ^ 2))

lemma radial_subject {k} {r : Radius} {ν v F a b β M}
    (h : Parabolic.Subject k r ν v F a b β M) : Subject k r ν v F a b β M :=
  ⟨h.toForced, h.visc, h.pos, h.le, h.nonneg, h.stress⟩

lemma radial_estimates {k C} (e : Estimates k C) : Parabolic.Estimates k C where
  gain h := e.gain (radial_subject h)
  lip h := e.lip (radial_subject h)

end WeightedParabolic

/-! ### Local curl estimate -/

lemma d_triangle (x y : R3) : d x ≤ d y + ‖x - y‖ := by
  rw [d, d, add_assoc, add_comm ‖y‖]
  exact add_le_add le_rfl (norm_le_norm_sub_add x y)

lemma norm_le_d (x : R3) : ‖x‖ ≤ d x := le_add_of_nonneg_left zero_le_one

variable {L : ℝ}

lemma in_ball {x y : R3} (hx : d x ≤ L / 2) (hxy : ‖x - y‖ ≤ 3 * L / 8) :
    d y ≤ L := by
  apply (d_triangle y x).trans
  rw [norm_sub_rev]
  linear_combination hx + hxy + hx / 4 + d_pos x / 4

attribute [local instance] rieszTheory kernelTheory

/-- Low-frequency contribution: use the speed estimate inside the giant ball. -/
lemma low {f : R3 → R3} {x : R3} {B : ℝ} (hL : 0 < L) (hB : 0 ≤ B)
    (hf : ∀ y, d y ≤ L → ‖f y‖ ≤ B / d y) (hx : d x ≤ L / 2) :
    ‖newtonErrorOp L f x‖ ≤ (16 * newtonC * (B / L)) * (2 * mass) := by
  have hC := newtonC_pos
  apply test hL (by positivity) x
  intro y hy _
  left
  rcases le_or_gt ‖x - y‖ (3 * L / 8) with h | h
  · have hdy := in_ball hx h
    rw [norm_smul]
    have he : ‖newtonError L (x - y)‖ ≤ newtonC / L ^ 3 :=
      (newtonEst.newtonError hL 0 _ (mem_univ _)).norm_le
    unfold density
    pay [he, hf y hdy, norm_le_d y, hdy, hy, hL, hC, hB]
  · rw [newtonError_eq_zero (Or.inr h), zero_smul, norm_zero]
    exact mul_nonneg (by positivity) (density_nonneg hL.le _)

/-- High-frequency contribution: integrate the absolute kernel against curl. -/
lemma high {f : R3 → R3} {x : R3} {h : ℝ} (hL : 0 < L) (h0 : 0 ≤ h)
    (hf : ∀ y, d y ≤ L → ‖f y‖ ≤ h / d y ^ 2) (hx : d x ≤ L / 2) :
    ‖biotSavart L f x‖ ≤ (16 * newtonC * (h / d x)) * (2 * mass) := by
  have hC := newtonC_pos
  have hd := d_pos x
  rw [biotSavart_eq_conv]
  apply test hd (by positivity) x
  intro y hy hy'
  have href := bsKernel_bound (𝕜 := ℝ)
  rcases lt_or_ge (3 * L / 8) ‖x - y‖ with hxy | hxy
  · left
    rw [href.far hL hxy, zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (density_nonneg hd.le _)
  have hker := href.norm_le L (norm_pos_iff.mp hy')
  rw [show (1 : ℝ) - (3 : ℕ) = -2 from by norm_num, Real.rpow_neg hy'.le,
    Real.rpow_two, ← div_eq_mul_inv] at hker
  have hval := hf y (in_ball hx hxy)
  have hi := (bsKernel L (x - y)).le_opNorm (f y)
  rcases le_total (d y) ‖x - y‖ with hmid | hmid
  · left
    unfold density
    pay [hker, hval, hi, hmid, norm_le_d y, d_triangle x y, hd, hy, hy', hC, h0]
  · right
    unfold density
    pay [hker, hval, hi, hmid, d_triangle x y, hd, d_pos y, hy', hC, h0]

/-- Weighted velocity recovery: high-frequency contribution from local curl;
remainder from the far shell. -/
public theorem curl_estimate : ∃ C : ℝ, 1 ≤ C ∧ CurlEstimate C := by
  let C := 16 * newtonC * (2 * mass)
  refine ⟨max 1 C, le_max_left .., ?_⟩
  intro f L h B hL hh hB hdiff hdiv hspeed hcurl x hx
  have hx' : d x ≤ L / 2 := by pay [hL, hx]
  calc
    ‖f x‖ = ‖biotSavart L (curl f) x + newtonErrorOp L f x‖ := by
      rw [biotSavart_curl_pos hdiff (funext hdiv) hL, Pi.sub_apply, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (high hL hh hcurl hx') (low hL hB hspeed hx')
    _ = C * (h / d x + B / L) := by
      rw [mul_add]
      simp only [C]
      rw [mul_right_comm (16 * newtonC) (h / d x), mul_right_comm (16 * newtonC) (B / L)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity [d_pos x])

end

namespace Local

open Trop (Trigger)

/-!
## Probes for weighted heat estimates

A probe picks a point and a relative length scale. We allow the inputs
a global loss (inverse-square) but ask for better control in the probe
ball. We collect data with costs depending only on the order, including
the kernel bounds and a cutoff to the probe ball.
-/

structure Probe where
  r : SpatialWeight
  x : R3
  b : ℝ
  b_pos : 0 < b
  b_le : b ≤ 1

def Probe.S (p : Probe) : ℝ := p.b * p.r p.x

def Probe.loss (p : Probe) (y : R3) : ℝ := 1 + (p.r p.x / p.r y) ^ 2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Size (p : Probe) (f : R3 → E) (M : ℝ) : Prop where
  cont : Continuous f
  nonneg : 0 ≤ M
  pointwise : ∀ y, ‖f y‖ ≤ M * p.loss y

structure Input (p : Probe) (k : ℕ) (f : R3 → E) (M : ℝ) : Prop extends Size p f M where
  jet : ∀ y, ‖p.x - y‖ ≤ p.S / 4 → JetBoundAt k 1 (p.S / 4) f y M

lemma Probe.pos (p : Probe) : 0 < p.S := mul_pos p.b_pos (p.r.pos p.x)

-- Register scale facts in this namespace for the pointwise solver `pay`.
@[local trop_rule] lemma radius_rule (r : SpatialWeight) (y : R3) :
    Trop.Trigger (r y) (0 < r y) := r.pos _

@[local trop_rule] lemma scale_rule (p : Probe) :
    Trop.Trigger p.S (p.S = p.b * p.r p.x ∧ 0 < p.b ∧ p.b ≤ 1) :=
  ⟨rfl, p.b_pos, p.b_le⟩

@[local trop_rule] lemma scale_pow_rule (p : Probe) (j : ℕ) :
    Trop.Trigger (p.S ^ j) (0 < p.S ^ j) := pow_pos p.pos _

@[local trop_rule] lemma loss_rule (p : Probe) (y : R3) :
    Trop.Trigger (p.loss y) (1 ≤ p.loss y) := le_add_of_nonneg_right (sq_nonneg _)

/-- Derivative kernel bounds in a common form. -/
structure KernelCost (is : List (Fin 3)) (C : ℝ) : Prop where
  heat {t : ℝ} (ht : 0 < t) (z : R3) :
    ‖iteratedPartialDeriv is (gaussianKernel t) z‖ ≤ C * √t / (√t + ‖z‖) ^ (4 + is.length)
  stokes {t : ℝ} (ht : 0 < t) (z : R3) :
    ‖iteratedPartialDeriv is (oseen t) z‖ ≤ C / (√t + ‖z‖) ^ (4 + is.length)

structure Costs (k : ℕ) where
  C : ℝ
  large : 65536 ≤ C
  fac : (k.factorial : ℝ) ≤ C
  exp : 16 ^ k ≤ C
  mass_le : mass ≤ C
  kernel : ∀ is : List (Fin 3), is.length ≤ k → KernelCost is C
  stokes_est {t : ℝ} (ht : 0 < t) {F : R3 → Mat 3 3} {M : ℝ}
    (h : ∀ x, ‖F x‖ ≤ M) (x : R3) : ‖stokes t F x‖ ≤ C / √t * M
  bump : R3 → ℝ
  inner : ∀ z, ‖z‖ ≤ 1 / 8 → bump z = 1
  exterior : ∀ z, 1 / 4 < ‖z‖ → bump z = 0
  jet : JetBoundOn k 1 1 bump univ C

@[local trop_rule] lemma costs_rule {k : ℕ} (c : Costs k) :
    Trop.Trigger c.C (65536 ≤ c.C) := c.large

section

lemma kernel_cost (is : List (Fin 3)) :
    ∀ᶠ C : ℝ in atTop, KernelCost is C := by
  obtain ⟨G, _, hg⟩ := KernelOperators.envelope_gaussianKernel (𝕜 := ℝ) is 1 (↑(4 + is.length : ℕ))
  obtain ⟨O, _, ho⟩ := norm_iteratedPartialDeriv_oseen_le (𝕜 := ℝ) is 1
  filter_upwards [eventually_ge_atTop G, eventually_ge_atTop O] with C hCG hCO
  constructor
  · intro t ht z
    refine ((hg ht (KernelOperators.sector_ofReal (𝕜 := ℝ) ht.le)).bound z).trans ?_
    have he : -(((3 : ℕ) : ℝ) + is.length) = 1 + -(↑(4 + is.length : ℕ) : ℝ) := by
      push_cast; ring
    rw [RCLike.re_to_real, he, Real.rpow_add (by positivity), Real.rpow_one, ← mul_assoc,
      KernelOperators.critical_factor ht, Real.rpow_natCast]
    gcongr
  · intro t ht z
    exact (ho ht (KernelOperators.sector_ofReal (𝕜 := ℝ) ht.le) z).trans
      (div_le_div_of_nonneg_right hCO (by positivity))

lemma has_costs (k : ℕ) : Nonempty (Costs k) := by
  obtain ⟨O, ho0, ho⟩ := oseen_estimate₀ zero_lt_one
  let b : ContDiffBump (0 : R3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ := show BoundedContDiff k b from
    contDiff_bc (b.contDiff (n := k)) b.hasCompactSupport
  let L := (Finset.range (k + 1)).biUnion (pdLists 3)
  have hK : ∀ᶠ C : ℝ in atTop, ∀ is ∈ L, KernelCost is C :=
    (eventually_all_finset L).mpr fun _ _ => kernel_cost _
  refine (show ∀ᶠ _ : ℝ in atTop, Nonempty (Costs k) from ?_).exists.choose_spec
  filter_upwards [hK, eventually_ge_atTop 65536,
    eventually_ge_atTop (k.factorial : ℝ), eventually_ge_atTop ((16 : ℝ) ^ k),
    eventually_ge_atTop mass, eventually_ge_atTop O,
    eventually_ge_atTop D] with C hker hL hf he hm hO hd
  refine ⟨⟨C, hL, hf, he, hm, ?_, ?_, b, ?_, ?_, hD.weaken hd⟩⟩
  · exact fun is hi => hker is (Finset.mem_biUnion.mpr ⟨_, Finset.mem_range_succ_iff.mpr hi,
      mem_pdLists.mpr rfl⟩)
  · intro t ht F M h x
    have hM := (norm_nonneg _).trans (h x)
    have hK := ho ht
    rw [one_mul] at hK
    exact (hK.apply h x).trans (by pay [hM, hO, ho0, ht])
  · intro z hz
    exact b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right])
  · intro z hz
    exact b.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)

variable {p : Probe} {k : ℕ} {M : ℝ} {f : R3 → E} {x : R3}

lemma Costs.pow_bound (c : Costs k) {a : ℝ} {j : ℕ}
    (h : 0 ≤ a) (h' : a ≤ 16) (hj : j ≤ k) : a ^ j ≤ c.C :=
  (pow_le_pow_left₀ h h' j).trans ((pow_le_pow_right₀ (by norm_num) hj).trans c.exp)

lemma fac_one (j : ℕ) : 1 ≤ (j.factorial : ℝ) := by
  exact_mod_cast (show 1 ≤ j.factorial from j.factorial_pos)

/-! ### Jets and partial derivatives -/

lemma pds_bound (c : Costs k) (hf : JetBoundAt k 1 p.S f x M)
    {is : List (Fin 3)} (hi : is.length ≤ k) :
    ‖iteratedPartialDeriv is f x‖ ≤ c.C * M / p.S ^ is.length := by
  refine (norm_iteratedPartialDeriv_le is (hf.order hi).smooth).trans ((hf.iter_le p.pos hi).trans ?_)
  rw [max_self, Real.rpow_one]
  have h : (is.length.factorial : ℝ) ≤ c.C :=
    (Nat.cast_le.mpr (Nat.factorial_le hi)).trans c.fac
  pay [hf.nonneg, h, fac_one is.length]

lemma iter_of_pds {j : ℕ} (hf : ContDiffAt ℝ j f x)
    (h : ∀ is : List (Fin 3), is.length = j → ‖iteratedPartialDeriv is f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ 3 ^ j * M := by
  have hs := Finset.sum_le_card_nsmul (pdLists 3 j) _ M fun i hi => h i (mem_pdLists.mp hi)
  simpa only [card_pdLists, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (norm_iteratedFDeriv_le_sum_iteratedPartialDeriv j hf).trans hs

lemma jet_of_pds (c : Costs k) {l : ℕ} (hl : l ≤ k) (hf : ContDiffAt ℝ l f x)
    (hM : 0 ≤ M)
    (h : ∀ is : List (Fin 3), is.length ≤ l → ‖iteratedPartialDeriv is f x‖ ≤ M / p.S ^ is.length) :
    JetBoundAt l 1 p.S f x (c.C ^ 2 * M) := by
  refine (jetAt_of_terms_half hf (A := c.C * M) ?_).weaken (by pay [hM])
  intro j hj
  have hb := iter_of_pds (M := M / p.S ^ j) (hf.of_le (Nat.cast_le.mpr hj)) fun is hi => by
    rw [← hi]; exact h is (hi.le.trans hj)
  have hp : ((2 : ℝ) * 3) ^ j ≤ c.C := c.pow_bound (by norm_num) (by norm_num) (hj.trans hl)
  rw [mul_pow] at hp
  rw [jetWeight, max_self, max_eq_right p.pos.le, Real.rpow_one, one_div, inv_pow]
  pay [hb, hM, hp, fac_one j, pow_pos (show (0 : ℝ) < 2 by norm_num) j]

/-! ### Probe ball and replacement on it -/

lemma Input.replace (c : Costs k) (hf : Input p k f M) :
    ∃ g, JetBoundOn k 1 p.S g univ (c.C ^ 2 * M) ∧
      ∀ y, ‖p.x - y‖ ≤ p.S / 8 → f y = g y := by
  have hs := inv_nonneg.mpr p.pos.le
  have hd (z : R3) : ‖p.S⁻¹ • (-p.x + z)‖ = p.S⁻¹ * ‖p.x - z‖ := by
    rw [norm_smul_of_nonneg hs, add_comm, ← sub_eq_add_neg, norm_sub_rev]
  refine ⟨fun z => c.bump (p.S⁻¹ • (-p.x + z)) • f z, ?_, ?_⟩
  · intro y _
    rcases le_or_gt ‖p.x - y‖ (p.S / 4) with hy | hy
    · have hf' : JetBoundAt k 1 p.S f y (c.C * M) := by
        refine (((hf.jet y hy).scale (show (1 : ℝ) ≤ 4 by norm_num)).shrink (by pay [])).weaken ?_
        exact mul_le_mul_of_nonneg_right (c.pow_bound (by norm_num) (by norm_num) le_rfl)
          hf.nonneg
      have hb := ((c.jet.everywhere (p.S⁻¹ • (-p.x + y))).precomp_smul
        (r := p.S) hs (by pay [])).shift
      exact (hb.smul hf').weaken (by pay [hf.nonneg])
    · refine (JetBoundAt.zero.weaken (by pay [hf.nonneg])).congr ?_
      have hc : Continuous (fun z => ‖p.x - z‖) := (continuous_const.sub continuous_id).norm
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hy)] with z (hz : _ < ‖p.x - z‖)
      rw [c.exterior _ (by rw [hd]; pay [hz]), zero_smul]
  · intro y hy
    dsimp only
    rw [c.inner _ (by rw [hd]; pay [hy]), one_smul]

omit [NormedSpace ℝ E] in
lemma Size.mem (hf : Size p f M) : MemLp f ⊤ volume := by
  apply memLp_top_of_bound hf.cont.aestronglyMeasurable
    (2 * M * (1 + (p.r p.x / p.r p.r.center) ^ 2))
  refine Eventually.of_forall fun y => (hf.pointwise y).trans ?_
  unfold Probe.loss
  pay [p.r.center_le y, hf.nonneg]

/-! ### A tail integral

When the kernel derivative decays like power `4+j`, use four powers
for integrability and use the rest to pay for the jet scaling.
-/

lemma tail_integral (p : Probe) (c : Costs k) {j : ℕ} (hj : j ≤ k)
    {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    (h : ∀ z, ‖f z‖ ≤ A * p.loss (p.x - z) / (s + ‖z‖) ^ (4 + j))
    (hzero : s < p.S → ∀ z, ‖z‖ ≤ p.S / 8 → f z = 0) :
    ‖∫ z, f z‖ ≤ c.C ^ 7 * A / p.S / p.S ^ j := by
  refine (p.r.tail p.x (B := c.C ^ 3 * A / p.S / p.S ^ j)
    p.pos (by pay []) (by pay [hA]) ?_).trans ?_
  · intro z
    change ‖f z‖ ≤ _ * _ * p.loss (p.x - z)
    rcases le_or_gt p.S (8 * (s + ‖z‖)) with hz | hz
    · have hp := pow_le_pow_left₀ p.pos.le hz j
      rw [mul_pow] at hp
      have hc : (8 : ℝ) ^ j ≤ c.C := c.pow_bound (by norm_num) (by norm_num) hj
      refine (h z).trans ?_
      rw [pow_add]
      pay [hs, hz, hp, hc, hA, pow_pos (show (0 : ℝ) < 8 by norm_num) j]
    · rw [hzero (by pay [hz, hs]) z (by pay [hz, hs]), norm_zero]
      pay [hA]
  · pay [hA, c.mass_le, mass_pos]

variable (c : Costs k) {t : ℝ} {is : List (Fin 3)}

/-- Common localization for heat and Stokes: after commuting on an input that
agrees near the center (need not agree if probe-scale diffusion), only a tail
error. `D` will be `√t` and 1 respectively. -/
lemma tail {K F : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ → (R3 → E) → R3 → F} {κ : ℝ → R3 → K} {L : K →L[ℝ] E →L[ℝ] F} {m D : ℝ}
    (op : KernelOperators.EvolutionOperator m T κ L)
    (hf : Size p f M) {g : R3 → E} (hg : JetBoundOn k 1 p.S g univ (c.C ^ 2 * M))
    (he : √t < p.S → ∀ y, ‖p.x - y‖ ≤ p.S / 8 → f y = g y)
    (hi : is.length ≤ k) (ht : 0 < t)
    (hD : 0 ≤ D) (hl : ∀ z a, ‖L z a‖ ≤ ‖z‖ * ‖a‖)
    (hb : ∀ z, ‖iteratedPartialDeriv is (κ t) z‖ ≤ c.C * D / (√t + ‖z‖) ^ (4 + is.length)) :
    ‖iteratedPartialDeriv is (T t f) p.x - T t (iteratedPartialDeriv is g) p.x‖ ≤
      c.C ^ 12 * M * D / p.S / p.S ^ is.length := by
  have bc := (hg.order hi).bcOn p.pos
  have hm := KernelOperators.bc_memLp bc
  rw [← op.iteratedPartialDeriv_comm ht is bc,
    op.iteratedPartialDeriv_eq ht le_top hf.mem, op.iteratedPartialDeriv_eq ht le_top hm]
  unfold MeasureTheory.convolution
  rw [← integral_sub (op.integ_iteratedPartialDeriv ht le_top hf.mem ..)
    (op.integ_iteratedPartialDeriv ht le_top hm ..)]
  have hs := Real.sqrt_pos.mpr ht
  refine (tail_integral p c hi hs
    (A := c.C ^ 4 * D * M) (by pay [hD, hf.nonneg]) ?_ ?_).trans ?_
  · intro z
    rw [← map_sub]
    refine (hl ..).trans ?_
    pay [hb z, hf.pointwise (p.x - z), (hg.everywhere (p.x - z)).norm_le, hD, hf.nonneg,
      pow_pos (add_pos_of_pos_of_nonneg hs (norm_nonneg z)) (4 + is.length)]
  · intro h z hz
    rw [he h _ (by rwa [sub_sub_cancel]), sub_self]
  · pay [hD, hf.nonneg]

/-! ### Heat estimates -/

lemma Size.heat_start (hf : Size p f M) (hi : is.length ≤ k)
    (ht : 0 < t) (hs : √t ≤ p.S) (h : √t < p.S → Input p k f M) :
    ‖iteratedPartialDeriv is (heat t f) p.x‖ ≤ c.C ^ 16 * M / p.S ^ is.length := by
  have : ∃ g, JetBoundOn k 1 p.S g univ (c.C ^ 2 * M) ∧
      (√t < p.S → ∀ y, ‖p.x - y‖ ≤ p.S / 8 → f y = g y) := by
    by_cases ht' : √t < p.S
    · obtain ⟨g, hg, he⟩ := (h ht').replace c
      exact ⟨g, hg, fun _ => he⟩
    · exact ⟨0, fun _ _ => JetBoundAt.zero.weaken (by pay [hf.nonneg]), fun h => (ht' h).elim⟩
  obtain ⟨g, hg, he⟩ := this
  have h := tail c KernelOperators.evolutionOperator_heat hf hg he hi ht (Real.sqrt_nonneg _)
    norm_smul_le (c.kernel is hi |>.heat ht)
  exact (norm_le_norm_sub_add ..).trans ((add_le_add h
    (norm_heat_le ht.le (fun y => pds_bound c (hg.everywhere y) hi) _)).trans
      (by pay [ht, hs, hf.nonneg]))

/-! ### Stokes estimate -/

variable {F : R3 → Mat 3 3}

lemma Input.stokes_short (hf : Input p k F M) (hi : is.length ≤ k)
    (ht : 0 < t) (hs : √t ≤ p.S) :
    ‖iteratedPartialDeriv is (stokes t F) p.x‖ ≤ c.C ^ 16 * M / p.S ^ is.length / √t := by
  obtain ⟨g, hg, he⟩ := hf.replace c
  have ht' := tail c (KernelOperators.evolutionOperator_stokes ℝ) hf.toSize hg (fun _ => he) hi ht
    zero_le_one (fun z a => z.le_opNorm _) (by simpa using (c.kernel is hi).stokes ht)
  exact (norm_le_norm_sub_add ..).trans ((add_le_add ht'
    (c.stokes_est ht (fun y => pds_bound c (hg.everywhere y) hi) _)).trans
      (by pay [ht, hs, hf.nonneg]))

/-! ### Two derivative refinement

To gain Lipschitz in time through order `k-2`, use the heat equation.
For Stokes, get a uniform estimate by bounding the time derivative by
`O(1/√t)` and integrating back from the probe-scale diffusion.
-/

lemma lap_bound (h : ∀ i : Fin 3, ‖iteratedPartialDeriv (i::i::is) f x‖ ≤ M) :
    ‖coordLaplacian (iteratedPartialDeriv is f) x‖ ≤ 3 * M := by
  unfold coordLaplacian
  refine (norm_sum_le_of_le _ (fun i _ => h i)).trans ?_
  simp

lemma integrate {a b D : ℝ} (ha : 0 ≤ a) (hle : a ≤ b) (hD : 0 ≤ D)
    (g g' : ℝ → E) (h : ∀ r ∈ Icc a b, HasDerivAt g (g' r) r ∧ ‖g' r‖ ≤ D) :
    ‖g b - g a‖ ≤ D * b :=
  (norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr => (h r hr).1.hasDerivWithinAt)
    (fun r hr => (h r (Ico_subset_Icc_self hr)).2) _ ⟨hle, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ ha) hD)

lemma Input.heat_time [CompleteSpace E] (hf : Input p k f M) (bc : BoundedContDiff k f)
    (hi : is.length + 2 ≤ k) (ht : 0 < t) (hs : √t ≤ p.S) :
    ‖iteratedPartialDeriv is (heat t f) p.x - iteratedPartialDeriv is f p.x‖ ≤
      c.C ^ 18 * M / p.S ^ is.length * (t / p.S ^ 2) := by
  have hl := BoundedMild.pds_heat_limit_right is (bc.order (by omega)) p.x
  refine le_of_tendsto ((tendsto_const_nhds.sub hl).norm) ?_
  filter_upwards [Ioc_mem_nhdsGT ht] with a ha
  refine (integrate ha.1.le ha.2 (D := 3 * (c.C ^ 16 * M / p.S ^ (is.length + 2)))
    (by pay [hf.nonneg]) (fun r => iteratedPartialDeriv is (heat r f) p.x)
    (fun r => coordLaplacian (iteratedPartialDeriv is (heat r f)) p.x) ?_).trans ?_
  · intro r hr
    have h0 := ha.1.trans_le hr.1
    exact ⟨KernelOperators.evolutionOperator_heat.deriv_iteratedPartialDeriv h0 le_top hf.mem ..,
      lap_bound fun _ => hf.heat_start c hi h0 ((Real.sqrt_le_sqrt hr.2).trans hs)
        (fun _ => hf)⟩
  · rw [pow_add]
    pay [hf.nonneg, ht]

lemma Input.stokes_uniform (hf : Input p k F M) (hi : is.length + 2 ≤ k)
    (ht : 0 < t) (hs : √t ≤ p.S) :
    ‖iteratedPartialDeriv is (stokes t F) p.x‖ ≤
      c.C ^ 18 * M / p.S ^ is.length / p.S := by
  have h := integrate (Real.sqrt_nonneg _) hs
    (D := 16 * (c.C ^ 16 * M / p.S ^ (is.length + 2))) (by pay [hf.nonneg])
    (fun r => iteratedPartialDeriv is (stokes (r * r) F) p.x)
    (fun r => (1 * r + r * 1) • coordLaplacian (iteratedPartialDeriv is (stokes (r * r) F)) p.x) (by
      intro r hr
      have h0 := (Real.sqrt_pos.mpr ht).trans_le hr.1
      have hr2 := mul_pos h0 h0
      constructor
      · exact ((KernelOperators.evolutionOperator_stokes ℝ).deriv_iteratedPartialDeriv hr2 le_top hf.mem is p.x).scomp r
          (h := fun t => t * t) ((hasDerivAt_id' r).mul (hasDerivAt_id' r))
      · have hl : ‖coordLaplacian (iteratedPartialDeriv is (stokes (r * r) F)) p.x‖ ≤
            3 * (c.C ^ 16 * M / p.S ^ (is.length + 2) / √(r * r)) :=
          lap_bound fun _ => hf.stokes_short c hi hr2 (by pay [h0, hr.2])
        rw [norm_smul_of_nonneg (by positivity)]
        pay [hl, h0, hf.nonneg])
  rw [Real.mul_self_sqrt ht.le, pow_add, norm_sub_rev] at h
  exact (norm_le_norm_sub_add ..).trans ((add_le_add h (hf.stokes_short c (by omega)
    (mul_pos p.pos p.pos) (by pay []))).trans (by pay [hf.nonneg]))

end

/-!
## Interior estimates in forced form

To estimate a velocity jet, use Duhamel on a time interval set
by the probe scale, possibly clipped at launch. For time increments
over shorter intervals, estimate the mild remainder and heat difference.
-/

open WeightedParabolic

variable {k : ℕ} {f : R3 → R3} {β M : ℝ}

lemma size_of_speed (p : Probe) (hM : 0 ≤ M)
    (hc : Continuous f) (h : ∀ y, ‖f y‖ ≤ M / p.r y) :
    Size p f (2 * M / p.r p.x) := by
  refine ⟨hc, by pay [hM], ?_⟩
  intro y
  unfold Probe.loss
  pay [h y, hM]

lemma input (p : Probe) (hM : 0 ≤ M) (h : Bound k p.r p.b M f) :
    Input p k f (2 * M / p.r p.x) := by
  refine ⟨size_of_speed p hM (continuous_iff_continuousAt.mpr
    fun y => (h y).smooth.continuousAt) (fun y => (h y).norm_le), ?_⟩
  intro y hy
  have hr : p.r p.x ≤ 2 * p.r y := by pay [hy, p.r.triangle p.x y]
  exact ((h y).shrink (by pay [hr])).weaken (by pay [hr, hM])

lemma stress_input (p : Probe) {G : R3 → Mat 3 3}
    (hM : 0 ≤ M)
    (h : ∀ y, JetBoundAt k 1 (p.b / 2 * p.r y) G y (M / p.r y ^ 2)) :
    Input p k G (4 * M / p.r p.x ^ 2) := by
  refine ⟨⟨continuous_iff_continuousAt.mpr (fun y => (h y).smooth.continuousAt),
    by pay [hM], ?_⟩, ?_⟩
  · intro y
    unfold Probe.loss
    pay [(h y).norm_le, hM]
  · intro y hy
    have hr : p.r p.x ≤ 2 * p.r y := by pay [hy, p.r.triangle p.x y]
    exact ((h y).shrink (by pay [hr])).weaken (by pay [hr, hM])

section

variable (c : Costs k) {r : SpatialWeight} {ν a b s t : ℝ}
variable {v : ℝ → R3 → R3} {F : ℝ → R3 → Mat 3 3}
variable {is : List (Fin 3)} {q : ℕ}

/-- Mild remainder. Always get exponent 1 in diffusive length;
get exponent 2 if there are two derivatives to spare. -/
lemma remainder (p : Probe) (h : Subject k p.r ν v F a b p.b M)
    (hq : q = 1 ∧ is.length ≤ k ∨ q = 2 ∧ is.length + 2 ≤ k)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t)
    (hd : √(ν * (t - s)) ≤ p.S) :
    ‖iteratedPartialDeriv is (v t) p.x - iteratedPartialDeriv is (heat (ν * (t - s)) (v s)) p.x‖ ≤
      c.C ^ 20 * M / p.r p.x * (√(ν * (t - s)) / p.S) ^ q / p.S ^ is.length := by
  have hv := h.visc
  have hM := h.nonneg
  have hg := sub_pos.mpr hst
  -- Uniform jets suffice for differentiation through the integral.
  have stress : ∀ u ∈ Ioo s t, JetBoundOn k 1 (p.b / 2 * p.r p.r.center) (F u) univ
      (M * ν / p.b / p.r p.r.center ^ 2) :=
    fun u hu y _ =>
      ((h.stress u ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩ y).shrink
        (by pay [p.r.center_le y, p.b_pos])).weaken (by pay [p.r.center_le y, p.b_pos, hv, hM])
  rw [(BoundedMild.Balance.stokes_pds (h.mild s hs t ht hst) hv hst.le
    ((h.smooth _ ht).of_le (nat_le_infty k)) (by pay [p.b_pos]) stress is (by omega) p.x).eq,
    sub_right_comm, sub_self, zero_sub, norm_neg,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
  refine (Volterra.norm_integral_le_cost (p := -(1 / 2)) (M := 1 / √(t - s))
    (B := c.C ^ 19 * M / p.r p.x * (√(ν * (t - s)) / p.S) ^ q / p.S ^ is.length)
    (by norm_num) hst.le ?_).trans ?_
  · intro u hu
    have hu' := stress_input p (by pay [hv, hM, p.b_pos])
      (h.stress u ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩)
    have hg' := sub_pos.mpr hu.2
    have hle := sub_le_sub_left hu.1.le t
    have hS : √(ν * (t - u)) ≤ p.S := by pay [hg', hle, hv, hd]
    rcases hq with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
    · exact (hu'.stokes_short c hi (mul_pos hv hg') hS).trans (by pay [hv, hM, hg, hg'])
    · exact (hu'.stokes_uniform c hi (mul_pos hv hg') hS).trans (by pay [hv, hM, hg', hle])
  · rw [Volterra.cost_neg_half]
    pay [hM, hg, pow_nonneg (div_nonneg (Real.sqrt_nonneg (ν * (t - s))) p.pos.le) q]

/-- Restart time. -/
lemma restart (hv : 0 < ν) (ht : t ∈ Icc a b) (h : a < t) {S : ℝ} (hS : 0 < S) :
    ∃ s ∈ Icc a b, s < t ∧ √(ν * (t - s)) ≤ S ∧
      (s = a ∨ √(ν * (t - s)) = S) := by
  rcases le_total (t - S ^ 2 / ν) a with ha | ha
  · refine ⟨_, ⟨le_rfl, ht.1.trans ht.2⟩, h, ?_, .inl rfl⟩
    pay [hv, sub_le_comm.mp ha, hS, sub_pos.mpr h]
  · have h0 : t - S ^ 2 / ν < t := sub_lt_self _ (by pay [hv, hS])
    have he : √(ν * (t - (t - S ^ 2 / ν))) = S := by
      rw [sub_sub_cancel]
      pay [hv, hS]
    exact ⟨_, ⟨ha, h0.le.trans ht.2⟩, h0, he.le, .inr he⟩

lemma smooth (h : Subject k r ν v F a b β M)
    (ht : t ∈ Icc a b) (j : ℕ) (x : R3) : ContDiffAt ℝ j (v t) x :=
  ((h.smooth t ht).of_le (nat_le_infty _)).contDiffAt

end

lemma estimates (hk : 2 ≤ k) (c : Costs k) : Estimates k (c.C ^ 24) where
  gain {r ν v F a b β M} h start speed t ht x := by
    rcases ht.1.eq_or_lt with he | ha
    · rw [← he]
      exact (start x).weaken (by pay [h.nonneg])
    let p : Probe := ⟨r, x, β, h.pos, h.le⟩
    obtain ⟨s, hs, hst, hd, hcase⟩ := restart h.visc ht ha p.pos
    refine (jet_of_pds c (p := p) (M := c.C ^ 21 * M / r x)
      le_rfl (smooth h ht k x) (by pay [h.nonneg]) ?_).weaken (by pay [h.nonneg])
    intro is hi
    have hrem := remainder c p h (is := is) (.inl ⟨rfl, hi⟩) hs ht hst hd
    have hheat := (size_of_speed p h.nonneg (h.smooth s hs).continuous
      (speed s hs)).heat_start c hi (mul_pos h.visc (sub_pos.mpr hst)) hd (by
        intro hshort
        obtain rfl := hcase.resolve_right hshort.ne
        exact input p h.nonneg start)
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add hrem hheat).trans ?_)
    pay [h.nonneg, hd]
  lip {r ν v F a b β M} h jet {s t} hs ht x := by
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm, ← neg_sub (v s)]
      exact (this ht hs (le_of_not_ge hst)).neg
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    rcases hst.eq_or_lt with rfl | hlt
    · rw [sub_self, sub_self, mul_zero, zero_div, mul_zero]
      exact JetBoundAt.zero
    let p : Probe := ⟨r, x, β, h.pos, h.le⟩
    have hp := mul_pos h.visc (sub_pos.mpr hlt)
    change JetBoundAt _ _ p.S _ _ (_ * (_ / p.S ^ 2))
    rcases le_total p.S (√(ν * (t - s))) with hd | hd
    · exact (((jet t ht x).sub (jet s hs x)).order (Nat.sub_le ..)).weaken
        (by pay [hd, hp, h.nonneg])
    have bc : JetBoundOn k 1 (β * r r.center) (v s) univ (M / r r.center) := fun y _ =>
      ((jet s hs y).shrink (by pay [r.center_le y, h.pos])).weaken
        (by pay [r.center_le y, h.nonneg])
    refine (jet_of_pds c (p := p)
      (M := c.C ^ 21 * M / r x * (ν * (t - s) / p.S ^ 2)) (Nat.sub_le ..)
      ((smooth h ht _ x).sub (smooth h hs _ x)) (by pay [hp, h.nonneg]) ?_).weaken
        (by pay [hp, h.nonneg])
    intro is hi
    have hrem := remainder c p h (is := is) (.inr ⟨rfl, by omega⟩) hs ht hlt hd
    have hheat := (input p h.nonneg (jet s hs)).heat_time (is := is) c
      (bc.bcOn (by pay [h.pos])) (by omega) hp hd
    rw [iteratedPartialDeriv_sub is (smooth h ht _ x) (smooth h hs _ x)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hrem hheat).trans ?_)
    pay [hp, h.nonneg]

/-!
## Derivative bounds from the physical mild equation (Paper IV GH)

Use a scale-doubling bootstrap across the whole time interval, at
fixed order and without any time continuity of weighted norms.
-/

/-- Collect hypotheses and budget. -/
structure Data (k : ℕ) where
  C : ℝ
  one : 1 ≤ C
  est : Estimates k C
  r : SpatialWeight
  v : ℝ → R3 → R3
  w : ℝ → R3 → R3
  a : ℝ
  b : ℝ
  ν : ℝ
  B : ℝ
  D : ℝ
  budget : C ≤ D
  rangeB : B ∈ Icc 10 D
  visc : ν ∈ Icc (1 / B) B
  reg : DriftSlab ν v w a b
  bc : ∃ C : ℝ, ∀ t ∈ Icc a b, JetBoundOn k 1 1 (v t) univ C
  small : ∀ t ∈ Icc a b, ∀ x, JetBoundAt k 1 (r x) (w t) x (1 / r x)
  start : ∀ x, JetBoundAt k 1 (r x / B) (v a) x (B / r x)
  speed : ∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ B / r x

namespace Data

variable (d : Data k)

def scale : ℝ := 1 / d.D ^ 10

def Claim (β : ℝ) : Prop :=
  ∀ t ∈ Icc d.a d.b, Bound k d.r β (d.D ^ 3) (d.v t)

@[local trop_rule] lemma budget_rule : Trop.Trigger d.C (1 ≤ d.C ∧ d.C ≤ d.D) :=
  ⟨d.one, d.budget⟩

@[local trop_rule] lemma D_rule : Trigger d.D (10 ≤ d.D) := d.rangeB.1.trans d.rangeB.2

@[local trop_rule] lemma B_rule : Trop.Trigger d.B (10 ≤ d.B ∧ d.B ≤ d.D) := d.rangeB

@[local trop_rule] lemma visc_rule : Trop.Trigger d.ν (1 / d.B ≤ d.ν ∧ d.ν ≤ d.B) := d.visc

@[local trop_rule] lemma scale_eq : d.scale = 1 / d.D ^ 10 := rfl

lemma ν_pos : 0 < d.ν := by pay []

/-- Unknown high norm allows starting at tiny relative scales. -/
lemma tiny : ∃ n : ℕ, d.Claim (d.scale / 2 ^ n) := by
  obtain ⟨A, hA⟩ := d.bc
  let R := max 1 (max A d.r.cap)
  have hR : 1 ≤ R := le_max_left ..
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R ^ 3) one_lt_two
  let β := d.scale / 2 ^ n
  refine ⟨n, ?_⟩
  intro t ht x
  have hr : d.r x ≤ R :=
    (d.r.le_cap x).trans ((le_max_right ..).trans (le_max_right ..))
  have hf := (hA t ht x (mem_univ x)).weaken
    (show A ≤ R from (le_max_left ..).trans (le_max_right ..))
  have h0 : 0 ≤ β * d.r x := by pay [hR, hn]
  refine ⟨hf.smooth, ?_⟩
  rw [jetNorm_eq]
  refine (add_le_add (d.speed t ht x) (show _ ≤ β * d.r x * R from ?_)).trans ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.hle h0)
    simpa only [mul_one] using jetSeminorm_shrink (r := 1) h0 (by pay [hR, hr, hn])
  · pay [hn, hr, hR]

lemma subject (hβ : 0 < β) (hscale : β ≤ d.scale) {γ : ℝ} (hγ : β / 2 ≤ γ)
    (h : d.Claim γ) (hM : 1 ≤ M) :
    Subject k d.r d.ν d.v
      (fun t y => outer (d.v t y + d.w t y) (d.v t y + d.w t y))
      d.a d.b β M := by
  refine ⟨d.reg, d.ν_pos, hβ,
    by pay [hβ, hscale], zero_le_one.trans hM, ?_⟩
  intro t ht y
  have hv := (h t ht y).shrink (show β / 2 * d.r y ≤ _ by pay [hβ, hγ])
  have hi := hv.add ((d.small t ht y).shrink (by pay [hβ, hscale]))
  exact (hi.outer hi).weaken (by pay [hβ, hscale, hM])

/-- Doubling the relative scale up to the fixed target. -/
lemma double (hβ : 0 < β) (hscale : β ≤ d.scale) (h : d.Claim (β / 2)) :
    d.Claim β := by
  intro t ht x
  exact (d.est.gain (d.subject hβ hscale le_rfl h (by pay []))
    (fun y => (d.start y).shrink (by pay [hβ, hscale])) d.speed t ht x).weaken (by pay [])

lemma target : d.Claim d.scale := by
  obtain ⟨n, hn⟩ := d.tiny
  suffices d.Claim (d.scale / 2 ^ (0 : ℕ)) by simpa using this
  refine Nat.decreasingInduction' (P := fun k => d.Claim (d.scale / 2 ^ k))
    ?_ (Nat.zero_le n) hn
  intro k _ _ ih
  rw [pow_succ, ← div_div] at ih
  have h := one_le_pow₀ (n := k) (show (1 : ℝ) ≤ 2 from one_le_two)
  exact d.double (by pay [h]) (by pay [h]) ih

lemma envelope :
    WeightedEnvelope k d.r (d.D ^ (10 * k + 26)) d.v (Icc d.a d.b) := by
  have h : 1 ≤ d.D ^ 10 := by pay []
  have hp (j : ℕ) := one_le_pow₀ h (n := j)
  rw [pow_add, pow_mul]
  constructor
  · intro t ht x
    exact (((d.target t ht x).scale h).shrink (by pay [])).weaken (by pay [hp k])
  · intro s t hs ht x
    have j := d.est.lip (d.subject (by pay []) le_rfl (by pay []) d.target (by pay []))
      d.target hs ht x
    refine ((j.scale h).shrink (by pay [])).weaken ?_
    pay [pow_le_pow_right₀ h (Nat.sub_le k 2), hp (k - 2), abs_nonneg (t - s)]

end Data
end Local

open Local

theorem weighted_parabolic_estimates (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ WeightedParabolic.Estimates k C := by
  obtain ⟨c⟩ := has_costs k
  exact ⟨_, one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 65536).trans c.large), estimates hk c⟩

public theorem parabolic_estimates (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ Parabolic.Estimates k C := by
  obtain ⟨C, pos, e⟩ := weighted_parabolic_estimates k hk
  exact ⟨C, pos, WeightedParabolic.radial_estimates e⟩

/-- Weighted interior regularity on a lab slab with velocity bounds. -/
public theorem weighted_interior_estimate (k : ℕ) (hk : 2 ≤ k) : ∃ N, WeightedInterior k N := by
  obtain ⟨C, hC, est⟩ := weighted_parabolic_estimates k hk
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 10 by norm_num)
  refine ⟨(m + 1) * (10 * k + 26), ?_⟩
  intro r B ν a b v w hB hvisc hv hbc hw hstart hspeed
  let D := B ^ (m + 1)
  have h1 : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 10).trans hB
  have hBD : B ≤ D := le_self_pow₀ h1 (Nat.succ_ne_zero _)
  have hc : C ≤ D :=
    hm.le.trans ((pow_le_pow_left₀ (by norm_num) hB _).trans
      (pow_le_pow_right₀ h1 (Nat.le_succ m)))
  rw [pow_mul]
  exact Data.envelope ⟨C, hC, est, r, v, w, a, b, ν, B, D, hc, ⟨hB, hBD⟩, hvisc, hv, hbc, hw,
    hstart, hspeed⟩


/-- Single-center specialization of the spatially weighted estimate. -/
public theorem interior_estimate (k : ℕ) (hk : 2 ≤ k) : ∃ N, Interior k N := by
  obtain ⟨N, h⟩ := weighted_interior_estimate k hk
  refine ⟨N, fun r _ _ _ _ _ _ hB hvisc hv hbc hw hstart hspeed => ?_⟩
  have env := h r.toWeight hB hvisc hv hbc hw hstart hspeed
  exact ⟨env.jet, env.time⟩

end StableCascade.PhysicalRecovery

end

end OAI.MathematicalPhysics.NavierStokes
