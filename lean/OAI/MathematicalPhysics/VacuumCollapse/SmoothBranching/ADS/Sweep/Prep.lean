module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.PatchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.RayBorel
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Preparing the compact PEC problem

Derives the germ and perturbation results `WP` from `Patch`
(success for smooth problems already prepared to infinite order).
This is part of the replacement of solver arguments in ADf by the
Sweep approach. Ingredients from elsewhere:

* `WP` and `Patch/API` for the contracts
* calculus of halos and Seeley-type extension: `Tools`, `Extend`
* formal uniqueness in time: `Calc`
* wall projection and tangential transport consistency.

## Strategy

At the initial slice we don't ask for an exact solution, just data.
But for drawing on `Patch` we must have an approximate solution whose
residual vanishes to **all orders** there, and which satisfies the
boundary condition **exactly**. This file performs these preparations
and shows why stability holds also with **finite regularity**.

Suppose first we are in `WP.solve` with smooth inputs. Throughout we're
keeping track of O(σ) proximity to the given approximate solution
("guide") up to some large *finite* budget of derivatives.

* Bottom: match prescribed data, using a cutoff.
* Elementary Euler-residual iteration at the initial slice:
  `y_{n+1} = y_n - t/(n+1) (∂ₜ y_n - slope y_n)`.
  The defect in parentheses is the PDE residual normalized
  by inversion of the time symbol. These steps give the formal
  solution cost-effectively because this residual is already small.
  They're first-order corrections on the whole target compact.
* Complete finite iteration with an arbitrarily small tail, by
  Borel and cutting off in a thin time slab. This is an ordinary
  theorem (`finish`) which we transfer; no need for uniform bounds
  on high derivatives of the inputs!
* Wall: correct boundary condition by the affine projection, extending
  the correction away from the wall in a collar. This preserves bottom jets
  since the compatibility requirement at the corner + formal uniqueness
  make the boundary discrepancy flat at the corner.

The perturbation calculus lets us invoke `Trial` estimates again
during this procedure. Euler iteration to order 2m, aiming for
bounds through m derivatives, works with 3m derivatives initially.

For `WP.germ`, we may start with poor residual. Here only the bottom
must be covered. We produce a standard formal solution on a
neighborhood, correct for the boundary again, then vary the **force**:
leave only a tiny residual in a thin slab, subtract the rest. The force
change respects the wall law because the residual's transport part vanishes
tangentially. This gives an exact solution where force didn't change.

Finally, handling finite regularity in `WP.solve`. Approximate
guide, temporal gauge and data with smooth ones, preserving gauge trace
and corner germs of gauge and data, so as to keep compatibility. Smooth
case gives an exact solution for each of these approximations. So, roughly,
we can now solve on a fixed neighborhood, arbitrarily accurately and
with jet bounds O(σ) on the correction. Getting the uniformity
as stated here is done using the ultrafilter. We pass to the limit
by local compactness with a spare derivative. Here one has to extend
corrections through the wall: then the local bounds on their derivatives
cover an ambient neighborhood.

## Landmarks (in order)

* `finish`: Euler iteration / Borel
* `Formal.corrected`: correcting for the wall
* `Input.germ`: proof for `WP.germ`
* `finish_halo`, `wall_halo`, `bottom_halo`: individual corrections, O(σ) cost
* `guide`, `replace`: perturbing trials
* `prepare`, `solve_smooth`: assembling smooth perturbation theorem
* `solve_fine`: smooth data/gauge (any guide)
* `solve_approx`: arbitrarily accurate approximate solutions
* `Compactness.solve`: taking limit
* `solve`: proof for `WP.solve`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Prep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open CEFE _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section FormalPart
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma smooth_smul {f : E → ℝ} {g : E → F} {x : E} (hf : SmoothNear f x)
    (hg : SmoothNear g x) : SmoothNear (fun y => f y • g y) x := by
  filter_upwards [hf, hg] with _ h₁ h₂ using h₁.smul h₂

/-! ## A few rules for time derivatives -/

section
variable {m n : ℕ} {x : V m} {p : V (m+1)} {f g : V (m+1) → F}

lemma smooth_time : SmoothNear (fun p => p 0) p :=
  .of_contDiff (contDiff_apply ℝ ℝ _)

lemma contDiff_tx (t : ℝ) : ContDiff ℝ ∞ (tx (n := m) t) :=
  contDiff_const.tx contDiff_id

lemma smooth_times (hf : SmoothNear f p) : SmoothNear (times n f) p := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.pd 0

lemma smooth_coeff (hf : SmoothNear f (tx 0 x)) : SmoothNear (times n f ∘ tx 0) x :=
  (smooth_times hf).comp (.of_contDiff (contDiff_tx 0))

lemma times_add (hf : SmoothNear f p) (hg : SmoothNear g p) :
    times n (fun q => f q + g q) p = times n f p + times n g p :=
  pds_fun_add (hf.cd.of_le (cast_le_infty _)) (hg.cd.of_le (cast_le_infty _))

lemma times_sub (hf : SmoothNear f p) (hg : SmoothNear g p) :
    times n (fun q => f q - g q) p = times n f p - times n g p :=
  pds_fun_sub (hf.cd.of_le (cast_le_infty _)) (hg.cd.of_le (cast_le_infty _))

lemma times_congr (h : f =ᶠ[𝓝 p] g) : times n f p = times n g p :=
  (h.pds _).eq_of_nhds

lemma times_const_smul (r : ℝ) :
    times n (fun q => r • f q) p = r • times n f p :=
  pds_const_smul r

lemma pd_time_smul (hf : SmoothNear f p) :
    pd 0 (fun q => q 0 • f q) =ᶠ[𝓝 p] fun q => f q + q 0 • pd 0 f q := by
  filter_upwards [hf] with q h
  rw [pd_fun_smul (smooth_time.cd.differentiableAt (by simp)) (h.differentiableAt (by simp)),
    pd_proj, ite_eq_left rfl, one_smul]

lemma times_time_smul (hf : SmoothNear f (tx 0 x)) :
    times (n+1) (fun q => q 0 • f q) (tx 0 x) = (n+1:ℝ) • times n f (tx 0 x) := by
  induction n generalizing f with
  | zero =>
    rw [times_succ', times_congr (pd_time_smul hf)]
    simp [times_zero]
  | succ n ih =>
    rw [times_succ', times_congr (pd_time_smul hf),
      times_add hf (smooth_smul smooth_time (hf.pd 0)),
      ih (hf.pd 0), ← times_succ', Nat.cast_succ]
    rw [add_smul (↑n+1:ℝ) 1, one_smul, add_comm]

lemma times_tx (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv n (fun t => f (tx t x)) = fun t => times n f (tx t x) := by
  induction n with
  | zero => rw [iteratedDeriv_zero, times_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (hasDerivAt_tx_left
      ((smooth_times (n := n) (.of_contDiff hf)).cd.differentiableAt (by simp))).deriv
end

/-! ## Realizing coherent bands -/

lemma cutoff [FiniteDimensional ℝ E] {s t : Set E} (hs : IsClosed s)
    (hst : ∀ x ∈ s, t ∈ 𝓝 x) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ s, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ (∀ x ∉ t, ∀ᶠ y in 𝓝 x, χ y = 0) := by
  have hd : Disjoint (interior t)ᶜ s :=
    Set.disjoint_left.mpr fun x hx hx' => hx (mem_interior_iff_mem_nhds.mpr (hst x hx'))
  obtain ⟨f, h₀, h₁, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ E) (n := ⊤) isOpen_interior.isClosed_compl hs hd
  exact ⟨f, f.contMDiff.contDiff, fun _ h => h₁.filter_mono (nhds_le_nhdsSet h),
    fun x h => h₀.filter_mono (nhds_le_nhdsSet
      (show x ∈ (interior t)ᶜ from fun hy => h (interior_subset hy)))⟩

lemma globalize [FiniteDimensional ℝ E] {s : Set E} {f : E → F} {k : ℕ∞ω}
    (hk : k ≤ ∞) (hs : IsClosed s) (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y) :
    ∃ g, ContDiff ℝ k g ∧ ∀ x ∈ s, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, h₁, h₀⟩ := cutoff (t := {y | ContDiffAt ℝ k f y}) hs hf
  refine ⟨(fun x => χ x • f x), contDiff_iff_contDiffAt.mpr fun y => ?_, fun x hx => ?_⟩
  · by_cases hy : ContDiffAt ℝ k f y
    · exact ((hχ.of_le hk).contDiffAt).smul hy
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      filter_upwards [h₀ y hy] with z hz
      rw [hz, zero_smul]
  · filter_upwards [h₁ x hx] with z hz
    rw [hz, one_smul]

lemma borel_band [CompleteSpace F] {m : ℕ} {s : Set (V m)} (hs : IsClosed s)
    {u : ℕ → V (m+1) → F} (hu : ∀ n, ∀ x ∈ s, SmoothNear (u n) (tx 0 x))
    (hb : ∀ j n, j ≤ n → ∀ x ∈ s, Band j (u n) (u j) 0 x) :
    ∃ v, ContDiff ℝ ∞ v ∧ ∀ n, ∀ x ∈ s, Band n v (u n) 0 x := by
  choose a ca ha using fun n => globalize (k := ∞) le_rfl hs
    (f := times n (u n) ∘ tx 0) (fun x hx => smooth_coeff (hu n x hx))
  obtain ⟨g, cg, hg, -⟩ := Play.borel_axis ca
  let v (p : V (m+1)) := g (sp p, p 0)
  have cv : ContDiff ℝ ∞ v := cg.comp (contDiff_id.sp.prodMk (contDiff_apply ℝ ℝ 0))
  have hv (n) : times n v ∘ tx 0 = a n := by
    funext x
    simp only [Function.comp_apply]
    have := congrFun (times_tx (n := n) (x := x) cv).symm 0
    simp only [v, sp_tx, tx_zero, hg] at this
    exact this
  refine ⟨v, cv, fun n x hx => ⟨cv.contDiffAt, (hu n x hx).cd, fun j hj => ?_⟩⟩
  rw [hv]
  exact (Agree.of_eq (ca j).contDiffAt (ha j x hx)).trans ((hb j n hj x hx).symm.eqs j le_rfl)

/-! ## Initial iteration -/

section
variable {P : Problem} {w u : V 4 → State} {n : ℕ} {p : V 4} {x : V 3}

/-- Ambient open regularity condition for evaluating the PDE. -/
structure Good (P : Problem) (w : V 4 → State) (p : V 4) : Prop where
  sm : SmoothNear w p
  sm_a : SmoothNear P.a p
  sm_force : SmoothNear P.force (p, (w p).I.Ω)
  thread : Thread (P.cof w p) 0

namespace Good
variable (h : Good P w p)
include h

lemma eventually : ∀ᶠ q in 𝓝 p, Good P w q := by
  have hf : SmoothNear (fun q => (q, (w q).I.Ω)) p :=
    SmoothNear.id.prodMk (h.sm.post cd_omega)
  have hc := (Problem.cd_cof h.sm.cd h.sm_a.cd).continuousAt
  filter_upwards [h.sm.eventually, h.sm_a.eventually,
    hf.continuousAt.eventually h.sm_force.eventually,
    hc (isOpen_thread.mem_nhds h.thread)] with _ h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩

lemma transfer (hu : SmoothNear u p) (he : u p = w p) : Good P u p :=
  ⟨hu, h.sm_a, he.symm ▸ h.sm_force, by unfold Problem.cof; rw [he]; exact h.thread⟩

lemma slope : SmoothNear (P.slope w) p := by
  filter_upwards [h.eventually] with _ h
  exact Problem.cd_slope le_rfl h.thread.toTimeFrame h.sm.cd h.sm_a.cd h.sm_force.cd

lemma resid : SmoothNear (P.resid w) p := by
  filter_upwards [h.eventually] with _ h
  exact Problem.cd_resid h.sm.cd h.sm_a.cd h.sm_force.cd h.thread.det
end Good

def defect (P : Problem) (w : V 4 → State) (q : V 4) :=
  pd 0 w q - P.slope w q

def step (P : Problem) (w : V 4 → State) (n : ℕ) (q : V 4) : State :=
  w q - (n+1:ℝ)⁻¹ • (q 0 • defect P w q)

lemma step_zero : step P w n (tx 0 x) = w (tx 0 x) := by simp [step]

lemma Good.sm_defect (h : Good P w p) : SmoothNear (defect P w) p :=
  (h.sm.pd 0).sub h.slope

lemma Good.sm_step (h : Good P w p) : SmoothNear (step P w n) p :=
  h.sm.sub (smooth_smul (.const _) (smooth_smul smooth_time h.sm_defect))

lemma times_step (h : Good P w (tx 0 x)) (j : ℕ) :
    times (j+1) (step P w n) (tx 0 x) =
      times j (pd 0 w) (tx 0 x) - (n+1:ℝ)⁻¹ • (j+1:ℝ) •
        (times j (pd 0 w) (tx 0 x) - times j (P.slope w) (tx 0 x)) := by
  unfold step
  rw [times_sub h.sm (smooth_smul (.const _) (smooth_smul smooth_time h.sm_defect)),
    times_const_smul, times_time_smul h.sm_defect, times_succ']
  unfold defect
  rw [times_sub (h.sm.pd 0) h.slope]

/-- Euler-type correction iteration. The (j+1)-th time coefficient after step n
takes the form

  old value - (j+1)/(n+1) • j-th coefficient of the old normal-form defect.

So if the old equation held through time order n-1, the coefficients through n
stay unchanged (all spatial jets too since this works on a neighborhood), the
next coefficient is picked precisely to solve at order n, and slope through n
does not change (`Problem.band_slope`). -/
def iterate (P : Problem) (w : V 4 → State) : ℕ → V 4 → State
  | 0 => w
  | n+1 => step P (iterate P w n) n

lemma iterate_zero : iterate P w n (tx 0 x) = w (tx 0 x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, step_zero, ih]

lemma Good.iter (h : Good P w (tx 0 x)) : Good P (iterate P w n) (tx 0 x) := by
  induction n with
  | zero => exact h
  | succ n ih => exact h.transfer (by rw [iterate]; exact ih.sm_step) iterate_zero

def Match (P : Problem) (u : V 4 → State) (n : ℕ) (x : V 3) : Prop :=
  ∀ j < n, times j (pd 0 u) (tx 0 x) = times j (P.slope u) (tx 0 x)

lemma step_eq (h : Good P u (tx 0 x)) (hm : Match P u n x) (j : ℕ) (hj : j ≤ n) :
    times j (step P u n) (tx 0 x) = times j u (tx 0 x) := by
  cases j with
  | zero => exact step_zero
  | succ j => rw [times_step h, times_succ', hm j hj, sub_self, smul_zero, smul_zero, sub_zero]

lemma step_band (h : Good P u (tx 0 x)) (hm : ∀ᶠ y in 𝓝 x, Match P u n y) :
    Band n u (step P u n) 0 x := by
  refine ⟨h.sm.cd, h.sm_step.cd, fun j hj => .of_eq (smooth_coeff h.sm).cd ?_⟩
  filter_upwards [hm, (contDiff_tx 0).continuous.continuousAt.eventually h.eventually]
    with _ hm h using (step_eq h hm j hj).symm

lemma step_match (h : Good P u (tx 0 x)) (hm : ∀ᶠ y in 𝓝 x, Match P u n y) :
    Match P (step P u n) (n+1) x := by
  have hs := Problem.band_slope (step_band h hm) h.thread.toTimeFrame h.sm_a.cd h.sm_force.cd
  intro j hj
  refine Eq.trans ?_ (hs.eqs j (Nat.lt_succ_iff.mp hj)).val
  rw [Function.comp_apply, ← times_succ']
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj | rfl
  · rw [step_eq h hm.self_of_nhds _ hj, times_succ', hm.self_of_nhds j hj]
  · rw [times_step h, inv_smul_smul₀ (by positivity), sub_sub_cancel]

lemma iterate_match (h : Good P w (tx 0 x)) :
    ∀ᶠ y in 𝓝 x, Match P (iterate P w n) n y := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ hj => False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    filter_upwards [(contDiff_tx 0).continuous.continuousAt.eventually h.eventually,
      eventually_eventually_nhds.mpr ih] with _ h ih
    exact step_match h.iter ih

lemma iterate_band (h : Good P w (tx 0 x)) {j : ℕ} (hj : j ≤ n) :
    Band j (iterate P w n) (iterate P w j) 0 x := by
  induction n, hj using Nat.le_induction with
  | base => exact .refl h.iter.sm.cd
  | succ n hj ih => exact ((step_band h.iter (iterate_match h)).symm.of_le hj).trans ih

lemma iterate_match_band (h : Good P w (tx 0 x)) :
    Band n (pd 0 (iterate P w (n+1))) (P.slope (iterate P w (n+1))) 0 x := by
  have hi := h.iter (n := n+1)
  refine ⟨(hi.sm.pd 0).cd, hi.slope.cd, fun j hj => .of_eq (smooth_coeff (hi.sm.pd 0)).cd ?_⟩
  filter_upwards [iterate_match h (n := n+1)] with _ hm using hm j (Nat.lt_succ_iff.mpr hj)

lemma flat_iterate (h : Good P w (tx 0 x)) (hb : ∀ n, Band n u (iterate P w n) 0 x) :
    FlatAt (P.resid u) (tx 0 x) := by
  have he : u (tx 0 x) = w (tx 0 x) := (hb 0).val
  have ht : Thread (P.cof u (tx 0 x)) 0 := by unfold Problem.cof; rw [he]; exact h.thread
  rw [Problem.resid_flat_iff ht.toTimeFrame (hb 0).left h.sm_a.cd]
  refine Band.agree fun n => ((hb (n+1)).time.trans (iterate_match_band h)).trans ?_
  have hi := h.iter (n := n+1)
  exact Problem.band_slope ((hb _).symm.of_le (Nat.le_succ n)) hi.thread.toTimeFrame
    hi.sm_a.cd hi.sm_force.cd

lemma realize {s : Set (V 3)} (hs : IsClosed s) (h : ∀ x ∈ s, Good P w (tx 0 x)) :
    ∃ u, ContDiff ℝ ∞ u ∧ ∀ n, ∀ x ∈ s, Band n u (iterate P w n) 0 x :=
  borel_band hs (fun _ x hx => (h x hx).iter.sm)
    (fun _ _ hj x hx => iterate_band (h x hx) hj)
end

/-! ## Time cutoff of high-order tails -/

open Metric

lemma taylor_bound {f : E → F} {s : Set E} {x : E} {B r : ℝ} {k : ℕ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hr : 0 ≤ r) (hr' : ∀ y ∈ s, dist y x ≤ r)
    (hf : ∀ y ∈ s, ContDiffAt ℝ ∞ f y) (hB : 0 ≤ B)
    (hb : ∀ y ∈ s, jnorm (k+1) f y ≤ B) (hz : jnorm k f x = 0)
    {j n : ℕ} (hj : j+n ≤ k+1) : ∀ y ∈ s, jnorm j f y ≤ B * r ^ n := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, mul_one]
    exact fun y hy => (jnorm_mono hj).trans (hb y hy)
  | succ n ih =>
    refine fun y hy => jnorm_le_iff.mpr fun i hi => ?_
    have hix : iteratedFDeriv ℝ i f x = 0 :=
      norm_le_zero_iff.mp ((iteratedFDeriv_le_jnorm (by omega : i ≤ k)).trans_eq hz)
    have hder (z) (hz : z ∈ s) : ‖fderiv ℝ (iteratedFDeriv ℝ i f) z‖ ≤ B * r ^ n := by
      rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
      exact (iteratedFDeriv_le_jnorm le_rfl).trans (ih (by omega) z hz)
    have h := hs.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf z hz).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i))) hder hx hy
    rw [hix, sub_zero, ← dist_eq_norm] at h
    rw [pow_succ, ← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (hr' _ hy) (by positivity))

lemma hood_subset {d : Drum} {K L : Set (V 4)} (h : K ⊆ d.tube) (hL : L ∈ d.hood K) :
    K ⊆ L :=
  fun _ hp => mem_of_mem_nhdsWithin (h hp) (Drum.mem_hood.mp hL _ hp)
section
variable {d : Drum} {K L : Set (V 4)} {f : V 4 → F} {k : ℕ}

lemma bound_compact {s : Set E} (hs : IsCompact s) {g : E → F}
    (hg : ∀ p ∈ s, ContDiffAt ℝ ∞ g p) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ s, jnorm k g p ≤ B := by
  have hc : ContinuousOn (jnorm k g) s := fun p hp =>
    ((hg p hp).of_le (cast_le_infty _)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hc
  exact ⟨max B 0, le_max_right .., fun p hp =>
    ((le_abs_self _).trans (hB p hp)).trans (le_max_left ..)⟩

lemma time_bound
    (hK : IsCompact K) (hs : K ⊆ d.tube) (hL : IsCompact L) (hl : L ∈ d.hood K)
    (hf : ∀ p ∈ L, ContDiffAt ℝ ∞ f p)
    (hz : ∀ x, tx 0 x ∈ L → jnorm (2*k) f (tx 0 x) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ p ∈ K, |p 0| ≤ r → jnorm k f p ≤ B * |p 0| ^ (k+1) := by
  obtain ⟨B, hB, hb⟩ := bound_compact hL hf (2*k+1)
  obtain ⟨r, hr, hr'⟩ := (hasBasis_nhdsSet_cthickening hK).mem_iff.mp
    (mem_inf_principal.mp hl)
  refine ⟨r, hr, B, hB, fun p hp ht => ?_⟩
  let q := tx 0 (sp p)
  have hd : dist q p = |p 0| := by
    simpa [q, tx_sp] using (dist_tx (t := 0) (s := p 0) (x := sp p) (y := sp p))
  have hm : segment ℝ q p ⊆ d.tube :=
    d.convex_tube.segment_subset (Drum.tx_mem_tube.mpr (hs hp)) (hs hp)
  have hi : segment ℝ q p ⊆ L := by
    intro z hz
    refine hr' (closedBall_subset_cthickening hp r ?_) (hm hz)
    exact closedBall_subset_closedBall (hd.le.trans ht) (segment_subset_closedBall_right q p hz)
  have hq := left_mem_segment ℝ q p
  refine taylor_bound (convex_segment q p) hq (abs_nonneg _) ?_
    (fun z h => hf z (hi h)) hB (fun z h => hb z (hi h)) (hz _ (hi hq))
    (by omega) p (right_mem_segment ..)
  intro z hz
  rw [← hd]
  exact segment_subset_closedBall_left q p hz

lemma tiny (D r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ r ∧ D * δ ≤ ε := by
  have h : ∀ᶠ δ in 𝓝 (0:ℝ), δ ≤ 1 ∧ δ ≤ r ∧ D * δ ≤ ε :=
    (ge_mem_nhds zero_lt_one).and ((ge_mem_nhds hr).and
      ((continuousAt_const.mul continuousAt_id) (ge_mem_nhds (by simpa using hε))))
  exact ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and (h.filter_mono nhdsWithin_le_nhds)).exists

/-- Smoothly cut away from the bottom, keeping an arbitrarily small finite jet
provided one started at sufficiently high order. -/
lemma time_cutoff
    (hK : IsCompact K) (hs : K ⊆ d.tube) (hL : IsCompact L) (hl : L ∈ d.hood K)
    (hf : ∀ p ∈ L, ContDiffAt ℝ ∞ f p)
    (hz : ∀ x, tx 0 x ∈ L → jnorm (2*k) f (tx 0 x) = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ χ : V 4 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, ∀ᶠ p in 𝓝 (tx 0 x), χ p = 1) ∧
      ∀ p ∈ K, jnorm k (fun q => χ q • f q) p ≤ ε := by
  obtain ⟨r, hr, B, hB, hb⟩ := time_bound hK hs hL hl hf hz
  obtain ⟨g, hg, h₁, h₀⟩ := cutoff (s := {(0:ℝ)}) (t := closedBall 0 1)
    isClosed_singleton (by rintro _ rfl; exact closedBall_mem_nhds _ zero_lt_one)
  obtain ⟨C, hC, hc⟩ := bound_compact (isCompact_closedBall (0:ℝ) 1)
    (fun _ _ => hg.contDiffAt) k
  obtain ⟨δ, hd, hd1, hdr, he'⟩ := tiny (2^k * C * B) r ε hr he
  let A : V 4 →L[ℝ] ℝ := δ⁻¹ • ContinuousLinearMap.proj 0
  have hA (p) : A p = δ⁻¹ * p 0 := rfl
  have hAi : max 1 ‖A‖ ≤ δ⁻¹ := by
    refine max_le ((one_le_inv₀ hd).mpr hd1)
      (A.opNorm_le_bound (by positivity) (fun p => ?_))
    rw [hA, norm_mul, Real.norm_of_nonneg (show 0 ≤ δ⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ..) (by positivity)
  have cd : ContDiff ℝ ∞ (fun p => g (A p)) := hg.comp A.contDiff
  refine ⟨_, cd, fun x => A.continuous.continuousAt.eventually (h₁ _ (by simp [hA])),
    fun p hp => ?_⟩
  by_cases heA : A p ∈ closedBall 0 1
  · have ht : |p 0| ≤ δ := by
      rw [hA, mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_mul, abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd, mul_one] at heA
      exact heA
    refine (jnorm_fun_smul ((cd.of_le (cast_le_infty k)).contDiffAt)
      ((hf _ (hood_subset hs hl hp)).of_le (cast_le_infty _))).trans ?_
    have hχ : jnorm k (fun q => g (A q)) p ≤ δ⁻¹ ^ k * C :=
      (jnorm_comp_clm A ((hg.of_le (cast_le_infty k)).contDiffAt)).trans
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hAi k) (hc _ heA)
          (jnorm_nonneg ..) (by positivity))
    have hδ : jnorm k f p ≤ B * δ^(k+1) :=
      (hb p hp (ht.trans hdr)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht _) hB)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hχ (by positivity)) hδ
      (jnorm_nonneg ..) (by positivity)).trans (le_trans (le_of_eq ?_) he')
    rw [inv_pow, pow_succ δ]
    field_simp
  · have ht : (fun q => g (A q) • f q) =ᶠ[𝓝 p] 0 := by
      filter_upwards [A.continuous.continuousAt.eventually (h₀ _ heA)] with q h
      rw [h, zero_smul, Pi.zero_apply]
    rw [jnorm_congr ht, jnorm_zero_fun]
    exact he.le
end

lemma band_jnorm {m k : ℕ} {f g : V (m+1) → F} {x : V m} (h : Band k f g 0 x) :
    jnorm k (fun p => f p - g p) (tx 0 x) = 0 := by
  refine le_antisymm (jnorm_le_iff.mpr fun i hi => norm_le_zero_iff.mpr ?_) (jnorm_nonneg ..)
  apply ContinuousMultilinearMap.ext
  intro v
  rw [iteratedFDeriv_apply_eq_sum_pds
    ((h.left.sub h.right).of_le (cast_le_infty _))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [pds_fun_sub (h.left.of_le (cast_le_infty _)) (h.right.of_le (cast_le_infty _)),
    h.pds_eq _ (by simpa using hi), sub_self, smul_zero]

/-- Complete finite Euler iteration to all orders. The jet cost of
this final step can be made arbitrarily small. -/
lemma finish {d : Drum} {K L : Set (V 4)} {P : Problem} {w : V 4 → State} {k : ℕ}
    (hK : IsCompact K) (hs : K ⊆ d.tube) (hL : IsCompact L) (hl : L ∈ d.hood K)
    (hw : ∀ p ∈ L, Good P w p)
    (hi : ∀ p ∈ L, SmoothNear (iterate P w (2*k)) p)
    {ε : ℝ} (he : 0 < ε) :
    ∃ u : V 4 → State,
      (∀ p ∈ K, SmoothNear u p ∧ jnorm k (fun q => u q - iterate P w (2*k) q) p ≤ ε) ∧
      (∀ x, tx 0 x ∈ K → u (tx 0 x) = w (tx 0 x) ∧ FlatAt (P.resid u) (tx 0 x)) := by
  obtain ⟨v, cv, hv⟩ := realize (hL.isClosed.preimage (contDiff_tx 0).continuous)
    (fun x hx => hw _ hx)
  let z := iterate P w (2*k)
  let f p := v p - z p
  have hf (p) (hp : p ∈ L) : SmoothNear f p := (.of_contDiff cv : SmoothNear v p).sub (hi p hp)
  obtain ⟨χ, cχ, h₁, hχ⟩ := time_cutoff hK hs hL hl (fun p hp => (hf p hp).cd)
    (fun x hx => band_jnorm (hv (2*k) x hx)) he
  let u p := χ p • f p + z p
  refine ⟨u, fun p hp => ?_, fun x hx => ?_⟩
  · have hp' := hood_subset hs hl hp
    refine ⟨(smooth_smul (.of_contDiff cχ) (hf _ hp')).add (hi _ hp'), ?_⟩
    simpa only [u, z, add_sub_cancel_right] using hχ p hp
  · have hx' := hood_subset hs hl hx
    have e : v =ᶠ[𝓝 (tx 0 x)] u := by
      filter_upwards [h₁ x] with p hp
      simp [u, f, hp]
    have b (n) := (hv n x hx').congr e .rfl
    exact ⟨(b 0).val, flat_iterate (hw _ hx') b⟩

/-! ## Wall correction -/

open Drum

section
variable {d : Drum} {K L : Set (V 4)} {P : Problem}
  {w u : V 4 → State} {b : V 3 → State} {p : V 4} {x : V 3}

abbrev CollarAt (d : Drum) (p : V 4) := d.depth (sp p) < d.width

lemma collar_eventually (h : CollarAt d p) : ∀ᶠ q in 𝓝 p, CollarAt d q :=
  continuous_sp.continuousAt.eventually (eventually_depth' h)

lemma smooth_retract (h : CollarAt d p) : SmoothNear d.retract p :=
  (collar_eventually h).mono fun _ h => contDiffAt_retract' h

lemma retract_twice (h : CollarAt d p) :
    (fun q => d.retract (d.retract q)) =ᶠ[𝓝 p] d.retract :=
  (collar_eventually h).mono fun _ h => retract_eq (retract_mem h)

/-- Smooth wall mask supported where projection reaches L. -/
structure Mask (d : Drum) (K L : Set (V 4)) (χ : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  on_wall : ∀ p ∈ K, p ∈ d.wall → ∀ᶠ q in 𝓝 p, χ q = 1
  active (p : V 4) : (∀ᶠ q in 𝓝 p, χ q = 0) ∨ (CollarAt d p ∧ d.retract p ∈ L)

lemma mask (hK : IsClosed K) (h : L ∈ d.hood K) : ∃ χ, Mask d K L χ := by
  let T := {p | CollarAt d p ∧ d.retract p ∈ L}
  have hT (p) (hp : p ∈ K ∩ d.wall) : T ∈ 𝓝 p :=
    inter_mem (collar_eventually (depth_lt_width hp.2)) ((tendsto_retract hp.2)
      (nhdsWithin_mono _ d.wall_subset_tube (mem_hood.mp h p hp.1)))
  obtain ⟨χ, hχ, h₁, h₀⟩ := cutoff (hK.inter d.isClosed_wall) hT
  exact ⟨χ, hχ, (fun p hp hg => h₁ p ⟨hp, hg⟩),
    fun p => or_iff_not_imp_right.mpr (h₀ p)⟩

lemma Mask.wall {χ : V 4 → ℝ} (hm : Mask d K L χ) :
    ∀ᶠ p in d.hood K, p ∈ d.wall → χ p = 1 := by
  refine mem_hood.mpr fun p hp => mem_nhdsWithin_of_mem_nhds ?_
  by_cases hw : p ∈ d.wall
  · exact (hm.on_wall p hp hw).mono fun _ h _ => h
  · exact eventually_of_mem (d.isClosed_wall.isOpen_compl.mem_nhds hw)
      (fun _ h hw => (h hw).elim)

/-- Correction extension from the wall using a smooth mask.
Also used for time gauge matching. -/
def spread (d : Drum) (χ : V 4 → ℝ) (f : V 4 → F) (p : V 4) : F :=
  χ p • f (d.retract p)

variable {χ : V 4 → ℝ} {f : V 4 → F}

lemma spread_wall (hw : p ∈ d.wall) (h : χ p = 1) : spread d χ f p = f p := by
  rw [spread, h, retract_eq hw, one_smul]

lemma spread_off (h : ∀ᶠ q in 𝓝 p, χ q = 0) :
    spread d χ f =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [h] with _ h
  rw [spread, h, zero_smul]

lemma spread_smooth (h : CollarAt d p) (hf : SmoothNear f (d.retract p))
    (hc : ContDiff ℝ ∞ χ) : SmoothNear (spread d χ f) p :=
  smooth_smul (.of_contDiff hc) (hf.comp (smooth_retract h))

lemma smul_flat {g : E → F} {a : E → ℝ} {y : E} (ha : ContDiffAt ℝ ∞ a y) (hg : FlatAt g y) :
    FlatAt (fun z => a z • g z) y := by
  have := ((Agree.refl ha).prodMk hg.agree).post (contDiffAt_fst.smul contDiffAt_snd)
  exact (this.congr .rfl (Eventually.of_forall fun _ => smul_zero _)).zero

lemma spread_flat (h : CollarAt d p) (hf : FlatAt (f ∘ d.retract) (d.retract p))
    (hc : ContDiff ℝ ∞ χ) : FlatAt (spread d χ f) p :=
  smul_flat hc.contDiffAt ((hf.comp (smooth_retract h).cd).congr ((retract_twice h).fun_comp f))

structure InitialJet (d : Drum) (P : Problem) (b : V 3 → State) (w : V 4 → State)
    (x : V 3) : Prop where
  thread : Thread (P.cof w (tx 0 x)) 0
  flat : FlatAt (P.resid w) (tx 0 x)
  bottom : Agree (w ∘ tx 0) b x
  corner : x ∈ d.rim → P.Corner d b x

/-- Formal solution including corner compatibility; the jet condition
is imposed only at time zero. -/
structure Formal (d : Drum) (P : Problem) (b : V 3 → State) (w : V 4 → State)
    (p : V 4) : Prop where
  nice : P.Nice d p
  sm_a : SmoothNear P.a p
  sm : SmoothNear w p
  initial : ∀ x, tx 0 x = p → InitialJet d P b w x

namespace Formal

lemma init (h : Formal d P b w (tx 0 x)) : InitialJet d P b w x :=
  h.initial x rfl

lemma good (h : Formal d P b w p) (ht : Thread (P.cof w p) 0) : Good P w p :=
  ⟨h.sm, h.sm_a, h.nice.smooth_force _, ht⟩

lemma transfer (h : Formal d P b w p) (hu : SmoothNear u p)
    (he : ∀ x, tx 0 x = p → Agree w u p) :
    Formal d P b u p := by
  refine ⟨h.nice, h.sm_a, hu, ?_⟩
  rintro x rfl
  have a := he x rfl
  have hr := Problem.agree_resid a (.refl h.sm_a.cd)
    (.refl (h.nice.smooth_force _).cd) rfl rfl h.init.thread.det
  exact ⟨((h.good h.init.thread).transfer hu a.val.symm).thread,
    hr.symm.flat_left h.init.flat,
    (a.symm.comp (.refl cd_bottom)).trans h.init.bottom, h.init.corner⟩

lemma smooth_gap (h : Formal d P b w p) (hp : p ∈ d.wall) :
    SmoothNear (P.gap d w) p := by
  filter_upwards [h.sm, h.nice.smooth_wall hp] with _ hw hz using Problem.cd_gap hw hz

lemma flat_gap (h : Formal d P b w (tx 0 x)) (hp : tx 0 x ∈ d.wall) :
    FlatAt (P.gap d w ∘ d.retract) (tx 0 x) :=
  have hx := tx_mem_wall.mp hp
  (h.init.corner hx).gap_flat hx h.init.thread.toTimeFrame h.sm.cd h.sm_a.cd
    (h.nice.smooth_force _).cd (h.nice.smooth_wall hp).cd h.init.flat h.init.bottom
end Formal

def correct (d : Drum) (χ : V 4 → ℝ) (P : Problem) (w : V 4 → State) (p : V 4) :=
  w p - spread d χ (P.gap d w) p

lemma correct_bc (hp : p ∈ d.wall) (he : χ p = 1) (hn : P.Nice d p) :
    P.gap d (correct d χ P w) p = 0 := by
  rw [Problem.gap, correct, spread_wall hp he]
  exact traceGap_correct hp (hn.wallLaw hp).law.adap _

lemma Formal.corrected (h : Formal d P b w p) (hc : ContDiff ℝ ∞ χ)
    (hm : (∀ᶠ q in 𝓝 p, χ q = 0) ∨
      (CollarAt d p ∧ Formal d P b w (d.retract p))) :
    Formal d P b (correct d χ P w) p := by
  rcases hm with hm | ⟨hm, hr⟩
  · have he : w =ᶠ[𝓝 p] correct d χ P w := by
      filter_upwards [spread_off (d := d) (f := P.gap d w) hm] with _ he
      rw [correct, he, sub_zero]
    exact h.transfer (h.sm.congr he) (fun _ _ => .of_eq h.sm.cd he)
  · have hp := retract_mem hm
    refine h.transfer (h.sm.sub (spread_smooth hm (hr.smooth_gap hp) hc)) ?_
    rintro x rfl
    have hf := spread_flat (f := P.gap d w) hm (by
      rw [retract_tx] at hr hp ⊢; exact hr.flat_gap hp) hc
    refine .of_flat h.sm.cd (hf.congr ?_)
    exact Eventually.of_forall fun _ => (sub_sub_cancel ..).symm

/-! ## Standard germ: building a guide -/

lemma mask_germ (hK : IsClosed K)
    (h : ∀ᶠ p in d.hood K, Formal d P b w p) :
    ∃ v, ∀ᶠ p in d.hood K, Formal d P b v p ∧ (p ∈ d.wall → P.gap d v p = 0) := by
  obtain ⟨χ, hm⟩ := mask hK h
  refine ⟨correct d χ P w, ?_⟩
  filter_upwards [h, hm.wall] with p hp he using
    ⟨hp.corrected hm.cd (hm.active p), fun hw => correct_bc hw (he hw) hp.nice⟩

lemma form_build (hK : IsCompact K)
    (h : ∀ᶠ p in d.hood K, P.Nice d p ∧ Good P w p ∧
      (∀ x, tx 0 x = p → Agree (w ∘ tx 0) b x ∧ (x ∈ d.rim → P.Corner d b x))) :
    ∃ v, ∀ᶠ p in d.hood K, Formal d P b v p ∧ (p ∈ d.wall → P.gap d v p = 0) := by
  obtain ⟨L, hl, hL, hs, hhood⟩ := shrink_hood hK h
  have hw (p) (hp : p ∈ L) : Good P w p := (hood_subset hs hhood hp).2.1
  obtain ⟨u, cu, hu⟩ := realize (hL.isClosed.preimage (contDiff_tx 0).continuous)
    (fun _ hx => hw _ hx)
  apply mask_germ (w := u) hK.isClosed
  filter_upwards [h, hl] with p hp hpL
  have sm : SmoothNear u p := .of_contDiff cu
  refine ⟨hp.1, hp.2.1.sm_a, sm, ?_⟩
  rintro x rfl
  have e : Band 0 u w 0 x := hu 0 x hpL
  exact ⟨(hp.2.1.transfer sm e.val).thread,
    flat_iterate hp.2.1 (fun n => hu n x hpL),
    e.bottom.trans (hp.2.2 x rfl).1, (hp.2.2 x rfl).2⟩

/-- Formal guide ready except for smallness of residual. -/
structure Ready (d : Drum) (P : Problem) (b : V 3 → State) (w : V 4 → State)
    (p : V 4) : Prop extends Formal d P b w p where
  thread : Thread (P.cof w p) 0
  bc : p ∈ d.wall → P.gap d w p = 0

structure Input (d : Drum) (S : Set (V 3)) (P : Problem) (b : V 3 → State) : Prop where
  compact : IsCompact S
  sub : S ⊆ d.base
  data : ∀ x ∈ S, ∀ᶠ p in 𝓝[d.tube] (tx 0 x), P.Nice d p ∧ SmoothNear P.a p
  smooth : ∀ x ∈ S, SmoothNear b x
  thread : ∀ x ∈ S, Thread ((b x).cof (P.a (tx 0 x))) 0
  corner : ∀ x ∈ S, ∀ᶠ y in 𝓝[d.rim] x, P.Corner d b y

variable {S : Set (V 3)}

lemma Input.build (h : Input d S P b) :
    ∃ v, ∀ᶠ p in d.hood (tx 0 '' S), Ready d P b v p := by
  let w := b ∘ sp
  have we : w ∘ tx 0 = b := funext fun y => congrArg b (sp_tx ..)
  have ht (x) (hx : x ∈ S) : tx 0 x ∈ d.tube := tx_mem_tube.mpr (h.sub hx)
  have hk := h.compact.image (contDiff_tx 0).continuous
  have g (x) (hx : x ∈ S) : Good P w (tx 0 x) := by
    obtain ⟨hn, ha⟩ := (h.data x hx).self_of_nhdsWithin (ht x hx)
    have hw : SmoothNear w (tx 0 x) :=
      SmoothNear.comp (g := b) (f := sp) (by rw [sp_tx]; exact h.smooth x hx)
        (.of_contDiff contDiff_id.sp)
    exact ⟨hw, ha, hn.smooth_force _, by
      unfold Problem.cof
      rw [show w (tx 0 x) = b x from congrFun we x]
      exact h.thread x hx⟩
  obtain ⟨v, hv⟩ := form_build (d := d) (P := P) (b := b) (w := w) hk (by
    rw [Filter.eventually_iff, mem_hood]
    rintro _ ⟨x, hx, rfl⟩
    have hs : Tendsto sp (𝓝[d.tube] (tx 0 x)) (𝓝 x) := by
      simpa only [sp_tx] using (tendsto_nhdsWithin_iff.mp (d.tendsto_sp (tx 0 x))).1
    have hc : ∀ᶠ y in 𝓝 x, y ∈ d.rim → P.Corner d b y := mem_inf_principal.mp (h.corner x hx)
    filter_upwards [h.data x hx, (g x hx).eventually.filter_mono nhdsWithin_le_nhds,
      hs.eventually hc] with p hp hg hc
    refine ⟨hp.1, hg, ?_⟩
    rintro y rfl
    rw [sp_tx] at hc
    exact ⟨.of_eq (cd_slice hg.sm.cd) (EventuallyEq.of_eq we), hc⟩)
  refine ⟨v, mem_hood.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hv : ∀ᶠ p in 𝓝[d.tube] (tx 0 x), Formal d P b v p ∧ (p ∈ d.wall → P.gap d v p = 0) :=
    mem_hood.mp hv _ (mem_image_of_mem _ hx)
  have h₀ := (hv.self_of_nhdsWithin (ht x hx)).1
  filter_upwards [hv, (h₀.good h₀.init.thread).eventually.filter_mono nhdsWithin_le_nhds]
    with _ h hg using ⟨h.1, hg.thread, h.2⟩

/-! ## Force shift for the germ theorem

Subtract most of the residual, leaving the portion with very small support
constructed above. Thus very near the initial slice nothing has changed.
-/

def tailResid (P : Problem) (w : V 4 → State) (χ : V 4 → ℝ) (p : V 4) : State :=
  χ p • P.resid w p

def shift (P : Problem) (w : V 4 → State) (χ : V 4 → ℝ) : Problem :=
  {P with force := fun y => P.force y + (P.resid w y.1 - tailResid P w χ y.1)}

lemma shift_resid : (shift P w χ).resid w = tailResid P w χ := by
  funext p
  change _ - (P.source w p + (P.resid w p - tailResid P w χ p)) = _
  rw [← sub_sub]
  change P.resid w p - _ = _
  rw [sub_sub_cancel]

lemma unshift_sol (h : (shift P w χ).Sol d u p) (he : χ p = 1) (hn : P.Nice d p) :
    P.Sol d u p := by
  refine ⟨hn.toValid, h.cd, h.thread, ?_, h.bc⟩
  refine Eq.trans (Problem.resid_congr (Q := shift P w χ) rfl rfl rfl rfl rfl ?_) h.eqn
  change _ = P.source u p + (P.resid w p - tailResid P w χ p)
  rw [tailResid, he, one_smul, sub_self, add_zero]

lemma Ready.smooth (h : Ready d P b w p) : SmoothNear (P.resid w) p :=
  (h.good h.thread).resid

lemma Ready.smooth_tail (h : Ready d P b w p) (hc : ContDiff ℝ ∞ χ) :
    SmoothNear (tailResid P w χ) p :=
  smooth_smul (.of_contDiff hc) h.smooth

lemma nice_shift (hp : p ∈ d.tube)
    (h : ∀ᶠ q in 𝓝[d.tube] p, Ready d P b w q) (hc : ContDiff ℝ ∞ χ) :
    (shift P w χ).Nice d p := by
  have r := h.self_of_nhdsWithin hp
  have hn := r.nice
  have hf (τ) : SmoothNear (shift P w χ).force (p, τ) :=
    (hn.smooth_force τ).add (SmoothNear.comp (f := Prod.fst)
      (g := fun q => P.resid w q - tailResid P w χ q) (x := (p, τ))
      (r.smooth.sub (r.smooth_tail hc)) (.of_contDiff contDiff_fst))
  refine ⟨⟨hn.allows, hn.cd_a, (fun τ => (hf τ).cd.of_le (cast_le_infty 2)),
    hn.cd_shadow, fun hw => ?_⟩, hf, hn.smooth_wall⟩
  have l := hn.wallLaw hw
  refine ⟨l.law, l.time, ?_⟩
  let A := tangTrL d (sp p)
  have hf₀ : A (P.force (p, 0)).tr = 0 := l.tang_zero
  have he := h.filter_mono (nhdsWithin_mono _ d.wall_subset_tube)
  have hr : A (P.resid w p).tr = 0 :=
    Problem.tangTr_resid hw (he.mono fun _ h => h.nice.toValid)
      (r.sm.cd.differentiableAt (by simp))
      ((he.and eventually_mem_nhdsWithin).mono fun _ h => h.1.bc h.2)
  change A ((P.force (p, 0)).tr + ((P.resid w p).tr - χ p • (P.resid w p).tr)) = 0
  rw [map_add, map_sub, map_smul, hf₀, hr, smul_zero, sub_self, add_zero]

lemma infinitesimal : ∃ σ : Hy ℝ, Ev (0 < σ) ∧ σ ≺ 1 := by
  obtain ⟨σ, h⟩ := exists_near (𝓝[>] (0:ℝ))
  obtain ⟨hz, hp⟩ := tendsto_nhdsWithin_iff.mp h
  refine ⟨σ, hp, ?_⟩
  rintro ⟨C, hC, hc⟩
  have : |(1:ℝ)| ≤ C * |(0:ℝ)| := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_nhds.mul hz.abs) hc
  norm_num at this

lemma choose_shift (hK : IsCompact K)
    (h : ∀ᶠ p in d.hood K, Ready d P b w p)
    (k : ℕ) (σ : Hy ℝ) (hp : Ev (0 < σ)) :
    ∃ χ : Hy (V 4 → ℝ), Ev (ContDiff ℝ ∞ χ) ∧ Ev (∀ x, ∀ᶠ p in 𝓝 (tx 0 x), χ p = 1) ∧
      ∀ p : Hy (V 4), d.Halo K p → JetAt .base k σ (tailResid P w χ) p := by
  obtain ⟨L, hl, hL, hs, h₁⟩ := shrink_hood hK h
  obtain ⟨M, hm, hM, hs', h₂⟩ := shrink_hood hK hl
  have hr (p) (hp : p ∈ L) : Ready d P b w p := hood_subset hs h₁ hp
  obtain ⟨χ, hχ⟩ := ev_exists.mp (hp.mono (fun hp => time_cutoff (k := k) hM hs' hL h₂
    (fun p hp => (hr p hp).smooth.cd)
    (fun x hx => (hr _ hx).init.flat.jets _) hp))
  refine ⟨χ, hχ.left, hχ.right.left, fun p hp => JetAt.of_bound (.refl σ) ?_⟩
  filter_upwards [hχ, hp.near_hood.tendsto hm] with _ h hp
  exact ⟨((hr _ (hood_subset hs' h₂ hp)).smooth_tail h.1).cd.of_le (cast_le_infty _), h.2.2 _ hp⟩

lemma jet_std {p : Hy E} {p₀ : E} {g : E → F} (hp : Near (𝓝 p₀) p)
    (hg : ContDiffAt ℝ ∞ g p₀) {k : ℕ} :
    JetAt .base k 1 g p :=
  JetAt.of_near (hg.of_le (cast_le_infty _)) hp

lemma near_bound_real {τ : Hy ℝ} (h : τ ≲ 1) : ∃ t, Near (𝓝 t) τ := by
  obtain ⟨_, h⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le h

lemma force_bound_shift {k : ℕ} {χ : Hy (V 4 → ℝ)}
    {p : Hy (V 4)} {p₀ : V 4} (hp : Near (𝓝 p₀) p)
    (h : Ready d P b w p₀) (ht : JetAt .base k 1 (tailResid P w χ) p)
    (τ : Hy ℝ) (hτ : τ ≲ 1) :
    JetAt .base k 1 (shift P w χ).force (p, τ) := by
  obtain ⟨t, ht'⟩ := near_bound_real hτ
  have hx := hp.prodMk ht'
  have hd := (jet_std hp h.smooth.cd).sub ht
  have h₁ := (jet_std hx (contDiffAt_fst)).comp_left hd (.const _)
  have := (jet_std hx (h.nice.smooth_force t).cd).add h₁
  exact this

lemma prepared_shift (k : ℕ) (hk : IsCompact K) (hs : K ⊆ d.tube)
    (h : ∀ᶠ p in d.hood K, Ready d P b w p) {σ : Hy ℝ} (hσ : Ev (0 < σ)) (he : σ ≺ 1) :
    ∃ χ : Hy (V 4 → ℝ), Ev (∀ x, ∀ᶠ p in 𝓝 (tx 0 x), χ p = 1) ∧
      Prepared d K k σ (shift P w χ) w := by
  obtain ⟨χ, hχ, h₁, hb⟩ := choose_shift hk h k σ hσ
  have hr (p) (hp : p ∈ K) : Ready d P b w p := hood_subset hs h hp
  have hv (p : Hy (V 4)) (hp : d.Halo K p) : Ev (Ready d P b w p) := hp.near_hood.tendsto h
  refine ⟨χ, h₁, {
    compact := hk
    sub := hs
    pos := hσ
    small := he
    nice p hp := by
      filter_upwards [hp.mem, hp.germ _ hv, hχ] with _ hp h hχ using nice_shift hp h hχ
    α_bound := Bound.const P.α
    c_bound := Bound.const P.c
    a_bound p hp := by
      obtain ⟨p₀, h₀, hp⟩ := hp.near
      exact jet_std hp (hr _ h₀).sm_a.cd
    force_bound p hp := by
      obtain ⟨p₀, h₀, hp'⟩ := hp.near
      exact force_bound_shift hp' (hr _ h₀)
        ((hb p hp).mono (Budget.bound_base.mpr he.bound))
    shadow_bound p hp hw := by
      obtain ⟨p₀, h₀, hp⟩ := hp.near
      exact jet_std hp ((hr _ h₀).nice.smooth_wall (d.isClosed_wall.mem_of_tendsto hp hw)).cd
    bound p hp := by
      obtain ⟨p₀, h₀, hp⟩ := hp.near
      exact jet_std hp (hr _ h₀).sm.cd
    robust p hp := by
      obtain ⟨p₀, h₀, hp⟩ := hp.near
      have r := hr _ h₀
      exact ⟨_, r.thread, hp.map (Problem.cd_cof r.sm.cd r.sm_a.cd).continuousAt⟩
    resid p hp := by
      simp only [shift_resid]
      exact (hb p hp).of_le (.of_forall (Nat.sub_le ..))
    smooth_a p hp := (hv p hp).mono fun h => h.sm_a
    smooth_w p hp := (hv p hp).mono fun h => h.sm
    bc p hp := (hv p hp).mono fun h => h.bc
    flat x hx := by
      filter_upwards [hv _ hx, hχ] with _ h hχ
      rw [shift_resid]
      exact smul_flat hχ.contDiffAt h.init.flat
  }⟩

/-- Move a halo statement on the bottom to an internal proposition at p. -/
lemma bottom_ev (Q : Hy (V 3 → Prop)) (h : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (Q x))
    {p : Hy (V 4)} (hp : d.Halo K p) :
    Ev (∀ x, tx 0 x = p → Q x) :=
  ev_forall.mpr fun x => ev_imp.mpr fun he => h x (hp.congr (he.mono Eq.symm))

/-- The `WP` germ theorem, conditional only on the flat-source perturbation result. -/
theorem Input.germ [Patch] (h : Input d S P b) :
    ∃ u : V 4 → State, ∀ x ∈ S,
      (∀ᶠ p in 𝓝[d.tube] (tx 0 x), P.Sol d u p ∧ SmoothNear u p) ∧
      (∀ᶠ y in 𝓝[d.base] x, u (tx 0 y) = b y) := by
  obtain ⟨w, hw⟩ := h.build
  let K := tx 0 '' S
  have hk : IsCompact K := h.compact.image (contDiff_tx 0).continuous
  have hs : K ⊆ d.tube := by
    rintro _ ⟨x, hx, rfl⟩
    exact tx_mem_tube.mpr (h.sub hx)
  obtain ⟨σ, hσ, he⟩ := infinitesimal
  obtain ⟨χ, hχ, hp⟩ := prepared_shift (0+100) hk hs hw hσ he
  obtain ⟨u, hu⟩ := Patch.solve hp
  obtain ⟨U, hU, h⟩ := halo_box hk (fun p =>
    (shift P w χ).Sol d u p ∧ SmoothNear u p ∧ ∀ x, tx 0 x = p → u (tx 0 x) = w (tx 0 x))
    (fun p hp => (hu.sol p hp).and ((hu.smooth p hp).and
      (bottom_ev (fun x => u (tx 0 x) = w (tx 0 x)) hu.bottom hp)))
  apply ev_const.mp
  filter_upwards [h, hχ] with _ h hχ
  refine ⟨u, fun x hx => ?_⟩
  have hxK : tx 0 x ∈ K := mem_image_of_mem _ hx
  have hr : ∀ᶠ p in 𝓝[d.tube] (tx 0 x), p ∈ U ∧ Ready d P b w p :=
    (mem_hood.mp (inter_mem hU hw)) _ hxK
  constructor
  · filter_upwards [hr, (hχ x).filter_mono nhdsWithin_le_nhds] with p hp he
    exact ⟨unshift_sol (h _ hp.1).1 he hp.2.nice, (h _ hp.1).2.1⟩
  · filter_upwards [(d.tendsto_tx 0 x).eventually hr] with y hy
    exact ((h _ hy.1).2.2 _ rfl).trans hy.2.init.bottom.val

end

/-! ## Formal preparation in the halo

The three replacements of a smooth trial for compatibility:
bottom, completion of a sufficiently long initial iteration,
wall (in that order). Each replacement costs a small error of
the indicated regularity. The fact of still being a trial is
taken care of separately by PDE calculus.
-/

variable {d : Drum} {K L : Set (V 4)} {P : Hy Problem}
  {w : Hy (V 4 → State)} {b : Hy (V 3 → State)}
  {p : Hy (V 4)} {k : ℕ} {σ : Hy ℝ}

abbrev J (k : ℕ) (σ : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  JetAt .base k σ f x

def Smooth (d : Drum) (K : Set (V 4)) (w : Hy (V 4 → State)) : Prop :=
  ∀ p : Hy (V 4), d.Halo K p → Ev (SmoothNear w p)

def Close (d : Drum) (K : Set (V 4)) (k : ℕ) (σ : Hy ℝ) (w u : Hy (V 4 → F)) : Prop :=
  ∀ p : Hy (V 4), d.Halo K p → J k σ (fun q => u q - w q) p

lemma J.smul_left {x : Hy E} {g : Hy (E → ℝ)} {f : Hy (E → F)} (hg : J k 1 g x)
    (hf : J k σ f x) : J k σ (fun y => g y • f y) x := by
  simpa only [one_mul] using hg.smul hf (.const _)

lemma box (hK : IsCompact K) (R : Hy (V 4 → Prop))
    (h : ∀ p : Hy (V 4), d.Halo K p → Ev (R p)) :
    ∃ L ∈ d.hood K, IsCompact L ∧ L ⊆ d.tube ∧ Ev (∀ p ∈ L, R p) := by
  obtain ⟨U, hU, h⟩ := halo_box hK R h
  obtain ⟨L, hl, hL, hs, hU⟩ := shrink_hood hK hU
  exact ⟨L, hl, hL, hs, h.mono fun h p hp => h p (hood_subset hs hU hp)⟩

lemma finish_halo (hK : IsCompact K) (hp : Ev (0 < σ))
    (hw : ∀ p : Hy (V 4), d.Halo K p → Ev (Good P w p))
    (hi : Smooth d K (iterate P w (2*k))) :
    ∃ u : Hy (V 4 → State), Smooth d K u ∧ Close d K k σ (iterate P w (2*k)) u ∧
      (∀ x : Hy (V 3), d.Halo K (tx 0 x) →
        Ev (u (tx 0 x) = w (tx 0 x) ∧ FlatAt (P.resid u) (tx 0 x))) := by
  obtain ⟨L, hl, hL, -, he⟩ := box hK (fun p => Good P w p ∧ SmoothNear (iterate P w (2*k)) p)
    (fun p hp => (hw p hp).and (hi p hp))
  obtain ⟨M, hm, hM, hs, hml⟩ := shrink_hood hK hl
  obtain ⟨u, hu⟩ := ev_exists.mp ((he.and hp).mono fun h =>
    finish hM hs hL hml (fun p hp => (h.1 p hp).1) (fun p hp => (h.1 p hp).2) h.2)
  refine ⟨u, fun p hp => ?_, fun p hp => JetAt.of_bound (.refl σ) ?_, fun x hx => ?_⟩
  · filter_upwards [hu, hp.near_hood.tendsto hm] with _ h hp using (h.1 _ hp).1
  · filter_upwards [hu, hp.near_hood.tendsto hm, hi p hp] with _ h hp hi
    exact ⟨((h.1 _ hp).1.sub hi).cd.of_le (cast_le_infty _), (h.1 _ hp).2⟩
  · filter_upwards [hu, hx.near_hood.tendsto hm] with _ h hx using h.2 _ hx

variable {χ : V 4 → ℝ}

lemma enlarge_wall (hK : IsCompact K) (R : Hy (V 4 → Prop)) (f : Hy (V 4 → F))
    (h : ∀ p : Hy (V 4), d.Halo K p → Ev (R p))
    (hf : ∀ p : Hy (V 4), d.Halo K p → Ev (p ∈ d.wall) → J k σ f p) :
    ∃ L ∈ d.hood K, ∀ p : Hy (V 4), d.Halo L p →
      Ev (R p) ∧ (Ev (p ∈ d.wall) → J k σ f p) := by
  have := d.cg_hood hK
  have h₁ := stencil_ev R (fun p hp => h p ((halo_iff hK).mpr hp))
  have h₂ := stencil_on (l := d.hood K) d.wall (stencil_jet (fun p => p)
    (fun p hp => hf p ((halo_iff hK).mpr (hp.tendsto.mono_right inf_le_left))
      ((hp.tendsto.mono_right inf_le_right) (mem_principal_self _))))
  obtain ⟨L, hl, -, -, he⟩ := halo_enlarge hK (h₁.and h₂)
  exact ⟨L, hl, he⟩

lemma jet_spread {p₀ : V 4} {f : Hy (V 4 → F)} (hp : Near (𝓝 p₀) p)
    (hχ : ContDiff ℝ ∞ χ) (hc : CollarAt d p₀)
    (hf : J k σ (f ∘ d.retract) (d.retract p)) :
    J k σ (spread d χ f) p := by
  have h := (jet_std hp (smooth_retract hc).cd).comp_left hf (.const _)
  have h' : J k σ (f ∘ d.retract) p :=
    h.congr ((hp.ev (collar_eventually hc)).mono fun h => (retract_twice h).symm.fun_comp f)
  exact J.smul_left (jet_std hp hχ.contDiffAt) h'

lemma Mask.jet {R : Hy (V 4 → Prop)} (hm : Mask d K L χ) (f : Hy (V 4 → F))
    (hL : ∀ q : Hy (V 4), d.Halo L q →
      Ev (R q) ∧ (Ev (q ∈ d.wall) → J k σ (f ∘ d.retract) q))
    (hp : d.Halo K p) :
    J k σ (spread d χ f) p ∧
      Ev ((∀ᶠ q in 𝓝 p, χ q = 0) ∨ (CollarAt d p ∧ R (d.retract p))) := by
  obtain ⟨p₀, -, hn⟩ := hp.near
  rcases hm.active p₀ with hz | ⟨hc, hℓ⟩
  · have hz := hn.ev (eventually_eventually_nhds.mpr hz)
    exact ⟨JetAt.zero.congr (hz.mono spread_off), hz.mono Or.inl⟩
  · have he := hn.ev (collar_eventually hc)
    have hw := he.mono retract_mem
    have hr : d.Halo L (d.retract p) :=
      ⟨hw.mono (fun hw => d.wall_subset_tube hw), _, hℓ,
        hn.map (smooth_retract hc).continuousAt⟩
    obtain ⟨hf, hj⟩ := hL _ hr
    exact ⟨jet_spread hn hm.cd hc (hj hw), (he.and hf).mono Or.inr⟩

/-- Wall correction. The projected points we use from the collar
need not be near K. So first enlarge the good region (`enlarge_wall`),
then obtain a fixed smooth cutoff with the needed support property
(`mask`). This technique also does duty later in gauge matching. -/
lemma wall_halo (hK : IsCompact K)
    (h : ∀ p : Hy (V 4), d.Halo K p → Ev (Formal d P b w p))
    (hg : ∀ p : Hy (V 4), d.Halo K p → Ev (p ∈ d.wall) → J k σ (P.gap d w ∘ d.retract) p) :
    ∃ u : Hy (V 4 → State), Close d K k σ w u ∧
      (∀ p : Hy (V 4), d.Halo K p →
        Ev (Formal d P b u p ∧ (p ∈ d.wall → P.gap d u p = 0))) := by
  obtain ⟨L, hl, hL⟩ := enlarge_wall hK (Formal d P b w) (P.gap d w ∘ d.retract) h hg
  obtain ⟨χ, hm⟩ := mask hK.isClosed hl
  have main (p : Hy (V 4)) (hp : d.Halo K p) :
      J k σ (spread d χ (P.gap d w)) p ∧ Ev (Formal d P b (correct d χ P w) p) := by
    obtain ⟨hj, he⟩ := hm.jet (R := Formal d P b w) (P.gap d w) hL hp
    exact ⟨hj, ((h p hp).and he).mono fun hh => hh.1.corrected hm.cd hh.2⟩
  refine ⟨correct d χ P w, fun p hp => ?_, fun p hp => ?_⟩
  · simpa only [correct, sub_sub_cancel_left] using (main p hp).1.neg
  · filter_upwards [(main p hp).2, hp.near_hood.ev hm.wall] with _ hf hw
    exact ⟨hf, fun hp => correct_bc hp (hw hp) hf.nice⟩

lemma extend_bottom {f : Hy (V 3 → F)} (hK : IsCompact K)
    (h : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (SmoothNear f x) ∧ J k σ f x) :
    ∃ g : Hy (V 4 → F),
      (∀ p : Hy (V 4), d.Halo K p → Ev (SmoothNear g p) ∧ J k σ g p) ∧
      (∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (g (tx 0 x) = f x)) := by
  let A : Set (V 3) := tx 0 ⁻¹' K
  have hA : IsClosed A := hK.isClosed.preimage (contDiff_tx 0).continuous
  have := d.cg_hood hK
  have h' (x : Hy (V 3)) (hx : Near (comap (tx 0) (d.hood K)) x) :=
    h x ((halo_iff hK).mpr ((near_comap _ _).mp hx))
  obtain ⟨U, ⟨L, hL, hU⟩, h'⟩ := stencil_iff.mp
    ((stencil_ev (SmoothNear f) (fun x hx => (h' x hx).1)).and
      (stencil_jet (fun x => x) (fun x hx => (h' x hx).2)))
  have ht (a) (ha : a ∈ A) : ∀ᶠ x in 𝓝 a, x ∈ d.base → x ∈ U := by
    apply mem_inf_principal.mp
    exact mem_of_superset ((d.tendsto_tx 0 a) (mem_hood.mp hL _ ha)) hU
  obtain ⟨c, cc, c₁, c₀⟩ := cutoff hA ht
  let g : Hy (V 4 → F) := fun p => c (sp p) • f (sp p)
  refine ⟨g, fun p hp => ?_, fun x hx => ?_⟩
  · by_cases hm : Ev (sp p ∈ U)
    · obtain ⟨hf, hj⟩ := h' _ hm
      have cs : ContDiff ℝ ∞ (sp : V 4 → V 3) := contDiff_id.sp
      obtain ⟨p₀, -, hn⟩ := hp.near
      refine ⟨?_, J.smul_left (jet_std hn (cc.comp cs).contDiffAt)
        ((jet_std hn cs.contDiffAt).comp_left hj (.const _))⟩
      filter_upwards [hf] with _ hf
      exact smooth_smul (.of_contDiff (cc.comp cs)) (hf.comp (.of_contDiff cs))
    · have he : Ev (g =ᶠ[𝓝 p] fun _ => 0) := by
        filter_upwards [ev_not.mpr hm, hp.mem] with _ h hp
        filter_upwards [continuous_sp.continuousAt.eventually (c₀ _ (fun he => h (he hp)))]
          with q hq
        simp only [g, hq, zero_smul]
      exact ⟨he.mono (fun h => (SmoothNear.const 0).congr h.symm), JetAt.zero.congr he⟩
  · obtain ⟨a, ha, hn⟩ := hx.slice
    filter_upwards [(tendsto_nhdsWithin_iff.mp hn).1.eventually (c₁ _ ha)] with _ he
    simp only [g, sp_tx, he, one_smul]

lemma bottom_halo (h : Trial d K k σ P b w) (hf : Fine d K P b) (hs : Smooth d K w) :
    ∃ u : Hy (V 4 → State), Smooth d K u ∧ Close d K k σ w u ∧
      ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (u (tx 0 x) = b x) := by
  let f : Hy (V 3 → State) := fun x => w (tx 0 x) - b x
  have sm (x : Hy (V 3)) (hx : d.Halo K (tx 0 x)) : Ev (SmoothNear f x) := by
    filter_upwards [hs _ hx, hf.bottom x hx] with _ hw hb
    exact (hw.comp (.of_contDiff (contDiff_tx 0))).sub hb
  obtain ⟨g, hg, he⟩ := extend_bottom h.compact (fun x hx => ⟨sm x hx, h.bottom x hx⟩)
  refine ⟨(fun p => w p - g p), fun p hp => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · filter_upwards [hs p hp, (hg p hp).1] with _ hw hg using hw.sub hg
  · simpa only [sub_sub_cancel_left] using (hg p hp).2.neg
  · filter_upwards [he x hx] with _ he
    rw [he]
    exact sub_sub_cancel _ _

end FormalPart

open Drum Symbol

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : Drum} {K : Set (V 4)} {P : Hy Problem} {j k : ℕ} {σ δ : Hy ℝ}
  {w u v : Hy (V 4 → State)} {a : Hy (V 4 → TAlg)} {b b' : Hy (V 3 → State)}
  {p : Hy (V 4)} {x : Hy (V 3)}

/-! ## Perturbation toolkit -/

lemma weaken {x : Hy E} {f : Hy (E → F)} (h : J k σ f x) (hj : j ≤ k) :
    J j σ f x :=
  h.of_le (.of_forall hj)

lemma relax {x : Hy E} {f : Hy (E → F)} (h : J k δ f x) (hd : δ ≲ σ) :
    J k σ f x :=
  h.mono (Budget.bound_base.mpr hd)

abbrev Pair (k : ℕ) (σ : Hy ℝ) (f g : Hy (E → F)) (x : Hy E) : Prop :=
  PairAt .base k σ f g x x

lemma pair {x : Hy E} {f g : Hy (E → F)} (hf : J k 1 f x)
    (hd : J k σ (fun y => g y - f y) x) (hs : σ ≺ 1) :
    Pair k σ f g x :=
  (PairAt.of_right hf (Budget.bound_base.mpr hs.bound) hd).symm

lemma pair_small {x : Hy E} {f g : Hy (E → F)} (h : Pair k σ f g x)
    (hf : J k σ f x) : J k σ g x := by
  simpa only [sub_add_cancel] using h.symm.sub_jet.add hf

lemma near_of_strict {t : Hy ℝ} (ht : t ≺ 1) : Near (𝓝 0) t :=
  Metric.tendsto_nhds.mpr fun ε he => by
    change Ev (dist t 0 < ε)
    simpa using ht.lt_mul he

lemma pair_near {x : Hy E} {f g : Hy (E → F)} {y : F} (h : Pair k σ f g x)
    (hs : σ ≺ 1) (hy : Near (𝓝 y) (f x)) :
    Near (𝓝 y) (g x) := by
  apply hy.tendsto.congr_dist
  simp only [dist_eq_norm]
  exact near_of_strict ((Budget.bound_base.mp h.val).trans_strict hs)

lemma jet_near [ProperSpace F] {x : Hy E} {f : Hy (E → F)} (hf : J k 1 f x) :
    ∃ y, Near (𝓝 y) (f x) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hf.val)
  exact exists_near_of_norm_le (hC.mono fun h => (le_abs_self _).trans h)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

@[elab_without_expected_type]
lemma pair_local {x : Hy E} {f g : Hy (E → F)} {q : F → G} {y : F}
    (h : Pair k σ f g x) (hs : σ ≺ 1) (hy : Near (𝓝 y) (f x))
    (hq : ContDiffAt ℝ ∞ q y) :
    Pair k σ (fun z => q (f z)) (fun z => q (g z)) x :=
  h.comp_left (PairAt.of_near
    (hq.of_le (by simp)) hy (pair_near h hs hy) h.val)

namespace Close
variable {f g g' : Hy (V 4 → F)}

lemma refl : Close d K k σ f f := by
  intro p hp
  simp only [sub_self]
  exact JetAt.zero

lemma trans (h : Close d K k σ f g) (h' : Close d K k σ g g') :
    Close d K k σ f g' := by
  intro p hp
  simpa only [sub_add_sub_cancel] using (h' p hp).add (h p hp)

lemma of_le (h : Close d K k σ f g) (hj : j ≤ k) :
    Close d K j σ f g :=
  fun p hp => weaken (h p hp) hj

end Close

/-! ## Perturbing slots -/

def retime (P : Problem) (a : V 4 → TAlg) := { P with a := a }

lemma jet_const {x : Hy E} {t : Hy ℝ} (h : t ≲ 1) : J k 1 (fun _ => t) x :=
  JetAt.const (Budget.bound_base.mpr h.abs)

lemma jet_id (hp : d.Halo K p) : J k 1 (fun p => p) p := by
  obtain ⟨_, _, hp⟩ := hp.near
  exact jet_std hp contDiffAt_id

lemma pair_slow {f g : Hy (V 4 → F)} (h : Pair (k+1) σ f g p)
    {α : Hy ℝ} (hα : α ≲ 1) :
    Pair k σ (slowParts α f) (slowParts α g) p := by
  apply PairAt.pi
  intro i
  have hs : slow α i ≲ 1 := by
    fin_cases i
    · exact Bound.const 1
    · exact Bound.const 1
    · exact hα
    · exact hα
  have := (PairAt.refl (jet_const hs)).smul (h.pd i)
  exact this

lemma pair_gap (hp : d.Halo K p) (h : Pair k σ w u p)
    (hz : J k 1 P.shadow p) :
    Pair k σ (P.gap d w) (P.gap d u) p := by
  have := ((PairAt.refl (jet_id hp)).prodMk ((PairAt.refl hz).prodMk h)).map_smooth
    (cd_traceOp (d := d))
  exact this

lemma pair_cof (h : Pair k σ w u p) (ha : Pair k σ P.a a p) :
    Pair k σ (P.cof w) ((retime P a).cof u) p := by
  have := (h.prodMk ha).map_smooth cd_coframe
  exact this

lemma robust_new (h : Pair k σ w u p) (ha : Pair k σ P.a a p)
    (hs : σ ≺ 1) (hr : Robust (P.cof w p)) :
    Robust ((retime P a).cof u p) := by
  obtain ⟨m, ht, hm⟩ := hr
  exact ⟨m, ht, pair_near (pair_cof h ha) hs hm⟩

lemma near_real_bound {t : ℝ} {τ : Hy ℝ} (h : Near (𝓝 t) τ) : τ ≲ 1 := by
  obtain ⟨C, _, hc⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, hc.mono fun h => h.le⟩

lemma near_segment {x y z : Hy E} {u : E} (hx : Near (𝓝 u) x) (hy : Near (𝓝 u) y)
    (hz : Ev (z ∈ segment ℝ x y)) : Near (𝓝 u) z := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h₁ := hx.tendsto.eventually (Metric.ball_mem_nhds _ he)
  have h₂ := hy.tendsto.eventually (Metric.ball_mem_nhds _ he)
  filter_upwards [h₁, h₂, hz] with i h₁ h₂ hz using (convex_ball u ε).segment_subset h₁ h₂ hz

lemma fst_segment {p : V 4} {a b : ℝ} {z : V 4 × ℝ} (hz : z ∈ segment ℝ (p, a) (p, b)) :
    (p, z.2) = z := by
  obtain ⟨x, y, -, -, h, rfl⟩ := hz
  exact Prod.ext (show p = x • p + y • p by rw [← add_smul, h, one_smul]) rfl

lemma pair_source (hp : d.Halo K p) (h : Pair k σ w u p) (hs : σ ≺ 1)
    (hf : ∀ τ : Hy ℝ, τ ≲ 1 → J (k+1) 1 P.force (p, τ)) :
    Pair k σ (P.source w) (P.source u) p := by
  have hx := (PairAt.refl (jet_id hp)).prodMk (h.map_smooth cd_omega)
  obtain ⟨_, hn⟩ := jet_near hx.left
  refine hx.comp_left (q := P.force) (r := P.force) (.of_segment (fun z hz => ?_) hx.val)
  have ht := near_segment hn (pair_near hx hs hn) hz
  exact (hf _ (near_real_bound ht.snd)).congr_point (hz.mono fst_segment)

abbrev Slots := ℝ × (TAlg × Frm TAlg) × (State × Frm State) × State

def slot_cof (x : Slots) := x.2.2.1.1.cof x.2.1.1

lemma cont_slot_cof : Continuous slot_cof := by
  have h : Continuous (fun x : Slots => (x.2.2.1.1, x.2.1.1)) :=
    continuous_snd.snd.fst.fst.prodMk continuous_snd.fst.fst
  exact (cd_coframe (k := ∞)).continuous.comp h

lemma slot_det {x : Hy Slots} {x₀ : Slots} (hx : Near (𝓝 x₀) x)
    (hr : Robust (slot_cof x)) : (slot_cof x₀).det ≠ 0 := by
  obtain ⟨m, hm, h⟩ := hr
  rw [tendsto_nhds_unique (hx.map cont_slot_cof.continuousAt) h]
  exact hm.det

lemma pair_resid_succ (hp : d.Halo K p) (h : Pair (k+1) σ w u p)
    (ha : Pair (k+1) σ P.a a p) (hs : σ ≺ 1)
    (hr : Robust (P.cof w p))
    (hf : ∀ τ : Hy ℝ, τ ≲ 1 → J (k+1) 1 P.force (p, τ))
    (hα : P.α ≲ 1) (hc : P.c ≲ 1) :
    Pair k σ (P.resid w) ((retime P a).resid u) p := by
  have h₁ := (ha.of_le (Nat.le_succ _)).prodMk (pair_slow ha hα)
  have h₂ := (h.of_le (Nat.le_succ _)).prodMk (pair_slow h hα)
  have h₃ := pair_source hp (h.of_le (Nat.le_succ _)) hs hf
  have h := (PairAt.refl (jet_const hc)).prodMk (h₁.prodMk (h₂.prodMk h₃))
  obtain ⟨x₀, hx⟩ := jet_near h.left
  simp only [Problem.resid_eq]
  exact pair_local h hs hx (cd_residOp (slot_det hx hr))

lemma pair_resid (hk : 1 ≤ k) (hp : d.Halo K p) (h : Pair k σ w u p)
    (ha : Pair k σ P.a a p) (hs : σ ≺ 1)
    (hr : Robust (P.cof w p))
    (hf : ∀ τ : Hy ℝ, τ ≲ 1 → J k 1 P.force (p, τ))
    (hα : P.α ≲ 1) (hc : P.c ≲ 1) :
    Pair (k-1) σ (P.resid w) ((retime P a).resid u) p := by
  cases k
  · omega
  · exact pair_resid_succ hp h ha hs hr hf hα hc

/-! ## Changing the trial -/

lemma lower (h : Trial d K k σ P b w) (hj : j ≤ k) :
    Trial d K j σ P b w :=
  {h with
    a_bound := fun p hp => weaken (h.a_bound p hp) hj
    force_bound := fun p hp τ hτ => weaken (h.force_bound p hp τ hτ) hj
    shadow_bound := fun p hp hw => weaken (h.shadow_bound p hp hw) hj
    bound := fun p hp => weaken (h.bound p hp) hj
    resid := fun p hp => weaken (h.resid p hp) (Nat.sub_le_sub_right hj _)
    gap := fun p hp hw => weaken (h.gap p hp hw) hj
    bottom := fun x hx => weaken (h.bottom x hx) hj}

lemma slice_jet {f : Hy (V 4 → F)} (hx : d.Halo K (tx 0 x))
    (hf : J k σ f (tx 0 x)) : J k σ (fun y => f (tx 0 y)) x := by
  obtain ⟨_, _, hn⟩ := hx.slice
  exact (jet_std (tendsto_nhdsWithin_iff.mp hn).1
    (contDiff_tx 0).contDiffAt).comp_left hf (.const _)

lemma wall_jet {f : Hy (V 4 → F)} (hp : d.Halo K p) (hw : Ev (p ∈ d.wall))
    (hf : J k σ f p) : J k σ (fun q => f (d.retract q)) p := by
  obtain ⟨_, _, hn⟩ := hp.near
  exact (jet_std hn (contDiffAt_retract (d.isClosed_wall.mem_of_tendsto hn hw))).comp_left
    (hf.congr_point (hw.mono fun hw => (retract_eq hw).symm)) (.const _)

lemma add_tail {x : Hy E} {f g : Hy (E → F)} (h : J k σ f x)
    (ht : J k σ (fun y => g y - f y) x) : J k σ g x := by
  simpa only [sub_add_cancel] using ht.add h

lemma guide (h : Trial d K k σ P b w) (hk : 1 ≤ k) (hu : Close d K k σ w u) :
    Trial d K k σ P b u := by
  have hh (p) hp := pair (h.bound p hp) (hu p hp) h.small
  refine {h with
    bound := fun p hp => (hh p hp).right
    robust := fun p hp => robust_new (hh p hp) (.refl (h.a_bound p hp)) h.small (h.robust p hp)
    resid := fun p hp => pair_small
      (pair_resid hk hp (hh p hp) (.refl (h.a_bound p hp)) h.small (h.robust p hp)
        (h.force_bound p hp) h.α_bound h.c_bound)
      (h.resid p hp)
    gap := fun p hp hw => add_tail (h.gap p hp hw)
      (wall_jet hp hw (pair_gap hp (hh p hp) (h.shadow_bound p hp hw)).symm.sub_jet)
    bottom := fun x hx => ?_}
  refine add_tail (h.bottom x hx) ?_
  simp only [sub_sub_sub_cancel_right]
  exact slice_jet hx (hu _ hx)

section
variable {Q : Problem} {a' : V 4 → TAlg} {p' : V 4}

lemma retime_nice (hn : Q.Nice d p') (ha : ContDiffAt ℝ 2 a' p')
    (he : p' ∈ d.wall → a' p' = Q.a p') :
    (retime Q a').Nice d p' :=
  ⟨⟨hn.allows, ha, hn.cd_force, hn.cd_shadow, fun hw =>
      let h := hn.wallLaw hw
      ⟨h.law, h.time.trans (he hw).symm, h.tang_zero⟩⟩,
    hn.smooth_force, hn.smooth_wall⟩

lemma retime_resid (he : a' =ᶠ[𝓝 p'] Q.a) (u : V 4 → State) :
    Q.resid u =ᶠ[𝓝 p'] (retime Q a').resid u := by
  filter_upwards [he.symm.eventuallyEq_nhds] with q h
  refine Problem.resid_congr (Q := retime Q a') rfl rfl h.eq_of_nhds ?_ rfl rfl
  funext i
  simp only [slowParts, parts, pd, retime, h.fderiv_eq]

lemma retime_corner {b₀ b₁ : V 3 → State} {x' : V 3}
    (h : Q.Corner d b₀ x') (he : a' =ᶠ[𝓝 (tx 0 x')] Q.a) (hb : b₁ =ᶠ[𝓝 x'] b₀) :
    (retime Q a').Corner d b₁ x' := by
  obtain ⟨v, hv, h₁, hr, hg⟩ := h
  refine ⟨v, hv, h₁.congr ?_, hr.congr (retime_resid he v), hg⟩
  filter_upwards [hb] with y hy
  rw [hy]
end

/-- Smooth data replacement preserving wall trace and corner germs. -/
structure Replacement (d : Drum) (K : Set (V 4)) (k : ℕ) (δ : Hy ℝ)
    (P : Hy Problem) (b : Hy (V 3 → State)) (a : Hy (V 4 → TAlg)) (b' : Hy (V 3 → State)) :
    Prop where
  fine : Fine d K (retime P a) b'
  time : Close d K k δ P.a a
  bottom (x : Hy (V 3)) : d.Halo K (tx 0 x) → J k δ (fun y => b' y - b y) x
  wall (p : Hy (V 4)) : d.Halo K p → Ev (p ∈ d.wall → a p = P.a p)
  rim (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (x ∈ d.rim) →
    Ev (a =ᶠ[𝓝 (tx 0 x)] P.a ∧ b' =ᶠ[𝓝 x] b)

lemma replace (h : Trial d K k σ P b w) (hk : 1 ≤ k)
    (r : Replacement d K k δ P b a b') (hd : δ ≲ σ) :
    Trial d K k σ (retime P a) b' w := by
  have ha (p) hp := pair (h.a_bound p hp) (relax (r.time p hp) hd) h.small
  refine {
    compact := h.compact
    sub := h.sub
    pos := h.pos
    small := h.small
    nice := fun p hp => ?_
    α_bound := h.α_bound
    c_bound := h.c_bound
    a_bound := fun p hp => (ha p hp).right
    force_bound := h.force_bound
    shadow_bound := h.shadow_bound
    bound := h.bound
    robust := fun p hp => robust_new (.refl (h.bound p hp)) (ha p hp) h.small (h.robust p hp)
    resid := fun p hp => pair_small
      (pair_resid hk hp (.refl (h.bound p hp)) (ha p hp) h.small (h.robust p hp)
        (h.force_bound p hp) h.α_bound h.c_bound)
      (h.resid p hp)
    gap := h.gap
    bottom := fun x hx => ?_
    corner := fun x hx hr => ?_}
  · filter_upwards [h.nice p hp, r.fine.time p hp, r.wall p hp] with _ hn ha he
    exact retime_nice hn (ha.cd.of_le (cast_le_infty 2)) he
  · simpa only [sub_sub_sub_cancel_right] using (h.bottom x hx).sub (relax (r.bottom x hx) hd)
  · filter_upwards [h.corner x hx hr, r.fine.time _ hx, r.fine.bottom x hx, r.rim x hx hr]
      with _ hc ha hb he
    exact ⟨ha, hb, retime_corner hc.2.2 he.1 he.2⟩

/-! ## Euler steps on a smooth trial -/

lemma good (h : Trial d K k σ P b w) (hf : Fine d K P b) (hw : Smooth d K w)
    (hp : d.Halo K p) : Ev (Good P w p) := by
  filter_upwards [hw p hp, hf.time p hp, h.nice p hp, (h.robust p hp).thread] with _ hw ha hn ht
  exact ⟨hw, ha, hn.smooth_force _, ht⟩

lemma cof_jet (h : Trial d K k σ P b w) (hp : d.Halo K p) :
    J k 1 (P.cof w) p :=
  (pair_cof (σ := σ) (.refl (h.bound p hp)) (.refl (h.a_bound p hp))).left

lemma defect_jet (h : Trial d K k σ P b w) (hf : Fine d K P b) (hw : Smooth d K w)
    (hp : d.Halo K p) :
    J (k-1) σ (defect P w) p := by
  obtain ⟨m, ht, hm⟩ := h.robust p hp
  have hn := (weaken (cof_jet h hp) (Nat.sub_le k 1)).comp_left
    (jet_std hm (cd_normalize ht.toTimeFrame)) (.const _)
  have hr := hn.clm_apply (h.resid p hp) (.const _)
  simp only [one_mul] at hr
  refine hr.congr ?_
  filter_upwards [good h hf hw hp] with _ hg
  filter_upwards [hg.eventually] with q hq
  exact (Problem.normalize_resid hq.thread.toTimeFrame).symm

lemma close_step (h : Trial d K k σ P b w) (hf : Fine d K P b) (hw : Smooth d K w) (n : ℕ) :
    Close d K (k-1) σ w (step P w n) := by
  intro p hp
  obtain ⟨_, _, hn⟩ := hp.near
  have hd := J.smul_left (jet_std hn smooth_time.cd) (defect_jet h hf hw hp)
  have ht := J.smul_left (jet_const (Bound.const ((n+1:ℝ)⁻¹))) hd
  simpa only [step, sub_sub_cancel_left] using ht.neg

lemma trial_iterate (h : Trial d K k σ P b w) (hf : Fine d K P b) (hw : Smooth d K w)
    (n : ℕ) (hj : 1 ≤ j) (hk : j + n ≤ k) :
    Smooth d K (iterate P w n) ∧ Close d K j σ w (iterate P w n) := by
  induction n generalizing j with
  | zero => exact ⟨hw, .refl⟩
  | succ n ih =>
    obtain ⟨hi, hc⟩ := ih (j := j+1) (by omega) (by omega)
    have ht := guide (lower h (by omega : j+1 ≤ k)) (by omega) hc
    exact ⟨(fun _ hp => (good ht hf hi hp).mono fun hg => hg.sm_step),
      (hc.of_le (Nat.le_succ _)).trans (close_step ht hf hi n)⟩

/-! ## Formalizing a trial -/

lemma halo_formal (h : Trial d K k σ P b w) (hf : Fine d K P b) (hw : Smooth d K w)
    (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (w (tx 0 x) = b x))
    (hr : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (FlatAt (P.resid w) (tx 0 x)))
    (p : Hy (V 4)) (hp : d.Halo K p) :
    Ev (Formal d P b w p) := by
  have hi (x : Hy (V 3)) (hx : d.Halo K (tx 0 x)) : Ev (InitialJet d P b w x) := by
    have he := hx.slice_germ (fun y => w (tx 0 y) = b y) hb
    have hc : Ev (x ∈ d.rim → P.Corner d b x) :=
      ev_imp.mpr fun hr => (h.corner x hx hr).right.right
    filter_upwards [good h hf hw hx, hr x hx, hc, hx.mem, hf.bottom x hx, he]
      with _ hg hr hc hm hb he
    exact ⟨hg.thread, hr, .of_eq_rel d.uniqueDiffOn_base (tx_mem_tube.mp hm)
      (cd_slice hg.sm.cd) hb.cd he, hc⟩
  filter_upwards [h.nice p hp, good h hf hw hp, bottom_ev (InitialJet d P b w) hi hp]
    with _ hn hg hi
  exact ⟨hn, hg.sm_a, hg.sm, hi⟩

lemma make_formal (h : Trial d K (3*k) σ P b w) (hk : 1 ≤ k)
    (hf : Fine d K P b) (hs : Smooth d K w) :
    ∃ u : Hy (V 4 → State), Close d K k σ w u ∧
      ∀ p : Hy (V 4), d.Halo K p → Ev (Formal d P b u p) := by
  obtain ⟨y, hy, hcy, hb⟩ := bottom_halo h hf hs
  have ht := guide h (by omega) hcy
  obtain ⟨hi, hci⟩ := trial_iterate ht hf hy (2*k) hk (by omega)
  obtain ⟨u, hu, hcu, hr⟩ := finish_halo h.compact h.pos (fun _ => good ht hf hy) hi
  have hc := (hcy.of_le (by omega : k ≤ 3*k)).trans (hci.trans hcu)
  refine ⟨u, hc, halo_formal (guide (lower h (by omega)) hk hc) hf hu
    (fun x hx => ?_) (fun x hx => (hr x hx).right)⟩
  filter_upwards [hr x hx, hb x hx] with _ hr hb using hr.1.trans hb

lemma prepare (h : Trial d K (3*k) σ P b w) (hk : 1 ≤ k)
    (hf : Fine d K P b) (hs : Smooth d K w) :
    ∃ u : Hy (V 4 → State), Close d K k σ w u ∧ Prepared d K k σ P u ∧
      (∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (u (tx 0 x) = b x)) := by
  obtain ⟨y, hcy, hy⟩ := make_formal h hk hf hs
  have ht := guide (lower h (by omega)) hk hcy
  obtain ⟨u, hcu, hu⟩ := wall_halo h.compact hy ht.gap
  have ht := guide ht hk hcu
  exact ⟨u, hcy.trans hcu, {
    compact := h.compact
    sub := h.sub
    pos := h.pos
    small := h.small
    nice := ht.nice
    α_bound := ht.α_bound
    c_bound := ht.c_bound
    a_bound := ht.a_bound
    force_bound := ht.force_bound
    shadow_bound := ht.shadow_bound
    bound := ht.bound
    robust := ht.robust
    resid := ht.resid
    smooth_a := hf.time
    smooth_w := fun p hp => (hu p hp).mono fun h => h.1.sm
    bc := fun p hp => (hu p hp).right
    flat := fun _ hx => (hu _ hx).mono fun h => h.1.init.flat
  }, fun _ hx => (hu _ hx).mono fun h => h.1.init.bottom.val⟩

/-- Core repair conditions. -/
structure Output (d : Drum) (K : Set (V 4)) (k : ℕ) (σ : Hy ℝ) (P : Hy Problem)
    (b : Hy (V 3 → State)) (w u : Hy (V 4 → State)) : Prop where
  sol (p : Hy (V 4)) : d.Halo K p → Ev (P.Sol d u p)
  bottom (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (u (tx 0 x) = b x)
  close : Close d K k σ w u

lemma Output.guide (h : Output d K k σ P b u v) (hc : Close d K k σ w u) :
    Output d K k σ P b w v :=
  ⟨h.sol, h.bottom, hc.trans h.close⟩

def cost (k : ℕ) : ℕ := 3*(k+100)

lemma cost_lb (k : ℕ) : k+2 ≤ cost k := by unfold cost; omega

theorem solve_smooth [Patch] (h : Trial d K (cost k) σ P b w)
    (hf : Fine d K P b) (hs : Smooth d K w) :
    ∃ v : Hy (V 4 → State), Output d K k σ P b w v ∧ Smooth d K v := by
  obtain ⟨u, hcu, hu, hb⟩ := prepare (k := k+100) h (by omega) hf hs
  obtain ⟨v, hv⟩ := Patch.solve hu
  refine ⟨v, ⟨hv.sol, fun x hx => ?_, (hcu.of_le (by omega)).trans hv.close⟩, hv.smooth⟩
  filter_upwards [hv.bottom x hx, hb x hx] with _ he he' using he.trans he'

/-! ## Smooth replacement with fixed germs -/

lemma approx_fixed [FiniteDimensional ℝ E] [CompleteSpace F]
    {s r : Set E} (hs : IsCompact s) (hr : IsClosed r)
    {f : E → F} (hf : ∀ x ∈ s, ContDiffAt ℝ k f x)
    (hsmooth : ∀ x ∈ s ∩ r, SmoothNear f x) {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → F, ∀ x ∈ s, SmoothNear g x ∧
      jnorm k (fun y => g y - f y) x ≤ ε ∧ (x ∈ r → g =ᶠ[𝓝 x] f) := by
  obtain ⟨χ, hχ, h₁, h₀⟩ := cutoff (t := {x | SmoothNear f x}) (hs.isClosed.inter hr)
    (fun x hx => (hsmooth x hx).eventually)
  obtain ⟨f₀, hf₀, e⟩ := globalize (cast_le_infty k) hs.isClosed
    (fun x hx => (hf x hx).eventually (by simp))
  obtain ⟨u, hu, h, -⟩ := SmoothBranching.PDE.smoothApprox (n := k) hf₀
  let g i x := u i x + χ x • (f x - u i x)
  have hg : TendsCOn k atTop g f s := by
    intro x hx
    have U : TendsCAt k atTop u f x :=
      (h x trivial).congr (Eventually.of_forall fun _ => rfl) (e x hx)
    have D := U.prodMk (((hχ.of_le (cast_le_infty k)).contDiffAt.tendsCAt).prodMk
      (hf x hx).tendsCAt)
    have op : ContDiff ℝ k (fun v : F × ℝ × F => v.1 + v.2.1 • (v.2.2 - v.1)) :=
      contDiff_fst.add (contDiff_snd.fst.smul (contDiff_snd.snd.sub contDiff_fst))
    simpa only [sub_self, smul_zero, add_zero] using D.andThen op.contDiffAt.tendsCAt
  obtain ⟨i, hi⟩ := ((hg.tendsto_jnorm_sub hs le_rfl).eventually
    (ge_mem_nhds he)).curry.exists
  refine ⟨g i, fun x hx => ⟨?_, hi.self_of_nhdsSet x hx, fun hr => ?_⟩⟩
  · have si : SmoothNear (u i) x := .of_contDiff (hu i)
    by_cases sm : SmoothNear f x
    · exact si.add (smooth_smul (.of_contDiff hχ) (sm.sub si))
    · refine si.congr ?_
      filter_upwards [h₀ x sm] with _ h
      simp only [g, h, zero_smul, add_zero]
  · filter_upwards [h₁ x ⟨hx, hr⟩] with _ h
    simp only [g, h, one_smul, add_sub_cancel]

lemma approx_halo [FiniteDimensional ℝ E] [CompleteSpace F] (A : E → V 4)
    (hA : ∀ L, IsCompact L → IsCompact (A ⁻¹' L))
    (hK : IsCompact K) {f : Hy (E → F)} {r : Set E} (hr : IsClosed r)
    (hd : Ev (0 < δ))
    (hf : ∀ y : Hy E, d.Halo K (A y) →
      Ev (ContDiffAt ℝ k f y ∧ (y ∈ r → SmoothNear f y))) :
    ∃ g : Hy (E → F), ∀ y : Hy E, d.Halo K (A y) →
      J k δ (fun z => g z - f z) y ∧ Ev (SmoothNear g y ∧ (y ∈ r → g =ᶠ[𝓝 y] f)) := by
  obtain ⟨L, hl, hL, -, he⟩ := box hK
    (fun p => ∀ y, A y = p → ContDiffAt ℝ k f y ∧ (y ∈ r → SmoothNear f y))
    (fun _ hp => ev_forall.mpr fun y => ev_imp.mpr fun e => hf y (hp.congr (e.mono Eq.symm)))
  obtain ⟨g, hg⟩ := ev_exists.mp ((he.and hd).mono fun h =>
    approx_fixed (hA L hL) hr (fun y hy => (h.1 _ hy y rfl).1)
      (fun y hy => (h.1 _ hy.1 y rfl).2 hy.2) h.2)
  refine ⟨g, fun y hy => ⟨JetAt.of_bound (.refl δ) ?_, ?_⟩⟩
  · filter_upwards [hg, hf y hy, hy.near_hood.tendsto hl] with _ hg hf hy
    exact ⟨((hg y hy).1.cd.of_le (cast_le_infty k)).sub hf.1, (hg y hy).2.1⟩
  · filter_upwards [hg, hy.near_hood.tendsto hl] with _ hg hy using
      ⟨(hg y hy).1, (hg y hy).2.2⟩

lemma smooth_guide (h : Trial d K k σ P b w) :
    ∃ u, Close d K k σ w u ∧ Smooth d K u := by
  obtain ⟨u, hu⟩ := approx_halo id (fun _ => id) h.compact isClosed_empty h.pos
    (fun p hp => (h.bound p hp).cd.mono fun h => ⟨h, False.elim⟩)
  exact ⟨u, fun p hp => (hu p hp).1, fun p hp => (hu p hp).2.left⟩

theorem solve_fine [Patch] (h : Trial d K (cost k) σ P b w)
    (hf : Fine d K P b) :
    ∃ v : Hy (V 4 → State), Output d K k σ P b w v ∧ Smooth d K v := by
  have hk := cost_lb k
  obtain ⟨u, hc, hu⟩ := smooth_guide h
  obtain ⟨v, hv, hs⟩ := solve_smooth (guide h (by omega) hc) hf hu
  exact ⟨v, hv.guide (hc.of_le (by omega)), hs⟩

lemma data_jet (h : Trial d K k σ P b w) (hx : d.Halo K (tx 0 x)) : J k 1 b x := by
  simpa only [sub_sub_cancel] using
    (slice_jet hx (h.bound _ hx)).sub (relax (h.bottom x hx) h.small.bound)

lemma slice_compact (L : Set (V 4)) (hL : IsCompact L) :
    IsCompact (tx 0 ⁻¹' L) :=
  (hL.image continuous_sp).of_isClosed_subset
    (hL.isClosed.preimage (contDiff_tx 0).continuous)
    (fun _ hx => ⟨_, hx, sp_tx ..⟩)

lemma smooth_data (h : Trial d K k σ P b w) (hd : Ev (0 < δ)) :
    ∃ b' : Hy (V 3 → State), ∀ x : Hy (V 3), d.Halo K (tx 0 x) →
      J k δ (fun y => b' y - b y) x ∧ Ev (SmoothNear b' x ∧ (x ∈ d.rim → b' =ᶠ[𝓝 x] b)) :=
  approx_halo (tx 0) slice_compact h.compact d.isClosed_rim hd fun x hx =>
    (data_jet h hx).cd.and (ev_imp.mpr fun hr => (h.corner x hx hr).right.left)

/-- A smoothing of the gauge field, exact as germs on the corner. -/
structure GaugeApprox (d : Drum) (K : Set (V 4)) (k : ℕ) (δ : Hy ℝ) (P : Hy Problem)
    (a : Hy (V 4 → TAlg)) : Prop where
  close : Close d K k δ P.a a
  sm (p : Hy (V 4)) : d.Halo K p → Ev (SmoothNear a p)
  rim (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (x ∈ d.rim) → Ev (a =ᶠ[𝓝 (tx 0 x)] P.a)

lemma smooth_gauge (h : Trial d K k σ P b w) (hd : Ev (0 < δ)) :
    ∃ a, GaugeApprox d K k δ P a := by
  let r := d.wall ∩ {p | p 0 = 0}
  have hr : IsClosed r :=
    d.isClosed_wall.inter (isClosed_eq (continuous_apply _) continuous_const)
  have hs (p : Hy (V 4)) (hp : d.Halo K p) : Ev (p ∈ r → SmoothNear P.a p) := by
    have he := bottom_ev (fun x => x ∈ d.rim → SmoothNear P.a (tx 0 x))
      (fun x hx => ev_imp.mpr (fun hr => (h.corner x hx hr).left)) hp
    filter_upwards [he] with _ he
    rintro ⟨hw, hz : p 0 = 0⟩
    have e : tx 0 (sp p) = p := by rw [← hz, tx_sp]
    exact e ▸ he _ e hw
  obtain ⟨a, ha⟩ := approx_halo id (fun _ => id) h.compact hr hd
    (fun p hp => (h.a_bound p hp).cd.and (hs p hp))
  refine ⟨a, fun p hp => (ha p hp).1, fun p hp => (ha p hp).2.left, fun x hx hr => ?_⟩
  filter_upwards [(ha _ hx).2.right, hr] with _ he hr using he ⟨tx_mem_wall.mpr hr, rfl⟩

lemma smooth_shift {P : Problem} {a : V 4 → TAlg} {χ : V 4 → ℝ}
    {p : V 4} (hc : CollarAt d p) (hχ : ContDiff ℝ ∞ χ)
    (ha : SmoothNear a (d.retract p))
    (hn : ∀ᶠ q in 𝓝[d.tube] (d.retract p), P.Nice d q) :
    SmoothNear (spread d χ (fun q => a q - P.a q)) p := by
  have hp := retract_mem hc
  have ht : ContDiff ℝ ∞ (fun z : Shadow => z.A 0) :=
    contDiff_pi.mp contDiff_snd 0
  have hz := (hn.self_of_nhdsWithin (d.wall_subset_tube hp)).smooth_wall hp
  refine (spread_smooth hc (ha.sub (hz.post ht)) hχ).congr ?_
  have he := (tendsto_retract' hc).eventually
    ((hn.filter_mono (nhdsWithin_mono _ d.wall_subset_tube)).and eventually_mem_nhdsWithin)
  filter_upwards [he] with q h
  rw [spread, spread, (h.1.wallLaw h.2).time]

lemma match_gauge (h : Trial d K k σ P b w) (g : GaugeApprox d K k δ P a) :
    ∃ a' : Hy (V 4 → TAlg), GaugeApprox d K k δ P a' ∧
      ∀ p : Hy (V 4), d.Halo K p → Ev (p ∈ d.wall → a' p = P.a p) := by
  let f : Hy (V 4 → TAlg) := fun q => a q - P.a q
  obtain ⟨L, hl, hL⟩ := enlarge_wall h.compact
    (fun p => SmoothNear a p ∧ ∀ᶠ q in 𝓝[d.tube] p, P.Nice d q) (f ∘ d.retract)
    (fun p hp => (g.sm p hp).and (hp.germ (P.Nice d) h.nice))
    (fun p hp hw => wall_jet hp hw (g.close p hp))
  obtain ⟨χ, hm⟩ := mask h.compact.isClosed hl
  let z : Hy (V 4 → TAlg) := spread d χ f
  have hs (p : Hy (V 4)) (hp : d.Halo K p) : J k δ z p ∧ Ev (SmoothNear z p) := by
    obtain ⟨hj, he⟩ := hm.jet
      (R := fun p => SmoothNear a p ∧ ∀ᶠ q in 𝓝[d.tube] p, P.Nice d q) f hL hp
    refine ⟨hj, he.mono ?_⟩
    rintro _ (hz | ⟨hc, ha, hn⟩)
    · exact (SmoothNear.const 0).congr (spread_off hz).symm
    · exact smooth_shift hc hm.cd ha hn
  refine ⟨(fun q => a q - z q),
    ⟨g.close.trans (fun p hp => ?_), fun p hp => ?_, fun x hx hr => ?_⟩, fun p hp => ?_⟩
  · simpa only [sub_sub_cancel_left] using (hs p hp).1.neg
  · filter_upwards [g.sm p hp, (hs p hp).2] with _ ha hz using ha.sub hz
  · filter_upwards [hr, g.rim x hx hr] with _ hx e
    have ht := tendsto_retract (tx_mem_wall (t := 0) |>.mpr hx)
    filter_upwards [e, (tendsto_nhdsWithin_iff.mp ht).1.eventually e] with q e e'
    unfold z f
    rw [spread, e, e', sub_self, smul_zero, sub_zero]
  · filter_upwards [hp.near_hood.ev hm.wall] with _ he
    intro hw
    unfold z f
    rw [spread_wall hw (he hw), sub_sub_cancel]

lemma replacement (h : Trial d K k σ P b w) (hd : Ev (0 < δ)) :
    ∃ a b', Replacement d K k δ P b a b' := by
  obtain ⟨b', hb⟩ := smooth_data h hd
  obtain ⟨_, ha⟩ := smooth_gauge h hd
  obtain ⟨a, g, hw⟩ := match_gauge h ha
  refine ⟨a, b', ⟨g.sm, fun x hx => (hb x hx).2.left⟩, g.close,
    fun x hx => (hb x hx).1, hw, fun x hx hr => (g.rim x hx hr).and ?_⟩
  filter_upwards [hr, (hb x hx).2.right] with _ hx e using e hx

/-! ## Approximate solution at any further scale -/

structure Approx (d : Drum) (K : Set (V 4)) (k : ℕ) (σ δ : Hy ℝ) (P : Hy Problem)
    (b : Hy (V 3 → State)) (w u : Hy (V 4 → State)) : Prop where
  bc (p : Hy (V 4)) : d.Halo K p → Ev (p ∈ d.wall → P.gap d u p = 0)
  bottom (x : Hy (V 3)) : d.Halo K (tx 0 x) → ‖u (tx 0 x) - b x‖ ≲ δ
  resid (p : Hy (V 4)) : d.Halo K p → ‖P.resid u p‖ ≲ δ
  close : Close d K k σ w u

lemma Approx.from_replacement (h : Trial d K k σ P b w) (hk : 1 ≤ k)
    (r : Replacement d K k δ P b a b') (hd : δ ≲ σ)
    (hu : Output d K k σ (retime P a) b' w u) :
    Approx d K k σ δ P b w u := by
  have hs := hd.trans_strict h.small
  have h := guide h hk hu.close
  refine ⟨(fun p hp => (hu.sol p hp).mono (fun h => h.bc)), fun x hx => ?_, fun p hp => ?_, hu.close⟩
  · refine Bound.trans (.of_ev_eq ?_) (Budget.bound_base.mp (r.bottom x hx).val)
    filter_upwards [hu.bottom x hx] with _ e
    rw [e]
  · have hr := pair_resid hk hp (.refl (h.bound p hp))
      (pair (h.a_bound p hp) (r.time p hp) hs) hs
      (h.robust p hp) (h.force_bound p hp) h.α_bound h.c_bound
    refine Bound.trans (.of_ev_eq ?_) (Budget.bound_base.mp hr.val)
    filter_upwards [hu.sol p hp] with _ h
    rw [h.eqn, sub_zero]

lemma Replacement.lower (r : Replacement d K k δ P b a b') (hj : j ≤ k) :
    Replacement d K j δ P b a b' :=
  ⟨r.fine, r.time.of_le hj, fun x hx => weaken (r.bottom x hx) hj, r.wall, r.rim⟩

theorem solve_approx [Patch] (h : Trial d K (cost k) σ P b w) (hk : 1 ≤ k)
    (hδ : Ev (0 < δ)) (hd : δ ≲ σ) :
    ∃ u, Approx d K k σ δ P b w u := by
  have hle : k ≤ cost k := (by have := cost_lb k; omega)
  obtain ⟨_, _, r⟩ := replacement h hδ
  obtain ⟨u, hu, -⟩ := solve_fine (replace h (hk.trans hle) r hd) r.fine
  exact ⟨u, .from_replacement (lower h hle) hk (r.lower hle) hd hu⟩

/-! ## Passing from arbitrary accuracy to an exact solution

The higher regularity assumptions on the data and problem in `Trial`
are still finite; this step uses compactness.
-/

/-- Uniformity trick. Parameter t (desired accuracy); z (solution)
depends on t; q a test pointwise in x, with constant n. At first there
is a standard constant allowed to depend on t and the test point x in
the halo. Make the constant uniform by saturation — twice since we
allow z to depend on t. Crucially, not on x. -/
lemma uniform_bridge {X Z T : Type} {l : Filter X} [l.IsCountablyGenerated]
    (c : Hy (T → Prop)) (q : Hy (T → Z → ℕ → X → Prop))
    (hm : Ev (∀ t, c t → ∀ z x, Monotone fun n => q t z n x))
    (h : ∀ t : Hy T, Ev (c t) →
      ∃ z : Hy Z, ∀ x : Hy X, Near l x → ∃ n : ℕ, Ev (q t z n x)) :
    ∃ n : ℕ, ∃ s ∈ l, Ev (∀ t, c t → ∃ z, ∀ x ∈ s, q t z n x) := by
  obtain ⟨s, hs, hb⟩ := l.exists_antitone_seq
  suffices ∃ n : ℕ, Ev (∀ t, c t → ∃ z, ∀ x ∈ s n, q t z n x) from
    this.imp fun n hn => ⟨s n, hb.mpr ⟨n, .rfl⟩, hn⟩
  apply uniformize (fun n t => c t → ∃ z, ∀ x ∈ s n, q t z n x)
  · filter_upwards [hm] with _ hm
    intro t m n hmn h ht
    obtain ⟨z, hz⟩ := h ht
    exact ⟨z, fun x hx => hm t ht z x hmn (hz x (hs hmn hx))⟩
  · intro t
    by_cases ht : Ev (c t)
    · obtain ⟨z, hz⟩ := h t ht
      have hm := (hm.and ht).mono fun h => h.1 t h.2 z
      obtain ⟨n, V, hV, he⟩ := uniformize_near (q t z) hm hz
      obtain ⟨i, hi⟩ := hb.mp hV
      refine ⟨max n i, ?_⟩
      filter_upwards [he, hm] with _ he hm
      exact fun _ => ⟨z, fun x hx =>
        hm x (le_max_left ..) (he x (hi (hs (le_max_right ..) hx)))⟩
    · exact ⟨0, ev_imp.mpr (fun h => (ht h).elim)⟩

namespace Compactness

def plus (w z : V 4 → State) : V 4 → State := fun p => w p + z p

structure SmallError (d : Drum) (P : Problem) (b : V 3 → State) (u : V 4 → State)
    (ε : ℝ) (p : V 4) : Prop where
  resid : ‖P.resid u p‖ ≤ ε
  bottom : p 0 = 0 → ‖u p - b (sp p)‖ ≤ ε
  wall : p ∈ d.wall → P.gap d u p = 0

/-- Approximation at accuracy δ. Here z is the additive correction to
the guide w. n is the constant in our uniformity trick. -/
def Test (d : Drum) (k : ℕ) (σ : ℝ) (P : Problem) (b : V 3 → State)
    (w : V 4 → State) (δ : ℝ) (z : V 4 → State) (n : ℕ) (p : V 4) : Prop :=
  ContDiffAt ℝ k z p ∧ jnorm k z p ≤ n * σ ∧
    (p ∈ d.tube → SmallError d P b (plus w z) (n * δ) p)

section
variable {s t : Set (V 4)} {r : ℝ} {n : ℕ} {Q : Problem} {B : V 3 → State}
  {f g : V 4 → State} {q : V 4}

lemma SmallError.limit {l : Filter ℝ} [l.NeBot] {u : ℝ → V 4 → State} {ε : ℝ → ℝ}
    (hv : Q.Valid d q) (hd : (Q.cof g q).det ≠ 0)
    (h : ∀ᶠ i in l, SmallError d Q B (u i) (ε i) q)
    (he : Tendsto ε l (𝓝 0)) (hu : TendsJet 1 l u (fun _ => q) g q) :
    SmallError d Q B g 0 q := by
  have hp : Tendsto (fun _ => q) l (𝓝 q) := tendsto_const_nhds
  constructor
  · have hr := Problem.tendsJet_resid (R := fun _ => Q) (n := 0) hp hu
      ((hv.cd_a.of_le (by norm_num)).tendsJet hp)
      (((hv.cd_force _).of_le (by norm_num)).tendsJet
        (hp.prodMk_nhds (hu.post cd_omega.contDiffAt).tendsto))
      tendsto_const_nhds tendsto_const_nhds hd
    exact le_of_tendsto_of_tendsto hr.tendsto.norm he (h.mono fun _ h => h.resid)
  · intro hq
    exact le_of_tendsto_of_tendsto (hu.tendsto.sub tendsto_const_nhds).norm he
      (h.mono fun _ h => h.bottom hq)
  · intro hw
    have hg := Problem.tendsJet_gap (R := fun _ => Q) (P := Q) (d := d) hp hu
      ((hv.cd_shadow hw).tendsJet hp)
    exact tendsto_nhds_unique_of_eventuallyEq hg.tendsto tendsto_const_nhds
      (h.mono fun _ h => h.wall hw)

/-- Test in the limit: assume nondegeneracy for passing the PDE
through (we get it later in the application from the bounds). -/
def Pass (d : Drum) (k : ℕ) (Q : Problem) (B : V 3 → State)
    (f : V 4 → State) (M : ℝ) (z : V 4 → State) (q : V 4) : Prop :=
  ContDiffAt ℝ k z q ∧ jnorm k z q ≤ M ∧
    (q ∈ d.tube → ContDiffAt ℝ k f q → Q.Valid d q → (Q.cof (plus f z) q).det ≠ 0 →
      SmallError d Q B (plus f z) 0 q)

/-- Ascoli limit. Used with s an ambient neighborhood (not necessarily
open). Within its interior we get convergence, on the tube a solution. -/
lemma pass (hr : 0 < r) (hk : 1 ≤ k)
    (h : ∀ δ ∈ Set.Ioc 0 r, ∃ z, ∀ q ∈ s, Test d (k+1) r Q B f δ z n q) :
    ∃ z, ∀ q ∈ interior s, Pass d k Q B f (n*r) z q := by
  choose! v hv using h
  let l : Filter ℝ := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl : l ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hi : Ioc 0 r ∈ l := hl (Ioc_mem_nhdsGT hr)
  have ht : Tendsto (fun δ => δ) l (𝓝 0) := tendsto_id.mono_right (hl.trans nhdsWithin_le_nhds)
  let z q := limUnder l (fun δ => v δ q)
  refine ⟨z, fun q hq => ?_⟩
  have he : ∀ᶠ p in l ×ˢ 𝓝 q, Test d (k+1) r Q B f p.1 (v p.1) n p.2 :=
    eventually_of_mem (prod_mem_prod hi (mem_interior_iff_mem_nhds.mp hq))
      (fun p h => hv _ h.1 _ h.2)
  have hc : TendsCAt k l v z q := by
    apply TendsCAt.ascoli (B := n*r)
    filter_upwards [he] with _ h using ⟨by simpa using h.1, h.2.1⟩
  refine ⟨hc.contDiffAt, le_of_tendsto (hc.tendsto_jnorm le_rfl)
    (he.mono fun _ h => (jnorm_mono (Nat.le_succ _)).trans h.2.1),
    fun hq' hf hvld hd => ?_⟩
  have he : ∀ᶠ i in l, SmallError d Q B (plus f (v i)) (n*i) q :=
    eventually_of_mem hi (fun i hi => (hv i hi q (interior_subset hq)).2.2 hq')
  refine SmallError.limit hvld hd he ?_
    (((hf.tendsJet tendsto_const_nhds).add (hc.tendsJet tendsto_const_nhds)).of_le hk)
  simpa using ht.const_mul (n:ℝ)

lemma SmallError.mono {ε ε' : ℝ} (h : SmallError d Q B g ε q) (he : ε ≤ ε') :
    SmallError d Q B g ε' q :=
  ⟨h.resid.trans he, fun hq => (h.bottom hq).trans he, h.wall⟩

lemma Test.mono {δ : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    Monotone fun n => Test d k r Q B f δ g n q :=
  fun _ _ h t => ⟨t.1, t.2.1.trans (by gcongr), fun ht => (t.2.2 ht).mono (by gcongr)⟩

def ext (d : Drum) (f g : V 4 → State) := d.collar.extend (fun p => g p - f p)

lemma turn_eq (hq : q ∈ d.tube) : plus f (ext d f g) q = g q := by
  rw [plus, ext, d.collar.extend_eq hq, add_sub_cancel]

lemma SmallError.turn {ε : ℝ} (h : SmallError d Q B g ε q) (hq : q ∈ d.tube)
    (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f q) (hd : ContDiffAt ℝ k (fun p => g p - f p) q)
    (hz : ContDiffAt ℝ k (ext d f g) q) :
    SmallError d Q B (plus f (ext d f g)) ε q := by
  have hg : ContDiffAt ℝ k g q := by simpa only [sub_add_cancel] using hd.add hf
  have hu : ContDiffAt ℝ k (plus f (ext d f g)) q := hf.add hz
  have hk' : (k:ℕ∞ω) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  constructor
  · rw [Problem.resid_congr_rel d.uniqueDiffOn_tube hq
      (hu.differentiableAt hk') (hg.differentiableAt hk')
      (eventually_mem_nhdsWithin.mono fun _ hp => turn_eq hp)]
    exact h.resid
  · rw [turn_eq hq]
    exact h.bottom
  · intro hw
    rw [Problem.gap, turn_eq hq]
    exact h.wall hw
end

lemma nat_bound {y r : Hy ℝ} (hr : Ev (0 < r)) (h : y ≲ r) :
    ∃ n : ℕ, Ev (y ≤ n * r) := by
  obtain ⟨C, _, hc⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, ?_⟩
  filter_upwards [hc, hr] with _ hc hr
  rw [abs_of_pos hr] at hc
  exact (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_right hn.le hr.le))

lemma approx_error (hδ : Ev (0 < δ)) (h : Approx d K k σ δ P b w u)
    (hp : d.Halo K p) :
    ∃ n : ℕ, Ev (SmallError d P b u (n * δ) p) := by
  obtain ⟨n, hn⟩ := nat_bound hδ (h.resid p hp)
  by_cases hz : Ev (p 0 = 0)
  · have he : Ev (tx 0 (sp p) = p) := by
      filter_upwards [hz] with _ hz
      rw [← hz, tx_sp]
    obtain ⟨m, hm⟩ := nat_bound hδ (h.bottom _ (hp.congr (he.mono Eq.symm)))
    refine ⟨max n m, ?_⟩
    filter_upwards [hn, hm, he, hδ, h.bc p hp] with _ hn hm he hδ hwall
    rw [he] at hm
    refine ⟨hn.trans ?_, fun _ => hm.trans ?_, hwall⟩
    · gcongr; exact le_max_left ..
    · gcongr; exact le_max_right ..
  · refine ⟨n, ?_⟩
    filter_upwards [hn, ev_not.mpr hz, h.bc p hp] with _ hn hz hwall using
      ⟨hn, fun he => (hz he).elim, hwall⟩

variable [Seeley.Theory]

/-- Setting up the approximation on the *ambient* halo of K, via
extending the correction (which preserves derivative bounds). -/
lemma approx_test (hk : 1 ≤ k) (hδ : Ev (0 < δ)) (h : Trial d K k σ P b w)
    (hu : Approx d K k σ δ P b w u) (hp : Near (𝓝ˢ K) p) :
    ∃ n : ℕ, Ev (Test d k σ P b w δ (ext d w u) n p) := by
  obtain ⟨p₀, h₀, hn⟩ := (near_set_iff h.compact _).mp hp
  have hz : J k σ (ext d w u) p :=
    d.collar.jetAt_extend_here (h.sub h₀) hn
      (fun q hq => hu.close q (.of_within h₀ hq))
  obtain ⟨m, hm⟩ := nat_bound h.pos (Budget.bound_base.mp hz.bound)
  by_cases ht : Ev (p ∈ d.tube)
  · have hp' : d.Halo K p := ⟨ht, p₀, h₀, hn⟩
    obtain ⟨n, herr⟩ := approx_error hδ hu hp'
    refine ⟨max m n, ?_⟩
    filter_upwards [hz.cd, hm, herr, (h.bound p hp').cd, (hu.close p hp').cd, h.pos, hδ]
      with _ hz hm herr hw hd hs hδ
    refine ⟨hz, hm.trans ?_, fun ht => (herr.turn ht hk hw hd hz).mono ?_⟩
    · gcongr; exact le_max_left ..
    · gcongr; exact le_max_right ..
  · refine ⟨m, ?_⟩
    filter_upwards [hz.cd, hm, ev_not.mpr ht] with _ hz hm ht using
      ⟨hz, hm, fun he => (ht he).elim⟩

variable [Patch]

lemma uniform (h : Trial d K (cost k) σ P b w) (hk : 1 ≤ k) :
    ∃ n : ℕ, ∃ s ∈ 𝓝ˢ K,
      Ev (∀ δ ∈ Ioc 0 σ, ∃ z, ∀ p ∈ s, Test d k σ P b w δ z n p) := by
  have := cg_nhdsSet h.compact
  refine uniform_bridge (fun δ => δ ∈ Ioc 0 σ) (Test d k σ P b w)
    (h.pos.mono fun hr _ hd _ _ => Test.mono hr hd.1) ?_
  intro δ hd
  have hδ := hd.mono fun h => h.1
  have hd : δ ≲ σ := .of_le (hδ.mono fun h => h.le) (hd.mono fun h => h.2)
  obtain ⟨u, hu⟩ := solve_approx h hk hδ hd
  exact ⟨ext d w u, fun _ => approx_test hk hδ (lower h (by have := cost_lb k; omega)) hu⟩

lemma solve (h : Trial d K (cost (k+1)) σ P b w) (hk : 2 ≤ k) :
    ∃ u, Output d K k σ P b w u := by
  obtain ⟨n, s, hs, he⟩ := uniform h (by omega)
  obtain ⟨z, hz⟩ := ev_exists.mp ((h.pos.and he).mono fun h => pass h.1 (by omega) h.2)
  have hz (p : Hy (V 4)) (hp : d.Halo K p) : Ev (Pass d k P b w (n * σ) z p) := by
    obtain ⟨p₀, h₀, hp⟩ := hp.near
    have hm : p₀ ∈ interior s := mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet h₀ hs)
    filter_upwards [hz, hp.tendsto (isOpen_interior.mem_nhds hm)] with _ hz hp using hz _ hp
  have hc : Close d K k σ w (plus w z) := by
    intro p hp
    simp only [plus, add_sub_cancel_left]
    exact JetAt.of_bound (Budget.Bound.mul_left (.const (n:ℝ)) (.refl σ))
      ((hz p hp).mono fun h => ⟨h.1, h.2.1⟩)
  have h := lower h (show k ≤ cost (k+1) by have := cost_lb (k+1); omega)
  have g := guide h (by omega) hc
  have herr (p : Hy (V 4)) (hp : d.Halo K p) : Ev (SmallError d P b (plus w z) 0 p) := by
    filter_upwards [hz p hp, hp.mem, (h.bound p hp).cd, h.nice p hp, (g.robust p hp).thread]
      with _ hz hp hw hn ht using hz.2.2 hp hw hn.toValid ht.det
  refine ⟨plus w z, (fun p hp => ?_), (fun x hx => ?_), hc⟩
  · filter_upwards [herr p hp, h.nice p hp, (g.bound p hp).cd, (g.robust p hp).thread]
      with _ he hn hu ht
    exact ⟨hn.toValid, hu.of_le (by exact_mod_cast hk), ht, norm_le_zero_iff.mp he.resid, he.wall⟩
  · filter_upwards [herr _ hx] with _ he
    simpa only [sp_tx, norm_le_zero_iff, sub_eq_zero] using he.bottom rfl

end Compactness

/-! ## Clean extension and assembly -/

lemma repair [Seeley.Theory] (h : Trial d K k σ P b w) (r : Output d K k σ P b w u)
    (hf : Fine d K P b → Smooth d K u) :
    Repair d K k σ P b w (d.collar.extend u) := by
  refine ⟨fun p hp => ?_, fun x hx => ?_, fun p hp => ?_, .of_forall (d.collar.clean_extend u),
    fun g p hp => ?_⟩
  · filter_upwards [hp.mem, r.sol p hp] with _ hp hs using hs.extend hp
  · filter_upwards [hx.mem, r.bottom x hx] with _ hx hb
    rw [d.collar.extend_eq hx, hb]
  · have hd := r.close p hp
    refine JetAt.of_bound hd.bound ?_
    filter_upwards [hd.cd, (h.bound p hp).cd, hp.mem] with _ hd hw hp
    have hu : ContDiffAt ℝ k u p := by simpa only [sub_add_cancel] using hd.add hw
    have he := d.collar.cd_extend_here (cast_le_infty _) hp hu.contDiffWithinAt
    refine ⟨he.sub hw, (jnorm_congr_rel d.uniqueDiffOn_tube hp (he.sub hw) hd ?_).le⟩
    filter_upwards [eventually_mem_nhdsWithin] with _ hq
    rw [d.collar.extend_eq hq]
  · filter_upwards [hf g p hp, hp.mem] with _ h hp using d.collar.smooth_extend_here hp h

theorem solve [Patch] [Seeley.Theory] (h : Trial d K (price k) σ P b w) :
    ∃ u, Repair d K k σ P b w u := by
  have hk : k ≤ price k := by unfold price; omega
  by_cases hf : Fine d K P b
  · obtain ⟨u, r, hf⟩ := solve_fine (k := k) (lower h (by unfold price cost; omega)) hf
    exact ⟨_, repair (lower h hk) r (fun _ => hf)⟩
  · obtain ⟨u, r⟩ := Compactness.solve (k := k+2)
      (lower h (by unfold price cost; omega)) (by omega)
    exact ⟨_, repair (lower h hk) ⟨r.sol, r.bottom, r.close.of_le (by omega)⟩
      (fun g => (hf g).elim)⟩

/-- Sweep existence and perturbation theorem, via the prepared theorem. -/
public theorem wp [Patch] [Seeley.Theory] : WP where
  germ hc hs hg hb ht h := Input.germ ⟨hc, hs, hg, hb, ht, h⟩
  solve := solve

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Prep.wp

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Prep
