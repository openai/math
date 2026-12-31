module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNextJoints
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI

/-!
# Ray transport for exterior continuation

Basic deck lemmas (including time-periodic compactness), optical estimates,
ray flow and retarded solver. This implements the geometric-optics transport
solve on a raw deck, used in WKB continuation (Hn), both west and east.

We may transport directly with data defined only on a strict annulus, even
only finitely differentiable, not necessarily periodic in time. We use a
smooth ODE on the background geometry; solutions are integral operators
along a **fixed interval of parameters**. The backward ray vector field
is normalized by age increase and smoothly stopped inside the shadow,
where we require the sources to vanish. We also lift the flow for parallel transport.

* The solver is `Deck.pass`.
* See `Fair.amplitude` (here `Fair` records deck and transport
  coefficient hypotheses) and `Firm.phase` for the resulting
  packages for the two cases we need. These give solutions with
  bounds all the way out to the edge, support and periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ha WJ EAlg Ground Ultra _root_.Set
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open _root_.Filter

variable {d : Deck} {q b : ℕ}

abbrev jump (d : Deck) : Sp := tx d.P 0

section

variable {X : Type} [NormedAddCommGroup X] {w : X} {U : Set X}

/-- Compact modulo a jump. -/
def Folds (U : Set X) (w : X) :=
  ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ U, ∃ m : ℤ, x + m • w ∈ K

theorem Folds.prod {Y : Type} [NormedAddCommGroup Y] (h : Folds U w)
    {V : Set Y} (hc : IsCompact V) : Folds (U ×ˢ V) (w, 0) := by
  obtain ⟨K, hk, hu, hs⟩ := h
  refine ⟨_, hk.prod hc, prod_mono hu Subset.rfl, fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_⟩
  obtain ⟨m, hm⟩ := hs x hx
  exact ⟨m, hm, show y + m • (0 : Y) ∈ V by simpa using hy⟩

variable {E : Type}

theorem Folds.image [TopologicalSpace E] (h : Folds U w)
    {f : X → E} (hp : Function.Periodic f w) (hc : ContinuousOn f U) :
    IsCompact (f '' U) := by
  obtain ⟨K, hk, hu, hs⟩ := h
  have : f '' U = f '' K := by
    apply Subset.antisymm _ (image_mono hu)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm⟩ := hs x hx
    exact ⟨_, hm, hp.zsmul m x⟩
  rw [this]
  exact hk.image_of_continuousOn (hc.mono hu)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ X]

theorem Folds.bound {k : ℕ} (h : Folds U w)
    {f : X → E} (hp : Function.Periodic f w) (hc : ∀ x ∈ U, ContDiffAt ℝ k f x) :
    JB U k 1 f := by
  have hp' : Function.Periodic (jnorm k f) w := fun x => by
    rw [← jnorm_comp_add_right, funext hp]
  obtain ⟨B, hB⟩ := (h.image hp' (fun x hx =>
    (hc x hx).continuousAt_jnorm.continuousWithinAt)).bddAbove
  exact fun _ hx => JetAt.of_bound (B := B) (by ugrow [])
    (hx.mono fun h => ⟨hc _ h, hB (mem_image_of_mem _ h)⟩)

end

theorem open_field (d : Deck) : IsOpen d.field :=
  isOpen_lt (continuous_rad.comp (txCLE 3).symm.continuous.snd) continuous_const

@[simp] theorem sp_jump (x : Sp) : sp (x + d.jump) = sp x := by
  change sp x + sp (tx d.P 0) = sp x
  rw [sp_tx, add_zero]

theorem jump_periodic {E : Type} {f : Ground E} (h : Function.Periodic f d.P) :
    Function.Periodic f.uncurry d.jump := fun x => by
  rw [uncurry_apply, sp_jump, Pi.add_apply, show d.jump 0 = d.P from rfl, h]
  rfl

theorem rad_le {x} (hx : x ∈ closure d.active) : rad (sp x) ≤ d.R :=
  (isClosed_le (continuous_rad.comp (txCLE 3).symm.continuous.snd) continuous_const)
    |>.closure_subset_iff.mpr (fun _ h => le_of_lt (show rad (sp _) < d.R from h.1)) hx

open scoped _root_.ContDiff

namespace Firm

variable (hd : d.Firm q b)
include hd

theorem cd_height : ContDiff ℝ ∞ d.h := by
  simpa only [uncurry_curry] using hd.height.cd

theorem open_active : IsOpen d.active :=
  d.open_field.inter (isOpen_lt continuous_const hd.cd_height.continuous)

theorem open_collar : IsOpen d.collar :=
  hd.open_active.inter (isOpen_lt hd.cd_height.continuous continuous_const)

theorem open_shadow : IsOpen d.shadow :=
  d.open_field.inter (isOpen_lt hd.cd_height.continuous continuous_const)

theorem jump_active (x) : x + d.jump ∈ d.active ↔ x ∈ d.active := by
  change (_ ∈ d.center ∧ _) ↔ (_ ∈ d.center ∧ _)
  rw [sp_jump, hd.echo]

theorem jump_collar (x) : x + d.jump ∈ d.collar ↔ x ∈ d.collar := by
  change (_ ∈ d.active ∧ _) ↔ (_ ∈ d.active ∧ _)
  rw [hd.jump_active, hd.echo]

theorem jump_closure (x) : x + d.jump ∈ closure d.active ↔ x ∈ closure d.active := by
  let e := Homeomorph.addRight d.jump
  change x ∈ e ⁻¹' closure d.active ↔ _
  rw [e.preimage_closure, show e ⁻¹' d.active = d.active from Set.ext hd.jump_active]

theorem folds {U} (hs : U ⊆ closure d.active) (hc : IsClosed U)
    (hp : ∀ x, x + d.jump ∈ U ↔ x ∈ U) : Folds U d.jump := by
  refine ⟨{x ∈ U | x 0 ∈ Icc 0 (0 + d.P)}, ?_, fun _ h => h.1, fun x hx => ?_⟩
  · refine ((isCompact_Icc (a := 0) (b := 0 + d.P) |>.prod (isCompact_rad_le d.R)).image
        (txCLE 3).continuous).of_isClosed_subset
      (hc.inter (isClosed_Icc.preimage (continuous_apply 0))) ?_
    exact fun y hy => ⟨(y 0, sp y), ⟨hy.2, rad_le (hs hy.1)⟩, tx_sp y⟩
  · obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico
      (zero_lt_one.trans_le hd.period) (x 0) 0).exists
    have per : Function.Periodic (· ∈ U) d.jump := fun _ => propext (hp _)
    exact ⟨m, (per.zsmul m x).mpr hx, hm.1, hm.2.le⟩

theorem folds_active : Folds (closure d.active) d.jump :=
  hd.folds Subset.rfl isClosed_closure hd.jump_closure

theorem cd_base {k : ℕ} (hk : k < q) (x) : ContDiffAt ℝ k d.u.uncurry x := by
  obtain ⟨_, h⟩ := hd.ext.iso
  rw [← tx_sp x]
  exact Iso_class (Iso_of_le h hk) isOpen_univ _ trivial _

theorem good {x} (hx : x ∈ closure d.active) : Reduced.Good (d.u.uncurry x) := by
  by_contra h
  have h' := hd.safe x hx
  unfold Safe at h'
  rw [Metric.infEDist_zero_of_mem h] at h'
  exact not_lt_bot h'

end Firm

/-! ## Backwards ray field

The transport operator in this file has vector part `vec`, not twice
that. We flow backwards, normalizing for age to go at rate minus one
where it matters, with a cutoff to stay inside the layer at the back.
-/

variable (d) in
abbrev ray := d.beam.vec d.baseA

section

variable (d)

def speed (x : Sp) := fderiv ℝ d.beam.age x (d.ray x)
def throttle (x : Sp) := Real.smoothTransition (d.h x + 1)
def load (x : Sp) := d.throttle x / d.speed x
def backward (x : Sp) := -(d.load x) • d.ray x

def tube := {x | x ∈ closure d.active ∧ d.beam.ρ x ≤ 7}

def lane := {x | x ∈ d.active ∧ d.beam.ρ x < 7}

theorem lane_tube : d.lane ⊆ d.tube :=
  fun _ h => ⟨subset_closure h.1, h.2.le⟩

end

namespace Firm

variable (hd : d.Firm q b)
include hd

theorem ray_periodic : Function.Periodic d.ray d.jump := fun x => by
  have h : grad d.beam.φ (x + d.jump) = grad d.beam.φ x := by
    funext i
    rw [grad, grad, pd, ← fderiv_comp_add_right, funext hd.rays.per_φ]; rfl
  unfold ray Beam.vec
  rw [h, baseA, Function.comp_apply, jump_periodic hd.base_per]
  rfl

theorem load_periodic : Function.Periodic d.load d.jump := fun x => by
  unfold load throttle speed
  rw [← fderiv_comp_add_right, funext hd.rays.per_age, hd.echo, hd.ray_periodic]

theorem backward_periodic : Function.Periodic d.backward d.jump := fun x => by
  unfold backward
  rw [hd.load_periodic, hd.ray_periodic]

theorem ray_cd {k : ℕ} (hk : k < q) {x} (hx : x ∈ closure d.active) :
    ContDiffAt ℝ k d.ray x :=
  (Reduced.psym_cd (hd.cd_base hk x) (hd.good hx)).matrix_mulVec
    ((hd.rays.cd_φ x hx).grad (by exact_mod_cast hk))

theorem optical {x} (hx : x ∈ d.tube) :
    d.beam.Optical d.baseA x :=
  hd.rays.rays _ hx.1 (hx.2.trans_lt (by norm_num))

theorem speed_ne {x} (hx : x ∈ d.tube) : d.speed x ≠ 0 :=
  right_ne_zero_of_mul (hd.optical hx).flight.ne'

theorem load_cd {k : ℕ} (hk : k < q) {x} (hx : x ∈ d.tube) :
    ContDiffAt ℝ k d.load x := by
  refine ContDiffAt.div ?_
    (((hd.rays.cd_age _ hx.1).fderiv_right ?_).clm_apply (hd.ray_cd hk hx.1))
    (hd.speed_ne hx)
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      ((hd.cd_height.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiffAt_const)
  · exact_mod_cast hk

theorem backward_cd {k : ℕ} (hk : k < q) {x} (hx : x ∈ d.tube) :
    ContDiffAt ℝ k d.backward x :=
  (hd.load_cd hk hx).neg.smul (hd.ray_cd hk hx.1)

theorem tube_closed : IsClosed d.tube :=
  ContinuousOn.preimage_isClosed_of_isClosed
    (fun x hx => (hd.rays.cd_ρ x hx).continuousAt.continuousWithinAt)
    isClosed_closure isClosed_Iic

theorem tube_folds : Folds d.tube d.jump := by
  apply hd.folds (fun _ h => h.1) hd.tube_closed
  intro x
  change (_ ∈ closure _ ∧ _) ↔ (_ ∈ closure _ ∧ _)
  rw [hd.jump_closure, hd.rays.per_ρ]

theorem jump_lane (x) : x + d.jump ∈ d.lane ↔ x ∈ d.lane := by
  change (_ ∈ d.active ∧ _) ↔ (_ ∈ d.active ∧ _)
  rw [hd.jump_active, hd.rays.per_ρ]

theorem lane_open : IsOpen d.lane := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (hd.open_active.eventually_mem hx.1).and
    ((hd.rays.cd_ρ x (subset_closure hx.1)).continuousAt.eventually (gt_mem_nhds hx.2))

theorem null_ray {x} (hx : x ∈ d.tube) : bil (met d.u x) (d.ray x) (d.ray x) = 0 := by
  let k := grad d.beam.φ x
  have h : k ⬝ᵥ d.ray x = 0 := by
    rw [← (hd.optical hx).null]
    change k ⬝ᵥ d.baseA x *ᵥ k = symb _ k
    simp only [Matrix.mulVec, dotProduct, symb, boxJet, Finset.mul_sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have hm := Reduced.sliced_decode _ |>.mpr (hd.good hx.1)
  generalize he : d.ray x = v at *
  have e : v = Reduced.psym (d.u.uncurry x) *ᵥ k := he.symm
  rw [bil, dotProduct_comm]
  nth_rw 1 [e]
  unfold met
  rw [Reduced.psym_decode, Matrix.smul_mulVec, Matrix.mulVec_smul,
    mv_inv hm.det_ne, smul_dotProduct, h, smul_zero]

theorem inward {x} (hx : x ∈ d.tube) (ht : 0 < d.throttle x) {g : Scalar}
    (hp : (Cone.ofSlice (met d.u x)).temporal (grad g x)) :
    fderiv ℝ g x (d.backward x) < 0 := by
  have hs : Sliced (met d.u x) := (Reduced.sliced_decode _).mpr (hd.good hx.1)
  have hv : 0 < (d.load x • d.ray x) 0 := by
    rw [Pi.smul_apply, smul_eq_mul, load, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_pos ht (div_pos_iff.mpr (mul_pos_iff.mp (hd.optical hx).flight))
  rw [backward, neg_smul, map_neg, neg_lt_zero, ← grad_dot]
  refine hp _ (hs.causal_iff.mpr ⟨?_, hv.le⟩) (fun h => ?_)
  · simp only [bil_smul_left, bil_smul_right, hd.null_ray hx, mul_zero, le_rfl]
  · rw [h] at hv
    exact lt_irrefl _ hv

end Firm

/-! ## Invariance -/

private theorem ahead {f : ℝ → ℝ} {v t} (h : HasDerivAt f v t) (hv : v < 0) :
    ∀ᶠ s in 𝓝[>] t, f s < f t := by
  filter_upwards [nhdsGT_le_nhdsNE _ (h.tendsto_slope.eventually (gt_mem_nhds hv)),
    self_mem_nhdsWithin] with s hs ht
  change slope f t s < 0 at hs
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr (show t < s from ht)), zero_mul, sub_neg] at hs
  exact hs

private theorem forbid {f : ℝ → ℝ} {s t v} (hst : s < t) (h : HasDerivAt f v t) (hv : v < 0)
    (hle : ∀ r ∈ Icc s t, f r ≤ f t) : False := by
  have hl : ∀ᶠ r in 𝓝[<] t, slope f t r < 0 :=
    nhdsLT_le_nhdsNE _ (h.tendsto_slope.eventually (gt_mem_nhds hv))
  obtain ⟨r, h', hm⟩ := (hl.and (eventually_mem_set.mpr (Icc_mem_nhdsLT hst))).exists
  rw [slope_def_field] at h'
  exact not_le.mpr h' (div_nonneg_of_nonpos
    (sub_nonpos.mpr (hle r hm)) (sub_nonpos.mpr hm.2))

private theorem increment (f : ℝ → ℝ) {s t v} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, HasDerivAt f v r) :
    f t - f s = v * (t - s) := by
  obtain rfl|hlt := hst.eq_or_lt
  · simp
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => v) hlt
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => h _ (Ioo_subset_Icc_self hx))
  exact (eq_div_iff (sub_pos.mpr hlt).ne').mp he |>.symm

namespace Firm
variable (hd : d.Firm q b)
include hd

theorem one_lt : 1 < q := lt_of_lt_of_le (by decide) hd.large
theorem q_ne : (q : ℕ∞ω) ≠ 0 := by
  exact_mod_cast (zero_lt_one.trans hd.one_lt).ne'

variable {s t : ℝ} {y : ℝ → Sp}

theorem locked (hst : s ≤ t)
    (dy : ∀ r ∈ Icc s t, HasDerivAt y (d.backward (y r)) r)
    (mem : ∀ r ∈ Icc s t, y r ∈ closure d.active ∧ d.beam.ρ (y r) < 8) :
    d.beam.ρ (y t) = d.beam.ρ (y s) := by
  have e := increment (d.beam.ρ ∘ y) (v := 0) hst fun r hr => by
    obtain ⟨hm, hl⟩ := mem r hr
    have h := ((hd.rays.cd_ρ _ hm).differentiableAt hd.q_ne).hasFDerivAt.comp_hasDerivAt r
      (dy r hr)
    rw [backward, map_smul, ray,
      (hd.rays.rays _ hm hl).lock, smul_zero] at h
    exact h
  rw [zero_mul] at e
  exact sub_eq_zero.mp e

theorem coast {t} (dy : HasDerivAt y (d.backward (y t)) t) (ht : y t ∈ d.tube)
    (ha : 0 < d.throttle (y t)) (he : rad (sp (y t)) = d.R) :
    ∃ v < 0, HasDerivAt ((rad ∘ sp) ∘ y) v t := by
  refine ⟨_, hd.inward ht ha (hd.outflow.1 _ he),
    HasFDerivAt.comp_hasDerivAt t (DifferentiableAt.hasFDerivAt ?_) dy⟩
  have hn : sp (y t) ≠ 0 := by
    intro hz
    rw [hz, rad_zero] at he
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.05) hd.radius.1).ne he
  exact (differentiableAt_rad hn).comp _ (txCLE 3).symm.differentiableAt.snd

theorem high_of_throttle {x} (ha : 0 < d.throttle x) : -d.depth < d.h x := by
  by_contra! he
  exact ha.ne' (Real.smoothTransition.zero_of_nonpos (by linarith [hd.deep]))

theorem drift (hst : s ≤ t)
    (dy : ∀ r ∈ Icc s t, HasDerivAt y (d.backward (y r)) r)
    (hs : y s ∈ d.tube)
    (stable : (∀ r ∈ Icc s t, y r = y s) ∨ (∀ r ∈ Icc s t, 0 < d.throttle (y r))) :
    y t ∈ d.tube ∧ (y s ∈ d.lane → y t ∈ d.lane) := by
  have ht := right_mem_Icc.mpr hst
  obtain h|ha := stable
  · rw [h t ht]
    exact ⟨hs, id⟩
  have hc : ContinuousOn y (Icc s t) :=
    fun _ hr => (dy _ hr).continuousAt.continuousWithinAt
  have mem : Icc s t ⊆ y ⁻¹' d.tube := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hs ?_
    · rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc hd.tube_closed
    rintro r ⟨hm, hr⟩
    change y r ∈ d.tube at hm
    have hrt := Ico_subset_Icc_self hr
    have hy := (dy r hrt).continuousAt
    have low := hm.2.trans_lt (by norm_num : (7 : ℝ) < 8)
    have outer : ∀ᶠ u in 𝓝[>] r, rad (sp (y u)) < d.R := by
      obtain h|h := (rad_le hm.1).lt_or_eq
      · exact hy.continuousWithinAt.eventually (d.open_field.mem_nhds h)
      obtain ⟨_, hv, hd⟩ := hd.coast (dy r hrt) hm (ha r hrt) h
      rw [← h]
      exact ahead hd hv
    have local' : ∀ᶠ u in 𝓝[>] r,
        u ∈ Icc s t ∧ y u ∈ closure d.active ∧ d.beam.ρ (y u) < 8 := by
      filter_upwards [Icc_mem_nhdsGT hr.2, outer, hy.continuousWithinAt.eventually
        ((hd.rays.cd_ρ _ hm.1).continuousAt.eventually (gt_mem_nhds low))] with u hu ho hl
      have hut := Icc_subset_Icc_left hr.1 hu
      exact ⟨hut, subset_closure ⟨ho, hd.high_of_throttle (ha u hut)⟩, hl⟩
    obtain ⟨v, hv, hlocal⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp local'
    filter_upwards [Ioc_mem_nhdsGT hv] with u hu
    obtain ⟨hut, hmu, _⟩ := hlocal hu
    refine ⟨hmu, le_trans (hd.locked hu.1.le
      (fun _ h => dy _ (Icc_subset_Icc hr.1 hut.2 h)) ?_).le hm.2⟩
    intro w hw
    obtain h|h := hw.1.eq_or_lt
    · exact h ▸ And.intro hm.1 low
    · exact (hlocal ⟨h, hw.2.trans hu.2⟩).2
  have hmem : ∀ r ∈ Icc s t, y r ∈ d.tube := fun _ h => mem h
  refine ⟨mem ht, fun hl => ?_⟩
  have lock := hd.locked hst dy fun r hr =>
    ⟨(hmem r hr).1, (hmem r hr).2.trans_lt (by norm_num)⟩
  refine ⟨⟨?_, hd.high_of_throttle (ha _ ht)⟩, lock.trans_lt hl.2⟩
  obtain h|h := hst.eq_or_lt
  · exact h ▸ hl.1.1
  refine (rad_le (hmem _ ht).1).lt_of_ne fun he => ?_
  obtain ⟨_, hv, hc⟩ := hd.coast (dy _ ht) (mem ht) (ha _ ht) he
  exact forbid h hc hv fun _ hr => (rad_le (hmem _ hr).1).trans_eq he.symm

/-- Backwards, the strict shadow is invariant. -/
theorem darkens (hst : s ≤ t)
    (dy : ∀ r ∈ Icc s t, HasDerivAt y (d.backward (y r)) r)
    (mem : ∀ r ∈ Icc s t, y r ∈ d.lane)
    (hs : d.h (y s) < 0) : d.h (y t) < 0 := by
  have hc : ContinuousOn (d.h ∘ y) (Icc s t) :=
    hd.cd_height.continuous.comp_continuousOn
      fun _ hr => (dy _ hr).continuousAt.continuousWithinAt
  -- A strictly negative barrier
  obtain ⟨a, ha, h0⟩ := exists_between (max_lt hs (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨hs', hmin⟩ := max_lt_iff.mp ha
  suffices Icc s t ⊆ (d.h ∘ y) ⁻¹' Iic a from (this (right_mem_Icc.mpr hst)).trans_lt h0
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hs'.le ?_
  · rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  rintro r ⟨hle, hr⟩
  have hrt := Ico_subset_Icc_self hr
  have hd' := (hd.cd_height.differentiable (by decide) (y r)).hasFDerivAt.comp_hasDerivAt r
    (dy _ hrt)
  obtain h|h := (show (d.h ∘ y) r ≤ a from hle).lt_or_eq
  · exact hd'.continuousAt.continuousWithinAt (Iic_mem_nhds h)
  subst a
  change -1 < d.h (y r) at hmin
  change d.h (y r) < 0 at h0
  have hv := hd.inward (d.lane_tube (mem _ hrt))
    (Real.smoothTransition.pos_of_pos (by linarith))
    (hd.outflow.2 _ (mem _ hrt).1.1 (abs_le.mpr ⟨hmin.le, by linarith⟩))
  exact (ahead hd' hv).mono fun _ h => h.le

end Firm

/-- Looking back further than this suffices. -/
def wait (d : Deck) : ℝ :=
  Classical.epsilon fun T => 0 < T ∧
    ∀ x ∈ d.active, ∀ y ∈ d.active, d.beam.age x - d.beam.age y < T

theorem Firm.wait_spec (hd : d.Firm q b) : 0 < d.wait ∧
    ∀ x ∈ d.active, ∀ y ∈ d.active, d.beam.age x - d.beam.age y < d.wait := by
  have him := hd.folds_active.image hd.rays.per_age fun x hx =>
    (hd.rays.cd_age x hx).continuousAt.continuousWithinAt
  obtain ⟨a, ha⟩ := him.bddBelow
  obtain ⟨b, hb⟩ := him.bddAbove
  obtain ⟨T, h⟩ := exists_gt (max 0 (b - a))
  apply Classical.epsilon_spec (p := fun T => 0 < T ∧
    ∀ x ∈ d.active, ∀ y ∈ d.active, d.beam.age x - d.beam.age y < T)
  exact ⟨T, (max_lt_iff.mp h).1, fun _ hx _ hy =>
    (sub_le_sub (hb (mem_image_of_mem _ (subset_closure hx)))
      (ha (mem_image_of_mem _ (subset_closure hy)))).trans_lt (max_lt_iff.mp h).2⟩

theorem Firm.wait_dark (hd : d.Firm q b) {t : ℝ} {y : ℝ → Sp}
    (dy : ∀ r, 0 ≤ r → HasDerivAt y (d.backward (y r)) r)
    (mem : ∀ r, 0 ≤ r → y r ∈ d.lane) (ht : d.wait ≤ t) :
    d.h (y t) < 0 := by
  by_contra h
  have hi r (hr : r ∈ Icc 0 t) : 0 ≤ d.h (y r) :=
    le_of_not_gt fun h' => h (hd.darkens hr.2 (fun _ z => dy _ (hr.1.trans z.1))
      (fun _ z => mem _ (hr.1.trans z.1)) h')
  have ht' := hd.wait_spec.1.le.trans ht
  have e := increment (d.beam.age ∘ y) (v := -1) ht' fun r hr => by
    have hm := d.lane_tube (mem r hr.1)
    have hall := ((hd.rays.cd_age _ hm.1).differentiableAt hd.q_ne).hasFDerivAt.comp_hasDerivAt r
      (dy _ hr.1)
    have one : d.throttle (y r) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hi r hr])
    rw [backward, load, one, map_smul, ← speed, smul_eq_mul,
      neg_mul, div_mul_cancel₀ _ (hd.speed_ne hm)] at hall
    exact hall
  have hl := hd.wait_spec.2 _ (mem 0 le_rfl).1 _ (mem _ ht').1
  simp only [Function.comp_apply] at e
  linarith

/-! ## The lifted ODE

We use the maximal evolution on a C¹ locus. Its propagator component
maps **back to** the initial fiber; thus if the ODE runs backwards,
the propagator goes forwards along the ray. We start at the identity
propagator.

For global existence in the tube we combine uniform short existence,
covariance (including a flow-composition rule), and invariance.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable (d) (B : Sp → (E →L[ℝ] E))

def wind (x : Sp) : Sp × (E →L[ℝ] E) :=
  (d.backward x, -(d.load x) • B x)

def liftWind (p : ℝ × Sp × (E →L[ℝ] E)) : Sp × (E →L[ℝ] E) :=
  let w := d.wind B p.2.1
  (w.1, p.2.2 * w.2)

def retro : Evolution (Sp × (E →L[ℝ] E)) :=
  ode {p | ContDiffAt ℝ 1 (d.wind B) p.2.1} (d.liftWind B)

def past (x : Sp) : ℝ → Sp × (E →L[ℝ] E) :=
  (d.retro B).flow 0 (x, 1)

theorem past_zero (x) : d.past B x 0 = (x, 1) :=
  (d.retro B).flow_self ..

end

structure Fair (d : Deck) (B : Sp → (E →L[ℝ] E)) (k : ℕ) : Prop where
  firm : ∃ q b, d.Firm q b ∧ k < q
  pos : 0 < k
  periodic : Function.Periodic B d.jump
  cd : ∀ x ∈ d.tube, ContDiffAt ℝ k B x

variable {B : Sp → (E →L[ℝ] E)} {k : ℕ}

private theorem liftWind_cd {l : ℕ∞ω} {p : ℝ × Sp × (E →L[ℝ] E)}
    (h : ContDiffAt ℝ l (d.wind B) p.2.1) : ContDiffAt ℝ l (d.liftWind B) p := by
  have h' := h.comp p contDiffAt_snd.fst
  exact h'.fst.prodMk (contDiffAt_snd.snd.mul h'.snd)

theorem retro_good [CompleteSpace E] (d : Deck) (B : Sp → (E →L[ℝ] E)) : (d.retro B).Good := by
  apply ode_good_of_contDiffOn
  · apply (isOpen_iff_mem_nhds).mpr
    intro p h
    change ContDiffAt ℝ 1 (d.wind B) p.2.1 at h
    have hc : ContinuousAt (fun q => q.2.1) p := continuousAt_snd.fst
    exact hc (h.eventually (by decide))
  · intro p h
    change ContDiffAt ℝ 1 (d.wind B) p.2.1 at h
    exact (liftWind_cd (p := p) h).contDiffWithinAt

namespace Fair

variable (h : d.Fair B k)
include h

theorem wind_per : Function.Periodic (d.wind B) d.jump := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  intro x
  rw [wind, wind, h.periodic, hd.backward_periodic, hd.load_periodic]

theorem wind_cd {x} (hx : x ∈ d.tube) : ContDiffAt ℝ k (d.wind B) x := by
  obtain ⟨_, _, hd, hk⟩ := h.firm
  exact (hd.backward_cd hk hx).prodMk ((hd.load_cd hk hx).neg.smul (h.cd _ hx))

theorem k_one : (1 : ℕ∞ω) ≤ k := by exact_mod_cast h.pos

variable [CompleteSpace E] {x : Sp} {s t : ℝ}
omit h in
theorem moves (hl : (d.retro B).Lives 0 (x, 1) t) :
    HasDerivAt (fun s => (d.past B x s).1) (d.backward (d.past B x t).1) t ∧
    HasDerivAt (fun s => (d.past B x s).2)
      ((d.past B x t).2 * (d.wind B (d.past B x t).1).2) t := by
  have hall := Evolution.Good.hasDerivAt (d.retro_good B) hl
  exact ⟨(ContinuousLinearMap.fst ℝ Sp (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hall,
    (ContinuousLinearMap.snd ℝ Sp (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hall⟩

theorem carry (hl : (d.retro B).Lives 0 (x, 1) t) (s) (m : ℤ) (M : E →L[ℝ] E) :
    (d.retro B).Lives s (x + m • d.jump, M) (s+t) ∧
    (d.retro B).flow s (x + m • d.jump, M) (s+t) =
      ((d.past B x t).1 + m • d.jump, M * (d.past B x t).2) := by
  let z (r : ℝ) := ((d.past B x (r-s)).1 + m • d.jump, M * (d.past B x (r-s)).2)
  have per := h.wind_per.zsmul m
  have hg := d.retro_good B
  have hz : (d.retro B).Sol z (uIcc s (s+t)) := by
    intro r hr
    have hu := (show Monotone (· - s) from fun _ _ h => sub_le_sub_right h _).mapsTo_uIcc hr
    rw [sub_self, add_sub_cancel_left] at hu
    have lr := hg.uIcc_life hl hu
    let y := d.past B x (r-s)
    constructor
    · change ContDiffAt ℝ 1 (d.wind B) (y.1 + m • d.jump)
      rw [← funext per.sub_eq]
      refine ContDiffAt.comp (g := d.wind B) (f := (· - m • d.jump)) _ ?_
        (contDiffAt_id.sub contDiffAt_const)
      rw [add_sub_cancel_right]
      exact hg.finish lr
    · apply HasDerivAt.hasDerivWithinAt
      change HasDerivAt z
        (((d.wind B (y.1 + m • d.jump)).1,
          M * y.2 * (d.wind B (y.1 + m • d.jump)).2)) r
      rw [per, mul_assoc]
      obtain ⟨ha, hb⟩ := moves lr
      have ha := ha.scomp r ((hasDerivAt_id' r).sub_const s)
      have hb := hb.scomp r ((hasDerivAt_id' r).sub_const s)
      rw [one_smul] at ha hb
      have hp := (ha.add_const (m • d.jump)).prodMk (hb.const_mul M)
      exact hp
  have e : z s = (x + m • d.jump, M) := by simp only [z, sub_self, past_zero, mul_one]
  refine ⟨⟨z, hz, e⟩, ?_⟩
  rw [← e, hg.eq_of_sol isPreconnected_uIcc hz left_mem_uIcc right_mem_uIcc]
  simp only [z, add_sub_cancel_left]

theorem jump_past (x : Sp) (t) :
    d.past B (x + d.jump) t = ((d.past B x t).1 + d.jump, (d.past B x t).2) := by
  by_cases hl : (d.retro B).Lives 0 (x, 1) t
  · simpa only [one_smul, zero_add, one_mul, past] using (h.carry hl 0 1 1).2
  have hl' : ¬(d.retro B).Lives 0 (x + d.jump, 1) t := fun h' => hl (by
    simpa only [neg_smul, one_smul, add_neg_cancel_right, zero_add]
      using (h.carry h' 0 (-1) 1).1)
  simp only [past, Evolution.flow, dite_eq_right hl, dite_eq_right hl']

theorem stays (ht : 0 ≤ t) (hx : x ∈ d.tube) (hl : (d.retro B).Lives 0 (x, 1) t) :
    (d.past B x t).1 ∈ d.tube ∧ (x ∈ d.lane → (d.past B x t).1 ∈ d.lane) := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have hg := d.retro_good B
  have life : Icc 0 t ⊆ (d.retro B).life 0 (x, 1) := (uIcc_of_le ht ▸ hg.uIcc_life hl)
  have init : (d.past B x 0).1 = x := by rw [past_zero]
  suffices (d.past B x t).1 ∈ d.tube ∧
      ((d.past B x 0).1 ∈ d.lane → (d.past B x t).1 ∈ d.lane) by rwa [init] at this
  refine hd.drift ht (fun _ hr => (moves (life hr)).1) (init.symm ▸ hx) ?_
  by_cases hn : ∀ r ∈ Icc 0 t, 0 < d.throttle (d.past B x r).1
  · exact .inr hn
  left
  push Not at hn
  obtain ⟨r, hr, hz⟩ := hn
  let z := d.past B x r
  have hz' : d.throttle z.1 = 0 := le_antisymm hz (Real.smoothTransition.nonneg _)
  have sol : (d.retro B).Sol (fun _ => z) (Icc 0 t) := by
    intro a _
    have he : d.liftWind B (a, z) = 0 := by
      simp [liftWind, wind, backward, load, hz']
    exact ⟨hg.finish (life hr), he.symm ▸ hasDerivWithinAt_const ..⟩
  have e := hg.unique isPreconnected_Icc (hg.mono (hg.sol_flow 0 (x, 1)) life) sol hr rfl
  exact fun _ hm => congrArg Prod.fst ((e hm).trans (e (left_mem_Icc.mpr ht)).symm)

theorem lives (hx : x ∈ d.tube) (ht : 0 ≤ t) : (d.retro B).Lives 0 (x, 1) t := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  obtain ⟨K, hc, hs, hk⟩ := hd.tube_folds
  have hg := d.retro_good B
  have init {y} (hy : y ∈ d.tube) : (d.retro B).Lives 0 (y, 1) 0 :=
    hg.lives_refl ((h.wind_cd hy).of_le h.k_one)
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ K, (d.retro B).Lives 0 (y, 1) s := by
    refine hc.eventually_forall_of_forall_eventually fun y hy => ?_
    have cont : ContinuousAt (fun p : ℝ × Sp =>
        ((0 : ℝ), (p.2, (1 : E →L[ℝ] E)), p.1)) (0, y) :=
      continuousAt_const.prodMk ((continuousAt_snd.prodMk continuousAt_const).prodMk
        continuousAt_fst)
    exact cont (hg.isOpen_flowSet.mem_nhds (init (hs hy)))
  obtain ⟨δ, hδ, step⟩ := (frequently_gt_nhds 0 |>.and_eventually near).exists
  have iter (n : ℕ) : (d.retro B).Lives 0 (x, 1) (n*δ) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact init hx
    | succ n ih =>
      obtain ⟨m, hm⟩ := hk _ (h.stays (by positivity) hx ih).1
      rw [Nat.cast_succ, add_mul, one_mul]
      refine hg.lives_trans ih ?_
      have hh := (h.carry (step _ hm) (n*δ) (-m) (d.past B x (n*δ)).2).1
      rw [neg_smul, add_neg_cancel_right] at hh
      exact hh
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  exact hg.uIcc_life (iter n) (Icc_subset_uIcc ⟨ht, ((div_lt_iff₀ hδ).mp hn).le⟩)

theorem maps (hx : x ∈ d.tube) (ht : 0 ≤ t) : (d.past B x t).1 ∈ d.tube :=
  (h.stays ht hx (h.lives hx ht)).1

theorem lane (hx : x ∈ d.lane) (ht : 0 ≤ t) : (d.past B x t).1 ∈ d.lane :=
  (h.stays ht (d.lane_tube hx) (h.lives (d.lane_tube hx) ht)).2 hx

theorem semigroup (hx : x ∈ d.tube) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d.past B x (s+t) =
    ((d.past B (d.past B x s).1 t).1, (d.past B x s).2 * (d.past B (d.past B x s).1 t).2) := by
  have eq := (h.carry (h.lives (h.maps hx hs) ht) s 0 (d.past B x s).2).2
  simp only [zero_smul, add_zero, Prod.mk.eta] at eq
  exact ((d.retro_good B).flow_flow (h.lives hx hs) (h.lives hx (add_nonneg hs ht))).symm.trans eq

theorem cd_past (hx : x ∈ d.tube) (ht : 0 ≤ t) :
    ContDiffAt ℝ k (Function.uncurry (d.past B)) (x, t) := by
  have hcd := Evolution.Good.contDiffAt_flowMap (d.retro_good B) (h.lives hx ht)
    h.k_one (by simp) fun u hu => liftWind_cd (h.wind_cd (h.maps hx ((uIcc_of_le ht) ▸ hu).1))
  exact hcd.comp (x, t) (contDiffAt_const.prodMk ((contDiffAt_fst.prodMk contDiffAt_const).prodMk
    contDiffAt_snd))

theorem lock (hx : x ∈ d.tube) (ht : 0 ≤ t) :
    d.beam.ρ (d.past B x t).1 = d.beam.ρ x := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have l := hd.locked ht (fun _ hr => (moves (h.lives hx hr.1)).1)
    (fun _ hr => ⟨(h.maps hx hr.1).1, (h.maps hx hr.1).2.trans_lt (by norm_num)⟩)
  rwa [past_zero] at l

theorem dark (hx : x ∈ d.lane) (ht : d.wait ≤ t) : d.h (d.past B x t).1 < 0 := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  exact hd.wait_dark (fun _ hr => (moves (h.lives (d.lane_tube hx) hr)).1)
    (fun _ => h.lane hx) ht

theorem shade (hx : x ∈ d.lane) (ht : 0 ≤ t) (hs : d.h x < 0) :
    d.h (d.past B x t).1 < 0 := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  exact hd.darkens ht (fun _ hr => (moves (h.lives (d.lane_tube hx) hr.1)).1)
    (fun _ hr => h.lane hx hr.1) (by rw [past_zero]; exact hs)

end Fair

/-! ## Retarded solver -/

open MeasureTheory

def takeIntegral (a b : ℝ) : (ℝ → E) →ₗ[ℝ] E :=
  total (fun f => IntervalIntegrable f volume a b) (fun f => ∫ t in a..b, f t)

theorem takeIntegral_eq {a b : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume a b) :
    takeIntegral a b f = ∫ t in a..b, f t := by
  unfold takeIntegral
  refine total_eq ?_ ?_ hf
  · exact fun _ _ hx hy => ⟨hx.add hy, intervalIntegral.integral_add hx hy⟩
  · exact fun r x hx => ⟨hx.smul r, intervalIntegral.integral_smul r x⟩

section

variable (d) (B)

/-- A beam-width cutoff. -/
def shade (x : Sp) := Real.smoothTransition (13 - 2 * d.beam.ρ x)

def parcel (f : Pad → E) (z : Pad) (t : ℝ) : E :=
  (d.past B z.1 t).2 (d.load (d.past B z.1 t).1 • f ((d.past B z.1 t).1, z.2))

def pass : (Pad → E) →ₗ[ℝ] (Pad → E) where
  toFun f z := d.shade z.1 • takeIntegral 0 d.wait (d.parcel B f z)
  map_add' f g := by
    funext z
    have ha : d.parcel B (f + g) z = d.parcel B f z + d.parcel B g z := by
      funext t; simp only [Pi.add_apply, parcel, smul_add, map_add]
    simp only [ha, map_add, smul_add, Pi.add_apply]
  map_smul' r f := by
    funext z
    have ha : d.parcel B (r • f) z = r • d.parcel B f z := by
      funext t; simp only [Pi.smul_apply, parcel, smul_comm _ r, map_smul]
    simp only [ha, map_smul, Pi.smul_apply, RingHom.id_apply, smul_comm _ r]

end

variable {f : Pad → E}

theorem shade_on {x} (hx : d.beam.ρ x < 6) : d.shade x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem pass_off {z} (hz : 13 < 2 * d.beam.ρ z.1) : d.pass B f z = 0 := by
  have h : d.shade z.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  change d.shade z.1 • takeIntegral 0 d.wait (d.parcel B f z) = 0
  rw [h, zero_smul]

def row (d : Deck) := {x ∈ d.active | d.h x < 0}

def CDOne (d : Deck) (f : Pad → E) :=
  ∀ z ∈ padded d.active, ContDiffAt ℝ 1 f z

variable [CompleteSpace E]

namespace Fair

variable (h : d.Fair B k)
include h

theorem parcel_cd (hf : d.CDOne f) {z : Pad} (hx : z.1 ∈ d.lane) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ 1 (d.parcel B f z) t := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have pf : ContDiffAt ℝ 1 (d.past B z.1) t :=
    ((h.cd_past (d.lane_tube hx) ht).of_le h.k_one).comp t
      (contDiffAt_const.prodMk contDiffAt_id)
  have hm := h.lane hx ht
  have load := hd.load_cd hd.one_lt (d.lane_tube hm)
  rw [Nat.cast_one] at load
  exact pf.snd.clm_apply ((load.comp t pf.fst).smul
    ((hf ((d.past B z.1 t).1, z.2) hm.1).comp t (pf.fst.prodMk contDiffAt_const)))

omit [CompleteSpace E] in
theorem later {t} (ht : t ∈ uIcc 0 d.wait) : 0 ≤ t := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  rw [uIcc_of_le hd.wait_spec.1.le] at ht
  exact ht.1

theorem parcel_ii (hf : d.CDOne f) {z : Pad} (hx : z.1 ∈ d.lane) :
    IntervalIntegrable (d.parcel B f z) volume 0 d.wait :=
  (show ContinuousOn _ _ from fun _ ht =>
    (h.parcel_cd hf hx (h.later ht)).continuousAt.continuousWithinAt).intervalIntegrable

theorem pass_eq (hf : d.CDOne f) {z : Pad} (hx : z.1 ∈ d.lane) :
    d.pass B f z = d.shade z.1 • ∫ t in 0..d.wait, d.parcel B f z t := by
  rw [← takeIntegral_eq (h.parcel_ii hf hx)]; rfl

theorem pass_zero (hf : d.CDOne f) {z : Pad} (hx : z.1 ∈ d.active)
    (hz : z.1 ∈ d.lane → ∀ t, 0 ≤ t → f ((d.past B z.1 t).1, z.2) = 0) :
    d.pass B f z = 0 := by
  rcases lt_or_ge (d.beam.ρ z.1) 7 with hl|hl
  · rw [h.pass_eq hf ⟨hx, hl⟩, intervalIntegral.integral_congr (g := fun _ => 0) ?_,
      intervalIntegral.integral_zero, smul_zero]
    intro t ht
    rw [parcel, hz ⟨hx, hl⟩ t (h.later ht), smul_zero, map_zero]
  · exact pass_off (by linarith)

theorem row_zero (hf : d.CDOne f) (hz : EqOn f 0 (padded d.row)) :
    EqOn (d.pass B f) 0 (padded d.row) := by
  intro z hx
  exact h.pass_zero hf hx.1 fun hl _ ht =>
    hz ⟨(h.lane hl ht).1, h.shade hl ht hx.2⟩

theorem angle_period (hf : d.CDOne f) {r}
    (hp : ∀ x ∈ d.active, Function.Periodic (fun t => f (x, t)) r) :
    ∀ x ∈ d.active, Function.Periodic (fun t => d.pass B f (x, t)) r := by
  intro x hx t
  rcases lt_or_ge (d.beam.ρ x) 7 with hl|hl
  · dsimp only
    rw [h.pass_eq hf (z := (x, t+r)) ⟨hx, hl⟩, h.pass_eq hf (z := (x, t)) ⟨hx, hl⟩]
    apply congrArg (d.shade x • ·)
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [parcel]
    have he := hp _ (h.lane ⟨hx, hl⟩ (h.later hs)).1 t
    dsimp only at he
    rw [he]
  · have hall (y) : d.pass B f (x, y) = 0 := pass_off (show 13 < 2 * d.beam.ρ x by linarith)
    exact (hall _).trans (hall _).symm

theorem support (hf : d.CDOne f) (hs : ∀ x ∈ d.active, 1 < d.beam.ρ x → ∀ t, f (x, t) = 0) :
    ∀ x ∈ d.active, 1 < d.beam.ρ x → ∀ t, d.pass B f (x, t) = 0 := fun _ hx hρ _ =>
  h.pass_zero hf hx fun hl _ ht =>
    hs _ (h.lane hl ht).1 (hρ.trans_eq (h.lock (d.lane_tube hl) ht).symm) _

theorem echo (hf : d.CDOne f) (hp : Shifts (padded d.active) (d.jump, 0) f) :
    Shifts (padded d.active) (d.jump, 0) (d.pass B f) := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  intro z hx
  have rho : d.beam.ρ (z + (d.jump, 0)).1 = d.beam.ρ z.1 := hd.rays.per_ρ _
  rcases lt_or_ge (d.beam.ρ z.1) 7 with hl|hl
  · have hx' : (z + (d.jump, 0)).1 ∈ d.lane := (hd.jump_lane _).mpr ⟨hx, hl⟩
    rw [h.pass_eq hf hx', h.pass_eq hf ⟨hx, hl⟩]
    unfold Deck.shade
    rw [rho]
    refine congrArg _ (intervalIntegral.integral_congr fun s hs => ?_)
    simp only [parcel, Prod.fst_add, Prod.snd_add, h.jump_past]
    have he := hp ((d.past B z.1 s).1, z.2) (h.lane ⟨hx, hl⟩ (h.later hs)).1
    rw [Prod.mk_add_mk] at he
    rw [he, hd.load_periodic]
  · rw [pass_off (by rw [rho]; linarith), pass_off (by linarith)]

theorem translate (hf : d.CDOne f) {z : Pad} (hz : z.1 ∈ d.beam.core d.active)
    {s : ℝ} (hs : 0 ≤ s) :
    (d.past B z.1 s).2 (d.pass B f ((d.past B z.1 s).1, z.2)) =
      ∫ t in s..(s+d.wait), d.parcel B f z t := by
  have hx : z.1 ∈ d.lane := ⟨hz.1, hz.2.trans (by norm_num)⟩
  have hh : ((d.past B z.1 s).1, z.2).1 ∈ d.lane := h.lane hx hs
  have low := (h.lock (d.lane_tube hx) hs).trans_lt hz.2
  rw [h.pass_eq hf hh, shade_on low, one_smul,
    ← (d.past B z.1 s).2.intervalIntegral_comp_comm (h.parcel_ii hf hh)]
  have tr := intervalIntegral.integral_comp_add_left (a := 0) (b := d.wait) (d.parcel B f z) s
  rw [add_zero] at tr
  rw [← tr]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [parcel, parcel, h.semigroup (d.lane_tube hx) hs (h.later ht)]
  rfl

omit h in
private theorem slide {g : ℝ → E} {a : ℝ} (hii : IntervalIntegrable g volume 0 a)
    (hc : ContDiffAt ℝ 1 g 0) (he : ContDiffAt ℝ 1 g a) :
    HasDerivAt (fun s => ∫ t in s..(s+a), g t) (g a - g 0) 0 := by
  have hm (r) (hr : ContDiffAt ℝ 1 g r) : StronglyMeasurableAtFilter g (𝓝 r) volume := by
    obtain ⟨_, hs, ho, hx⟩ := mem_nhds_iff.mp (hr.eventually (by decide))
    exact ContinuousAt.stronglyMeasurableAtFilter ho (fun y hy =>
      (show ContDiffAt ℝ 1 g y from hs hy).continuousAt) _ hx
  have hd := intervalIntegral.integral_hasFDerivAt hii (hm 0 hc) (hm a he)
    hc.continuousAt he.continuousAt
  have hp := (hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_id' 0).add_const a)
  nth_rw 1 [show ((0 : ℝ), a) = (0, 0+a) by rw [zero_add]] at hd
  have q := hd.comp_hasDerivAt (f := _) 0 hp
  change HasDerivAt _ ((1 : ℝ) • g a - (1 : ℝ) • g 0) 0 at q
  rw [one_smul, one_smul] at q
  exact q

theorem solves (hf : d.CDOne f) (h0 : EqOn f 0 (padded d.row))
    {z : Pad} (hz : z.1 ∈ d.beam.core d.active)
    (diff : DifferentiableAt ℝ (d.pass B f) z) :
    fderiv ℝ (d.pass B f) z (d.ray z.1, 0) + B z.1 (d.pass B f z) = f z := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have hx : z.1 ∈ d.lane := ⟨hz.1, hz.2.trans (by norm_num)⟩
  by_cases hr : d.h z.1 < 0
  · have hm : z ∈ padded d.row := ⟨hz.1, hr⟩
    have ho : IsOpen d.row := hd.open_active.inter
      (isOpen_lt hd.cd_height.continuous continuous_const)
    have he := (h.row_zero hf h0).eventuallyEq_of_mem
      ((ho.preimage continuous_fst).mem_nhds hm)
    rw [he.fderiv_eq, he.eq_of_nhds, h0 hm]
    simp
  have hw := hd.wait_spec.1.le
  have rhs := slide (h.parcel_ii hf hx) (h.parcel_cd hf hx le_rfl) (h.parcel_cd hf hx hw)
  have endz : d.parcel B f z d.wait = 0 := by
    have hm : ((d.past B z.1 d.wait).1, z.2) ∈ padded d.row :=
      ⟨(h.lane hx hw).1, h.dark hx le_rfl⟩
    rw [parcel, h0 hm]
    rw [Pi.zero_apply, smul_zero, map_zero]
  rw [endz, parcel, past_zero] at rhs
  obtain ⟨ha, hb⟩ := moves (h.lives (d.lane_tube hx) le_rfl)
  rw [past_zero] at ha hb
  have dz := ha.prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have hdiff : HasFDerivAt (d.pass B f) (fderiv ℝ (d.pass B f) z)
      ((d.past B z.1 0).1, z.2) := by
    rw [past_zero]
    exact diff.hasFDerivAt
  have lhs := hb.clm_apply (hdiff.comp_hasDerivAt 0 dz)
  simp only [one_mul, Function.comp_apply, past_zero, Prod.mk.eta] at lhs
  have e := (uniqueDiffOn_Ici 0 _ self_mem_Ici).eq_deriv _ lhs.hasDerivWithinAt
    (rhs.hasDerivWithinAt.congr (fun _ => h.translate hf hz) (h.translate hf hz le_rfl))
  change (-(d.load z.1)) • B z.1 (d.pass B f z) +
      fderiv ℝ (d.pass B f) z (d.backward z.1, 0) = 0 - d.load z.1 • f z at e
  have ew : (d.backward z.1, (0 : ℝ)) = -(d.load z.1) • (d.ray z.1, 0) :=
    Prod.ext rfl (smul_zero _).symm
  rw [ew, map_smul, add_comm, ← smul_add, zero_sub, ← neg_smul] at e
  have nth : 0 < d.throttle z.1 :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have nl : d.load z.1 ≠ 0 := div_ne_zero nth.ne' (hd.speed_ne (d.lane_tube hx))
  exact smul_right_injective E (neg_ne_zero.mpr nl) e

/-! ## Bounds

No size incurred besides the source size; for this fixed-flow operator
we don't even need derivative loss. For the flow displacement we use
compactness after accounting for period shifts.
-/

variable {n : ℕ} {a : Hy ℝ}

theorem past_bound (hn : n ≤ k) :
    JB (d.tube ×ˢ Icc 0 d.wait) n 1
      (fun p => ((d.past B p.1 p.2).1 - p.1, (d.past B p.1 p.2).2)) := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  apply (hd.tube_folds.prod isCompact_Icc).bound
  · intro p
    simp only [Prod.fst_add, Prod.snd_add, add_zero, h.jump_past, add_sub_add_right_eq_sub]
  · intro p hp
    have c := (h.cd_past hp.1 hp.2.1).of_le (show (n : ℕ∞ω) ≤ k by exact_mod_cast hn)
    exact (c.fst.sub contDiffAt_fst).prodMk c.snd

theorem parcel_bound (hn : n ≤ k) {f : Hy (Pad → E)} (hf : JB (padded d.active) n a f) :
    JB (padded d.lane ×ˢ Icc 0 d.wait) n a (Function.uncurry (d.parcel B f)) := by
  obtain ⟨_, _, hd, hk⟩ := h.firm
  intro p hp
  let I := ContinuousLinearMap.id ℝ (Pad × ℝ)
  have hpj : AtCost n 1 (fun z => z - p) p := by
    refine (JetAt.of_hasFDerivAt (k := n) (JetAt.const (c := I) (.const _)) ?_ ?_).of_le
      (.of_forall (Nat.le_succ _))
    · simp only [sub_self, norm_zero]; exact .zero
    · exact .of_forall (Eventually.of_forall fun _ => I.hasFDerivAt.sub_const _)
  let y (z : Pad × ℝ) := (d.past B z.1.1 z.2).1
  have hc := JetAt.comp_centered (x := p) (f := fun z : Pad × ℝ => (z.1.1, z.2))
    (h.past_bound hn _ (hp.mono fun hm => ⟨d.lane_tube hm.1, hm.2⟩))
    (hpj.fst.fst.prodMk hpj.snd) (.const _)
  have hyd : AtCost n 1 (fun z => y z - y p) p := by
    refine ((hc.fst.sub (JetAt.const hc.fst.val)).add hpj.fst.fst).congr
      (.of_forall (Eventually.of_forall fun z => ?_))
    change y z - y p = y z - z.1.1 - (y p - p.1.1) + (z.1.1 - p.1.1)
    abel
  have hy : Ev (y p ∈ d.lane) := hp.mono fun hm => h.lane hm.1 hm.2.1
  have load := hd.tube_folds.bound hd.load_periodic (fun _ => hd.load_cd (hn.trans_lt hk))
  have ld := JetAt.comp_centered (x := p) (f := y)
    (load _ (hy.mono fun h => d.lane_tube h)) hyd (.const _)
  have fy := JetAt.comp_centered (x := p) (f := fun z : Pad × ℝ => (y z, z.1.2))
    (hf _ (hy.mono fun h => h.1)) (hyd.prodMk hpj.fst.snd) (.const _)
  exact (hc.snd.clm_apply (ld.smul fy (.const _)) (.const _)).mono (by ugrow [])

theorem pass_bound (npos : 0 < n) (hn : n ≤ k)
    {f : Hy (Pad → E)} (hf : JB (padded d.active) n a f) :
    JB (padded d.active) n a (d.pass B f) := by
  obtain ⟨q, _, hd, hk⟩ := h.firm
  have cutoff : JB (closure d.active) n 1 d.shade := by
    apply hd.folds_active.bound
    · intro x; unfold Deck.shade; rw [hd.rays.per_ρ]
    · intro x hx
      have low : (n : ℕ∞ω) ≤ q := by exact_mod_cast hn.trans hk.le
      exact Real.smoothTransition.contDiff.contDiffAt.comp x
        (contDiffAt_const.sub (contDiffAt_const.mul ((hd.rays.cd_ρ _ hx).of_le low)))
  have cd : Ev (d.CDOne f) := hf.cd.mono fun h z hz => (h z hz).of_le (by exact_mod_cast npos)
  intro z hz
  have hz' := hz.mono fun h => subset_closure (show _ ∈ d.active from h)
  have alt : Ev (d.beam.ρ z.1 < 7 ∨ 7 ≤ d.beam.ρ z.1) := .of_forall (lt_or_ge _ _)
  rcases ev_or.mp alt with hl|hl
  · have lane : Ev (z ∈ padded d.lane) := hz.and hl
    have ji := JetAt.setIntegral_compact (K := Icc 0 d.wait) (μ := volume) (x := z)
      (by apply Ev.of_forall; intro i; exact isCompact_Icc)
      fun _ ht => h.parcel_bound hn hf _ (lane.and ht)
    refine (((cutoff.pad z hz').smul ji (.const _)).mono (by ugrow [])).congr ?_
    filter_upwards [cd, lane] with _ hc hx
    filter_upwards [(hd.lane_open.preimage continuous_fst).mem_nhds hx] with w hw
    rw [h.pass_eq hc hw, intervalIntegral.integral_of_le hd.wait_spec.1.le,
      integral_Icc_eq_integral_Ioc]
  · refine JetAt.zero.congr ?_
    filter_upwards [hz', hl] with _ hx hl
    have hc := (hd.rays.cd_ρ _ hx).continuousAt.comp (x := z) continuousAt_fst
    filter_upwards [hc (lt_mem_nhds (show (6.5 : ℝ) < d.beam.ρ z.1 by linarith))] with w hw
    exact pass_off (by linarith [show 6.5 < d.beam.ρ w.1 from hw])

end Fair

/-! ## Packages for the amplitude and phase equations -/

variable {n : ℕ} {a : Hy ℝ}

theorem Fair.amplitude {B : Sp → Ten ℝ →L[ℝ] Ten ℝ}
    (h : d.Fair B k) (npos : 0 < n) (hn : n ≤ k) {f : Hy Carrier}
    (hf : JB (padded d.active) n a f)
    (hs : Ev (Shape d.beam d.active f)) (h0 : Ev (EqOn f 0 (padded d.row))) :
    let u : Hy Carrier := d.pass B f
    JB (padded d.active) n a u ∧
    Ev (Shape d.beam d.active u ∧ EqOn u 0 (padded d.row) ∧
      (Shifts (padded d.active) (d.jump, 0) f → Shifts (padded d.active) (d.jump, 0) u) ∧
      ∀ z ∈ padded d.active, fderiv ℝ u z (d.ray z.1, 0) + B z.1 (u z) = f z) := by
  have jb := h.pass_bound npos hn hf
  obtain ⟨_, _, hd, _⟩ := h.firm
  refine ⟨jb, ?_⟩
  filter_upwards [hs, h0, hf.cd, jb.cd] with _ hs hz hf hu
  have c : d.CDOne f := fun _ hx => (hf _ hx).of_le (by exact_mod_cast npos)
  have s := h.support c hs.support
  refine ⟨⟨h.angle_period c hs.periodic, s⟩, h.row_zero c hz, h.echo c, fun z hm => ?_⟩
  obtain hl|hl := lt_or_ge (d.beam.ρ z.1) 6
  · exact h.solves c hz ⟨hm, hl⟩ ((hu z hm).differentiableAt (by exact_mod_cast npos.ne'))
  · have hi : 1 < d.beam.ρ z.1 := by linarith
    have he : d.pass B f =ᶠ[𝓝 z] 0 := by
      filter_upwards [continuousAt_fst (hd.open_active.mem_nhds hm),
        continuousAt_fst ((hd.rays.cd_ρ _ (subset_closure hm)).continuousAt (lt_mem_nhds hi))]
        with w hm hi
      exact s _ hm hi w.2
    have fz : f z = 0 := hs.support _ hm hi z.2
    rw [he.fderiv_eq, he.eq_of_nhds, fz]
    simp

def slidePhase (d : Deck) : Scalar →ₗ[ℝ] Scalar where
  toFun f x := d.pass 0 (f ∘ Prod.fst) (x, 0)
  map_add' f g := funext fun _ => congrFun ((d.pass 0).map_add (f ∘ Prod.fst) (g ∘ Prod.fst)) _
  map_smul' r f := funext fun _ => congrFun ((d.pass 0).map_smul r (f ∘ Prod.fst)) _

theorem Firm.phase (hd : d.Firm q b) (npos : 0 < n) (hn : n < q) {f : Hy Scalar}
    (hf : JB d.active n a f) (h0 : Ev (EqOn f 0 d.row)) :
    let u : Hy Scalar := d.slidePhase f
    JB d.active n a u ∧
    Ev (EqOn u 0 d.row ∧
      (Shifts d.active d.jump f → Shifts d.active d.jump u) ∧
      ∀ x ∈ d.beam.core d.active, fderiv ℝ u x (d.ray x) = f x) := by
  have h : d.Fair (E := ℝ) 0 n :=
    ⟨⟨q, b, hd, hn⟩, npos, fun _ => rfl, fun _ _ => contDiffAt_const⟩
  have jb := h.pass_bound npos le_rfl hf.pad
  refine ⟨fun x hx => (jb (x, 0) hx).partial_left, ?_⟩
  filter_upwards [h0, hf.pad.cd, jb.cd] with _ hz hf hu
  have c : d.CDOne (f ∘ Prod.fst) := fun _ hx => (hf _ hx).of_le (by exact_mod_cast npos)
  have z : EqOn (f ∘ Prod.fst) 0 (padded d.row) := fun _ hx => hz hx
  refine ⟨fun x hx => h.row_zero c z (x := (x, 0)) hx, ?_, fun x hx => ?_⟩
  · intro hp x hx
    have he := h.echo c (fun _ hm => hp _ hm) (x, 0) hx
    rw [Prod.mk_add_mk, add_zero] at he
    exact he
  · let L := ContinuousLinearMap.inl ℝ Sp ℝ
    have dif : DifferentiableAt ℝ (d.pass 0 (f ∘ Prod.fst)) (L x) :=
      (hu (x, 0) hx.1).differentiableAt (by exact_mod_cast npos.ne')
    have eq := h.solves c z hx dif
    change fderiv ℝ (d.pass 0 (f ∘ Prod.fst) ∘ L) x _ = _
    rw [(dif.hasFDerivAt.comp x L.hasFDerivAt).fderiv]
    exact (add_zero _).symm.trans eq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Deck
