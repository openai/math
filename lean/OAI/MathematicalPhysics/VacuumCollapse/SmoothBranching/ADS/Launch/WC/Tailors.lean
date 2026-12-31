module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Commit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.LightEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Adding knobs to genuine launch exteriors

ADS, exit launch theorem (constraint correction); also SB ADg.
See also `Fit`.

* Cut the given exterior to empty towards the center, where it need
  no longer solve vacuum.
* Add the given deformation near the seam, and the linear knob waves
  with their amplitudes (`light`). This gives an approximate trial.
* Apply commitment (`Proposal.commit`) to get genuine vacuum
  exteriors. Check they tolerate the required changes and fit.

This uses that `light` is an empty-space linearized solution and the
**exterior** is close to empty space. We do not add such linear waves
directly to a pulsing solution or evolve perturbations through it.

As a companion we prove the strong linearized property of these
same additions (`LightEuler`), for use elsewhere in the experiments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

noncomputable section

open scoped RealLinear

open Filter Canvas Ultra Years
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped Price

section Tailoring
open SmoothBranching.Extensions

open Align

local macro "width " "[" hs:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [slab, Out, rim, Keep, Pin, Save, Margins, catchment,
    jacketShort, jacketLong, short, lightRegion]) [$hs,*])

/-! ### Cutting the interior

All along, `g` below denotes the given exterior; we only use properties
from half the launch radius out. Smoothly cut it to empty between radii
0.5 and 0.75 (in launch radii). `Out`, where a good residual is needed,
is a subset of the region where the background is unchanged.
-/

/-- Radial cutoff on a unit scale. -/
def collar (x : V 3) : ℝ :=
  Real.smoothTransition (4 * rad x - 2)

theorem collar_zero {x : V 3} (hx : rad x < 1/2) : collar x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rlinear [hx])

theorem collar_one {x : V 3} (hx : 3/4 < rad x) : collar x = 1 :=
  Real.smoothTransition.one_of_one_le (by rlinear [hx])

theorem cd_collar : ContDiff ℝ ∞ collar := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · have hr : rad x < 1/2 := by rw [hx, rad_zero]; norm_num
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hr)] with y hy
    exact collar_zero hy
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul (contDiffAt_rad hx)).sub contDiffAt_const)

variable [Request] [Design]

section
variable [Moment]

theorem jacket_catch (hm : Margins) : jacketShort ∪ jacketLong ⊆ catchment :=
  fun _ hp => by width [hp, hm]

theorem catch_slab : catchment ⊆ slab (30 * r0) :=
  catchment_slab.trans slab24

theorem catch_out {p : V 4} (hp : p ∈ catchment) : Out p := by width [hp, r1_pos]

def shutter (p : V 4) : ℝ := collar (r0⁻¹ • sp p)

theorem smooth_shutter {p : V 4} : Smooth shutter p :=
  smooth_of (cd_collar.comp (contDiff_const.fun_smul (spCLM 3).contDiff))

theorem rad_scaled (p : V 4) : rad (r0⁻¹ • sp p) = χ p / r0 := by
  rw [rad_smul, abs_of_pos (inv_pos.mpr r0_pos), inv_mul_eq_div]

def cut (g : Tensor) : Tensor :=
  emptyMetric + fun p => shutter p • (g p - emptyMetric p)

theorem cut_center {p : V 4} (hp : χ p < r0 / 2) (g : Tensor) :
    cut g =ᶠ[𝓝 p] emptyMetric := by
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hp)] with x hx
  change χ x < _ at hx
  rw [cut, Pi.add_apply, shutter, collar_zero, zero_smul, add_zero]
  rw [rad_scaled, div_lt_iff₀ r0_pos]
  rlinear [hx]

theorem shutter_one {p : V 4} (hp : 0.75 * r0 < χ p) :
    shutter =ᶠ[𝓝 p] (fun _ => 1) := by
  filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  change _ < χ x at hx
  apply collar_one
  rw [rad_scaled, lt_div_iff₀ r0_pos]
  rlinear [hx]

theorem cut_eq {p : V 4} (hp : 0.75 * r0 < χ p) (g : Tensor) :
    cut g =ᶠ[𝓝 p] g := by
  filter_upwards [shutter_one hp] with x hx
  rw [cut, Pi.add_apply, hx, one_smul, add_sub_cancel]

end

theorem cost_shutter [Scene] [Sparse] {p : Hy (V 4)} (hp : OnCanvas p) :
    AllJetAt b1 1 shutter p := by
  by_cases h : Ev (0.75 * r0 < χ p)
  · exact (AllJetAt.const (.const _)).congr (h.mono fun hp => shutter_one hp)
  have hr : AllJetAt b1 1 (fun _ => r0⁻¹) p := AllJetAt.const (by price [])
  have hs : AllJetAt b1 1 (fun x => r0⁻¹ • sp x) p := by
    have hd : AllJetAt b1 1 sp p := AllJetAt.of_near (spCLM 3).contDiff.contDiffAt hp.point
    simpa only [one_mul] using hr.smul hd
  apply hs.comp_left
  apply AllJetAt.of_compact (isCompact_rad_le 1) (fun _ _ => cd_collar.contDiffAt)
  filter_upwards [ev_not.mpr h] with i hi
  rw [rad_scaled, div_le_iff₀ r0_pos]
  width [hi, r0_pos]

section
variable [Scene]

/-- Input properties of the background. -/
structure Ahead (g : Hy Tensor) : Prop where
  good : Ev (∀ p ∈ short, r0 / 2 ≤ χ p → Valid 1 ∞ g p ∧ Hem g p)
  cost {p : Hy (V 4)} : Ev (p ∈ short ∧ r0 / 2 ≤ χ p) →
    AllJetAt b1 (M ^ (0.4 : ℝ)) (g - emptyMetric) p

variable [Sparse]

theorem ahead_ext [Arenas] [ArenaAPI] [EmptyAPI] {g : Hy Tensor} (hg : Exterior g) :
    Ahead g := by
  obtain ⟨u, he⟩ : ∃ u : Use, Ev (g = arena.ext u) := by
    rcases hg with h | h
    · exact ⟨.cap, h⟩
    · exact ⟨.seed .past, h⟩
  constructor
  · have hb : Ev (m * u.bottomRadius Arenas.δ ≤ r0 / 2) := by price []
    filter_upwards [ArenaAPI.valid u, ArenaAPI.edge_jet u, he, hb] with i hv hj he hb p hp hχ
    have h := hv p hp (hb.trans hχ)
    rw [he]
    exact ⟨h, fun hw => .of_jnorm (h.cd.sub EmptyAPI.smooth.contDiffAt) (hj p hp hw)⟩
  · intro p hp
    have h := ArenaAPI.alignment u
    have h₁ := h.far (hp.mono fun a => ⟨a.1, by width [a.2, r0_pos]⟩)
    have h₂ := h.fill_close (hp.mono And.left)
    exact all_eq (all_trans ((h₁.mono_budget b0_le_b1).mono (by price []))
      (h₂.mono_budget b1.base_le)) (he.mono fun e => by rw [e])

theorem Ahead.cut_cost {g : Hy Tensor} (hg : Ahead g) {p : Hy (V 4)}
    (hp : Ev (p ∈ slab (30 * r0))) :
    AllJetAt .base rate (cut g - emptyMetric) p := by
  by_cases h : Ev (χ p < r0 / 2)
  · exact AllJetAt.zero.congr (h.mono fun hi => (cut_center hi _).mono fun _ e => sub_eq_zero.mpr e)
  · have h₁ := hg.cost (p := p) ((hp.and (ev_not.mpr h)).mono fun a => by width [a, r0_pos])
    apply absorb (b := b1) (A := M ^ (0.4 : ℝ))
    · simpa only [one_mul, cut, add_sub_cancel_left] using! (cost_shutter (on_slab hp)).smul h₁
    · exact rate_step (by norm_num)

end

/-! ### Trial and single-index checks -/

omit [Request] [Design] in
theorem tends_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} {l : Filter ι} {c : ι → E} {c₀ : E} {p : V 4}
    (L : E →ₗ[ℝ] Tensor) (hL : ∀ a, ContDiffAt ℝ ∞ (L a) p)
    (hc : Tendsto c l (𝓝 c₀)) :
    TendsCAt ∞ l (fun i => L (c i)) (L c₀) p := by
  let b := Module.finBasis ℝ E
  have he : ⇑L = fun a p => ∑ j, b.coord j a • L (b j) p := by
    funext a p
    have h := congrArg L (b.sum_repr a)
    simp only [map_sum, map_smul] at h
    rw [← h, Finset.sum_apply]
    rfl
  rw [he]
  exact .sum fun j _ =>
    (tendsCAt_const (((b.coord j).continuous_of_finiteDimensional.tendsto _).comp hc)).smul
      (hL (b j)).tendsCAt

variable [Scene] [Dial] [Motives]

section
variable [UIdx]

/-- First add the knob perturbation, throughout our wide time slab. -/
def startWave (g : Tensor) : Batch :=
  fun q => cut g + light (amp q)

/-- Add also the "swatch", the given patch deformation near the seam.
(Here the knob does not contribute, so we can take advantage of the
vacuum seam in the input.) -/
def trial (g : Tensor) (e : Batch) : Batch :=
  fun q => startWave g q + e q

/-- Input properties for an ordinary index, uniformly for all parameters.
This bundles the internal conditions we need from `Swatch`, `LightBase`,
etc.; estimates are handled separately. -/
structure Conditions (g : Tensor) (e : Batch) : Prop where
  margins : Margins
  good : ∀ p ∈ short, r0 / 2 ≤ χ p → Valid 1 ∞ g p ∧ Hem g p
  light_add : ∀ a b, light (a + b) = light a + light b
  light_smul : ∀ (s : ℝ) a, light (s • a) = s • light a
  inner : ∀ a, ∀ p ∈ lightRegion, χ p ≤ 10 ^ 4 * r0 → light a =ᶠ[𝓝 p] 0
  wave : ∀ a, ∀ p : V 4, |p 0| ≤ 50 * r0 → χ p ≤ π / 2 → Pencil (light a) p
  patch : ∀ q ∈ controlSet, ∀ p, IsTensor (e q) p
  support : ∀ q ∈ controlSet, ∀ p, e q p ≠ 0 → |χ p - rim| ≤ 0.04 * r1
  varies : Varies Set.univ e
  valid : ∀ q ∈ controlSet, ∀ p,
    |p 0 - r0| ≤ 0.002 * r1 → |χ p - rim| ≤ 0.02 * r1 →
      Valid 1 ∞ (g + e q) p
  endpoint : ∀ q ∈ controlSet, q.1 = 1 → e q = 0

namespace Conditions

variable {g : Tensor} {e : Batch} (h : Conditions g e) {p : V 4} {q : Control}

include h

theorem near_valid (hp : p ∈ slab (30 * r0)) (ho : Out p) :
    ∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → Valid 1 ∞ g x := by
  filter_upwards [eventually_slab (T := 31 * r0) (by width [hp, r0_pos]),
    continuous_radius.continuousAt.eventually (lt_mem_nhds
      (show r0 / 2 < χ p by width [ho, h.margins]))] with x hx hr hw
  exact (h.good x (by width [hx hw, r0_pos]) (le_of_lt hr)).1

theorem pencil (a : Axle) (hp : p ∈ slab (30 * r0)) :
    ∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → Pencil (light a) x := by
  filter_upwards [eventually_slab (T := 31 * r0) (by width [hp, r0_pos])] with x hx hw
  exact h.wave a x (by width [hx hw, r0_pos]) hw

theorem pencil_here (a : Axle) (hp : p ∈ slab (30 * r0)) : Pencil (light a) p :=
  (h.pencil a hp).self_of_nhds hp.2

theorem cut_out (ho : Out p) : cut g =ᶠ[𝓝 p] g :=
  cut_eq (by width [ho, h.margins]) g

theorem cut_valid [Canvas.API] (hp : p ∈ slab (30 * r0)) (ho : Out p) :
    ∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → Valid 1 ∞ (cut g) x := by
  filter_upwards [h.near_valid hp ho, (h.cut_out ho).eventuallyEq_nhds] with x hx he hw
  exact Canvas.API.valid_congr (hx hw) he.symm

theorem tensor [EmptyAPI] (hp : p ∈ slab (30 * r0)) : IsTensor (cut g) p := by
  have he := tensor_basic (EmptyAPI.valid hp.2).toBasic
  rcases lt_or_ge (χ p) (r0 / 2) with hi | ho
  · exact he.congr (cut_center hi g)
  · have hg := tensor_basic (h.good p (by width [hp, r0_pos]) ho).1.toBasic
    exact he.add ((hg.sub he).smul smooth_shutter)

theorem trial_varies [EmptyAPI] : Varies (slab (30 * r0)) (trial g e) := by
  intro q hq p hp
  let L : Axle →ₗ[ℝ] Tensor := ⟨⟨light, h.light_add⟩, h.light_smul⟩
  have hw := tends_linear L (fun a => (h.pencil_here a hp).cd)
    (show Tendsto amp (𝓝[controlSet] q) (𝓝 (amp q)) from
      amp_continuous.continuousAt.continuousWithinAt)
  exact ((h.tensor hp).cd.tendsCAt.add hw).add (h.varies q hq p (Set.mem_univ _))

theorem light_zero : light 0 = 0 := by
  simpa only [zero_smul] using h.light_smul 0 0

theorem trial_wall (hq : q ∈ controlSet) (hw : χ p = π / 2) :
    trial g e q =ᶠ[𝓝 p] startWave g q := by
  have hr : 0.5 < χ p := by width [hw, h.margins]
  filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hr)] with x hx
  change 0.5 < χ x at hx
  have hz : e q x = 0 := by
    by_contra hn
    width [h.support q hq x hn, hx, h.margins]
  rw [trial, Pi.add_apply, hz, add_zero]

theorem trial_pin (hq : q ∈ controlSet) (hpin : Pin q) :
    trial g e q = cut g := by
  rw [trial, h.endpoint q hq hpin.1, add_zero, startWave, hpin.2, h.light_zero, add_zero]

theorem cut_hem (hp : p ∈ slab (30 * r0)) : Hem (cut g) p := by
  intro hw
  have he := h.good p (by width [hp, r0_pos]) (by width [hw, h.margins])
  exact (he.2 hw).congr ((h.cut_out (by width [hw, h.margins])).sub (EventuallyEq.refl _ _))

theorem trial_hem (hp : p ∈ slab (30 * r0)) (hq : q ∈ controlSet) :
    Hem (trial g e q) p := by
  intro hw
  have he : Hem (startWave g q) p := (h.cut_hem hp).add (h.pencil_here _ hp).order
  exact (he hw).congr ((h.trial_wall hq hw).sub (EventuallyEq.refl _ _))

theorem early [Canvas.API] [CoreAPI] [EmptyAPI] (hp : p ∈ slab (30 * r0))
    (hq : q ∈ controlSet) (hw : χ p = π / 2) :
    JOrder 5 (Q (trial g e q)) p ∧ (Pin q → Compatible (trial g e q) p) := by
  have hv := h.cut_valid hp (by width [hw, h.margins])
  constructor
  · have he : JOrder 6 (Q (startWave g q)) p :=
      early_add hw hv (h.cut_hem hp) (h.pencil _ hp)
    exact (he.of_le (by decide)).congr
      ((h.trial_wall hq hw).eventuallyEq_nhds.mono fun _ hx => Q_congr hx)
  · intro hpin
    rw [h.trial_pin hq hpin]
    exact .of_valid hv

theorem trial_inner (hp : p ∈ slab (30 * r0)) (ho : Out p) (hi : χ p ≤ 10 ^ 4 * r0) :
    trial g e q =ᶠ[𝓝 p] g + e q := by
  filter_upwards [h.inner (amp q) p (by width [hp, r0_pos]) hi, h.cut_out ho] with x hi hx
  rw [trial, startWave, Pi.add_apply, Pi.add_apply, Pi.add_apply, hi, Pi.zero_apply, add_zero, hx]

theorem trial_end (hp : p ∈ slab (30 * r0)) (hq : q ∈ controlSet)
    (ho : Out p) (hf : q.1 = 1) (hi : amp q = 0 ∨ χ p ≤ 10 ^ 4 * r0) :
    trial g e q =ᶠ[𝓝 p] g := by
  rcases hi with hi | hi
  · rw [h.trial_pin hq ⟨hf, hi⟩]
    exact h.cut_out ho
  · simpa only [h.endpoint q hq hf, add_zero] using h.trial_inner (q := q) hp ho hi

variable [CoreAPI]

theorem exact_end (hp : p ∈ slab (30 * r0)) (hq : q ∈ controlSet)
    (ho : Out p) (hf : q.1 = 1) (hi : amp q = 0 ∨ χ p ≤ 10 ^ 4 * r0) :
    Q (trial g e q) p = 0 := by
  rw [Q_congr (h.trial_end hp hq ho hf hi)]
  exact valid_zero hp.2 (h.near_valid hp ho)

theorem exact_seam (hp : p ∈ slab (0.002 * r1)) (hq : q ∈ controlSet)
    (ho : Out p) (hi : χ p ≤ rim + 0.02 * r1) :
    Q (trial g e q) p = 0 := by
  have hm := h.margins
  rw [Q_congr (h.trial_inner (by width [hp, hm]) ho (by width [hi, hm]))]
  exact CoreAPI.valid_Q (h.valid q hq p hp.1 (by width [hi, ho, hm])) (by width [hi, hm])

theorem bottom (hp : p ∈ slab 0) (hq : q ∈ controlSet) (ho : Out p)
    (hk : Keep q p) : Q (trial g e q) p = 0 := by
  have hp' := slab_mono (U := 30 * r0) (by width [r0_pos]) hp
  rcases hk with hi | ⟨hf, hi⟩ | hpin
  · exact h.exact_seam (by width [hp, r1_pos]) hq ho (by width [hi, r1_pos])
  · exact h.exact_end hp' hq ho hf (.inr (by width [hi, r0_pos]))
  · exact h.exact_end hp' hq ho hpin.1 (.inl hpin.2)

/-! ### Checking sufficient domains of dependence

At the seam the vacuum strip suffices even when modifying the patch. At
the endpoint we have not modified that patch and the solution is vacuum
through the buffer, up to `10 ^ 4` launch radii if perturbing, and
everywhere exterior otherwise. The smaller output buffer in `Jacket`
therefore has sufficient domains of dependence.
-/

/-- The seam is retained over the shorter width. -/
theorem commit_seam (hp : p ∈ jacketShort) (hq : q ∈ controlSet)
    (hi : χ p ≤ rim + 0.001 * r1) : CommitAt (trial g e q) q p := by
  have hm := h.margins
  refine ⟨0.0001 * r1, by width [hm], by width [hp, hm], fun x hx hd =>
    ⟨.inl (by width [hd, hi, hm]), h.exact_seam (by width [hx, hm]) hq
      (by width [hp, hd, hm]) (by width [hi, hd, hm])⟩⟩

/-- Buffer through both widths. -/
theorem commit_end (hp : p ∈ jacketShort ∪ jacketLong) (hq : q ∈ controlSet)
    (hf : q.1 = 1) (hi : amp q = 0 ∨ χ p ≤ 700 * r0) :
    CommitAt (trial g e q) q p := by
  have hm := h.margins
  have ht : |p 0 - r0| + 0.0001 * r1 < 24 * r0 := by width [hp, hm]
  refine ⟨_, ht, by width [hm], fun x hx hd => ?_⟩
  have hm' : amp q = 0 ∨ χ x < 8000 * r0 := by width [hi, hd, ht, hm]
  exact ⟨by width [hf, hm'], h.exact_end (by width [hx, ht, hm]) hq
    (by width [hp, hd, hm]) hf (by width [hm', hm])⟩

end Conditions

end

/-! ### Estimates and proposal

Before adding the patch: the full exterior error has the gain of a
mixed remainder. Even after budget losses it is strictly below the slack
(`wave_error`). Thus the trial meets the wall budget; away from the wall,
it still meets the looser budget after adding the patch. This latter
cost is a simple application of Lipschitz estimates (`ByEmpty.Q_sub`)
and the price of the swatch.
-/

structure Settings (g : Hy Tensor) (e : Hy Batch) : Prop where
  ahead : Ahead g
  internal : Ev (Conditions g e)
  cost {q : Hy Control} (p : Hy (V 4)) :
    Ev (q ∈ controlSet) → AllJetAt b1 (slack q) (e q) p

variable [Sparse] [EmptyAPI] {g : Hy Tensor} {e : Hy Batch}

theorem settings [Arenas] [ArenaAPI] [LightBase] [LightWall]
    (hg : Exterior g) (he : Swatch g e) : Settings g e := by
  have ha := ahead_ext hg
  refine ⟨ha, ?_, fun p hq => (he.price p hq).mono
    (.of_le (.of_forall m_pos.le) (.of_forall (m_le_slack _)))⟩
  filter_upwards [margins, ha.good, LightBase.add, LightBase.smul, LightBase.inner,
    LightWall.pencil, he.smooth, he.symm, he.support, he.varies, he.valid, he.endpoint]
    with i hm hg ha hs hi hw hr hy hu hv hd hf
  exact ⟨hm, hg, ha, hs, hi, hw, fun q hq _ => ⟨smooth_of (hr q hq), .of_forall (hy q hq)⟩,
    fun q hq p hn => (hu q hq p hn).2, hv, hd, hf⟩

namespace Settings

variable (h : Settings g e) {q : Hy Control} {p : Hy (V 4)}

include h

theorem cut_near (hp : Ev (p ∈ slab (30 * r0))) : Close .base rate (cut g) p :=
  (on_slab hp).close ((h.internal.and hp).mono fun s => s.1.tensor s.2) rate_tiny
    (h.ahead.cut_cost hp)

variable [LightBase]

omit h [EmptyAPI] in
theorem light_cost (q : Hy Control) (hp : Ev (p ∈ slab (30 * r0))) :
    AllJetAt b1 ‖amp q‖ (light (amp q)) p := by
  refine (LightBase.price _ ?_).mono_budget b0_le_b1
  exact hp.mono fun hp => by width [hp, r0_pos]

theorem wave_near (hp : Ev (p ∈ slab (30 * r0))) (hq : Ev (q ∈ controlSet)) :
    Close .base rate (startWave g q) p :=
  (h.cut_near hp).add ((h.internal.and hp).mono fun s => (s.1.pencil_here _ s.2).toIsTensor)
    rate_tiny (absorb (light_cost q hp) (fun hb => rate_gap (hb.trans (amp_small hq).bound)))

theorem trial_near (hp : Ev (p ∈ slab (30 * r0))) (hq : Ev (q ∈ controlSet)) :
    Close .base rate (trial g e q) p :=
  (h.wave_near hp hq).add ((h.internal.and hq).mono fun s => s.1.patch _ s.2 _)
    rate_tiny (absorb (h.cost p hq) (slack_rate hq))

variable [Canvas.API] [CoreAPI]

/-- Exterior residual of the wave stage, gaining strict smallness
against the tolerance even in the microscopic annulus budget. -/
theorem wave_error (hp : Ev (p ∈ slab (30 * r0))) (hq : Ev (q ∈ controlSet))
    (ho : Ev (Out p)) :
    AllJetAt .base (slack q) (Q (startWave g q)) p := by
  have hv : Ev (∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → Valid 1 ∞ (cut g) x) := by
    filter_upwards [h.internal, hp, ho] with i h hp ho
    exact h.cut_valid hp ho
  suffices AllJetAt b1 (rate * ‖amp q‖) (Q (startWave g q)) p by
    refine absorb this ?_
    unfold rate slack
    price []
  have promote {f : Hy Tensor} (n : Close .base rate f p) : Close b1 rate f p :=
    ⟨n.toByEmpty, n.cost.mono_budget b1.base_le⟩
  exact all_cancel
    ((promote (h.cut_near hp)).add_pencil (promote (h.wave_near hp hq)) (light_cost q hp)
      ((h.internal.and hp).mono fun s => s.1.pencil _ s.2))
    (all_valid (hp.mono fun a => a.2) hv)

theorem proposal : Proposal (trial g e) where
  regular := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq =>
      ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    filter_upwards [h.internal, hp, hq, (h.trial_near hp hq).basic] with i h hp hq hb
    exact ⟨hb, h.trial_hem hp hq⟩
  varies := h.internal.mono fun h => h.trial_varies
  early := h.internal.mono fun h _ hq _ hp => h.early hp hq
  bottom := h.internal.mono fun h _ hq _ hp => h.bottom hp hq
  close hx := (h.trial_near (hx.mono And.right) (hx.mono And.left)).cost
  wall hx := by
    have hb := h.wave_error (hx.mono fun s => s.2.1) (hx.mono And.left)
      ((hx.and margins).mono fun s => by width [s.1.2.2, s.2])
    apply hb.congr
    filter_upwards [h.internal, hx] with i h hx
    exact (h.trial_wall hx.1 hx.2.2).eventuallyEq_nhds.mono fun _ he => Q_congr he
  error hx := by
    have hq := hx.mono And.left
    have hp := hx.mono fun s => s.2.1
    have hb := h.wave_error hp hq (hx.mono fun s => s.2.2)
    refine all_cancel ((h.trial_near hp hq).Q_sub (h.wave_near hp hq).toByEmpty ?_)
      (hb.mono_budget b1.base_le)
    simpa only [trial, add_sub_cancel_left] using h.cost _ hq

end Settings

/-! ### Result -/

variable [CoreAPI]

omit [EmptyAPI] in
theorem jacket (h : Settings g e) {w : Hy Batch} (hw : Commitment (trial g e) w) :
    Jacket g e w where
  valid := by
    filter_upwards [margins, hw.valid] with i hm hv q hq p hp
    exact hv q hq p (jacket_catch hm (hp.imp_right And.right))
  varies := by
    filter_upwards [margins, hw.varies] with i hm hv q hq p hp
    exact hv q hq p (jacket_catch hm (.inl hp))
  agree := by
    filter_upwards [h.internal, hw.agree] with i h ha q hq p hp hi
    have hc := jacket_catch h.margins (.inl hp)
    rw [ha q hq p hc (h.commit_seam hp hq hi)]
    exact (h.trial_inner (catch_slab hc) (catch_out hc)
      (by width [hi, h.margins])).self_of_nhds
  buffer := by
    filter_upwards [h.internal, hw.agree] with i h ha q hq hf p hp hi
    have hc := jacket_catch h.margins hp
    rw [ha q hq p hc (h.commit_end hp hq hf hi)]
    exact (h.trial_end (catch_slab hc) hq (catch_out hc) hf
      (by width [hi, r0_pos])).self_of_nhds
  price {q p} hx := by
    have hq := hx.mono And.left
    have hc : Ev (p ∈ catchment) := by
      filter_upwards [margins, hx] with i hm hx
      exact jacket_catch hm (hx.2.imp_right And.right)
    apply ((hw.cost (hq.and hc)).add (h.cost p hq)).congr
    filter_upwards [h.internal, hc] with i h hc
    filter_upwards [h.cut_out (catch_out hc)] with x hx
    rw [trial, startWave, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
      Pi.add_apply, hx, ← sub_sub, sub_add_cancel, ← sub_sub]

public theorem tailor
    [Canvas.API] [Arenas] [ArenaAPI] [LightBase] [LightWall]
    [Columns] [ColumnLaw] [WallPrep] [Anchor] [MatterShort] : Tailors where
  fit hg he := by
    have h := settings hg he
    obtain ⟨w, hw⟩ := h.proposal.commit
    exact ⟨w, jacket h hw⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.tailor

end Tailoring

/-! ### Euler defect of the linear pencils

As opposed to commitment, we take the elementary straight pencil
on empty space *without* corrections and check its defect.
-/

open Soft.Geo

theorem inside_of_z_pos {p : V 4} (hp : χ p < π) (hz : 0 < z p) : χ p < π / 2 := by
  by_contra! ho
  rw [z_eq] at hz
  exact hz.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le ho (by rlinear [hp, Real.pi_pos]))

variable [Canvas.API] [EmptyAPI] [CoreAPI] [Soft.Geo.Theory]

theorem defect {p : V 4} {h : Tensor} (hp : χ p ≤ π / 2)
    (hh : ∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → Pencil h x) :
    let r := pencilEuler emptyMetric h
    (∀ᶠ q in 𝓝 p, Skin.polar.Pencil emptyMetric h r q) ∧
    r 0 p = 0 ∧ HasDerivAt (fun t => r t p) 0 0 := by
  have hg := empty_metric hp
  have ht := thick_pencil hp hh
  have hw := (hh.self_of_nhds hp).toIsTensor
  have hd : ∀ᶠ q in 𝓝 p, χ q < π :=
    continuous_radius.continuousAt.eventually (gt_mem_nhds (hp.trans_lt half_lt_pi))
  refine ⟨?_, pencilEuler_zero, (pencilEuler_cd hg ht).2⟩
  filter_upwards [hg.eventually, hw.eventually, ht.eventually,
    eventually_eventually_nhds.mpr hd, eventually_eventually_nhds.mpr hh]
    with q hg hw ht hd hh
  refine ⟨hd.self_of_nhds, hg.cd, hw.cd, (pencilEuler_cd hg ht).1,
    Skin.polar.near_bg hd.self_of_nhds, (hg.symm.and hw.symm).mono fun _ s _ => s, ?_⟩
  filter_upwards [pencilEuler_eq hg hw ht,
    continuousAt_snd.eventually hd, continuousAt_snd.eventually hh] with x he hd hh hz
  have hi := inside_of_z_pos hd hz
  exact he hz.ne' (CoreAPI.Q_empty hi.le) (CoreAPI.lin_empty (hh hi.le) hi)

public theorem euler_of_light
    [Request] [Design] [Scene] [Dial] [Motives] [LightWall] : LightEuler where
  euler := by
    filter_upwards [LightWall.pencil] with i h a
    refine ⟨_, fun p ht hp => defect hp ?_⟩
    have ht' : |p 0| < 50 * r0 := by rlinear [ht, r0_pos]
    filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds ht')]
      with x hx
    exact h a x (le_of_lt hx)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.euler_of_light

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
