module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Rolling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Reachable region

On a logarithmic-time segment, build a region of phase space reaching
the center by approximately following the normalized flow. The path
criterion means reachable points cannot exit through the radial edges,
and they are all earlier in the sense of the maximal test.

Mollifying the reachable region gives a cutoff decreasing along the
flow where there is significant field strength (`mist_decay`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Topology

open scoped Price

/-! ## Reachable paths with integral errors

We want a region whose characteristic function is monotone under
small steps in (a cone around) the direction V, yet any point in the
region leads to an approximate V trajectory that is C¹. A convenient
trick for both properties at once: require just a *continuous*
path, with an integral error bounded by tolerance times time length.
Prepending a straight segment then works by adding errors. Nevertheless
we easily get a C¹ path: subtract the error (then check estimates).
-/

structure Route (V : Phase → Phase) (S : Set Phase) (ε a b : ℝ)
    (Z : ℝ → Phase) : Prop where
  le : a ≤ b
  cont : Continuous Z
  span (t : ℝ) : Z t ∈ S
  /-- Integral error, stated with any primitive (normalized at b). -/
  error (P : ℝ → Phase) (_ : P b = Z b)
      (_ : ∀ t ∈ Set.Icc a b, HasDerivAt P (V (Z t)) t) (t) (_ : t ∈ Set.Icc a b) :
    dist (Z t) (P t) ≤ ε * (b-t)

def basin (V : Phase → Phase) (S : Set Phase) (ε b : ℝ) (o : Phase) : Set Phase :=
  {z | ∃ a Z, Route V S ε a b Z ∧ Z a = z ∧ Z b = o}

namespace Route
open scoped VPrice

variable {V : Phase → Phase} {S : Set Phase} {ε b : ℝ} {o z v : Phase}

theorem center (ho : o ∈ S) : o ∈ basin V S ε b o := by
  refine ⟨b, fun _ => o, ⟨le_rfl, continuous_const, fun _ => ho, ?_⟩, rfl, rfl⟩
  intro P hp _
  simp [hp]

/-- A short straight segment can be prepended. -/
theorem prepend {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ t ∈ Set.Icc 0 δ, z + t • v ∈ S ∧ ‖V (z + t • v) - v‖ ≤ ε)
    (hz : z + δ • v ∈ basin V S ε b o) :
    z ∈ basin V S ε b o := by
  obtain ⟨a, Z, h, e, ho⟩ := hz
  let c := a - δ
  have ca : c ≤ a := sub_le_self _ hδ
  -- Construct the concatenated path.
  let Y t := if t ≤ a then z + (max (t-c) 0) • v else Z t
  have junction : z + (max (a-c) 0) • v = Z a := by simp [c, max_eq_left hδ, e]
  have right {t} (ht : a ≤ t) : Y t = Z t := by
    rcases ht.eq_or_lt with rfl | hlt
    · simpa [Y] using junction
    · simp [Y, not_le.mpr hlt]
  have left {t} (hct : c ≤ t) (hta : t ≤ a) : Y t = z + (t-c) • v := by
    simp [Y, hta, max_eq_left (sub_nonneg.mpr hct)]
  have fast {t} (ht : t ≤ a) : Y t ∈ S ∧ ‖V (Y t) - v‖ ≤ ε := by
    simp only [Y, ite_eq_left ht]
    exact hs _ (by unfold c; price only [ht, hδ])
  have span (t) : Y t ∈ S := by
    rcases le_total t a with ht | ht
    · exact (fast ht).1
    · rw [right ht]
      exact h.span t
  have cont : Continuous Y :=
    Continuous.if_le (by fun_prop) h.cont continuous_id' continuous_const
      (by rintro t rfl; exact junction)
  refine ⟨c, Y, ⟨ca.trans h.le, cont, span, ?_⟩, by simp [left le_rfl ca], (right h.le).trans ho⟩
  -- Check the integral error bound, splitting at a.
  intro P eb hd
  have late (t) (ha : a ≤ t) (hb : t ≤ b) : dist (Y t) (P t) ≤ ε * (b-t) := by
    rw [right ha]
    exact h.error P (eb.trans (right h.le)) (fun u hu => by
      rw [← right hu.1]
      exact hd u ⟨ca.trans hu.1, hu.2⟩) t ⟨ha, hb⟩
  intro t ht
  rcases le_total a t with hat | hta
  · exact late t hat ht.2
  have early : ‖P a - Y a - (P t - Y t)‖ ≤ ε * (a-t) := by
    rw [left ca le_rfl, left ht.1 hta]
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun u => V (Y u) - v)
      (f := fun u => P u - (z + (u-c) • v)) (a := t) (b := a)
      ?_ (fun u hu => (fast hu.2.le).2) a ⟨hta, le_rfl⟩
    intro u hu
    refine ((hd u ⟨ht.1.trans hu.1, hu.2.trans h.le⟩).sub ?_).hasDerivWithinAt
    simpa using (((hasDerivAt_id' u).sub_const c).smul_const v).const_add z
  vprice only [early, late a le_rfl h.le]

@[expose] public def clock : Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).comp (ContinuousLinearMap.fst ..)

/-- Pass to a C¹ path. -/
theorem correct (hz : z ∈ basin V S ε b o) (hc : ContinuousOn V S)
    (hv : ∀ w ∈ S, clock (V w) = 1) (ho : clock o = b) :
    ∃ (a : ℝ) (Y Z : ℝ → Phase), a ≤ b ∧ Y b = o ∧ Z a = z ∧
      ∀ t ∈ Set.Icc a b, Z t ∈ S ∧ CAt 1 Y t ∧ deriv Y t = V (Z t) ∧
        clock (Y t) = t ∧ dist (Z t) (Y t) ≤ ε * (b-t) := by
  obtain ⟨a, Z, h, e, rfl⟩ := hz
  let f t := V (Z t)
  let Y t := Z b + ∫ u in b..t, f u
  have hf : Continuous f := hc.comp_continuous h.cont h.span
  have hd (t) : HasDerivAt Y (f t) t :=
    (hf.integral_hasStrictDerivAt _ _).hasDerivAt.const_add _
  have hY : ContDiff ℝ 1 Y := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
    rwa [show deriv Y = f from funext fun t => (hd t).deriv]
  have eb : Y b = Z b := by simp [Y]
  refine ⟨a, Y, Z, h.le, eb, e, fun t ht =>
    ⟨h.span t, hY.contDiffAt, (hd t).deriv, ?_, h.error Y eb (fun u _ => hd u) t ht⟩⟩
  unfold Y
  rw [map_add, ho, ← clock.intervalIntegral_comp_comm (hf.intervalIntegrable b t)]
  simp [show ∀ u, clock (f u) = 1 from fun u => hv _ (h.span u)]

end Route

/-! ## Reaching the center -/

namespace Lens
open scoped Dominance EvRW VDom
variable {α ι : Type} [Fintype ι] [DecidableEq ι] (L : Lens α ι)

local notation "d" => L.m.d
local notation "x₀" => L.target.x
local notation "T" => L.target.x 0
local notation "τ" => L.h * Real.log L.K.val

def strip : ℋ (Set Phase) :=
  {z | T - z.1 0 ≤ 0.9 * τ ∧
    L.K.val ^ (-5e-7 : ℝ) ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ L.K.val ^ (5e-7 : ℝ) ∧
    ‖L.p z‖ ≤ L.K.val ^ (-d-0.0002) ∧
    ∃ y ∈ L.anchors, dist z.1 y ≤ L.K.val ^ (-0.003 : ℝ)}

abbrev tolerance : ℋ ℝ := L.K.val ^ (-d-0.0008)
attribute [price_unfold] tolerance

/-- Points reaching the center in the strip. -/
def reach : ℋ (Set Phase) := basin L.V L.strip L.tolerance T L.o

variable {L} {z z' : ℋ Phase}

theorem strip_imp (hz : Ev (z ∈ L.strip)) :
    L.Thin z ∧ Ev (T - z.1 0 ≤ 0.9 * τ) := by
  simp only [strip, Set.mem_ofPred_eq, Ev.and_iff, Ev.exists_iff] at hz
  obtain ⟨ht, lo, hi, hp, y, hy, he⟩ := hz
  exact ⟨⟨⟨⟨y, hy, by vdom [he]⟩, by constructor <;> dominance⟩, by dominance⟩, ht⟩

variable (L)

theorem strip_cont : Ev (ContinuousOn L.V L.strip) := by
  unfold ContinuousOn
  refine Ev.forall_imp.mpr fun z hz => ?_
  evt [sym_diff (strip_imp hz).1.sheet.velocity] with hd
  exact hd.continuousAt.continuousWithinAt

theorem horizon : Ev (0 < τ) ∧ L.K.Mag 0 τ := by
  have hp : Ev (0 < Real.log L.K.val) :=
    L.K.log_tendsto.eventually (eventually_gt_atTop _)
  constructor <;> dominance [L.w.pos, L.K.log_mag]

theorem center_strip : Ev (L.o ∈ L.strip) := by
  simp only [strip, Set.mem_ofPred_eq, Ev.and_iff, Ev.exists_iff]
  refine ⟨?_, ?_, ?_, ?_, x₀, L.anchor_center, ?_⟩
  · change Ev (T - T ≤ _)
    vdom [L.horizon]
  · dominance [L.center_mag]
  · dominance [L.center_mag]
  · exact L.center_elliptic _ (by price)
  · change Ev (dist x₀ x₀ ≤ _)
    vdom []

theorem reach_center : Ev (L.o ∈ L.reach) := by
  evt [L.center_strip] with hs
  exact Route.center hs

/-! ## Properties of reachable points -/

/-- Conditions on the C¹ path we get from a route. -/
structure Traveling (Y : ℋ (ℝ → Phase)) (t : ℋ ℝ) : Prop extends
    L.Thin (Y t), Rate L.K Y t (-d-0.00078) (L.V (Y t)) where
  span : Ev (T - t ≤ τ)
  clock : Ev ((Y t).1 0 = t)

variable {L} {Y : ℋ (ℝ → Phase)} {a t : ℋ ℝ}

theorem travel (hz : Ev (z ∈ L.strip)) (ht : Ev (t ≤ T)) (hc : Ev (CAt 1 Y t))
    (hd : Ev (deriv Y t = L.V z)) (hy : Ev ((Y t).1 0 = t))
    (he : Ev (dist z (Y t) ≤ L.tolerance * (T-t))) :
    L.Traveling Y t ∧ L.K.Bd (-d-0.0008) (Y t - z) := by
  have n := L.numbers
  have ho := L.horizon
  obtain ⟨hz, ht'⟩ := strip_imp hz
  have span : Ev (T - t ≤ τ) := by vdom [n, he, hy, ht, ht']
  have ht'' : L.K.Bd 0 (T-t) := by vdom [ht, span, ho]
  have e : L.K.Bd (-d-0.0008) (Y t - z) := by vdom [he, ht'']
  refine ⟨⟨⟨hz.near (e.mono (by price)), ?_⟩, ⟨hc, ?_⟩, span, hy⟩, e⟩
  · vdom [hz.small, hz.change_p (by price) e]
  · evrw [hd]
    exact (hz.sheet.change_vel (by price) e).sub_flip.mono (by price)

/-- Extract the C¹ path. -/
theorem journey (hz : Ev (z ∈ L.reach)) :
    ∃ (a : ℋ ℝ) (Y : ℋ (ℝ → Phase)), Ev (a ≤ T) ∧ Ev (Y T = L.o) ∧
      (∀ t : ℋ ℝ, Ev (t ∈ Set.Icc a T) → L.Traveling Y t) ∧
      L.K.Bd (-d-0.0008) (Y a - z) := by
  have hv : Ev (∀ u ∈ L.strip, Route.clock (L.V u) = 1) :=
    Ev.forall_imp.mpr fun _ hu => (strip_imp hu).1.sheet.time
  have h := (hz.and (L.strip_cont.and hv)).mono
    fun p => Route.correct p.1 p.2.1 p.2.2 rfl
  simp only [Ev.exists_iff, Ev.and_iff, Ev.forall_imp] at h
  obtain ⟨a, Y, Z, ha, e, ea, hY⟩ := h
  have H (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc a T)) :
      L.Traveling Y t ∧ L.K.Bd (-d-0.0008) (Y t - Z t) := by
    obtain ⟨hz, hc, hd, hy, he⟩ := hY t ht
    exact travel hz (Ev.and_iff.mp ht).2 hc hd hy he
  refine ⟨a, Y, ha, e, fun t ht => (H t ht).1, ?_⟩
  evrw [← ea]
  exact (H a (ha.mono fun h => ⟨le_rfl, h⟩)).2

/-- Along such a path p stays small (V annihilates p and we start
at the center, going backwards). -/
theorem transport_p (ha : Ev (a ≤ T)) (he : Ev (Y T = L.o))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc a T) → L.Traveling Y t) :
    L.K.Bd (-d-0.0007) (L.p (Y a)) := by
  have span : L.K.Bd 0 (a - T) := by
    vdom [ha, (h a (ha.mono fun ha => ⟨le_rfl, ha⟩)).span, L.horizon]
  have ho : L.K.Bd (-d-0.0007) (L.p (Y T)) := by
    evrw [he]; exact L.center_elliptic.mono (by price)
  refine .of_dom (Gauge.Dom.mvt_end (f := L.p ∘ Y) ho.dom
    (Scale.Bd.zero_iff.mp span) fun t ht => ?_)
  have ht := h t (by evt [ht, ha]; rwa [Set.uIcc_of_ge ha] at ht)
  have hr := ht.toRate.map ht.symbol.drift
  have e := hr.error
  evrw [L.annihilate (Y t)] at e
  simp only [sub_zero] at e
  exact ⟨_, hr.cont.mono fun h => h.diff1.hasDerivAt,
    (e.mono (by price)).dom⟩

/-- Improved location of reachable points and their close neighbors. -/
public structure Well (L : Lens α ι) (z : ℋ Phase) : Prop extends L.Earlier z where
  lo : L.K.Lo (-1e-7) z.2
  hi : L.K.Bd 1e-7 z.2
  small : L.K.Bd (-L.m.d - 0.0006) (L.p z)
  time : Ev (|L.target.x 0 - z.1 0| ≤ 2 * (L.h * Real.log L.K.val))

public theorem Well.thin (h : L.Well z) : L.Thin z := ⟨h.toZone, h.small.mono (by price)⟩

theorem reached (hz : Ev (z ∈ L.reach)) (e : L.K.Bd (-d-0.001) (z'-z)) :
    L.Well z' := by
  obtain ⟨a, Y, ha, he, h, e₀⟩ := journey hz
  -- Project Y onto the characteristic and apply path criterion.
  have h₀ := h a (ha.mono fun h => ⟨le_rfl, h⟩)
  have h₁ := h T (ha.mono fun h => ⟨h, le_rfl⟩)
  have hr (t : ℋ ℝ) (ht : Ev (t ∈ Set.Icc a T)) : L.Rolling (L.project ∘ Y) t :=
    (h t ht).roll ((h t ht).toRate.mono (by price)) (h t ht).clock
  have hn : L.Near (L.project (Y T)) L.o := by vdom [h₁.near_project, he]
  obtain ⟨hs, lo, hi⟩ := traveled ha h₀.span hr hn
  -- These estimates (and small p) still apply at z'.
  have e' : L.K.Bd (-d-0.0008) (z' - Y a) := (e.mono (by price)).sub_tri e₀.sub_flip
  have en : L.Near z' ((L.project ∘ Y) a) :=
    (e'.mono (by price)).sub_tri h₀.near_project.sub_flip
  have n := L.numbers
  refine ⟨hs.near en, by vdom [lo, en, n], by vdom [hi, en, n], ?_, ?_⟩
  · vdom [transport_p ha he h, h₀.change_p (by price) e']
  · vdom [L.horizon, e', h₀.clock, h₀.span, ha, n]

/-- Where the field is bright, we are safely inside the strip. -/
theorem inside (h : L.Well z) (hb : L.K.Lo L.bright (L.Tv z))
    (e : L.K.Bd (-d-0.001) (z'-z)) :
    Ev (z' ∈ L.strip ∧ ‖L.V z' - L.V z‖ ≤ L.tolerance) := by
  simp only [strip, Set.mem_ofPred_eq, Ev.and_iff, Ev.exists_iff]
  have n := L.numbers
  refine ⟨⟨?_, ?_, ?_, ?_, z.1, h.anchor hb, ?_⟩, ?_⟩
  · vdom +defeq [e, n, L.horizon, h.not_too_early hb]
  · vdom [h.lo, e, n]
  · vdom [h.hi, e, n]
  · vdom [h.small, h.change_p (by price) e]
  · vdom [e, n]
  · exact h.thin.sheet.change_vel (by price) e _ (by price)

/-! ## Mollification -/

variable (L)

def dim : ℕ := Module.finrank ℝ Phase

def flat : Phase ≃L[ℝ] X dim :=
  (Module.finBasis ℝ Phase).equivFun.toContinuousLinearEquiv

abbrev blurRadius : ℋ ℝ := L.K.val ^ (-(d+0.0015))
attribute [price_unfold] blurRadius

def blurSet : ℋ (Set (X dim)) := flat.symm ⁻¹' L.reach

/-- Mollified cutoff to reachable region. -/
public def mist : ℋ (Phase → ℝ) := (fog L.blurSet L.blurRadius) ∘ flat

public theorem mist_range (z : ℋ Phase) : Ev (L.mist z ∈ Set.Icc 0 1) := by
  evt [show Ev (0 < L.blurRadius) by dominance] with hr
  exact ⟨fog_nonneg hr .., fog_le_one hr ..⟩

public theorem mist_smooth (z : ℋ Phase) : L.K.Sym (d+0.0015) 0 L.mist z := by
  have h : L.K.Sym (d+0.0015) 0 (fog L.blurSet L.blurRadius) (flat z) := fog_ok
  exact h.comp (.of_linear flat.toContinuousLinearMap fun _ _ => by dominance only)

variable {L}

public theorem disk_one (hz : Ev (z ∈ L.disk)) : Ev (L.mist z = 1) := by
  have ho : Ev (flat L.o ∈ L.blurSet) := by simpa [blurSet] using L.reach_center
  have e : L.K.Bd (-d-0.002) (z - L.o) := by unfold disk at hz; vdom [hz]
  have h : L.K.Bd (-d-0.002) (flat z - flat L.o) := by
    simp only [← map_sub]
    exact .of_dom (e.dom.clm flat.toContinuousLinearMap)
  exact (fog_one ho h (by price)).mono fun e => e.self_of_nhds

/-- On support of mist. -/
@[expose] public def Active (L : Lens α ι) (z : ℋ Phase) : Prop :=
  Ev (¬ L.mist =ᶠ[𝓝 z] 0)

public theorem disk_active (hz : Ev (z ∈ L.disk)) : L.Active z := by
  unfold Active
  evt [disk_one hz] with he
  exact fun h => one_ne_zero (he.symm.trans h.self_of_nhds)

public theorem Active.well (ha : L.Active z) : L.Well z := by
  rcases fog_cases (S := L.blurSet) (K := L.K) (a := d+0.0015) (t := flat z)
      with h | ⟨u, hu, e⟩
  · exfalso
    apply Ev.not_iff.mp ha
    evt [h]
    exact h.comp_tendsto flat.continuous.continuousAt
  · apply reached (z := flat.symm u) hu
    have : L.K.Bd (-(d+0.0015)) (flat.symm (flat z - u)) :=
      .of_dom (e.dom.clm flat.symm.toContinuousLinearMap)
    simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply] at this
    exact this.mono (by price)

/-- Taking a tiny step along V at z, locally the indicator of
reach can only decrease (we state this in flat coordinates).
Indeed we'll still be in the strip, so reaching after the step
implies reaching before, by prepending the step. -/
theorem one_step (h : L.Well z) (hb : L.K.Lo L.bright (L.Tv z)) :
    Ev (∀ (t : ℝ), t ∈ Set.Icc 0 L.blurRadius →
      ∀ u : X dim, ‖u‖ < 2 * L.blurRadius →
        flat (z + t • L.V z) + u ∈ L.blurSet → flat z + u ∈ L.blurSet) := by
  refine Ev.forall_imp.mpr fun t ht =>
    Ev.forall_imp.mpr fun u hu => ?_
  have eu : L.K.Bd (-(d+0.0015)) u := by dominance
  have estep : Ev (∀ s ∈ Set.Icc 0 t,
      z + flat.symm u + s • L.V z ∈ L.strip ∧
      ‖L.V (z + flat.symm u + s • L.V z) - L.V z‖ ≤ L.tolerance) := by
    refine Ev.forall_imp.mpr fun s hs => inside h hb ?_
    have : L.K.Bd (-(d+0.0015)) s := by vdom [ht, hs]
    simp only [add_assoc, add_sub_cancel_left]
    have hu' : L.K.Bd (-(d+0.0015)) (flat.symm u) :=
      .of_dom (eu.dom.clm flat.symm.toContinuousLinearMap)
    dominance only [this, hu', h.thin.sheet.velocity.kval]
  simp only [blurSet, Set.mem_preimage, map_add, ContinuousLinearEquiv.symm_apply_apply]
  evt [estep, ht]
  rw [add_right_comm]
  exact Route.prepend ht.1 estep

/-- Thus by mollification, directional derivative sign. -/
public theorem mist_decay (ha : L.Active z) (hb : L.K.Lo L.bright (L.Tv z)) :
    Ev (fderiv ℝ L.mist z (L.V z) ≤ 0) := by
  evt [one_step ha.well hb, sym_diff (L.mist_smooth z)] with h hd
  have hr : 0 < L.blurRadius := Real.rpow_pos_of_pos L.K.pos _
  apply le_of_tendsto (hd.hasFDerivAt.hasLineDerivAt _).tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT hr] with t ht
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr (fog_shift_le hr (h t ⟨ht.1.le, ht.2⟩)))

end Lens

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
