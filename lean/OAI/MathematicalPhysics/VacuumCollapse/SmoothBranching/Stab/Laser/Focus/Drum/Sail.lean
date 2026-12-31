module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Integration along a slightly turning generator

This will produce the transport profile in diffraction. We include a
rough all-orders zoom estimate. Zoom the initial variables. On bounded
intervals, the angle of the trajectory, as a function of the initial
variables, has bounded jets: otherwise, stop at first failure for
some finite jet; by the ODE the jet has only changed infinitesimally.
This argument needs no bounds on joint derivatives involving the
integration parameter.

The other main analysis here is the angular estimate. `Voyage.disk`
and `Voyage.origin` give the derivative controls on the result of
integrating. In particular we get **two** good angular derivatives
(on all slices with majorants and at the origin without radial
majorant). The `Feed` structure is designed for the correction term
from `dap_pull`; i.e., a metric wave estimate on the source is used
to propagate this angular regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gust (g : Cloth) (p : ℝ × Z) := wind g p.2
abbrev route (g : Cloth) := odeC (gust g)

def trip (g : Cloth) (z : Z) (s : ℝ) := (route g).flow z.1 z (z.1+s)

/-- Set the radial and time coordinates explicitly. This changes
nothing where the flow is defined. -/
def sail (g : Cloth) (z : Z) (s : ℝ) : Z :=
  (z.1+s,z.2.1-s,(trip g z s).2.2)

def cargo (g : Cloth) (f : Z → ℝ) (z : Z) :=
  -∫ s in Ici (0:ℝ), f (sail g z s)

section
variable {g : Cloth} {z : Z} {s : ℝ}

lemma regular (g : Cloth) : (route g).Good := odeC_good _

private lemma determinant {u : ℝ → N} {v : N} {s : ℝ} (h : HasDerivAt u v s)
    (t : u s ⬝ᵥ v = 0) :
    HasDerivAt (fun r => u r ⬝ᵥ u r) 0 s := by
  have a i : HasDerivAt (fun r => u r i) (v i) s :=
    (ContinuousLinearMap.proj i : N →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h
  have b := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (a i).mul (a i)
  rw [Finset.sum_add_distrib] at b
  change HasDerivAt (fun r => u r ⬝ᵥ u r) (v ⬝ᵥ u s + u s ⬝ᵥ v) s at b
  rwa [dotProduct_comm v,t,zero_add] at b

private lemma rate_line {a b c : ℝ} {u : ℝ → ℝ}
    (h : ∀ r ∈ uIcc a b, HasDerivAt u c r) :
    u b = u a + (b-a)*c := by
  rw [← sub_eq_iff_eq_add']
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt h intervalIntegrable_const]
  simp

private lemma place (l : (route g).Lives z.1 z s) :
    let w := (route g).flow z.1 z s
    w.1 = s ∧ w.2.1 = tau z - s ∧ rad w.2.2 = rad z.2.2 := by
  let u := (route g).flow z.1 z
  have e : u z.1 = z := Evolution.flow_self ..
  have a r (hr : r ∈ uIcc z.1 s) : HasDerivAt u (wind g (u r)) r :=
    (regular g).hasDerivAt ((regular g).uIcc_life l hr)
  have p r (hr : r ∈ uIcc z.1 s) : HasDerivAt (fun r => (u r).1) 1 r := by
    have v := (ContinuousLinearMap.fst ..).hasFDerivAt.comp_hasDerivAt _ (a r hr)
    rw [wind_eq] at v
    exact v

  have y r (hr : r ∈ uIcc z.1 s) :
      HasDerivAt (fun r => (u r).2) (wind g (u r)).2 r :=
    (ContinuousLinearMap.snd ℝ ℝ Y).hasFDerivAt.comp_hasDerivAt _ (a r hr)
  have q r (hr : r ∈ uIcc z.1 s) : HasDerivAt (fun r => (u r).2.1) (-1) r := by
    have v := (ContinuousLinearMap.fst ℝ ℝ N).hasFDerivAt.comp_hasDerivAt _ (y r hr)
    rw [wind_eq] at v
    exact v
  have t r (hr : r ∈ uIcc z.1 s) :=
    determinant (u := fun r => (u r).2.2)
      ((ContinuousLinearMap.snd ℝ ℝ N).hasFDerivAt.comp_hasDerivAt _ (y r hr)) (windy g _)
  change (u s).1 = s ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [rate_line p,e]; ring
  · change (u s).2.1 = _
    rw [rate_line q,e,tau]; ring
  · suffices rad (u s).2.2 ^ 2 = rad z.2.2 ^ 2 from
      (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp this
    rw [rad_sq,rad_sq,rate_line t,e]
    ring

lemma sail_zero (g : Cloth) (z : Z) : sail g z 0 = z := by
  simp [sail,trip,Evolution.flow_self]

lemma tau_sail (g : Cloth) (z : Z) (s : ℝ) : tau (sail g z s) = tau z := by
  unfold tau sail
  ring

lemma sail_trip (h : (route g).Lives z.1 z (z.1+s)) :
    sail g z s = (route g).flow z.1 z (z.1+s) := by
  exact Prod.ext (place h).1.symm (Prod.ext
    ((place h).2.1.trans (by unfold tau sail; ring)).symm rfl)

lemma sail_deriv (h : (route g).Lives z.1 z (z.1+s)) :
    HasDerivAt (sail g z) (wind g (sail g z s)) s := by
  rw [sail_trip h]
  have d := (hasDerivAt_id' s).const_add z.1
  have a := ((regular g).hasDerivAt h).scomp _ d
  rw [one_smul] at a
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.eventually (((regular g).isOpen_life z.1 z).mem_nhds h)]
    with r hr using sail_trip hr

namespace Tidy
variable (t : Tidy g)
include t

lemma breeze (hz : round z) (s : ℝ) : ContDiffAt ℝ ∞ (gust g) (s,z) :=
  (t.wind hz).comp (s,z) contDiffAt_snd

lemma through (hz : round z) (s : ℝ) : (route g).Lives z.1 z s := by
  let I := uIcc z.1 s
  have c : IsCompact I := isCompact_uIcc
  let K := I ×ˢ (((fun r => tau z-r) '' I) ×ˢ unit)
  have k : IsCompact K :=
    c.prod ((c.image (by fun_prop)).prod compact_unit)
  have ready {w : Z} (h : round w) (r : ℝ) : (r,w) ∈ (route g).domain :=
    (t.breeze h r).of_le (show 1 ≤ ∞ by decide)
  refine (regular g).subset_life_of_isCompact isPreconnected_uIcc left_mem_uIcc
    (ready hz _) k (fun _ h => ready h.2.2.2 _) ?_ right_mem_uIcc
  intro r hr l
  obtain ⟨e,a,b⟩ := place l
  exact ⟨e.symm ▸ hr,⟨r,hr,a.symm⟩,b.trans hz⟩

lemma unit (hz : round z) (s : ℝ) : round (sail g z s) :=
  (place (t.through hz (z.1+s))).2.2.trans hz

lemma rate (hz : round z) (s : ℝ) :
    HasDerivAt (sail g z) (Drum.wind g (sail g z s)) s := sail_deriv (t.through hz _)

lemma group (hz : round z) (s r : ℝ) :
    sail g (sail g z s) r = sail g z (s+r) := by
  rw [sail_trip (t.through (t.unit hz s) _)]
  change (route g).flow (z.1+s) (sail g z s) ((z.1+s)+r) = _
  rw [sail_trip (t.through hz _), sail_trip (t.through hz _), add_assoc]
  exact (regular g).flow_flow (t.through hz _) (t.through hz _)

lemma chart (hz : round z) (s : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (sail g)) (z,s) := by
  have a : ContDiffAt ℝ ∞ (route g).flowMap (z.1,z,z.1+s) :=
    (regular g).contDiffAt_flowMap (t.through hz _) (by decide) (by decide)
      fun r _ => t.breeze ((place (t.through hz r)).2.2.trans hz) _
  have u : ContDiffAt ℝ ∞ (Function.uncurry (trip g)) (z,s) :=
    a.comp (f := fun p : Z × ℝ => (p.1.1,p.1,p.1.1+p.2)) (z,s) (by fun_prop)
  exact (contDiffAt_fst.fst.add contDiffAt_snd).prodMk
    ((contDiffAt_fst.snd.fst.sub contDiffAt_snd).prodMk u.snd.snd)

lemma chart_apply {f : Z → E} (h : Sm f) (hz : round z) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : Z × ℝ => f (sail g p.1 p.2)) (z,s) :=
  (h (t.unit hz s)).comp (f := Function.uncurry (sail g)) _ (t.chart hz s)

lemma continuous {f : Z → E} (h : Sm f) (hz : round z) :
    Continuous (fun r => f (sail g z r)) :=
  continuous_iff_continuousAt.mpr fun r =>
    (h (t.unit hz r)).continuousAt.comp (t.rate hz r).continuousAt

end Tidy

/-- Compactly supported as needed to pick up cargo. -/
structure Goods (d : ℝ) (f : Z → ℝ) : Prop where
  pos : 0 < d
  sm : Sm f
  tail (z : Z) : d/2 < z.1 ∨ d < |tau z| → f z = 0

variable {f : Z → ℝ} {d : ℝ}

lemma Goods.field (h : Goods d f) : Field f :=
  field_tau h.sm fun z k => h.tail z (.inr k)

lemma cargo_stop (h : Goods d f) (hs : d/2 < z.1+s) :
    cargo g f z = -∫ r in Icc (0:ℝ) s, f (sail g z r) := by
  unfold cargo
  congr 1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    Icc_subset_Ici_self fun r hr => h.tail _ (.inl ?_)
  have e : s < r := lt_of_not_ge fun e => hr.2 ⟨hr.1,e⟩
  exact hs.trans (by change _ < z.1+r; gcongr)

lemma cargo_end (h : Goods d f) (hs : d/2 < z.1+s) :
    cargo g f =ᶠ[𝓝 z] (fun w => -∫ r in Icc (0:ℝ) s, f (sail g w r)) :=
  ((continuous_fst.add continuous_const).continuousAt.eventually (lt_mem_nhds hs)).mono
    fun _ k => cargo_stop h k

lemma cargo_goods (t : Tidy g) (h : Goods d f) : Goods d (cargo g f) where
  pos := h.pos
  sm := by
    intro z hz
    exact (contDiffAt_setIntegral_compact isCompact_Icc
      (f := fun w r => f (sail g w r)) (fun s _ => t.chart_apply h.sm hz s)
      (by decide)).neg.congr_of_eventuallyEq
        (cargo_end h (s := d-z.1) (by linarith [h.pos]))
  tail z e := by
    have k : EqOn (fun s => f (sail g z s)) (fun _ => 0) (Ici 0) := by
      intro s hs
      apply h.tail
      rw [tau_sail]
      exact e.imp (fun a => lt_of_lt_of_le a (le_add_of_nonneg_right hs)) id
    rw [cargo,setIntegral_congr_fun measurableSet_Ici k]
    simp

lemma cargo_D (t : Tidy g) (h : Goods d f) (hz : round z) :
    D g (cargo g f) z = f z := by
  have a : HasDerivAt (fun s => cargo g f (sail g z s))
      (D g (cargo g f) z) 0 := by
    have v := ((cargo_goods t h).sm (t.unit hz 0)).df.hasFDerivAt.comp_hasDerivAt _
      (t.rate hz 0)
    rw [sail_zero] at v
    exact v
  apply a.unique
  obtain ⟨b,b0,bz⟩ : ∃ b : ℝ, 0 < b ∧ d/2 < z.1+b :=
    ⟨d + |z.1|,by linarith [h.pos, abs_nonneg z.1],
      by linarith [h.pos,neg_le_abs z.1]⟩
  have c := t.continuous h.sm hz
  have v := (intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable 0 b)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).neg
  rw [neg_neg,sail_zero] at v
  refine v.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds b0] with s hs
  have k : d/2 < (sail g z s).1+(b-s) := by change _ < z.1+s+_; linarith
  rw [cargo_stop h k,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.le)]
  simp only [t.group hz]
  simpa using congrArg Neg.neg (intervalIntegral.integral_comp_add_left
    (a := 0) (b := b-s) (fun r => f (sail g z r)) s)

end

/-! ## Stopping a jet -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : E → ℝ → F} {k : ℕ}

def along (k : ℕ) (f : E → ℝ → F) (s : ℝ) := jnorm k (fun w => f w s) 0
abbrev Sailing (f : E → ℝ → F) := ∀ s, ContDiffAt ℝ ∞ (Function.uncurry f) (0,s)

lemma along_cont (h : Sailing f) : Continuous (along k f) := by
  have a : Continuous (fun s => f 0 s) :=
    continuous_iff_continuousAt.mpr fun s =>
      (h s).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  unfold along
  induction k generalizing F with
  | zero => simpa only [jnorm_zero] using a.norm
  | succ k ih =>
    let v := fun w s => fderiv ℝ (fun w => f w s) w
    have d : Sailing v := by
      intro s
      exact ContDiffAt.fderiv (f := fun p : E × ℝ => fun w => f w p.2)
        ((h s).comp ((0,s),0) (contDiffAt_snd.prodMk contDiffAt_fst.snd))
        contDiffAt_fst (by decide)
    simp only [jnorm_succ']
    exact a.norm.max (ih d (continuous_iff_continuousAt.mpr fun s =>
      (d s).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)))

structure Departure (f g : E → ℝ → F) : Prop where
  route : Sailing f
  speed : Sailing g
  start : ∀ w, f w 0 = 0
  deriv (s : ℝ) :
    ∀ᶠ p : E × ℝ in 𝓝 (0,s), HasDerivAt (f p.1) (g p.1 p.2) p.2

variable [CompleteSpace F]

lemma advance (h : Departure f g) {s : ℝ} (hs : 0 ≤ s) :
    along k f s ≤ ∫ r in Icc 0 s, along k g r := by
  have e : (fun w => f w s) =ᶠ[𝓝 0] (fun w => ∫ r in Icc 0 s, g w r) := by
    have d r := ((h.speed r).of_le (show 1 ≤ ∞ by decide)).eventually (by decide)
    filter_upwards [isCompact_uIcc (a := (0:ℝ)) (b := s)
      |>.eventually_forall_of_forall_eventually (P := fun w r =>
        HasDerivAt (f w) (g w r) r ∧ ContDiffAt ℝ 1 (Function.uncurry g) (w,r))
        (fun r _ => (h.deriv r).and (d r))] with w p
    have c : ContinuousOn (g w) (uIcc 0 s) := fun r hr =>
      ((p r hr).2.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => (p r hr).1)
        (c.intervalIntegrable),h.start,sub_zero]
  unfold along
  rw [jnorm_congr e]
  refine jnorm_le_iff.mpr fun j hj => ?_
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc (fun r _ =>
    (h.speed r).of_le (WithTop.coe_le_coe.mpr le_top))]
  exact norm_integral_le_of_norm_le
    ((along_cont h.speed).continuousOn.integrableOn_compact isCompact_Icc)
    (.of_forall fun _ => iteratedFDeriv_le_jnorm hj)

lemma start_stop {u : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : Continuous u) (h0 : u 0 ≤ 1) (he : 1 ≤ u s) :
    ∃ t ∈ Icc 0 s, u t = 1 ∧ ∀ r ∈ Icc 0 t, u r ≤ 1 := by
  obtain ⟨p,hp,e⟩ := intermediate_value_Icc hs h.continuousOn ⟨h0,he⟩
  obtain ⟨t,⟨ht,et⟩,l⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq h continuous_const)).exists_isLeast
      ⟨p,hp,e⟩
  refine ⟨t,ht,et,fun r hr => ?_⟩
  by_contra! high
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc hr.1 h.continuousOn ⟨h0,high.le⟩
  have lt : t ≤ q := l ⟨⟨hq.1,(hq.2.trans hr.2).trans ht.2⟩,eq⟩
  exact high.ne ((le_antisymm hq.2 (hr.2.trans lt)) ▸ eq.symm)

open Gauge

lemma launch {f g : Hy (E → ℝ → F)} {s : Hy ℝ}
    (h : Ev (Departure f g)) (hs : Ev (0 ≤ s))
    (est : ∀ k : ℕ, Major volume fun r c => Ev (r ∈ Icc 0 s) →
      JetAt Budget.base k 1 (fun w => f w r) 0 →
        along k g r ≺₀ c^2) :
    SmoothJetAt Budget.base 1 (fun w => f w s) 0 := by
  have sm (r : Hy ℝ) : Ev (ContDiffAt ℝ ∞ (fun w => f w r) 0) :=
    h.mono fun h => (h.route r).comp (f := fun w => (w,r)) _ (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨fun k => ?_,fun _ => sm s⟩
  have small (r : Hy ℝ) (hr : Ev (along k f r ≤ 1)) :
      JetAt Budget.base k 1 (fun w => f w r) 0 := by
    have e : Ev (0 ≤ along k f r) := .of_forall (jnorm_nonneg ..)
    refine ⟨(sm r).mono fun a => a.of_le (WithTop.coe_le_coe.mpr le_top),?_⟩
    change along k f r ≲[_] _
    ugrow [hr,e]
  apply small
  by_contra ne
  have stop : Ev (∃ t ∈ Icc 0 s, along k f t = 1 ∧ ∀ r ∈ Icc 0 t, along k f r ≤ 1) := by
    have high : Ev (1 ≤ along k f s) := by ugrow [ne]
    filter_upwards [h,hs,high] with i h hs high
    exact start_stop hs (along_cont h.route) (by simp [along,h.start,jnorm_const]) high
  obtain ⟨t,ht⟩ := ev_exists.mp stop
  have a : along k g ≺₀g[L1 (volume.restrict (Icc 0 t))] 1 := by
    refine gbound_major_one.mpr ((Major.restrict_iff (.of_forall measurableSet_Icc)).mpr ?_)
    majorize [est k] with r c p hr
    have v := p ((hr.and ht).mono fun z => ⟨z.1.1,z.1.2.trans z.2.1.2⟩)
      (small r ((hr.and ht).mono fun z => z.2.2.2 r z.1))
    ugrow [v]
  have l : Ev (1 ≤ ∫ r in Icc 0 t, along k g r) :=
    (h.and ht).mono fun z => z.2.2.1 ▸ advance z.1 z.2.1.1
  exact ne (by ugrow [l,a.lintegral_real])

end

def spin (g : Cloth) (z : Z) := (wind g z).2.2

lemma sail_depart {g : Cloth} {z : Z} (t : Tidy g) (hz : round z)
    (r d : ℝ) :
    Departure
      (fun w s => (sail g (zoomZ r d 1 z w) s).2.2 - (zoomZ r d 1 z w).2.2)
      (fun w s => spin g (sail g (zoomZ r d 1 z w) s)) := by
  let V (p : Z × ℝ) := zoomZ r d 1 z p.1
  have v : ContDiff ℝ ∞ V := by unfold V zoomZ; fun_prop
  have v0 (s) : V (0,s) = z := zoomZ_zero ..
  have chart s :
      ContDiffAt ℝ ∞ (fun p => sail g (V p) p.2) (0,s) := by
    refine ContDiffAt.comp (f := fun p => (V p,p.2)) (g := Function.uncurry (sail g))
      _ ?_ (v.contDiffAt.prodMk contDiffAt_snd)
    simpa only [v0] using t.chart hz s
  refine ⟨fun s => (chart s).snd.snd.sub v.contDiffAt.snd.snd,
    fun s => ?_, fun w => by rw [sail_zero,sub_self],fun s => ?_⟩
  · have hw : round (sail g (V (0,s)) s) := by rw [v0]; exact t.unit hz s
    exact ((t.wind hw).comp (0,s) (chart s)).snd.snd
  · have e : ∀ᶠ p in 𝓝 ((0,s) : Z × ℝ),
        (route g).Lives (V p).1 (V p) ((V p).1+p.2) :=
      (v.continuous.fst.prodMk (v.continuous.prodMk
        (v.continuous.fst.add continuous_snd))).continuousAt
        ((regular g).isOpen_flowSet.mem_nhds (t.through (show round (V (0,s)) by rwa [v0]) _))
    let L : Z →L[ℝ] N := (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)
    exact e.mono fun p hp =>
      (L.hasFDerivAt.comp_hasDerivAt _ (sail_deriv hp)).sub_const (V p).2.2

structure Floats (r d : Hy ℝ) (g : Hy Cloth) : Prop where
  tidy : Ev (Tidy g)
  drift : Major volume fun x c => ∀ z : Hy Z, Ev (z.1 = x ∧ round z) →
    ∃ A : Hy ℝ, Lens Budget.base r d 1 z A (spin g) ∧ A ≺₀ c^2

namespace Floats
variable {g : Hy Cloth} {z : Hy Z} {r d s : Hy ℝ}

lemma angle (h : Floats r d g) (hz : Ev (round z)) (hs : Ev (0 ≤ s)) :
    Lens Budget.base r d 1 z 1 (fun w => (sail g w s).2.2) := by
  have n : Lens Budget.base r d 1 z 1 (fun w => w.2.2) :=
    Lens.normal hz (by ugrow [])
  suffices Lens Budget.base r d 1 z 1 (fun w => (sail g w s).2.2 - w.2.2) by
    simpa using this.add n
  refine launch ((h.tidy.and hz).mono fun p => sail_depart p.1 p.2 r d) hs fun k => ?_
  majorize [major_pull (.of_forall (measurePreserving_add_left volume z.1)) h.drift] with u c p _ j
  have hw := (h.tidy.and hz).mono fun l => l.1.unit l.2 u
  obtain ⟨A,a,low⟩ := p (sail g z u) (hw.mono fun e => ⟨rfl,e⟩)
  have m : JetAt Budget.base k 1 (fun w => (sail g (zoomZ r d 1 z w) u).2.2) 0 := by
    simpa using j.add (n.jet k)
  have i := (sj_id_zero Z).jet k
  let v : Hy (Z → Z) := fun w =>
    (w.1,w.2.1,(sail g (zoomZ r d 1 z w) u).2.2 - (sail g z u).2.2)
  have jet : JetAt Budget.base k 1 v 0 :=
    i.fst.prodMk (i.snd.fst.prodMk (m.sub
      ((JAt.const (s := True) (by ugrow [direction_cost hw])).jet k)))
  have cost : JetAt Budget.base k A (fun w => spin g (sail g (zoomZ r d 1 z w) u)) 0 := by
    refine (jet.comp_left ((a.jet k).congr_point (.of_forall (by simp [v,Prod.ext_iff]))) (.const k)).congr ?_
    refine .of_forall (.of_forall fun w => congrArg (spin g) ?_)
    simp [sail,v,zoomZ,stretch_eq,Prod.ext_iff]
    constructor <;> ring
  unfold along
  ugrow [cost.bound,low]

variable {b : Budget} {n A : Hy ℝ}

lemma boarding (h : Floats r d g) (o : Open (n*r) (n*d) n) (hn : n ≲[b] 1)
    (hz : Ev (round z)) (hs : Ev (0 ≤ s)) {f : Hy (Z → E)}
    (k : Lens b (n*r) (n*d) n (sail g z s) A f) :
    Lens b (n*r) (n*d) n z A (fun w => f (sail g w s)) := by
  refine k.via o (.of_forall (by simp)) ?_ ?_ ?_
  · simpa [sail] using (Lens.r_coord (b := b) (r := n*r) (t := n*d) (n := n) (z := z))
  · simpa [sail] using (Lens.t_coord (b := b) (r := n*r) (t := n*d) (n := n) (z := z))
  · have i : SmoothJetAt b n (fun w : Z => n • w) 0 :=
      ((JAt.const (A := n) (by ugrow [])).smul (JAt.id (by ugrow []))).mono (by ugrow [])
    have a := (angle h hz hs).mono_budget b.base_le
    refine ((sj_variation i (a.congr_point (.of_forall (by simp))) hn).mono (by ugrow [])).congr ?_
    refine .of_forall (.of_forall fun w => ?_)
    have e : zoomZ r d 1 z (n • w) = zoomZ (n*r) (n*d) n z w := by
      simp [zoomZ,stretch_eq]
      constructor <;> ring
    simp only [e,smul_zero,zoomZ_zero]

end Floats

variable {b : Budget} {A : Hy ℝ}

lemma sj_sum_continuum {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {f : Hy (E → G → F)} {x : Hy E} {k : Hy (Set G)}
    (hk : Ev (IsCompact k))
    (hc : Ev (∀ y ∈ k, ContDiffAt ℝ ∞ (Function.uncurry f) (x,y)))
    (h : ∀ y : Hy G, Ev (y ∈ k) → SmoothJetAt b A (fun w => f w y) x) :
    SmoothJetAt b (A * μ.real k) (fun w => ∫ y in k, f w y ∂μ) x := by
  refine ⟨fun n => JetAt.setIntegral_compact' hk (fun y hy => ?_) (fun y hy => (h y hy).jet n),
    fun _ => ?_⟩
  · exact (hc.and hy).mono fun p => (p.1 _ p.2).of_le (WithTop.coe_le_coe.mpr le_top)
  · exact (hk.and hc).mono fun p => contDiffAt_setIntegral_compact p.1 p.2 (by decide)

lemma cargo_lens {r d n : Hy ℝ} {g : Hy Cloth} {z : Hy Z} {f : Hy (Z → ℝ)}
    (h : Floats r d g) (o : Open (n*r) (n*d) n) (hn : n ≲[b] 1)
    (hf : Ev (Goods d f))
    (k : ∀ z : Hy Z, Ev (round z) → Lens b (n*r) (n*d) n z A f)
    (hz : Ev (round z)) (l : Ev (d/2 < z.1+1)) :
    Lens b (n*r) (n*d) n z A (cargo g f) := by
  let u := fun [UIdx] w s => f (sail g (zoomZ (n*r) (n*d) n z w) s)
  have p : SmoothJetAt b (A*volume.real (Icc (0:ℝ) 1))
      (fun w => ∫ s in Icc 0 1, u w s) 0 := by
    refine sj_sum_continuum (.of_forall (fun [_] => isCompact_Icc)) ?_
      (fun s hs => h.boarding o hn hz (hs.mono fun a => a.1)
        (k _ ((h.tidy.and hz).mono fun a => a.1.unit a.2 s)))
    filter_upwards [h.tidy,hz,hf] with i t hz hf s _
    refine ContDiffAt.comp (g := fun p : Z × ℝ => f (sail g p.1 p.2))
      (f := fun p : Z × ℝ => (zoomZ (n*r) (n*d) n z p.1,p.2)) _ ?_ (by unfold zoomZ; fun_prop)
    simpa only [zoomZ_zero] using t.chart_apply hf.sm hz s
  refine (p.neg.mono (by ugrow [])).congr ?_
  filter_upwards [hf,l] with i hf l
  have e : Tendsto (zoomZ (n*r) (n*d) n z) (𝓝 0) (𝓝 z) := by
    nth_rw 2 [← zoomZ_zero (n*r) (n*d) n z]
    apply ContinuousAt.tendsto; unfold zoomZ; fun_prop
  exact (cargo_end hf l).comp_tendsto e

/-! ## Profile theorem -/

variable {W : Scale} {d s L m : Hy ℝ}

/-- Packages the order comparisons. `d` working size; `s` target
gain; `m` joining scale; `L` extent bound for the source. -/
structure Spacing (W : Scale) (d s L m : Hy ℝ) : Prop where
  area : Ev (0 < d) ∧ d ≺ 1 ∧ 1 ≲[W.sub] d
  gain : Ev (0 < s) ∧ s ≺[W.sub] 1 ∧ W.a ≺[W.sub] s^100
  extent : Ev (0 < L) ∧ (W.a^2 ≲[W.sub] L) ∧ L ≲[W.sub] 1
  seam : Ev (0 < m) ∧ (h W ≲[W.sub] m) ∧ m ≲[W.sub] W.a^2/s
  waist : L / (W.K*m) ≲[W.sub] W.a^2*s

lemma axes (W : Scale) :
    Ev (0 < W.K ∧ 0 < W.a ∧ 0 < h W ∧ W.a^4 = W.K⁻¹) ∧
      ((h W)^2 ≐ W.a^7) ∧ W.a ≺[W.sub] 1 := by
  unfold h
  constructor <;> [skip; constructor]
  all_goals ugrow [W.K_pos,W.a_pos,W.a_pow,W.a_sub]

abbrev Grain (W : Scale) (z : Hy Z) (A : Hy ℝ) (f : Hy (Z → E)) :=
  Lens W.sub (h W*W.K⁻¹) (h W) (h W) z A f

abbrev Belt (d r : Hy ℝ) := Ev (|r| ≤ d)

lemma grain_open (W : Scale) : Open (h W*W.K⁻¹) (h W) (h W) := by
  unfold Open
  ugrow [axes W]

namespace Spacing
variable (P : Spacing W d s L m)
include P

lemma belt0 : Belt d 0 := P.area.1.mono fun h => by simpa using h.le
lemma band : Ev (d ≤ far W) := by ugrow [P.area,far_huge W]
lemma margin : m ≺[W.sub] d := by ugrow [P.seam,P.gain,P.area]
lemma richness :
    (L ≐[W.poly] 1) ∧ (s ≐[W.poly] 1) ∧ (m ≐[W.poly] 1) ∧ h W ≐[W.poly] 1 := by
  have h' : h W ≐[W.poly] 1 := by ugrow [(axes W).2.1,W.a_poly]
  have s' : s ≐[W.poly] 1 := by ugrow [P.gain,W.a_poly,W.sub_le]
  exact ⟨by ugrow [P.extent,W.a_poly,W.sub_le],s',
    by ugrow [P.seam,h',s',W.a_poly,W.sub_le],h'⟩

lemma cargo {g : Hy Cloth} {f : Hy (Z → ℝ)} {z : Hy Z}
    (hg : Floats W.K⁻¹ d g)
    (hf : Ev (Goods d f))
    (k : ∀ z : Hy Z, Ev (round z) → Grain W z A f)
    (hz : Ev (round z)) (l : Belt d z.1) :
    Grain W z A (cargo g f) := by
  have o : Open (h W * W.K⁻¹) (h W*d) (h W) := by unfold Open; ugrow [axes W,P.area]
  have le : Ev (d / 2 < z.1 + 1) := by
    have a : Ev (d < 1/2) := by ugrow [P.area]
    filter_upwards [l,a] with i u v
    linarith [abs_le.mp u]
  refine (cargo_lens (A := A) hg o (by ugrow [axes W]) hf
    (fun z hz => (k z hz).shrink (grain_open W) (by ugrow []) (by ugrow [P.area]) (by ugrow []))
    hz le).shrink o (by ugrow []) (by ugrow [P.area]) (by ugrow [])

variable {r t : Hy ℝ}

omit P in lemma between (hr : Belt d r) (ht : Belt d t) :
    Ev (∀ x ∈ uIcc r t, |x| ≤ d) := (hr.and ht).mono fun h _ hx =>
  abs_le.mpr (ordConnected_Icc.uIcc_subset (abs_le.mp h.1) (abs_le.mp h.2) hx)

lemma strip (hr : Belt d r) (ht : Belt d t) :
    Ev (uIcc r t ⊆ Icc (-(far W)) (far W)) :=
  ((between hr ht).and P.band).mono fun h _ hx => abs_le.mp ((h.1 _ hx).trans h.2)

lemma self : Belt d d := P.area.1.mono fun h => (abs_of_pos h).le

lemma plump : Radii W fun r q => Belt d r →
    Ev (0 < q) ∧ (1 ≲[W.sub] q) ∧ R W r + W.a ≺ q^2 := by
  rings [radii_pos W,radii_far W,radii_tiny W P.area.2.1] with r q h j k l
  exact ⟨h.mono (·.2),j ((l.and P.band).mono fun p => p.1.trans p.2),
    k (l.mono fun p => p.trans (le_abs_self _))⟩

lemma cost (l : Belt d r) : R W r + W.a ≺ 1 := by
  unfold Belt at l
  ugrow [l,Rprops W r,axes W,P.area]

end Spacing

structure Current (W : Scale) (g : Hy Cloth) (z : Hy Z) : Prop where
  tiny i j : checkered g i j z ≺ 1
  commute : Commuting Budget.base g z ((R W z.1 + W.a) / R W z.1)
  bend i : R W z.1 * drift g i z ≲[W.sub] R W z.1 + W.a^2
  temporal i : R W z.1 * Dt (drift g i) z ≲[W.sub] 1

structure Waters (W : Scale) (d : Hy ℝ) (g : Hy Cloth) : Prop where
  tidy : Ev (Tidy g)
  floats : Floats W.K⁻¹ d g
  slow : SlowTurning W (drift g)
  current (z : Hy Z) : Ev (round z) → Belt d z.1 → Current W g z

structure Feed (W : Scale) (d s L m : Hy ℝ) (g : Hy Cloth)
    (f e : Hy (Z → ℝ)) : Prop where
  goods : Ev (Goods d f)
  endcap : Ev (Goods d e)
  crude : ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ z : Hy Z, Ev (round z) → Grain W z A f
  seam : Ev (∀ z, round z → |z.1| ≤ 4*m → f z = 0 ∧ e z = 0)
  costs : Disk W fun z M =>
    (R W z.1 * f z ≲[W.sub] L*s^8*M) ∧
    (R W z.1 * Dt f z ≲[W.sub] M) ∧
    (e z ≲[W.sub] L*M) ∧
    R W z.1 * (dap g f z + D g e z) ≲[W.sub] L*M

structure Voyage (W : Scale) (d s L m : Hy ℝ) (g : Hy Cloth)
    (f e y : Hy (Z → ℝ)) : Prop where
  P : Spacing W d s L m
  waters : Waters W d g
  feed : Feed W d s L m g f e
  goods : Ev (Goods d y)
  eqn : Ev (∀ z, round z → D g y z = f z)
  crude : ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ z : Hy Z, Ev (round z) →
    Belt d z.1 → Grain W z A y

variable {g : Hy Cloth}
variable {f e y : Hy (Z → ℝ)}

lemma journey (P : Spacing W d s L m) (g0 : Waters W d g)
    (hf : Feed W d s L m g f e) :
    Voyage W d s L m g f e (cargo g f) where
  P := P
  waters := g0
  feed := hf
  goods := (g0.tidy.and hf.goods).mono fun h => cargo_goods h.1 h.2
  eqn := (g0.tidy.and hf.goods).mono fun h _ hz => cargo_D h.1 h.2 hz
  crude := hf.crude.imp fun _ h => ⟨h.1, fun _ => P.cargo g0.floats hf.goods h.2⟩

section
variable {d : ℝ} {f e : Z → ℝ}

lemma Goods.dz (h : Goods d f) {v : Z → Z} (k : Sm v) :
    Goods d (dz v f) where
  pos := h.pos
  sm _ hz := (h.sm hz).dz (k hz)
  tail z hz := by
    have t : f =ᶠ[𝓝 z] (fun _ => 0) := by
      rcases hz with a|a
      · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds a)] with w b
          using h.tail w (.inl b)
      · filter_upwards [tau_sm.continuousAt.abs.eventually (lt_mem_nhds a)] with w b
          using h.tail w (.inr b)
    rw [dz_congr t,dz_const]

lemma Goods.dt (h : Goods d f) : Goods d (Dt f) := h.dz fun _ _ => st
lemma Goods.o (h : Goods d f) (i : Idx) : Goods d (O i f) := h.dz fun _ _ => so i

lemma Goods.dtN (h : Goods d f) (n : ℕ) : Goods d (dtN n f) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.dt

def charge (g : Cloth) (y e : Z → ℝ) (z : Z) := dap g y z + e z

lemma Goods.charge {g : Cloth} (h : Goods d f) (p : Goods d e) (t : Tidy g) :
    Goods d (charge g f e) where
  pos := h.pos
  sm _ hz := ((h.field.dap t).sm hz).add (p.sm hz)
  tail z hz := by
    have a i j := ((h.o i).o j).tail z hz
    simp [Drum.charge,dap,lap,a,p.tail z hz]

end

lemma initial (h : Ev (Goods d f)) :
    Slice (fun u C => f (d,u) ≲[b] A*C) := by
  majorize [] with u C
  have e : Ev (f (d,u) = 0) := h.mono fun h => h.tail _ (.inl (half_lt_self h.pos))
  ugrow [e]

lemma charge_deriv {g : Cloth} {y e f : Z → ℝ}
    (hg : Tidy g) (hy : Field y) (he : Sm e) (hf : Sm f)
    (k : ∀ z, round z → D g y z = f z) {z : Z} (hz : round z) :
    run (drift g) (charge g y e) z =
      (D g (dap g y) z - dap g (D g y) z) + (dap g f z + D g e z) := by
  rw [D_run,dap_on g hz (hg.D hy.sm) hf (.of_forall k)]
  exact (dz_add ((hy.dap hg).sm hz) (he hz)).trans (by abel)

namespace Voyage
variable (v : Voyage W d s L m g f e y) {r : Hy ℝ}
include v

lemma field : Ev (Field y) := v.goods.mono fun h => h.field

lemma low (l : Belt d r) :
    Slice (fun u C => y (r,u) ≲[W.sub] L*s^8*C) := by
  refine transport v.field v.waters.slow (initial v.goods) (v.P.strip v.P.self l) ?_
  drum [v.feed.costs,disk_round] with z M p hz _
  have q : Ev (run (drift g) y z = f z) :=
    (v.eqn.and hz).mono fun h => by rw [D_run,h.1 z h.2]
  ugrow [q,p.1]

lemma high {A : Hy ℝ} (l : Belt d r)
    (dap_cost : Slice fun u C => dap g y (r,u) ≲[b] A*C) :
    Slice (fun u C => (lap y (r,u) ≲[b] A*C) ∧ ∀ i j, O i (O j y) (r,u) ≲[b] A*C) := by
  have p : energy (lap y) r ≲[b] A^2 := by
    refine lap_elliptic (err := fun z => lap y z - dap g y z) v.field ?_
    majorize [slice_round,dap_cost] with u C h q
    refine ⟨by simpa using q,fun B oo => ?_⟩
    have k := v.waters.current (r,u) h l
    simp only [dap,sub_add_cancel_left]
    pick_terms with i a j c
    ugrow [a,c,k.tiny j i,oo j i]
  majorize [(slice_price (v.field.mono fun h => h.lap)).mp p,lap_second v.field p]
    with u C a b
  exact ⟨a,b⟩

lemma flux_cost (l : Belt d r) :
    Slice (fun u C => charge g y e (r,u) ≲[W.sub] L*C) := by
  have h := (v.goods.and (v.feed.endcap.and v.waters.tidy)).mono fun p =>
    p.1.charge p.2.1 p.2.2
  refine carry (h.mono fun h => h.field) v.waters.slow (initial h) ?_
  intro M big
  have costs := v.feed.costs
  unfold Disk at costs
  rings [costs,v.P.plump] with t q p plump k stop
  have belt : Belt d t :=
    (k.and (Spacing.between v.P.self l)).mono fun p => p.2 _ p.1
  obtain ⟨pos,thick,tiny⟩ := plump belt
  -- Even if q is small in the base order, we cannot lose on
  -- commutators in Gronwall. Use 1+q times M.
  have hi := v.high (b := Budget.base) (A := M*(1+q)) belt (by
    majorize [p,stop] with u C p a
    unfold charge at a
    ugrow [p.2.2.1,a,big,pos])
  have lo : Slice (fun u C => y (t,u) ≲[Budget.base] M*(1+q)*C) :=
    (v.low belt).mono fun _ _ a => by ugrow [a,big,pos,v.P.gain]
  have mid := lap_first (D := M*(1+q)) v.field lo
    (hi.mono fun _ _ a => a.1) (by ugrow [])
  majorize [p,hi,mid,slice_round] with u C p hi mid hz
  have current := v.waters.current (t,u) hz belt
  have err := dap_commute current.commute
    (v.waters.tidy.and ((v.field.mono fun h => h.sm).and hz))
    mid hi.2
  have eq : Ev (run (drift g) (charge g y e) (t,u) =
      (D g (dap g y) (t,u) - dap g (D g y) (t,u)) + (dap g f (t,u) + D g e (t,u))) := by
    filter_upwards [v.waters.tidy,v.field,v.feed.endcap,v.feed.goods,v.eqn,hz]
      with i t a b c k hz using charge_deriv t a b.sm c.sm k hz
  ugrow [eq,p.2.2.2,big,thick,pos,err,tiny,v.P.cost belt]

structure Loaded (W : Scale) (d L : Hy ℝ) (e : Hy (Z → ℝ)) (r q : Hy ℝ) : Prop where
  l : Belt d r
  thick : 1 ≲[W.sub] q
  cost : Slice fun u C => e (r,u) ≲[W.sub] L*(q*C)

lemma loads :
    Radii W (fun r q => Belt d r → Loaded W d L e r q) := by
  have c := v.feed.costs
  unfold Disk at c
  rings [c,v.P.plump] with r q c p l
  exact ⟨l,(p l).2.1,c.mono fun _ _ a => a.2.2.1⟩

lemma axis : Loaded W d L e 0 1 := by
  refine ⟨v.P.belt0, by ugrow [],?_⟩
  majorize [slice_round] with u C h
  have p : Ev (e (0,u) = 0) := by
    filter_upwards [v.feed.seam,h,v.P.seam.1] with i k h m
    exact (k (0,u) h (by simp; positivity)).2
  ugrow [p]

variable {q : Hy ℝ}

lemma angular (h : Loaded W d L e r q) :
    Slice (fun u C =>
      (∀ i, O i y (r,u) ≲[W.sub] L*s^4*(q*C)) ∧
      ∀ i j, O i (O j y) (r,u) ≲[W.sub] L*(q*C)) := by
  have hi := v.high (b := W.sub) (A := L*q) h.l (by
    majorize [v.flux_cost h.l,h.cost] with u C a b
    unfold charge at a
    ugrow [a,b,h.thick])
  have mid := lap_first (D := L*s^4*q) v.field (v.low h.l)
    (hi.mono fun _ _ a => a.1) (by ugrow [h.thick])
  majorize [hi,mid] with u C a b
  exact ⟨fun i => by ugrow [b i], fun i j => by ugrow [a.2 i j]⟩

lemma speed (l : Belt d r) :
    Slice (fun u C => Dt y (r,u) ≲[W.sub] C) := by
  suffices Slice (fun u C => Dt y (r,u) ≲[W.sub] 1*C) by simpa using this
  have h := v.goods.mono fun h => h.dt
  refine transport (h.mono fun h => h.field) v.waters.slow (initial h)
    (v.P.strip v.P.self l) ?_
  have c := v.feed.costs
  unfold Disk at c ⊢
  rings [c,v.loads] with t q p load
  dsimp only
  apply slice_all
  intro ht
  have lt' : Belt d t := (ht.and (Spacing.between v.P.self l)).mono fun p => p.2 _ p.1
  majorize [slice_round,p,v.angular (load lt')] with u C hz p a
  have eq : Ev (run (drift g) (Dt y) (t,u) =
      Dt f (t,u) - ∑ i, Dt (drift g i) (t,u) * O i y (t,u)) := by
    filter_upwards [v.waters.tidy,v.field,v.feed.goods,v.eqn,hz]
      with j k y f h hz
    rw [D_run,D_dt k hz (y.sm hz)]
    congr 1
    exact dz_on hz (k.D y.sm hz) (f.sm hz) tt (.of_forall h)
  pick_terms in eq with i b
  ugrow [eq,p.2.1,b,(v.waters.current (t,u) hz lt').temporal i,a.1 i,
    v.P.extent,v.P.gain]

end Voyage

lemma Field.returnGoods {d : ℝ} {y : Z → ℝ} (h : Goods d y) :
    Field (returnWave y) := by
  refine field_tau (d := d) ?_ ?_
  · intro z hz
    exact (h.sm (show round (0,tau z,z.2.2) from hz)).comp
      (f := fun w => (0,tau w,w.2.2)) z
      (contDiffAt_const.prodMk (tau_sm.prodMk contDiffAt_snd.snd))
  · intro z hz
    exact h.tail _ (.inr (by simpa [tau] using hz))

lemma D_return {y : Z → ℝ} {z : Z} (h : Sm y) (hz : round z) (g : Cloth) :
    D g (returnWave y) z = ∑ i, drift g i z * returnWave (O i y) z := by
  let u : Z →L[ℝ] Z := .prod 0 (.prod
    (((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)) +
      ContinuousLinearMap.fst ..)
    ((ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)))
  change fderiv ℝ (y ∘ u) z (wind g z) = _
  have w : u (wind g z) = ∑ i, drift g i z • vo i (u z) := by
    rw [wind_eq]
    simp [u,vo,Prod.ext_iff,Prod.fst_sum,Prod.snd_sum]
  rw [fderiv_comp z (h (show round (u z) from hz)).df u.differentiableAt,
    u.fderiv,ContinuousLinearMap.comp_apply,w,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

namespace Voyage
variable (v : Voyage W d s L m g f e y)
include v

lemma shore {r : Hy ℝ} (k : Belt (4*m) r) :
    Slice (fun u C => y (r,u) - returnWave y (r,u) ≲[W.sub] W.a^2*s^3*C) := by
  have l : Belt d r := by unfold Belt at *; ugrow [k,v.P.margin,v.P.area]
  have h := v.goods.mono fun h => h.field.sub (Field.returnGoods h)
  refine transport h v.waters.slow ?_ (v.P.strip v.P.belt0 l) ?_
  · majorize [] with u C
    simp [returnWave,tau]
    ugrow []
  unfold Disk
  rings [v.P.plump] with t q p
  majorize [slice_shift (v.angular v.axis) t,slice_round] with u C a hz ht
  have small : Belt (4*m) t :=
    (k.and ht).mono fun p => (abs_le.mpr (ordConnected_Icc.uIcc_subset
      (show 0 ∈ Icc (-(4*m)) (4*m) from abs_le.mp (by simpa using (abs_nonneg _).trans p.1))
      (abs_le.mp p.1) p.2))
  have l' : Belt d t := (ht.and (Spacing.between v.P.belt0 l)).mono fun p => p.2 _ p.1
  have eq : Ev (run (drift g) (fun z => y z - returnWave y z) (t,u) =
      0 - ∑ i, drift g i (t,u) * O i y (0,u.1+t,u.2)) := by
    filter_upwards [v.goods,v.eqn,v.feed.seam,hz,small] with i h eqn k hz l
    rw [D_run]
    refine (dz_sub (h.sm hz) ((Field.returnGoods h).sm hz)).trans ?_
    change D g y (t,u) - D g (returnWave y) (t,u) = _
    rw [eqn _ hz,(k _ hz l).1,D_return h.sm hz]
    rfl
  have bound : R W t + W.a^2 ≲[W.sub] W.a^2/s := by
    unfold Belt at small
    ugrow [small,v.P.seam,v.P.gain,Rprops W t,axes W]
  pick_terms in eq with i b
  ugrow [eq,b,(v.waters.current (t,u) hz l').bend i,bound,a.1 i,(p l').2.1,v.P.extent]

end Voyage

/-! ## Temporal jets by slice interpolation -/

open Gauge

lemma slice_room (b : ℝ) :
    Slice fun u C => Belt b u.1 → 1 ≲ C := by
  have h : (fun _ => (1:ℝ)) ≲g[Budget.base,L1 (side.restrict (block b))] 1 :=
    GBound.lof_integral
      (.of_forall (continuousOn_const.integrableOn_compact (compact_block b)))
      (by ugrow [])
  majorize [slice_round,(Major.restrict_iff
    (.of_forall (compact_block b).measurableSet)).mp h.major1] with u C p q l
  have e : Ev (u ∈ block b) := (p.and l).mono fun h => ⟨abs_le.mp h.2,h.1⟩
  ugrow [q e]

variable {r B : Hy ℝ}

lemma time_tail (le : B ≲[W.poly] A) :
    ∀ᶠ n : ℕ in atTop, B / h W ^ n ≲[W.sub] A * W.K^n := by
  obtain ⟨k,e⟩ := W.poly_iff.mp le
  have a : Ev (0 < h W ∧ 0 < W.K ∧ W.K ≤ (W.K*h W)^9 ∧ 1 < W.K*h W) := by
    ugrow [axes W]
  filter_upwards [eventually_ge_atTop (9*k)] with n hn
  have q : Ev (|B/h W^n| ≤ |A*W.K^n|) := by
    filter_upwards [a,e] with i a e
    rcases a with ⟨p,p',le,gt⟩
    rw [abs_div,abs_of_pos (pow_pos p n),div_le_iff₀ (pow_pos p n),abs_mul,
      abs_of_pos (pow_pos p' n),mul_assoc,← mul_pow,mul_comm]
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    refine (pow_le_pow_left₀ p'.le le k).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ gt.le hn
  ugrow [q]

lemma Grain.dtN {f : Hy (Z → E)} {z : Hy Z} (k : Grain W z B f) (n : ℕ) :
    Grain W z (B/h W^n) (dtN n f) := by
  induction n with
  | zero => simpa [Drum.dtN] using k
  | succ n ih => simpa only [Drum.dtN,pow_succ,← div_div] using ih.dt (grain_open W)

def Rough (W : Scale) (d : Hy ℝ) (f : Hy (Z → ℝ)) :=
  Ev (Goods d f) ∧ ∃ B : Hy ℝ, (B ≲[W.poly] 1) ∧ ∀ z : Hy Z, Ev (round z) →
    Belt d z.1 → Grain W z B f

namespace Rough
variable (t : Rough W d f) (P : Spacing W d s L m)
include t P

lemma dt : Rough W d (Dt f) := by
  obtain ⟨h,B,p,k⟩ := t
  exact ⟨h.mono fun h => h.dt,B / Focus.h W,by ugrow [p,P.richness.2.2.2],
    fun z hz l => (k z hz l).dt (grain_open W)⟩

lemma o (i : Idx) : Rough W d (O i f) := by
  obtain ⟨h,B,p,k⟩ := t
  exact ⟨h.mono fun h => h.o i,B / Focus.h W,by ugrow [p,P.richness.2.2.2],
    fun z hz l => (k z hz l).angular (grain_open W) hz (by ugrow [axes W]) i⟩

lemma iterate (l : Belt d r) (thick : 1 ≲[W.poly] A)
    (low : Slice fun u C => f (r,u) ≲[W.sub] A*C) :
    Slice fun u C => ∀ n, dtN n f (r,u) ≲[W.sub] A*W.K^n*C := by
  obtain ⟨h,B,p,k⟩ := t
  have dsmall : Ev (d < 1/2) := by ugrow [P.area]
  refine slice_all (time_interp (h.mono fun h => h.field) low ?_)
  filter_upwards [time_tail (W := W) (B := B) (A := A) (by ugrow [p,thick])] with n le
  majorize [slice_room 1,slice_round] with u C q g
  by_cases b : Belt 1 u.1
  · ugrow [((k (r,u) g l).dtN n).value,le,q b]
  · have a : Ev (1 < |u.1|) := by unfold Belt at b; ugrow [b]
    have e : Ev (dtN n f (r,u) = 0) := by
      filter_upwards [h,l,dsmall,a] with i h l d a
      apply (h.dtN n).tail
      right
      change _ < |u.1+r|
      linarith [abs_sub_abs_le_abs_add u.1 r]
    ugrow [e]

end Rough

lemma dtN_o {y : Z → ℝ} (h : Field y) (i : Idx) {z : Z}
    (n : ℕ) (hz : round z) :
    O i (dtN n y) z = dtN n (O i y) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [dtN,dtN,← dz_dt_o ((h.tN n).sm hz)]
    exact dz_on hz (((h.tN n).o i).sm hz) (((h.o i).tN n).sm hz) tt
      (.of_forall fun _ => ih)

lemma dtN_oo {y : Z → ℝ} (h : Field y) (i j : Idx) {z : Z}
    (n : ℕ) (hz : round z) :
    O i (O j (dtN n y)) z = dtN n (O i (O j y)) z := by
  rw [← dtN_o (h.o j) i n hz]
  exact dz_on hz (((h.tN n).o j).sm hz) (((h.o j).tN n).sm hz) (to_ i)
    (.of_forall fun _ => dtN_o h j n)

lemma dtN_dt (y : Z → ℝ) (n : ℕ) : dtN n (Dt y) = dtN (n+1) y := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Dt ih

structure Readout (W : Scale) (s L : Hy ℝ) (y : Hy (Z → ℝ)) (z : Hy Z) (M : Hy ℝ) : Prop where
  value n : dtN n y z ≲[W.sub] W.K^n*L*s^8*M
  speed n : dtN (n+1) y z ≲[W.sub] W.K^n*M
  o n i : O i (dtN n y) z ≲[W.sub] W.K^n*L*s^4*M
  oo n i j : O i (O j (dtN n y)) z ≲[W.sub] W.K^n*L*M

namespace Voyage
variable (v : Voyage W d s L m g f e y)
include v

lemma rough : Rough W d y := ⟨v.goods,v.crude⟩

lemma see {q : Hy ℝ} (h : Loaded W d L e r q) :
    Slice (fun u C => Readout W s L y (r,u) (q*C)) := by
  have L' := v.P.richness.1
  have s' := v.P.richness.2.1
  have t : 1 ≲[W.poly] q := by ugrow [h.thick,W.sub_le]
  have val := v.rough.iterate v.P h.l (by ugrow [L',s']) (v.low h.l)
  have speed := (v.rough.dt v.P).iterate (A := 1) v.P h.l (by ugrow []) (by simpa using v.speed h.l)
  have o := Major.all fun i =>
    (v.rough.o v.P i).iterate (A := L*s^4*q) v.P h.l (by ugrow [L',s',t])
      ((v.angular h).mono fun _ _ a => by ugrow [a.1 i])
  have oo := Major.all fun i => Major.all fun j =>
    ((v.rough.o v.P j).o v.P i).iterate (A := L*q) v.P h.l (by ugrow [L',t])
      ((v.angular h).mono fun _ _ a => by ugrow [a.2 i j])
  majorize [slice_round,val,speed,o,oo] with u C hz a b c d
  refine ⟨fun n => by ugrow [a n,h.thick],fun n => ?_,fun n i => ?_,fun n i j => ?_⟩
  · simp only [dtN_dt] at b
    ugrow [b n,h.thick]
  · ugrow [c i n,(v.field.and hz).mono (fun p => dtN_o p.1 i n (z := (r,u)) p.2)]
  · ugrow [d i j n,(v.field.and hz).mono (fun p => dtN_oo p.1 i j n (z := (r,u)) p.2)]

lemma origin : Slice (fun u C => Readout W s L y (0,u) C) := by
  simpa using v.see v.axis

omit v in
private lemma slice_pair {p q : Hy Y → Hy ℝ → Prop} (h : Slice p) (k : Slice q) :
    Slice (fun u C => p @u @C ∧ q @u @C) := Major.and h k

lemma disk : Disk W fun z M =>
    (Belt d z.1 → Readout W s L y z M) ∧
    (Belt (4*m) z.1 → y z - returnWave y z ≲[W.sub] W.a^2*s^3*M) := by
  unfold Disk
  rings [v.loads,v.P.plump] with r q load p
  dsimp only
  apply slice_pair
  · apply slice_all; intro l; exact v.see (load l)
  apply slice_all
  intro k
  have l : Belt d r := by unfold Belt at *; ugrow [k,v.P.margin,v.P.area]
  majorize [v.shore k] with u C a
  ugrow [a,(p l).2.1]

end Voyage

namespace Readout
variable {z : Hy Z} {M : Hy ℝ} (k : Readout W s L y z M)
include k

lemma zero : y z ≲[W.sub] L*s^8*M := by simpa using! k.value 0
lemma time : Dt y z ≲[W.sub] M := by simpa using! k.speed 0
lemma rot (i : Idx) : O i y z ≲[W.sub] L*s^4*M := by simpa using! k.o 0 i
lemma twice (i j : Idx) : O i (O j y) z ≲[W.sub] L*M := by simpa using! k.oo 0 i j

end Readout

/-! ## Mild cloth produces all flow hypotheses -/

variable {z : Hy Z}

lemma Lens.localize {r t n : Hy ℝ} {f p : Hy (Z → E)}
    (h : Lens b r t n z A f) (e : Ev (p =ᶠ[𝓝 z] f)) :
    Lens b r t n z A p := by
  refine h.congr (e.mono fun k => k.comp_tendsto ?_)
  have a : Continuous (zoomZ r t n z) := by unfold zoomZ; fun_prop
  simpa using a.continuousAt (x := 0) |>.tendsto

lemma flat_drift {g : Cloth} {z : Z} (h : g =ᶠ[𝓝 z] fun _ => eta 4) (i : Idx) :
    drift g i =ᶠ[𝓝 z] (fun _ => 0) := by
  filter_upwards [h] with w e
  simp [drift,tilt,e,fault]

abbrev View (b : Budget) (W : Scale) (d : Hy ℝ) (z : Hy Z)
    (A : Hy ℝ) (f : Hy (Z → E)) :=
  Lens b (R W z.1) d 1 z A f

structure Mild (W : Scale) (d : Hy ℝ) (g : Hy Cloth) (z : Hy Z) : Prop where
  area : Ev (0 < d) ∧ d ≺ 1 ∧ 1 ≲[W.sub] d
  round : Ev (round z)
  flat : (¬ Belt (32*d) z.1 ∨ Belt ((2*W.K)⁻¹) z.1) → Ev (g =ᶠ[𝓝 z] fun _ => eta 4)
  lens : View Budget.base W d z (R W z.1 + W.a) (fun w => fault (g w))
  tooth : View W.sub W d z (R W z.1 + W.a^2) (fun w => fault (g w))

namespace Mild
variable (h : Mild W d g z)
include h

lemma open_ : Open (R W z.1) d 1 := by unfold Open; ugrow [h.area,Rprops W z.1]

lemma radial (l : Belt (32*d) z.1) : (R W z.1 ≲ d) ∧ R W z.1 + W.a ≺ 1 := by
  unfold Belt at l
  constructor <;> ugrow [l,h.area,Rprops W z.1,axes W]

lemma orient (l : Belt (32*d) z.1) :
    Oriented Budget.base (R W z.1 + W.a)
      (zoomZ (R W z.1) d 1 z) (g ∘ zoomZ (R W z.1) d 1 z) 0 := by
  refine ⟨⟨Lens.normal h.round (by ugrow []),h.lens⟩,
    by ugrow [h.radial l],?_⟩
  apply Setup.safe (A := R W z.1 + W.a) (b := Budget.base)
  · exact ⟨Lens.normal h.round (by ugrow []),h.lens⟩
  · ugrow [h.radial l]

lemma haze : Oriented Budget.base 1 (zoomZ (R W z.1) d 1 z)
    (g ∘ zoomZ (R W z.1) d 1 z) 0 := by
  by_cases l : Belt (32*d) z.1
  · have a := h.orient l
    exact ⟨⟨a.sj,a.error.mono a.size⟩,by ugrow [],a.rate⟩
  · have k : View Budget.base W d z 0 (fun w => fault (g w)) :=
      Lens.localize (f := fun _ => 0) JAt.zero
        ((h.flat (.inl l)).mono fun e => e.mono fun _ e => by simp [fault,e])
    have a : Setup Budget.base 0 (zoomZ (R W z.1) d 1 z)
        (g ∘ zoomZ (R W z.1) d 1 z) 0 := ⟨Lens.normal h.round (by ugrow []),k⟩
    exact ⟨⟨a.sj,k.mono (by ugrow [])⟩, by ugrow [], a.safe (by ugrow [])⟩

lemma rate : mass (g z) z ≐ 1 := by simpa using h.haze.rate

lemma helm : View Budget.base W d z 1 (Drum.helm g) := h.haze.first
lemma stern : View Budget.base W d z 1 (Drum.stern g) := h.haze.last
lemma mass : View Budget.base W d z 1 (fun w => Drum.mass (g w) w) := h.haze.density
lemma check (i j : Idx) :
    View Budget.base W d z 1 (checkered g i j) := h.haze.rule i j

lemma drift_cost (i : Idx) :
    View Budget.base W d z ((R W z.1+W.a)/R W z.1) (drift g i) ∧
    View W.sub W d z ((R W z.1+W.a^2)/R W z.1) (drift g i) := by
  by_cases l : ¬ Belt (32*d) z.1 ∨ Belt ((2*W.K)⁻¹) z.1
  · have e := (h.flat l).mono fun e => flat_drift e i
    exact ⟨Lens.localize JAt.zero e, Lens.localize JAt.zero e⟩
  push Not at l
  have a := h.orient l.1
  have i2 : Oriented W.sub (R W z.1 + W.a^2)
      (zoomZ (R W z.1) d 1 z) (g ∘ zoomZ (R W z.1) d 1 z) 0 :=
    ⟨⟨Lens.normal h.round (by ugrow []),h.tooth⟩,
      by ugrow [h.radial l.1,axes W],a.rate⟩
  have e : z.1 ≐ R W z.1 := by
    have k := l.2
    unfold Belt at k
    ugrow [k,Rprops W z.1,axes W]
  have r : View Budget.base W d z (R W z.1) Prod.fst :=
    Lens.rad (by ugrow [e]) (by ugrow [])
  refine ⟨(a.lean i).div r ?_ ?_,
    (i2.lean i).div (r.mono_budget W.sub.base_le) ?_ ?_⟩
  all_goals try simp only [zoomZ_zero]
  all_goals ugrow [e,Rprops W z.1]

lemma spin : View Budget.base W d z ((R W z.1+W.a)/R W z.1) (Drum.spin g) := by
  unfold View Lens Drum.spin
  simp only [wind_eq]
  exact JAt.sum fun i _ =>
    ((h.drift_cost i).1.smul (h.haze.sj.map (turn i))).mono (by ugrow [])

lemma D_cost (l : Belt (32*d) z.1) {f : Hy (Z → E)}
    (k : View Budget.base W d z A f) :
    View Budget.base W d z (A/R W z.1) (D g f) := by
  unfold View Lens
  simp only [D_eq]
  exact ((k.dr h.open_).sub ((k.dt h.open_).mono
    (by ugrow [h.radial l,Rprops W z.1]))).add (JAt.sum fun i _ =>
      ((h.drift_cost i).1.smul (k.angular h.open_ h.round (by ugrow []) i)).mono
        (by ugrow [h.radial l]))

lemma current (l : Belt (32*d) z.1) : Current W g z := by
  have ch (i j) : View Budget.base W d z (R W z.1 + W.a) (checkered g i j) :=
    (h.orient l).rule i j
  have o (i j) : View Budget.base W d z ((R W z.1+W.a)/R W z.1)
      (O j (drift g i)) :=
    ((h.drift_cost i).1.angular h.open_ h.round (by ugrow []) j).mono (by ugrow [])
  refine ⟨fun i j => by ugrow [(ch i j).value,h.radial l],
    ?_, fun i => by ugrow [(h.drift_cost i).2.value],
    fun i => by ugrow [((h.drift_cost i).1.dt h.open_).value,h.radial l,h.area]⟩
  exact {
    c i := by ugrow [(h.drift_cost i).1.value]
    o i j := by ugrow [(o i j).value]
    oo i j k := by ugrow [((o i j).angular h.open_ h.round (by ugrow []) k).value]
    check i j := by ugrow [(h.check i j).value]
    run i j := by ugrow [(h.D_cost l (ch i j)).value] }

lemma twist (l : Belt (32*d) z.1) :
    R W z.1 * Drum.twist (drift g) z ≲ R W z.1 + W.a := by
  unfold Drum.twist
  pick_terms with i p
  ugrow [p,(h.current l).commute.o i i]

lemma calm (l : ¬ Belt (32*d) z.1) :
    View Budget.base W d z 0 (Drum.spin g) ∧ Ev (Drum.twist (drift g) z = 0) := by
  refine ⟨Lens.localize (f := fun _ => 0) JAt.zero ?_,?_⟩
  · exact (h.flat (.inl l)).mono fun e => e.mono fun _ e => by
      simp [Drum.spin,wind_eq,drift,tilt,e,fault]
  · exact (h.flat (.inl l)).mono fun e => Finset.sum_eq_zero fun i _ =>
      (dz_congr (flat_drift e i)).trans (dz_const _)

end Mild

lemma ev_each {ι : Sort*} [Finite ι] {p : Hy (ι → Prop)}
    (h : ∀ i, Ev (p i)) : Ev (∀ i, p i) := by
  exact eventually_all.mpr h

lemma make_waters (dpos : Ev (0 < d)) (dsmall : d ≺ 1)
    (h : ∀ z : Hy Z, Ev (round z) → Mild W d g z) : Waters W d g := by
  have helm' : Ev (Sm (helm g)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).helm.sm (h z hz).open_
  have stern' : Ev (Sm (stern g)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).stern.sm (h z hz).open_
  have c : Ev (∀ i, Sm (drift g i)) := ev_each fun i =>
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ((h z hz).drift_cost i).1.sm (h z hz).open_
  have v : Ev (∀ i j, Sm (checkered g i j)) := ev_each fun i => ev_each fun j =>
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ((h z hz).check i j).sm (h z hz).open_
  have tidy : Ev (Tidy g) := by
    filter_upwards [c,v,helm',stern'] with i a b e f using ⟨a,b,e,f⟩
  have tiny := radii_tiny W (d := 32*d) (by ugrow [dsmall])
  refine ⟨tidy,⟨tidy,?_⟩,⟨c,?_⟩,fun z hz l => (h z hz).current ?_⟩
  · majorize [tiny] with r q p z hz
    have k := h z (hz.mono And.right)
    have a : W.K⁻¹ ≲[Budget.base] R W z.1 := by ugrow [Rprops W z.1,W.K_pos]
    by_cases l : Belt (32*d) z.1
    · refine ⟨_,k.spin.shrink k.open_ a (by ugrow []) (by ugrow []),?_⟩
      have s : Ev (|r| ≤ |32*d| ∧ R W r = R W z.1) := by
        filter_upwards [hz,l] with i hz l
        rw [← hz.1]
        exact ⟨l.trans (le_abs_self _),rfl⟩
      ugrow [p (s.mono And.left),s,Rprops W z.1,W.a_pos]
    · exact ⟨0,(k.calm l).1.shrink k.open_ a (by ugrow []) (by ugrow []), by ugrow []⟩
  · rings [tiny] with r q p u hu
    have k := h (r,u) hu
    by_cases l : Belt (32*d) r
    · ugrow [p (l.mono fun a => a.trans (le_abs_self _)),k.twist l]
    · ugrow [(k.calm l).2]
  · exact (l.and dpos).mono fun p => p.1.trans (by linarith [p.2])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum
