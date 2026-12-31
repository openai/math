module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.ReefEngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Lane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.Ops
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Interior transport at the focus: fixed-key interface

Here we use the common solvers with a single key (a fixed Eulerian
geometry and fleet) and give the overlap and reading bridges. This is the
version with a vanishing property in a prescribed past, including a
past-preserving phase shift (`PhaseAPI.pocket`).

See [V] K3, K7; Hl.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ GlobalK SmoothBranching.Stab.Laser.Ray Branching.Stab.Port SmoothBranching.Stab.Port Branching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar Polar.Reef
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Fixed fleet flux -/

namespace GlobalK.Key

open EAlg.Reduced

def surround (K : Key) (i : Fin K.count) : Surround :=
  ⟨K.base, K.param, K.fleet.phase, K.fleet.flux i⟩

namespace Core

variable {K : Key} {i : Fin K.count} {s : Half} {l : Label} {x : V 4} (g : K.Core)
include g

private theorem eik (hx : x ∈ K.zone) (ha : x ∈ K.fleet.lanes) :
    bil (psym (K.base x)) (K.fleet.k x) (K.fleet.k x) = 0 := by
  rw [show psym (K.base x) = _ from g.psym_eq hx, bil, Matrix.smul_mulVec,
    dotProduct_smul, ← bil, (g.geometry.wav ha).null, smul_zero]

private theorem k_ne (ha : x ∈ K.fleet.lanes) : K.fleet.k x ≠ 0 := fun h => by
  simpa [h] using (g.geometry.wav ha).neg

private theorem flux_cd (hx : x ∈ K.zone) (ha : K.fleet.On i s l x) :
    ContDiffAt ℝ ∞ (K.fleet.flux i) x :=
  g.geometry.cd_flux g.geometry.smoothD (by decide) ha hx

variable [PolarAPI]

private theorem flux_rate (hx : x ∈ K.zone) (ha : K.fleet.On i s l x) :
    fderiv ℝ (K.fleet.flux i) x (K.fleet.velocity x) =
      ttRate (K.state x) (jCov K.fleet.phase x) * K.fleet.flux i x := by
  let L : V 4 →L[ℝ] ℝ := (-2 : ℝ) • ContinuousLinearMap.proj 0
  rw [← g.vel_eq hx]
  refine ttRate_flux ((g.base_cd hx).of_le (by decide))
    ((g.geometry.smoothD.phase ha.lanes hx).of_le (by decide)) (g.base_good hx)
    (k_ne g ha.lanes) (eik g hx ha.lanes) L.differentiableAt
    ((flux_cd g hx ha).differentiableAt (by decide)) ?_ ?_
  · rw [g.dell hx]
    funext j
    rw [grad, pd, L.fderiv]
    change _ = (-2 : ℝ) * (Pi.single j 1 : V 4) 0
    by_cases hj : j = 0
    · rw [hj, Pi.single_eq_same, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (Ne.symm hj), mul_zero]
  · refine (Finset.sum_congr rfl fun j _ => ?_).trans (g.geometry.current_div ha hx)
    unfold pd
    apply congrArg (fun M : V 4 →L[ℝ] V 4 => M (Pi.single j 1) j)
    apply EventuallyEq.fderiv_eq
    filter_upwards [g.geometry.openD.mem_nhds hx] with y hy
    rw [← g.metric hy]
    rfl

lemma works (hx : x ∈ K.zone) (ha : K.fleet.On i s l x) :
    (K.surround i).Works x where
  base_good := g.base_good hx
  base_cd := g.base_cd hx
  param_cd := g.param_cd hx
  φ_cd := g.geometry.smoothD.phase ha.lanes hx
  cov := g.k_ne ha.lanes
  eik := by
    filter_upwards [g.geometry.openD.mem_nhds hx, g.geometry.near_on ha] with y hy hay using
      g.eik hy hay.lanes
  flux_cd := g.flux_cd hx ha
  pos := g.geometry.flux_pos g.geometry.smoothD ha hx
  flux_rate := by
    have h := g.flux_rate hx ha
    rw [← g.vel_eq hx] at h
    exact h

lemma inlet_flux (i) : (K.inlet i).FluxOK where
  cd h := g.flux_cd (g.geometry.diamond i h.mem) ((g.inlet_on h.mem).mp h)
  pos h := (g.works (g.geometry.diamond i h.mem) ((g.inlet_on h.mem).mp h)).pos
  rate {s l x} h := by
    have ha := (g.inlet_on h.mem).mp h
    have hx := g.geometry.diamond i h.mem
    have e := g.phase_germ ha h.mem
    have r := g.flux_rate hx ha
    rw [← g.vel_eq hx, Fleet.k, grad_congr e, jCov, grad_congr e, hess_congr e] at r
    exact r
  density_cd hp hl h := g.geometry.density_cd hp (K.inlet_labels i ▸ hl) h

end Core

theorem laneAPI [PolarAPI] [TTAPI] : LaneAPI where
  propagate {K i _ l} g {_} hi hp {_ _} ha hb {_ _} ht hu :=
    TTAPI.propagate (K.surround i) (K.fleet.place i l) hi
      (fun _ h => g.works (hp _ h).2 (hp _ h).1.on)
      (fun t h => (g.geometry.smoothD.place (hp t h).1 (hp t h).2).comp
        (f := fun r => (l, r)) t (contDiffAt_const.prodMk contDiffAt_id))
      (by
        intro t h
        have d := g.geometry.place_deriv (hp t h).1
        rw [← g.vel_eq (hp t h).2] at d
        exact d)
      ha hb ht hu

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.GlobalK.Key.laneAPI

/-! ## Comparison of short readings -/

namespace Core
open scoped SmoothBranching.Ultra.Grow

variable {K : Key} (g : K.Core) {i : Fin K.count} {s : Half} {l : Label} {x : V 4}
include g

lemma inlet_seam [Tram] (hl : l ∈ K.fleet.labels) :
    (K.inlet i).seam s l = K.seam i s l :=
  Tram.point (g.inlet i) ((g.inlet_on
    (K.fleet.diamond_mono i g.geometry.eight (g.geometry.seam_diamond i s hl))).mpr
    (g.seam_on i s hl))

lemma inlet_rhs (hm : x ∈ K.fleet.diamond i K.fleet.maxT) (ha : K.fleet.On i .back l x)
    (w : MeanFn) :
    Sky.rhs K.fleet.g (Sky.variation K.base w) (K.fleet.fly i l (x 0)) =
      (K.inlet i).rhs w x := by
  rw [g.rhs_eq ha.toPass (by rw [ha.eq]; exact g.geometry.diamond i hm), ha.eq, tc, Fleet.k, h,
    grad_congr (g.phase_germ ha hm), Inlet.rhs, div_eq_inv_mul]
  rfl

open MeasureTheory

lemma inlet_read [Tram] (hl : l ∈ K.fleet.labels) {w : MeanFn} (hed : K.Edible i w l) :
    (K.inlet i).Edible w l ∧ (K.inlet i).readShort w l = K.readShort i w l := by
  have he : ∀ᵐ t : ℝ, t ∈ uIoc ((K.inlet i).stamp .back) ((K.inlet i).c.clock l.1) →
      Sky.rhs K.fleet.g (Sky.variation K.base w) (K.fleet.fly i l t) =
        (K.inlet i).rhs w ((K.inlet i).point l t) := by
    filter_upwards [show ∀ᵐ t, t ≠ (K.inlet i).c.clock l.1 by simp [ae_iff]] with t ht h
    have hs := Tram.seam_on (g.inlet i) .back ((K.inlet_labels i).symm ▸ hl)
    obtain ⟨ha, e, _⟩ := Tram.segment (g.inlet i) hs le_rfl hs.mem (t := t)
      (by rw [Tram.seam_time (g.inlet i) .back hs.small, uIcc_comm]; exact uIoc_subset_uIcc h) ht
    simpa only [e] using g.inlet_rhs ha.mem ((g.inlet_on ha.mem).mp ha) w
  exact ⟨IntervalIntegrable.congr_ae hed ((ae_restrict_iff' measurableSet_uIoc).mpr he),
    (intervalIntegral.integral_congr_ae he).symm⟩

lemma spread_lower (i) (β : Budget) : 1 ≲[β] (K.harbor i).q.spread := by
  change 1 ≲[β] K.fleet.width
  ugrow [g.geometry.width_pos]

end Core
end GlobalK.Key

/-! ## Fixed-key bridges -/

namespace Polar

open Polar.Stream

namespace Chart

variable {K : Key} (g : K.Core) {d : ℝ} (hd : K.Range d)
  {i : Fin K.count} {s : Half} {l : Label} {x z : V 4} {θ : ℝ}

include g hd

theorem top : d < K.fleet.maxT :=
  hd.2.trans (mul_lt_mul_of_pos_right (by norm_num) g.geometry.L_pos)

theorem pos : 0 < d :=
  (mul_pos (by norm_num) g.geometry.L_pos).trans_le hd.1

theorem domePoint_dome (hl : l ∈ K.fleet.labels) : Dome d (domePoint l) :=
  ⟨(g.geometry.short hl).trans (by linarith only [hd.1, g.geometry.L_pos]),
    rad_skyDir ((g.geometry.narrow hl).trans (by norm_num)).le⟩

theorem dia_max (hz : diamond d z) : z ∈ dia K.fleet.maxT :=
  dia_mono (top g hd).le hz

theorem signed_max (hz : punct d z) : signed s z ∈ Fleet.polar K.fleet.maxT :=
  signed_mem s (dia_max g hd hz.1) (rad_pos_iff.mp hz.2)

theorem origin_cd (hz : punct d z) :
    ContDiffAt ℝ ∞ (origin K i s) z :=
  (g.cove i).origin_cd (top g hd).le hz

theorem origin_dome (hz : punct d z) : Dome d (origin K i s z) :=
  (g.cove i).origin_dome (top g hd).le hz

theorem origin_phase (hz : punct d z) :
    (origin K i s z).1 = K.fleet.φ i s (K.fleet.chart i z) :=
  (g.cove i).origin_phase (dia_max g hd hz.1)

theorem origin_eq_iff (hz : punct d z) (hl : l ∈ K.fleet.labels) :
    origin K i s z = domePoint l ↔ K.fleet.On i s l (K.fleet.chart i z) := by
  have hm : K.fleet.chart i z ∈ K.fleet.diamond i K.fleet.maxT := ⟨_, dia_max g hd hz.1, rfl⟩
  rw [← g.inlet_on hm]
  exact ((g.inlet i).on_iff (top g hd).le hz ((K.inlet_labels i).symm ▸ hl)).symm

theorem active_iff {z : Hy (V 4)} (hz : Ev (punct d z)) :
    Active K i s z ↔ ∃ l : Hy Label, Near (𝓝 0) l ∧
      Ev (K.fleet.On i s l (K.fleet.chart i z)) := by
  rw [Active, spotting_iff (hz.mono fun h => (origin_dome g hd h).2)]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  have hl' := hl.open K.fleet.labels_open g.geometry.zero_label
  exact ⟨fun h => by
    filter_upwards [hz, hl', h] with k hk hl e
    exact (origin_eq_iff g hd hk hl).mp e,
    fun h => by
      filter_upwards [hz, hl', h] with k hk hl e
      exact (origin_eq_iff g hd hk hl).mpr e⟩

theorem on_north (hz : punct d z) (ha : K.fleet.On i s l (K.fleet.chart i z)) :
    0.98 < (sight s z).2 2 := by
  have hm : K.fleet.chart i z ∈ K.fleet.diamond i K.fleet.maxT := ⟨_, dia_max g hd hz.1, rfl⟩
  rw [← g.geometry.left_inv i (dia_max g hd hz.1)]
  exact (g.inlet i).sight_north ((g.inlet_on hm).mpr ha)

theorem on_punct (hx : x ∈ K.fleet.diamond i d) (ha : K.fleet.On i s l x) :
    punct d (K.fleet.toChart i x) :=
  ⟨g.geometry.toChart_mem (top g hd).le hx,
    rad_pos_iff.mpr (g.geometry.off_axis ha (K.fleet.diamond_mono i (top g hd).le hx))⟩

theorem waveE_apply (w : WaveFn) (hz : diamond d z) :
    waveE K i w (K.fleet.chart i z, θ) = w (z, θ) := by
  change w (K.fleet.toChart i _, θ) = _
  rw [g.geometry.left_inv i (dia_max g hd hz)]

theorem phaseE_apply (ψ : PhaseFn) (hz : diamond d z) :
    phaseE K i ψ (K.fleet.chart i z) = ψ z := by
  change ψ (K.fleet.toChart i _) = _
  rw [g.geometry.left_inv i (dia_max g hd hz)]

theorem waveOp_eq (w : WaveFn) (hx : x ∈ K.fleet.diamond i d) (ha : K.fleet.On i s l x) :
    K.W K.fleet.phase (waveE K i w) (x, θ) =
      waveOp K i s w (K.fleet.toChart i x) θ := by
  have hm := K.fleet.diamond_mono i (top g hd).le hx
  have he := g.phase_germ ha hm
  rw [waveOp, g.geometry.right_inv hm]
  simp only [Key.W, jCov, grad_congr he, hess_congr he]

theorem phaseOp_eq (ψ : PhaseFn) (hx : x ∈ K.fleet.diamond i d) (ha : K.fleet.On i s l x) :
    K.D K.fleet.phase (phaseE K i ψ) x =
      phaseOp K i s ψ (K.fleet.toChart i x) := by
  have hm := K.fleet.diamond_mono i (top g hd).le hx
  rw [phaseOp, g.geometry.right_inv hm, Key.D, Key.D, grad_congr (g.phase_germ ha hm)]

theorem origin_eq (hx : x ∈ K.fleet.diamond i d) (ha : K.fleet.On i s l x) :
    origin K i s (K.fleet.toChart i x) = domePoint l :=
  (origin_eq_iff g hd (on_punct g hd hx ha) ha.small).mpr (by
    rwa [g.geometry.right_inv (K.fleet.diamond_mono i (top g hd).le hx)])

end Chart

abbrev stream (K : Key) (i : Fin K.count) := (K.cove i).stream

abbrev domeCov (K : Key) (i : Fin K.count) := (K.cove i).domeCov

/-! ## Wave transport wrappers -/

namespace WaveAPI

variable [Transit]

theorem transport_tt [Reduced.PolarAPI] {K : Key} {i : Fin K.count} {s : Half} {d : ℝ}
    (g : K.Core) (hd : K.Range d) {l : Label} {z : V 4}
    (hz : punct d z) (ha : K.fleet.On i s l (K.fleet.chart i z)) (Z : ℝ)
    (b c : Screen) (hb : Continuous (fun θ => b (domePoint l, θ)))
    (hc : Continuous (fun θ => c (domePoint l, θ))) :
    let u := K.base (K.fleet.center i l.1)
    let k := domeCov K i (domePoint l)
    let B := harmon 1 (fun θ => b (domePoint l, θ))
    let C := harmon 1 (fun θ => c (domePoint l, θ))
    let x := K.fleet.chart i z
    let u' := K.base x
    let k' := K.fleet.k x
    let B' := harmon 1 (fun θ => stream K i s b (z, θ))
    let C' := harmon 1 (fun θ => stream K i s c (z, θ))
    lorOK u k B → lorOK u k C → intensity u B C = skyDir l.2 2 * Z →
    lorOK u' k' B' ∧ lorOK u' k' C' ∧ intensity u' B' C' = K.fleet.flux i x * Z := by
  intro u k B C x u' k' B' C' h1 h2 hz'
  have hm := K.fleet.diamond_mono i (Chart.top g hd).le (show x ∈ K.fleet.diamond i d from ⟨_, hz.1, rfl⟩)
  obtain ⟨h3, h4, _, h⟩ := Transit.transport_tt (g.inlet i) (g.inlet_flux i) hd hz
    ((g.inlet_on hm).mpr ha) b c hb hc h1 h2
  have e : k' = _ := grad_congr (g.phase_germ ha hm)
  rw [e]
  exact ⟨h3, h4, h Z hz'⟩

theorem edge {K : Key} {i : Fin K.count} {s : Half} {β : Budget} {d : ℝ} {n : ℕ}
    (g : K.Core) (hd : K.Range d) {T : ℝ} (hT : K.Range T) (hlt : T < d)
    {w : Hy WaveFn} (hw : (K.pier i).Broadcast s β d n w) :
    K.WaveAt i T n β s (waveE K i w) :=
  (g.inlet_wave (Chart.top g hT).le _).mp (Transit.edge (g.harbor i) hd hT hlt hw)

theorem incoming [Tram] {K : Key} {i : Fin K.count} {β : Budget} {d : ℝ} {n : ℕ}
    (g : K.Core) (hd : K.Range d) {T : ℝ} (hT : K.Range T)
    {f m : Hy WaveFn} (hf : (K.pier i).Signal .back β d n f)
    (hm : K.WaveAt i T n β .back m) :
    ∃ w : Hy WaveFn, (K.pier i).Broadcast .back β d n w ∧
      Ev (∀ z, punct d z → ∀ θ, waveOp K i .back w z θ = f (z, θ)) ∧
      Ev (∀ l ∈ K.fleet.labels, ∀ θ, waveE K i w (K.seam i .back l, θ) =
        m (K.seam i .back l, θ)) ∧
      Ev (∀ P, Past P → P (-2 * K.fleet.L) → darkWave d P f →
        (∀ l ∈ K.fleet.labels, ∀ θ, m (K.seam i .back l, θ) = 0) → darkWave d P w) := by
  obtain ⟨h, e, hs, hp⟩ := Transit.incoming (g.harbor i) hd hf
    (((g.inlet_wave (Chart.top g hT).le _).mpr hm).record (g.harbor i) hT)
    (g.spread_lower i β)
  refine ⟨_, h, e, ?_, ?_⟩
  · filter_upwards [hs] with j he l hl θ
    rw [←g.inlet_seam hl]
    exact he l ((K.inlet_labels i).symm ▸ hl) θ
  · filter_upwards [hp] with j hp P h t f h0
    apply hp P h t f
    intro l hl θ
    have hl' := K.inlet_labels i ▸ hl
    have e := h0 l hl' θ
    rw [←g.inlet_seam hl'] at e
    exact e

end WaveAPI

/-! ## Phases -/

class PhaseAPI : Prop where
  /-- Instead start at a past section (incoming). Correct by a dome function
  preserving the budget, matching the required seam offset on labels. -/
  pocket {K : Key} {i : Fin K.count} {β : Budget} {d : ℝ}
      (g : K.Core) (hd : K.Range d) {d' : ℝ} (hd' : K.Range d') (hlt : d' < d)
      {ψ : Hy PhaseFn} (hψ : Axis β d (fun z => ψ z / rz z)) :
    ∃ y : Hy (SkyPt → ℝ), DomeTame β d' y ∧
      Ev (∀ P, Past P → P (-2 * K.fleet.L) → darkPhase d P (phaseOp K i .back ψ) →
        (∀ u, Dome d' u → P u.1 → y u = 0) ∧
        darkPhase d' P (fun z => ψ z + y (origin K i .back z)) ∧
        ∀ l ∈ K.fleet.labels, y (domePoint l) = -phaseE K i ψ (K.seam i .back l))

namespace PhaseAPI

variable [Passages]

theorem marking {K : Key} (i : Fin K.count) {β : Budget} {d : ℝ}
    (g : K.Core) (hd : K.Range d) {e : Hy (Label → ℝ)}
    (he : ∀ l : Hy Label, Ev (K.fleet.size l < 12) → TameAt β e l) :
    ∃ y : Hy (SkyPt → ℝ), DomeTame β d y ∧
      Ev (∀ l, K.fleet.size l < 10 → y (domePoint l) = e l) := by
  have e1 (l : Hy Label) (hl : Ev ((K.inlet i).size l < 11)) :
      TameAt β e l := by
    apply he
    filter_upwards [hl] with j hl
    rw [K.inlet_size] at hl
    exact hl.trans (by norm_num)
  obtain ⟨h, v⟩ := Passages.marking (g.harbor i) hd e1 (g.spread_lower i β)
  refine ⟨_, h, ?_⟩
  filter_upwards [v] with j v l hl
  rw [← K.inlet_size i] at hl
  exact v l hl

theorem phase_edge {K : Key} {β : Budget} {d : ℝ}
    (i) (s) (g : K.Core) (hd : K.Range d) {T : ℝ} (hT : K.Range T) (hlt : T < d)
    {ψ : Hy PhaseFn} (hψ : Axis β d ψ) :
    BoundedOn β (K.overlap i T ∩ K.lane i s 12) (phaseE K i ψ) := by
  have a := Passages.phase_edge s (g.harbor i) hd hT hlt hψ
  have b : Fenced β (K.overlap i T ∩ K.lane i s 12) (phaseE K i ψ) := by
    apply a.mono
    exact .of_forall fun hx => ⟨(g.inlet_overlap (Chart.top g hT).le).symm ▸ hx.1,
      (g.inlet_lane (K.fleet.diamond_mono _ (Chart.top g hT).le hx.1.1) s 12).mpr hx.2⟩
  exact ⟨b.jet, b.smooth, b.bounded⟩

theorem section_tame [Tram] {K : Key} {β : Budget} {d : ℝ}
    (i) (s) (g : K.Core) (hd : K.Range d)
    {ψ : Hy PhaseFn} (hψ : Axis β d ψ)
    (l : Hy Label) (hl : Ev (K.fleet.size l < 12)) :
    TameAt β (fun a => phaseE K i ψ (K.seam i s a)) l := by
  have h : Ev (l ∈ K.fleet.labels) := hl.mono fun h => h.trans (by norm_num)
  refine (Passages.section_tame s (g.harbor i) hd hψ l (h.mono fun h =>
    (K.inlet_labels i).symm ▸ h)).congr ?_
  filter_upwards [h] with j h
  filter_upwards [K.fleet.labels_open.mem_nhds h] with l hl
  rw [← g.inlet_seam hl]
  rfl

variable [Tram] {K : Key} {i : Fin K.count} {s : Half} {β : Budget} {d T : ℝ}

/-- Mark a phase difference (on one side of an aperture). -/
theorem offset (g : K.Core) (hd : K.Range d) (hT : K.Range T)
    {ψ m : Hy PhaseFn} (hψ : Axis β d ψ)
    (hm : BoundedOn β (K.overlap i T ∩ K.lane i s 12) m) :
    ∃ y : Hy (SkyPt → ℝ), DomeTame β d y ∧
      Ev (∀ l, K.fleet.size l < 10 → y (domePoint l) =
        m (K.seam i s l) - phaseE K i ψ (K.seam i s l)) := by
  refine marking i g hd
    (e := fun l => m (K.seam i s l) - phaseE K i ψ (K.seam i s l)) ?_
  intro l hl
  have hl' : Ev (l ∈ K.fleet.labels) := hl.mono fun h => h.trans (by norm_num)
  have hs : TameAt β (K.seam i s) l :=
    ⟨g.seam_tame i s β hl, fun _ => hl'.mono fun h => g.seam_cd i s h⟩
  have hx : Ev (K.seam i s l ∈ K.overlap i T ∩ K.lane i s 12) := by
    filter_upwards [hl, hl'] with k hl hl'
    exact ⟨g.seam_overlap i s hT hl', l, g.seam_on i s hl', hl⟩
  have ht : TameAt β m (K.seam i s l) := by
    refine ⟨hm.jet _ hx, fun _ => ?_⟩
    filter_upwards [hm.smooth, hx] with k hm hx using hm _ hx
  exact (hs.comp_left ht).sub (section_tame i s g hd hψ l hl)

end PhaseAPI

end Polar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
