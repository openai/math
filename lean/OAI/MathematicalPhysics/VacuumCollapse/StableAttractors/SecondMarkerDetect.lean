module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Factory
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.OrbitHistory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker.Capture
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Markers for amplitude detection

After planting, take the periodic linear response to scaling the station's
own message. Upgrade its regularity on a wedge deck, so the readout of
`Capture` applies to it. Therefore it can't be dark; get a sensor detecting
it, supported in a patch well inside the past horizon with good clearance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl

variable {c : Source.Config}

namespace Marker
open Foundry Aug Tail

variable [c.Ready] {s : Station c} {D : Wedge.Drum} {x : Run c ℝ}
variable {U : Set (X 3)} {B : ℝ}

lemma scaling_capture (h : Access s B U) (d : s.Deck D)
    (hx : s.orbit.LinOrbit (.ofProfile s.profile) x) : Capture s D x 1 U := by
  have ha : s.orbit.Admits (workHi c) (.ofProfile s.profile) := .ofProfile h.good.profile
  obtain ⟨r, hb⟩ := hx.some_orbit_bound h.good.host ha
  have nom := d.nominal
  refine ⟨d, hx.lin.reg, fun t => ⟨_, 1, univ_mem, ?_⟩, h.patch, h.lit d⟩
  rw [send, one_smul]
  refine d.upgrade_full (Envelope.one _ h.good.source.pos.le _) ?_
    (fun _ _ _ => WSmooth.zero)
  exact .of_orbit (.all h.good.host) (.all Past.univ) (.const r)
    (.all hx) (.all ha) (.all hb) (.all rfl) nom.profile nom.contained nom.fits

/-- The scaling response is nonzero at a point with margins. -/
lemma audible (h : Access s B U) (hl : 2 < s.L)
    (hx : s.orbit.LinOrbit (.ofProfile s.profile) x) :
    ∃ y, Room s B y ∧ y 0 ∈ Ioo 0 (s.L-1) ∧ x.g y ≠ 0 := by
  by_contra! he
  have hd : Dark s x U 1 := by
    intro z hz
    evt [h.room 1 z hz] with hy
    have ht : (s.orbit.phi (lamp s 1 z)) 0 ∈ Ioo 0 (s.L-1) :=
      show (1 : ℝ) ∈ _ from ⟨zero_lt_one, by linarith only [hl]⟩
    exact (hy.near.and ((continuous_apply 0).continuousAt.eventually
      (isOpen_Ioo.eventually_mem ht))).mono fun w hw => he w hw.1 hw.2
  obtain ⟨D, d, -⟩ := h.good.exists_deck
  exact zero_ne_one ((scaling_capture h d hx).rate hd.reads)

open MeasureTheory

/-- Hence we can sense it (standard distributional uniqueness). -/
lemma pair {g : ER.TenF} {y : Pt} {W : Set Pt} (hw : W ∈ 𝓝 y)
    (hc : ContinuousOn g W) (h : g y ≠ 0) :
    ∃ f : ER.TenF, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ W ∧
      ∫ z, f z ⬝ᵥ g z = (1 : ℝ) := by
  by_contra he
  apply h
  funext i
  have c := continuousOn_pi.mp (hc.mono interior_subset) i
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior c continuousOn_const
    (mem_interior_iff_mem_nhds.mpr hw)
  rw [EventuallyEq, ae_restrict_iff' isOpen_interior.measurableSet]
  apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (c.locallyIntegrableOn isOpen_interior.measurableSet)
  intro φ hf hc hs
  let a := ∫ z, φ z * g z i
  by_contra ha
  refine he ⟨fun z => φ z • Pi.single i a⁻¹, hf.smul contDiff_const, hc.smul_right,
    (tsupport_smul_subset_left ..).trans (hs.trans interior_subset), ?_⟩
  simp only [smul_dotProduct, single_dotProduct, smul_eq_mul,
    mul_left_comm _ a⁻¹, integral_const_mul]
  exact inv_mul_cancel₀ ha

variable {d : Passage.Design}

lemma detector (h : Access s d.B U) (hs : s.Stable) (hl : 2 < s.L) :
    ∃ f, Detector s d f := by
  have hp := h.good.profile
  obtain ⟨x, hx⟩ := h.good.stable_cycle hs hp
  obtain ⟨y, ⟨r, hr, e⟩, t, hy⟩ := audible h hl hx
  let W := Metric.closedBall y (r/2) ∩ {z | z 0 ∈ Ioo 0 (s.L-1)}
  have hw : W ∈ 𝓝 y := inter_mem (Metric.closedBall_mem_nhds y (half_pos hr))
    ((continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem t))
  have lab : W ⊆ s.orbit.lab univ := by
    rw [h.good.lab_univ]
    intro z hz
    have m := e s h.good ((Station.soft.refl s).mono hr.le) z (le_trans hz.1 (half_le_self hr.le))
    exact h.good.inside_tube m.inside.le
  obtain ⟨f, hf, hc, hsub, eq⟩ := pair hw (fun _ hz =>
    (hx.lin.reg.g _ (lab hz)).continuousAt.continuousWithinAt) hy
  refine ⟨f, hf, hc, ⟨_, half_pos hr, fun T tg hl m => ?_⟩, fun y hy => ?_⟩
  · have k := e T tg (m.mono (half_le_self hr.le))
    constructor
    · intro z hz
      have u := k z (le_trans (hsub hz).1 (half_le_self hr.le))
      rw [hl]
      exact ⟨(hsub hz).2, u.radius.1, u.radius.2, u.inside⟩
    · intro z hz v hv
      rw [dist_comm]
      by_contra! hd
      refine (k v ?_).deep d rfl hv
      exact (dist_triangle v z y).trans
        ((add_le_add hd.le (hsub hz).1).trans_eq (add_halves _))
  · refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) eq
    change f z ⬝ᵥ y.g z = f z ⬝ᵥ x.g z
    by_cases hz : z ∈ tsupport f
    · rw [(hs.unique h.good.host (.ofProfile hp) hy hx).g (lab (hsub hz))]
    · simp [image_eq_zero_of_notMem_tsupport hz]

end Marker

/-- Plant to ensure the existence of a detector, as required by the foundry. -/
public theorem Foundry.canMark [c.Ready] : Foundry.CanMark c := by
  intro s h hl d hd _ hB
  obtain ⟨φ, v, ε, e, m⟩ := Marker.marker h (zero_lt_two.trans_le hd.tube.large) hB.compact hB.off
  refine ⟨φ, ε, v, e, fun T tg ts l n a ha p => ?_⟩
  obtain ⟨_, t⟩ := m T tg l n a ha p
  exact Marker.detector t ts (l ▸ hl)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
