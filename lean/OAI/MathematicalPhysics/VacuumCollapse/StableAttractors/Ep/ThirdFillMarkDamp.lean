module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEDamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillMarkDampDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEAttach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

-- internal

/-!
# Damping at the installed station

Reference damping norms (from the flat station), reused for
packet construction and macro propagation. Public estimates for
their coercivity and the damping test near the ray.

Internal `Breeze` lemmas also support the transfer of damping to
full macro chambers, in `Climate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Cyl ER

/-- Robustness at flat station. -/
public theorem flat_cool : Usually (flatStation.Cool Δ flatDamp) := /-impl-/ by
  refine ((flatStation_good.and flatStation_period).and ready).mono ?_
  rintro _ ⟨⟨h, hp⟩, hr⟩
  rw [← hp]
  exact h.bg.cool

-- begin internal

open Set Gauge Station
open scoped Accelerate

namespace Breeze
open scoped Epoch

epoch_bundle Desk where
  ready' := ready
  flat := flatStation_good
  good := station_good
  cvg := station_cvg
  period := flatStation_period
  bounds := station_bounds
  fir := stationFIR
  clearance := clearance_readPatch
  cool := flat_cool

end Breeze

open Breeze
attribute [local instance] Desk.bounds Desk.ready'

namespace Breeze
open scoped ER.PolyRel.Tactic

/-! ## Coercivity for ordinary-safe norms -/

lemma coercive {n : ℋ (Ten ℝ)}
    (safe : ordinary.Safe {m | Mat.PosDef (unpack m)} n) (v : ℋ (X 4)) :
    ordinary.Dom (‖v‖^2) (Raw.quad n v) := by
  obtain ⟨m, hm, cv⟩ := safe.exists_cv
  obtain ⟨c, hc, e⟩ := Mat.PosDef.eventually_bound hm
  refine ⟨c⁻¹, ?_⟩
  evt [(cv.post unpackCLM.continuous.continuousAt).eventually e] with h
  rw [Real.norm_of_nonneg (sq_nonneg _), le_inv_mul_iff₀ hc]
  exact (h v).trans (le_abs_self _)

/-! ## Robustness transfer flat station → station -/

lemma stitch {E : Type} [PseudoMetricSpace E] {x y z : E} {ε : ℝ}
    (h : dist x y ≤ ε / 2) (k : dist y z ≤ ε / 2) : dist x z ≤ ε :=
  (dist_triangle x y z).trans (by linarith)

section
variable [Epoch] [Desk]

lemma pos : 0 < Δ := Desk.period ▸ Desk.flat.bg.geometry.geo.pos

lemma level (s : Side) : (1 : ℕ∞) ≤ stationLevel s := by
  have lower : cfg.M < cfg.r :=
    (Nat.le_self_pow (by decide) _).trans_lt (Source.Config.EReady.M_lt cfg)
  have := Desk.ready'.large
  norm_cast
  cases s <;> simp only [stationLevel, farLevel, nearLevel] <;> omega

lemma robust_station (s : Side) :
    ∃ ε : ℝ, 0 < ε ∧ Ev (∀ x ∈ tube 1, ∀ g a c,
      dist g (station.g s x) ≤ ε →
      dist a ((station.frozen s).a x) ≤ ε →
      dist c ((station.frozen s).C (station.g s) x) ≤ ε →
      Strict g a c (flatDamp s x) (grad4 (flatDamp s) x)) := by
  obtain ⟨ε, he, rob⟩ := Desk.cool.robust
  have cv : TubeCv 1 (station.g s) (flatStation.g s) := by
    cases s
    · exact Desk.cvg.inner.mono (level .inner)
    · exact Desk.cvg.outer.mono (level .outer)
  refine ⟨_, half_pos he, ?_⟩
  have unif := Desk.flat.bg.uniform (b' := station.toBackground)
    (Desk.cvg.period.and Desk.cvg.par) (Desk.good.mono fun h => h.bg) cv (half_pos he)
  evt [unif] with unif
  intro x hx g a c eg ea ec
  obtain ⟨hg, ha, hc⟩ := unif x hx
  exact rob s x hx g a c (stitch eg hg) (stitch ea ha) (stitch ec hc)

/-! ## Station settings

Frozen settings agree with bare ones away from possible
feedback through the read patch. Also their weight component
is prescribed. -/

lemma off (s : Side) :
    Ev (∀ x, (s = .inner → x ∉ readPatch) → ∀ u,
      ((station.law s).freeze u).a x = (station.par s).base.a x) := by
  evt [Desk.fir.off, Desk.good] with off h
  intro x hx u
  change (station.par s).base.a x + (station.law s).ia u x = _
  suffices (station.law s).ia u x = 0 by rw [this, add_zero]
  cases s with
  | inner => exact (off x (hx rfl)).1 u
  | outer =>
    have cap := h.bg.setup.cap
    simp [Background.law, Settings.repeated, responseRep, shift, Settings.auxCh, cap.gauge,
      cap.scale, response_nil]

lemma z_base (s : Side) :
    Ev (∀ x, Raw.z ((station.par s).base.a x) = grad4 (ell s) x) := by
  evt [Desk.good] with h
  rw [← h.bg.setup.ell s]
  exact fun _ => rfl

lemma z_inner :
    Ev (∀ x u, Raw.z (((station.law .inner).freeze u).a x) = grad4 (ell .inner) x) := by
  evt [Desk.good, z_base .inner] with h z
  intro x u
  have setting := h.bg.setup.inner
  obtain ⟨_, _, ch⟩ := setting.channels
  have hz (y : X 4) : grad4 (0 : ScalF) y = 0 := by ext; simp [grad4, pd]
  have zero : Raw.z ((station.law .inner).ia u x) = 0 := by
    simp only [Background.law, Settings.repeated, responseRep, shift, ch.auxCh_formula,
      setting.scale, response_nil, hz]
    rfl
  change Raw.z ((station.par .inner).base.a x) + Raw.z ((station.law .inner).ia u x) = _
  rw [z, zero, add_zero]

end

/-! ## Constraint stability at first jet level -/

-- The constraint depends only on the metric first jet and settings.

abbrev DataC := Ten ℝ × Four (Ten ℝ) × Aux ℝ

def observe (z : DataC) : X 4 :=
  Raw.C z.1 (invTen z.1) z.2.1 z.2.2

lemma observe_smooth {z : DataC} (hz : Temporal (unpack z.1)) :
    CAt 1 observe z := by
  unfold observe
  polysmooth
  exact ((invTen_cAt hz.lorentz.det).lower le_top).chain contDiffAt_fst

variable [Epoch] [Desk]

/-- Small changes from station give proportionally small changes in constraint. -/
lemma C_change (s : Side) {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1))
    {g : ℋ TenF} {f : ℋ Frozen} (h : ordinary.Dom (f.a x) 1)
    (eg : Cv (g x - station.g s x) 0)
    (ed : Cv (grad4 g x - grad4 (station.g s) x) 0)
    (ea : Cv (f.a x - (station.frozen s).a x) 0) :
    Cv (f.C g x - (station.frozen s).C (station.g s) x) 0 ∧
    ordinary.Dom (f.C g x - (station.frozen s).C (station.g s) x)
      ‖(g x - station.g s x, grad4 g x - grad4 (station.g s) x,
        f.a x - (station.frozen s).a x)‖ := by
  have smooth := StationBounds.g s x hx
  obtain ⟨m, cm⟩ := smooth.val.exists_cv
  have hm : Temporal (unpack m) := by
    obtain ⟨_, hm, lim⟩ := (StationBounds.safe s x hx).exists_cv
    have e := tendsto_nhds_unique lim (cm.post unpackCLM.continuous.continuousAt)
    exact e ▸ hm
  have der : ordinary.Dom (grad4 (station.g s) x) 1 :=
    Dom.pi fun i => smooth.bound_one [i] (level s)
  obtain ⟨d, cd⟩ := der.exists_cv
  obtain ⟨a, ca⟩ := h.exists_cv
  have ca' : Cv ((station.frozen s).a x) a := by simpa using ca.sub ea
  let b : DataC := (m, d, a)
  let z : ℋ DataC := (station.g s x, grad4 (station.g s) x, (station.frozen s).a x)
  let y : ℋ DataC := (g x, grad4 g x, f.a x)
  have hz : Cv z b := cm.prodMk_nhds (cd.prodMk_nhds ca')
  have he : Cv (y - z) 0 := eg.prodMk_nhds (ed.prodMk_nhds ea)
  have hy : Cv y b := by simpa using he.add hz
  have hobs := dom_post_cv (observe_smooth (z := b) hm) hy hz
  exact ⟨hobs.cv_zero (by simpa using he.norm), hobs⟩

lemma jet1 (s : Side) (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1))
    {g : ℋ TenF} (hg : Ev (CAt 1 g x)) (i : Fin 4) :
    Ev (pds [i] (g - station.g s) x = (grad4 g x - grad4 (station.g s) x) i) := by
  have hh := (StationBounds.g s x hx).uc 1 (level s)
  evt [hg, hh] with hg hh
  rw [pds_cons, pds_nil]
  exact pd_sub i hg.diff1 hh.diff1

omit [Epoch] [Desk] in
lemma small {E : Type} [NormedAddCommGroup E] {u v : ℋ E}
    (h : Cv (u - v) 0) {ε : ℝ} (he : 0 < ε) : Ev (dist u v ≤ ε) := by
  simp only [dist_eq_norm]
  exact h.norm.eventually (ge_mem_nhds (by simpa))

end Breeze

-- end internal

/-- Bounds and uniform coercivity of the reference norms. -/
public theorem flat_coercive : Usually FlatCoercive := /-impl-/ by
  refine Desk.usually.mono ?_
  intro _ _ s x hx v n
  obtain ⟨hc, good⟩ := Desk.cool.compact pos s
  have safe : ordinary.Safe _ n :=
    (Safe.of_compact hc (hx.mono fun h => mem_image_of_mem _ h)).mono good
  exact ⟨safe.dom,
    coercive (safe.map continuous_fst.continuousOn fun _ h => h.1) v,
    coercive (safe.map continuous_snd.continuousOn fun _ h => h.2) v⟩

/-- Damping test near the ray. There are no feedback corrections to
the reference auxiliaries on this tube, by read-patch clearance. -/
public theorem mark_damp : Usually MarkDamp := /-impl-/ by
  refine Desk.usually.mono ?_
  intro _ _
  obtain ⟨ε, he, rob⟩ := robust_station .inner
  obtain ⟨r, hr, clear⟩ := Desk.clearance
  refine ⟨_, half_pos hr, fun x hx g hg cv f hf => ?_⟩
  obtain ⟨hx, near⟩ := Ev.and_iff.mp hx
  have ea : Cv (f.a x - (station.frozen .inner).a x) 0 := by
    apply cv_const.congr_ev
    evt [hf, near, clear, off .inner] with hf near clear off
    have outside : x ∉ readPatch := fun p =>
      (half_lt_self hr).not_ge (((clear x p).2 (x 0)).trans near)
    rw [hf, Background.frozen, off x (fun _ => outside), sub_self]
  have aux : ordinary.Dom (f.a x) 1 :=
    (StationBounds.aux .inner x hx).val.congr (hf.mono fun h => h.symm)
  have test (w : List (Fin 4)) (hw : w.length ≤ 1) :
      Cv (pds w (g - station.g .inner) x) 0 :=
    tendsto_pi_nhds.mp cv ⟨w, hw⟩
  have eg : Cv (g x - station.g .inner x) 0 := by
    simpa [pds_nil] using test [] (by simp)
  have ed : Cv (grad4 g x - grad4 (station.g .inner) x) 0 :=
    tendsto_pi_nhds.mpr fun i => (test [i] le_rfl).congr_ev (jet1 _ x hx hg i)
  have ec := (C_change .inner hx aux eg ed ea).1
  evt [rob, hx, small eg he, small ea he, small ec he] with rob hx eg ea ec
  exact rob x hx _ _ _ eg ea ec

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
