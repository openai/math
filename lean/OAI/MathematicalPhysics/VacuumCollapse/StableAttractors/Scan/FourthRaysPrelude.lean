module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Common epoch hypotheses for ray proofs; freezing station rays
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open scoped Accelerate FastAdditive

open StableAttractors.Extensions
open scoped Epoch Price

open Ep Cyl

lemma drift_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}
    {G : Gauge} {c s : ℋ ℝ} {k : ℕ∞} (p q : ℋ (X 4))
    (h : ∀ z : ℋ (X 4), G.Drift k f z (fun _ => c) s) (hk : 1 ≤ k) :
    G.Dom (f p - f q) ((s * c) * ‖p - q‖) :=
  Gauge.dom_segment (fun z _ => ⟨(h z).uc.diff hk, (h z).p1 hk⟩)

epoch_bundle Stage where
  ladder' := ladder
  ready' := ready
  bounds := station_bounds
  flat := flatStation_good
  good := station_good
  period := station_period
  cvg := station_cvg
  room := station_roomy
  rateκ := rates_κ
  rim := rims
  kit := Kit.spacing

attribute [scoped instance] Stage.ladder' Stage.ready' Stage.bounds

namespace Stage
open scoped Dominance

variable [Epoch] [Stage]

def mapBound : ℝ := kit.atlas.choose

lemma atlas : Ev (Kit.Atlas mapBound) := kit.atlas.choose_spec
lemma map_pos : 0 < mapBound := atlas.exists.elim fun _ h => h.pos

lemma wide_tape : Ev (∀ s (x : X 4), x ∈ tube 1 →
    tape (Station.farLevel cfg) (station.wide s) x =
      tape (Station.farLevel cfg) (station.G s) x) := by
  evt [good, StationBounds.good] with h h'
  exact CoreModel.wide_tape h' h.pos h.geo.periodic

lemma wide_eq : Ev (∀ s, Set.EqOn (station.wide s) (station.G s) (tube 1)) :=
  (good.and StationBounds.good).mono fun ⟨h, h'⟩ => CoreModel.wide_eq h' h.pos h.geo.periodic

lemma far3 : 3 ≤ Station.farLevel cfg := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := ready'
  unfold Station.farLevel
  omega

lemma far2 : 2 ≤ (Station.farLevel cfg : ℕ∞) := by
  exact_mod_cast (show 2 ≤ Station.farLevel cfg from le_trans (by decide) far3)

lemma hM : 100 ≤ cfg.M := by price only [ready'.large]

lemma regular (R : Region) : ∃ C : ℝ, Ev (Ray.Regular R.scene.g C) := by
  cases R <;> exact StationBounds.wide_regular _

lemma drift (R : Region) (x : ℋ (X 4)) :
    ordinary.Drift 2 R.scene.g x (fun _ => 1) 1 := by
  cases R <;> exact (StationBounds.wide _ x).drift.lower far2

lemma lip (R : Region) (x y : ℋ (X 4)) :
    ordinary.Dom (R.scene.g x - R.scene.g y) ‖x - y‖ := by
  simpa only [one_mul] using drift_diff x y (drift R) (by decide)

lemma knot_clear {k : ℋ Kit.Knot} (ok : Ev k.Ok) {x : ℋ (X 4)}
    (h : ¬ K.Lo 0 (x - k.pt)) : Ev (x ∈ work 0.1 ∧ x ∈ tube 0.3) := by
  obtain ⟨C, r⟩ := rim.point
  have p : 0 < C := r.exists.elim fun _ h => lt_of_lt_of_le zero_lt_one h.one_le
  have d : Ev (‖x - k.pt‖ ≤ rimDelta / C) := by dominance only [rim.deltaMag, rim.deltaPos, p, h]
  evt [atlas, ok, d, r] with a ok d r
  have w := r.work 0.1 ⟨le_rfl, by norm_num⟩
  have hgap := (a.knot ok).inside.trans (neg_nonpos_of_nonneg (inv_nonneg.mpr a.pos.le))
  have hx : x ∈ work 0.1 := interior_subset (w.inside _ hgap
    (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using d)))
  exact ⟨hx, w.small hx⟩

open Ray Kit

lemma velocity {c : ℋ Cast} (ok : Ev c.Ok) :
    Ev (event 1 (rhs stationI 0 c.u c.z) =
      clock (stationI c.knot.pt) 0 c.z.2 • vel (stationI c.knot.pt) 0 c.z.2) := by
  obtain ⟨_, reg⟩ := StationBounds.wide_regular .inner
  evt [atlas, ok, reg] with a o r
  have g : Ray.Good stationI 0 c.u c.z :=
    good_null.mpr ⟨(r _).1, freq_pos.mp (by rw [(a.flight o).unit]; norm_num)⟩
  rw [← (a.flight o).launch]
  exact g.base

lemma start_lens {l : ℋ Lens} (ok : Ev l.Ok) :
    Ev (event l.t (l.line .inner l.t) = l.pt ∧
      event 1 (rhs (station.wide .inner) 0 l.t (l.line .inner l.t)) = l.bend.vel) := by
  evt [atlas, ok, velocity (c := .rule l) ok] with a ok v
  have e : l.line .inner l.t = l.z := flow_self
  rw [e]
  exact ⟨(a.flight (c := .rule l) ok).launch, v⟩

end Stage

/-! ## Freezing station rays

Shift time by a period; metric jets and ray flow jets converge in the cylinder,
even with o(1) excursions (in the wide extension).
-/

lemma periodic_cv {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {f₀ : E → F}
    {x y d : ℋ E} {x₀ : E} {n : ℕ∞}
    (c : CvJet n f y f₀ x₀) (p : Ev (Function.Periodic f d)) (e : Ev (y + d = x)) :
    CvJet n f x f₀ x₀ :=
  (CvJet.translate_iff e).mp (c.congr (p.mono fun p => Filter.Eventually.of_forall p) .rfl)

lemma freq_cv {z : ℋ (Ray.Phase 3)} {z₀ : Ray.Phase 3} (c : Cv z z₀) :
    Cv (Ray.freq z) (Ray.freq z₀) :=
  Cv.post c.snd_nhds continuous_len.continuousAt

lemma unit_freq {z : ℋ (Ray.Phase 3)} {z₀ : Ray.Phase 3} (c : Cv z z₀) (h : Ev (Ray.freq z = 1)) :
    Ray.freq z₀ = 1 :=
  (freq_cv c).mem_closed isClosed_singleton h

lemma stamp_shift (x : ℋ (X 3)) (t d : ℋ ℝ) :
    Ev (X.cons (t - d) x + X.cons d 0 = X.cons t x) := by
  evt []
  rw [← X.cons_add, add_zero, sub_add_cancel]

open Set

variable [Epoch] {σ : Side}

def Echo (σ : Side) (d : ℋ ℝ) : Prop :=
  Ev (Periodic (station.wide σ) d ∧ Periodic (station.H σ) d)

local notation "S" => (station.wide σ)
local notation "F" => (flatStation.G σ)

namespace Stage
variable [Stage]

lemma station_echo (k : ℋ ℤ) : Echo σ (k * Δ) := by
  evt [good, period, StationBounds.good] with h p b
  rw [← p]
  exact ⟨(CoreModel.wide_periodic b h.pos h.geo.periodic σ).int_mul k,
    (h.geo.horPeriodic σ).int_mul k⟩

lemma frozen_temporal {x : X 4} (i : x ∈ tube 1) : TemporalAt 2 F x :=
  (StationBounds.flat_good.of_le far2).good _ _ i

lemma frozen_jet {p : ℋ (X 4)} {x : X 4} (c : Cv p x) (i : x ∈ tube 1) :
    CvJet 2 S p F x := by
  have d := (StationBounds.wide_cv σ p x c).lower far2
  refine ⟨d.uc, (frozen_temporal i).smooth, fun w hw => ?_⟩
  let k : TapeIdx (Fin 4) (Station.farLevel cfg) := ⟨w, by exact_mod_cast hw.trans far2⟩
  have e := congrFun (CoreModel.wide_tape StationBounds.flat_good flat.pos
    flat.geo.periodic σ x i) k
  change pds w _ _ = pds w _ _ at e
  rw [← e]
  exact d.cv w hw

lemma wide_flows {z : ℋ (Ray.Phase 3)} (unit : Ev (Ray.freq z = 1)) (s u : ℋ ℝ) :
    Ev (Ray.Flows S 0 s u z) := by
  obtain ⟨_, r⟩ := StationBounds.wide_regular σ
  evt [r, unit] with r i
  exact r.flows _ _ (Ray.freq_pos.mp (by rw [i]; norm_num))

lemma gap_jet {t : ℋ ℝ} {x : ℋ (X 3)} {y : X 3} {s : ℝ} (c : Cv t s) (p : Cv x y) (n : y ≠ 0) :
    CvJet 1 (gap (station.H σ)) (X.cons t x) (gap (flatStation.H σ)) (X.cons s y) := by
  have r := CvJet.fixed (k := 1) (rad_cAt (by rw [rad_cons]; exact len_pos.mpr n))
    (c.xcons p)
  have h := cvg.hor flat good σ (by simpa using c) p n
  exact r.sub (h.lower (by have := hM; norm_cast; omega))

end Stage

variable [Stage]

/-- Center on a period. As long as the limiting segment stays in the tube,
the 1-jet of the flow converges to that of the frozen station. -/
lemma Echo.freeze_ray {d a b : ℋ ℝ} (e : Echo σ d)
    {z : ℋ (Ray.Phase 3)} {a₀ b₀ : ℝ} {z₀ : Ray.Phase 3}
    (ca : Cv (a - d) a₀) (cb : Cv (b - d) b₀) (cz : Cv z z₀)
    (unit : Ev (Ray.freq z = 1))
    (space : ∀ t : ℋ ℝ, Ev (t ∈ uIcc a b) →
      ∃ y ∈ ball 1, Cv (Ray.flow S 0 a t z).1 y) :
    Ray.Segment F a₀ b₀ z₀ (tube 1) ∧
    CvJet 1 (fun q => Ray.flow S 0 q.1 q.2.1 q.2.2) (a, b, z)
      (fun q => Ray.flow F 0 q.1 q.2.1 q.2.2) (a₀, b₀, z₀) := by
  have nz : z₀.2 ≠ 0 := Ray.freq_pos.mp (by rw [unit_freq cz unit]; norm_num)
  obtain ⟨seg, cv⟩ := Ray.flowCv_segment (k := 1) (G₀ := F) (D := tube 1)
    (Stage.wide_flows unit _ _) ca cb cz nz (by
      intro u i
      obtain ⟨t, _, cu⟩ := exists_cv_uIcc ca cb i
      obtain ⟨y, j, x⟩ := space (u + d) (by evt [i]; rw [mem_uIcc] at i ⊢; price)
      have x' : Cv (Ray.flow S 0 (a - d) u z).1 y := by
        apply x.congr_ev
        evt [e]
        rw [← e.1.flow (a - d) u, sub_add_cancel]
      exact ⟨X.cons t y, j, cu.xcons x', Stage.frozen_temporal j,
        Stage.frozen_jet (cu.xcons x') j⟩)
  refine ⟨seg, periodic_cv (d := (d, d, 0)) cv.flow ?_ ?_⟩
  · evt [e]
    rintro ⟨s, t, x⟩
    change Ray.flow S 0 (s + d) (t + d) (x + 0) = _
    rw [e.1.flow, add_zero]
  · evt []
    simp

namespace Echo
variable {t : ℋ ℝ}
variable {d : ℋ ℝ} {s : ℝ} {x : ℋ (X 3)} {y : X 3} (e : Echo σ d) (c : Cv (t - d) s) (p : Cv x y)
include e c p

lemma jet (i : y ∈ ball 1) : CvJet 2 S (X.cons t x) F (X.cons s y) :=
  periodic_cv (Stage.frozen_jet (c.xcons p) i)
    (e.mono fun h => h.1) (stamp_shift x t d)

lemma gap_cv (n : y ≠ 0) :
    CvJet 1 (gap (station.H σ)) (X.cons t x) (gap (flatStation.H σ)) (X.cons s y) :=
  periodic_cv (Stage.gap_jet c p n) (by
    evt [e]
    intro z
    unfold gap rad
    rw [e.2 z, X.tail_add, X.tail_cons, add_zero]) (stamp_shift x t d)
end Echo

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
