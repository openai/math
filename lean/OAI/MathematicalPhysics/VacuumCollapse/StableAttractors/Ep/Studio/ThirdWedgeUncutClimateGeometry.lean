module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeForward
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBoundsDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit

/-!
# Pose geometry shared by coupling, assembly and auxiliary estimates

`Climate` bundles station, wedge geometry and slow-forward hypotheses.
This file studies the change of variables used with the host metrics.
The pose determines a time-preserving chart, aligned → lab; `ChartWay` studies
that map and its inverse together.

If the pose at site time is close enough to the station one (`Clear`: power-small
`salt` difference, derivative rate `R` modest; `Plumed`: including variations),
the same goes for the chart at site (`base_diff`, `Plumed.change`), in either
direction. `salt` absorbs low-order derivative costs: in particular the maps
respect rate R (`fits`), and global-in-time `ClearAll` gives global chart
properties and `Nearby` for the wedge geometry.

We also set up a macro region `Sky` in lab independent of the pose perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance Price

open Wedge Cyl Source Filter Topology Function
open scoped Accelerate

/-- Epoch context repeated throughout the uncut implementation. -/
class Climate [Epoch] : Prop extends StationBounds where
  fw : Forward
  rim : Rims
  valid : Ev station.Good
  per : Ev (station.L = Δ)
  rate : Source.Good cfg rates
  kappa : rates.κ = κ

/-! ## Modest rates -/

variable [Epoch]

/-- Slow derivative rate between 1 and `RSolver`, up to subpowers. -/
structure Modest (R : ℋ ℝ) : Prop where
  lo : K.g.Dom (1 : ℋ ℝ) R
  hi : K.g.Dom R (H.val ^ σSolver)

variable {R : ℋ ℝ}

namespace Modest

theorem of_R [Ladder] (h : Ev (RI ≤ R ∧ R ≤ RSolver)) : Modest R := by
  obtain ⟨hl, hu⟩ := Ev.and_iff.mp h
  unfold RSolver at hu
  exact ⟨by dominance only [hl], by dominance only [hl, hu]⟩

theorem ri [Ladder] : Modest RI :=
  ⟨by dominance only, by dominance only⟩

theorem of_spool {S : Spool} (h : S.Ok) : Modest S.R :=
  ⟨by dominance only [show Ev (1 ≤ S.R) from h.one_le], h.rate⟩

theorem salt_R [Ladder] (h : Modest R) : K.g.Dom (R * salt) 1 := by
  unfold salt; dominance only [h.hi]

theorem salt_small [Ladder] : ¬ K.g.Dom (1 : ℋ ℝ) salt := by
  unfold salt; dominance only

end Modest

private theorem mild [Ladder] : K.g.Dom salt 1 := by
  dominance only [Modest.salt_small]

private theorem Modest.salt_inv [Ladder] (h : Modest R) : K.g.Dom salt R⁻¹ := by
  dominance only [h.lo, h.salt_R]

theorem root_large [Ladder] : 1000000 < root := by price only

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {x : ℋ E} {s : ℋ ℝ}

/-- Liquidate all the rate derivatives on a low finite jet. -/
theorem liquidate [Ladder] (h : Modest R) {k : ℕ} (hk : k ≤ root)
    (hf : K.g.Sym k f x (fun _ => R) s) :
    K.g.Sym k f x (fun _ => 1) (s * H.val ^ σX) := by
  refine (hf.cash_out h.lo).mono (Gauge.Dom.refl.mul ?_)
  refine Gauge.Dom.trans (a := R ^ root) (by dominance only [h.lo, hk]) ?_
  exact (h.hi.pow _).trans (by dominance only)

end

theorem Modest.time_fits (h : Modest R) (x : ℋ (X 4)) :
    K.g.Fits ⊤ (fun y => y 0) x (fun _ => R) (fun _ => R) :=
  ((Gauge.Drift.id.raise_unit h.lo).apply 0).fits_inv

variable [Climate]

theorem m_near : Ep.s - 1 ≤ Source.m rates ∧ Source.m rates ≤ Ep.s := by
  have eq : rates.s = Ep.s := by unfold Rates.s Ep.s; rw [Climate.kappa]
  obtain ⟨l, u⟩ := Climate.rate.m_bounds
  constructor <;> linarith

theorem rem_depth [Ladder] : (kRem : ℝ) ≤ Source.m rates := by
  have b : (100:ℝ) * kRem ≤ 65 * root := by
    exact_mod_cast show 100 * kRem ≤ 65 * root by unfold kRem; omega
  price only [b, m_near, s_close]

/-! ## The station pose -/

abbrev reference : ℋ (ℝ → Pose cfg) := station.orbit.pose

theorem ref_safe (t : ℋ ℝ) : ordinary.Safe ChartWay.site (reference t) :=
  StationBounds.pose_safe t

theorem stationFrame (t : ℋ ℝ) :
    K.g.Sym ⊤ station.frame t (fun _ => 1) 1 :=
  Climate.fw.tiny.frame t

theorem ref_pose (t : ℋ ℝ) : K.g.Sym ⊤ reference t (fun _ => 1) 1 :=
  (stationFrame t).fst

theorem ref_map (σ : ChartWay) (x : ℋ (X 4)) :
    K.g.Sym ⊤ (σ.map reference - id) x (fun _ => 1) 1 :=
  σ.unit (ref_pose _) (ref_safe _).liftFromOrdinary

theorem ref_drift (σ : ChartWay) (x : ℋ (X 4)) :
    K.g.Drift ⊤ (σ.map reference) x (fun _ => 1) 1 :=
  σ.unit_drift (ref_pose _) (ref_safe _).liftFromOrdinary

/-! ## A pose at one time -/

/-- Pose close to station at time `t`. -/
structure Clear (R : ℋ ℝ) (z : ℋ (ℝ → Pose cfg)) (t : ℋ ℝ) : Prop extends Modest R where
  diff : K.g.Sym ⊤ (z - reference) t (fun _ => R) salt

namespace Clear

variable {z w : ℋ (ℝ → Pose cfg)} {t : ℋ ℝ} (h : Clear R z t)

omit [Climate] in
theorem base (hR : Modest R) (t : ℋ ℝ) : Clear R reference t :=
  ⟨hR, by simp only [sub_self]; exact Gauge.Sym.zero⟩

variable [Ladder]

include h

theorem safe : ordinary.Safe ChartWay.site (z t) := by
  apply (ref_safe t).perturb Pose.isOpen_valid
  have e : K.g.Dom (z t - reference t) salt := h.diff.val
  rw [show (dist (z t) (reference t) : ℋ ℝ) = (‖z t - reference t‖ : ℋ ℝ) by
    funext; exact dist_eq_norm _ _]
  dominance only [e, Modest.salt_small]

theorem valid : Ev ((z t).Valid) := h.safe.mem

theorem high : K.g.Sym ⊤ z t (fun _ => R) 1 := by
  have d := h.diff.mono mild
  simpa using d.add ((ref_pose _).cost (fun _ => h.lo))

theorem pose_low : ordinary.Sym (Station.nearLevel cfg) z t (fun _ => 1) 1 := by
  have low : Station.nearLevel cfg ≤ root := by change 65 * root / 100 ≤ root; omega
  have d := liquidate h.toModest low (h.diff.lower le_top)
  have b := d.bank (s := 1) (by unfold salt; dominance only)
  have st : ordinary.Sym (Station.nearLevel cfg) reference t (fun _ => 1) 1 :=
    StationBounds.pose t
  simpa using b.add st

end Clear

variable [Ladder]

namespace Clear
variable {z w : ℋ (ℝ → Pose cfg)}
variable {x : ℋ (X 4)} (h : Clear R z (x 0))
include h

theorem low (σ : ChartWay) :
    ordinary.Sym (Station.nearLevel cfg) (σ.map z - id) x (fun _ => 1) 1 :=
  σ.unit h.pose_low h.safe

theorem change (σ : ChartWay) (hw : Clear R w (x 0)) {s : ℋ ℝ}
    (hd : K.g.Sym ⊤ (z - w) (x 0) (fun _ => R) s) :
    K.g.Sym ⊤ (σ.map z - σ.map w) x (fun _ => R) s := by
  have i : K.g.Drift ⊤ id x (fun _ => 1) 1 := Gauge.Drift.id
  have f := h.time_fits x
  exact (σ.pair (i.cost fun _ => h.lo) (fun _ => z) (fun _ => w)
    (f.postSym h.high) h.safe.liftFromOrdinary
    (f.postSym hw.high) hw.safe.liftFromOrdinary (f.postSym hd)).2

theorem base_diff (σ : ChartWay) :
    K.g.Sym ⊤ (σ.map z - σ.map reference) x (fun _ => R) salt :=
  h.change σ (base h.toModest _) h.diff

theorem offset (σ : ChartWay) :
    K.g.Sym ⊤ (σ.map z - id) x (fun _ => R) 1 := by
  have d := (h.base_diff σ).mono mild
  simpa using! d.add ((ref_map σ x).cost (fun _ => h.lo))

theorem drift (σ : ChartWay) :
    K.g.Drift ⊤ (σ.map z) x (fun _ => R) R⁻¹ := by
  have d := (h.base_diff σ).drift.mono h.salt_inv
  simpa using! d.add ((ref_drift σ x).raise_unit h.lo)

theorem larger_fits (σ : ChartWay) {s : ℋ ℝ} (b : K.g.Dom R s) :
    K.g.Fits ⊤ (σ.map z) x (fun _ => s) (fun _ => s) :=
  ((h.drift σ).raise_iso b).fits_inv

theorem fits (σ : ChartWay) :
    K.g.Fits ⊤ (σ.map z) x (fun _ => R) (fun _ => R) :=
  h.larger_fits σ .refl

theorem fleck (σ : ChartWay) : Fleck (σ.map z x) (σ.map reference x) := by
  have e : K.g.Dom (σ.map z x - σ.map reference x) salt := (h.base_diff σ).val
  unfold Fleck
  dominance only [e, Modest.salt_small]

theorem left : Ev (unchart z (chart z x) = x) := h.valid.mono fun v => unchart_chart v
theorem right : Ev (chart z (unchart z x) = x) := h.valid.mono fun v => chart_unchart v

end Clear

/-! ## A plotted pose -/

/-- `Clear` with feathers: includes parameter variations on a plot at base `p`,
with parameter costs `pc` and optional mask `m`. -/
structure Plumed {n : ℕ} (R : ℋ ℝ) (p : ℋ (X n)) (pc : ℋ (X n))
    (z : ℋ (X n → ℝ → Pose cfg)) (t : ℋ ℝ)
    (m : Mask (Fin n) := ⊤) : Prop extends Modest R where
  diff : K.g.Sym ⊤ (uncurry fun q => z q - reference) (p, t)
    (Sum.elim pc (fun _ => R)) salt m.left

section
omit [Epoch] [Ladder] [Climate]
variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {g : Gauge} {k : ℕ∞} {x : ℋ E} {y : ℋ F}
  {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {s : ℋ ℝ}

theorem plotSym [Fintype κ] {f : ℋ (F → G)} {m : Mask (ι ⊕ κ)}
    (h : g.Sym k f y d s) :
    g.Sym k (fun z => f z.2) (x, y) (Sum.elim c d) s m :=
  h.comp (f := Prod.snd) Gauge.Fits.snd_proj

theorem plotDrift [Fintype κ] {f : ℋ (F → G)} {m : Mask (ι ⊕ κ)}
    (h : g.Drift k f y d s) :
    g.Drift k (fun z => f z.2) (x, y) (Sum.elim c d) s m :=
  h.comp (f := Prod.snd) Gauge.Fits.snd_proj

end

namespace Plumed
variable {n : ℕ} {p pc : ℋ (X n)}
  {z : ℋ (X n → ℝ → Pose cfg)} {m : Mask (Fin n)}

omit [Climate] [Ladder] in
theorem clear {t : ℋ ℝ} (h : Plumed R p pc z t m) : Clear R (z p) t :=
  ⟨h.toModest, h.diff.onFiber⟩

variable {x : ℋ (X 4)} (h : Plumed R p pc z (x 0) m)
include h

omit [Climate] [Ladder] in
theorem gap : K.g.Sym ⊤ (fun y => z y.1 (y.2 0) - reference (y.2 0))
    (p, x) (Sum.elim pc (fun _ => R)) salt m.left :=
  h.diff.fiber (g := fun y => y.2 0) (x := x)
    ((h.time_fits x).comp (f := Prod.snd) (x := (p, x)) Gauge.Fits.snd_proj)

omit [Ladder] in
theorem flat : K.g.Sym ⊤ (fun y => reference (y.2 0))
    (p, x) (Sum.elim pc (fun _ => R)) 1 m.left :=
  plotSym ((h.time_fits x).postSym ((ref_pose _).cost (fun _ => h.lo)))

theorem here : K.g.Sym ⊤ (fun y => z y.1 (y.2 0))
    (p, x) (Sum.elim pc (fun _ => R)) 1 m.left := by
  have d := h.gap.mono mild
  simpa using d.add h.flat

theorem change (σ : ChartWay) :
    K.g.Sym ⊤ (uncurry fun q => σ.map (z q) - σ.map reference)
      (p, x) (Sum.elim pc (fun _ => R)) salt m.left := by
  have i : K.g.Drift ⊤ id x (fun _ => 1) 1 := Gauge.Drift.id
  exact (σ.pair (plotDrift (i.cost fun _ => h.lo))
    (fun y => z y.1) (fun _ => reference)
    h.here h.clear.safe.liftFromOrdinary h.flat (ref_safe _).liftFromOrdinary h.gap).2

theorem drift (σ : ChartWay) :
    K.g.Drift ⊤ (uncurry fun q => σ.map (z q))
      (p, x) (Sum.elim pc (fun _ => R)) R⁻¹ m.left := by
  have d := (h.change σ).drift.mono h.salt_inv
  apply (d.add (plotDrift ((ref_drift σ x).raise_unit h.lo))).congr
  evt []
  exact Eventually.of_forall fun y => (sub_add_cancel _ _).symm

theorem fits (σ : ChartWay) :
    K.g.Fits ⊤ (uncurry fun q => σ.map (z q))
      (p, x) (Sum.elim pc (fun _ => R)) (fun _ => R) m.left :=
  (h.drift σ).fits_inv

theorem valid_near : Ev (∀ᶠ y in 𝓝 (p, x), (z y.1 (y.2 0)).Valid) := by
  evt [h.here.uc.continuous, h.clear.valid] with c v
  exact c.eventually (Pose.isOpen_valid.mem_nhds v)

theorem left :
    Ev (∀ᶠ y in 𝓝 (p, x), unchart (z y.1) (chart (z y.1) y.2) = y.2) :=
  h.valid_near.mono fun m => m.mono fun _ hy => unchart_chart hy

theorem right :
    Ev (∀ᶠ y in 𝓝 (p, x), chart (z y.1) (unchart (z y.1) y.2) = y.2) :=
  h.valid_near.mono fun m => m.mono fun _ hy => chart_unchart hy

end Plumed

/-! ## Global properties -/

/-- Global pose condition. -/
structure ClearAll (R : ℋ ℝ) (z : ℋ (ℝ → Pose cfg)) : Prop where
  at_ (t : ℋ ℝ) : Clear R z t

namespace ClearAll

omit [Ladder] [Climate] in
theorem base (m : Modest R) : ClearAll R reference := ⟨Clear.base m⟩

variable {z : ℋ (ℝ → Pose cfg)} (h : ClearAll R z)
include h

theorem valid : Ev (∀ t, (z t).Valid) :=
  Ev.forall_iff.mpr fun t => (h.at_ t).valid

theorem left : Ev (LeftInverse (unchart z) (chart z)) :=
  h.valid.mono fun v _ => unchart_chart (v _)

theorem right : Ev (RightInverse (unchart z) (chart z)) :=
  h.valid.mono fun v _ => chart_unchart (v _)

theorem nearby : Ev (Nearby z) := by
  have reg : Ev (∀ t, CAt 1 z t) :=
    Ev.forall_iff.mpr fun t => (h.at_ t).high.uc.ev_one le_top
  have e : Ev (∀ t, dist (tape 1 z t) (tape 1 reference t) ≤ rimDelta ^ 3) := by
    apply Ev.forall_iff.mpr
    intro t
    have a := h.at_ t
    have d := (liquidate a.toModest (by have := root_large; omega)
      (a.diff.lower le_top)).tape_difference (n := 1) ((ref_pose t).uc 1 le_top)
    unfold salt at d
    have sm : ¬ K.g.Dom (1 : ℋ ℝ) ‖tape 1 z t - tape 1 reference t‖ := by
      dominance only [d]
    simp only [dist_eq_norm]
    dominance only [sm, Climate.rim.deltaMag, Climate.rim.deltaPos]
  evt [reg, e]
  exact ⟨fun t _ => reg t, e⟩

end ClearAll

/-! ## Macroscopic sites

An Eulerian point is in `Sky` if its station inverse is well inside
the 100-wedge and away from the ray (robust to any power-small displacement).
This lets every nearby pose treat it as an interior site.
-/

structure Inland (p : ℋ (X 4)) : Prop where
  mem : Ev (p ∈ interior (drum 100).wedge)
  lo : K.Lo 0 ((drum 100).rel p)

def Sky (x : ℋ (X 4)) :=
  ∀ p : ℋ (X 4), Fleck p (unchart reference x) → Inland p

section
omit [Ladder]

omit [Climate] [Epoch] in
theorem lv95 : (95 : ℝ) ∈ levels := by constructor <;> norm_num
omit [Climate] [Epoch] in
theorem lv100 : (100 : ℝ) ∈ levels := by constructor <;> norm_num

theorem wedge95_subset : Ev ((drum 95).wedge ⊆ (drum 100).wedge) := by
  obtain ⟨_, a⟩ := Climate.rim.point
  exact a.mono fun h => (h.drum_pair lv95 lv100 (by norm_num)).wedge

theorem punct95_inside :
    Ev ((drum 95).wedge ∩ (drum 95).punct ⊆ interior (drum 100).wedge) := by
  obtain ⟨_, a⟩ := Climate.rim.point
  exact a.mono fun h => (h.drum_pair lv95 lv100 (by norm_num)).strict

variable {x y : ℋ (X 4)}

/-- A level-95 point slides into level-100 interior if moved by much less than
any power of its distance to the ray. Use both at macro scale and at polynomial
distance (with negligible motion). -/
theorem slide95 (hw : Ev (x ∈ (drum 95).wedge))
    (d : ∀ k : ℕ, ¬ K.g.Dom (‖(drum 95).rel x‖ ^ k) ‖y-x‖) :
    Ev (y ∈ interior (drum 100).wedge) ∧
      K.g.Dom ((drum 95).rel x) ‖(drum 100).rel y‖ := by
  constructor
  · obtain ⟨C, c, a⟩ := Climate.rim.point_pos
    have ne : Ev ((drum 95).rel x ≠ 0) := by dominance only [d 1]
    have bd : Ev (dist y x <
        (100-95) * rimDelta / C * ‖(drum 95).rel x‖ ^ (2 * cfg.N)) := by
      norm_num [dist_eq_norm]
      dominance only [d (2 * cfg.N), c, Climate.rim.deltaMag, Climate.rim.deltaPos]
    evt [a, hw, ne, bd]
    have e := (a.drum_pair lv95 lv100 (by norm_num)).margin x ⟨hw, sub_ne_zero.mp ne⟩
    exact interior_maximal
      ((Metric.ball_subset_closedBall.trans e).trans Set.inter_subset_left)
      Metric.isOpen_ball bd
  · change K.g.Dom _ ‖(drum 95).rel y‖
    have e : Ev ((drum 95).rel x = (drum 95).rel y - X.tail (y-x)) := by
      evt []; simp [Drum.rel]
    dominance only [d 1, e, show Ev (‖X.tail (y-x)‖ ≤ ‖y-x‖) from .all (X.norm_tail_le _)]

theorem inland95 (hw : Ev (x ∈ (drum 95).wedge))
    (hx : K.Lo 0 ((drum 95).rel x)) (hy : Fleck y x) : Inland y := by
  have a := slide95 (y := y) hw (fun k => by dominance only [hx, hy.not_lo])
  exact ⟨a.1, by dominance only [hx, a.2]⟩

theorem Sky.near (h : Sky x) (f : Fleck y x) : Sky y := by
  have g : Fleck (unchart reference y) (unchart reference x) := by
    have b := Climate.rim.unchart_dist_dom Climate.rim.near_station y x
    simp only [dist_eq_norm] at b
    exact f.dom (Gauge.Dom.of_ordinary b.of_norm)
  exact fun p fp => h p (fp.trans g)

end

variable {x : ℋ (X 4)} {z : ℋ (ℝ → Pose cfg)}

theorem Sky.inland (h : Sky x) (c : Clear R z (x 0)) : Inland (unchart z x) :=
  h _ (c.fleck .back)

theorem Clear.sky (c : Clear R z (x 0)) (hw : Ev (unchart z x ∈ (drum 95).wedge))
    (hl : K.Lo 0 ‖(drum 95).rel (unchart z x)‖) : Sky x :=
  fun _ f => inland95 hw (by dominance only [hl]) (f.trans (c.fleck .back).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
