module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI

-- internal

/-!
# Chart comparisons and estimation

At polynomial frequency the pose variables — hence the chart — play a
slow role. Correction changes these negligibly. Thus, in low jet
estimates, perturbations around the station measured in the aligned
chart carry over to the lab chart (provided we leave room for the
drift). Also, such estimates pass to companions. See
`Companion.transfer`: now the profile estimates (`Transfer`) only
have to give the perturbation at the original play, in aligned
coordinates.

Here and below, `j.base` is the reference deck play, `p` is the new
play from the insertion, and `q` is its companion after correction
(use `Presented.refl` to deal with `p` alone). Some reminders:

* `q.phi`, `q.psi`: aligned → lab and inverse. Outside a spatial
  ball they are the identity. The chart changes little after insertion:
  compare via slots, see `ChartsDelta`.
* `q.g` is the (packed) metric in lab, `q.G` those same metric
  components evaluated after `q.phi`, `q.pull` the actual pullback,
  `q.aligned` those entries (matrix, cf. `Play.tensor_pull`).
* We write `d` here for the drift (see cost in `drift_mag`), `m`
  for `watch`. The latter is the monitor order: companions come
  with comparisons just to that order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
open scoped Accelerate
public section
noncomputable section

open scoped Dominance Price Source.Config

open Aug Set Gauge Cyl Filter Topology ER
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p q : ℋ (Play c)} {n : ℕ}
local notation "m" => (watch c)
local notation "k" => (K.val)
local notation "d" => (j.drift k)

omit [c.Ready] in
theorem drift_mag (K : Scale) (j : Job c) :
    K.Mag (-((j.order : ℝ)+1)/4) (j.drift K.val) := /-impl-/ by
  unfold Job.drift a
  dominance only

omit [c.Ready] in
theorem Presented.refl (h : Presented v K p) : Companion v K p p := /-impl-/
  ⟨h, h.approx.fixed, h.approx.solves, by simp only [sub_self]; dominance only⟩

namespace Companion

variable (h : Companion v K p q)
include h

omit [c.Ready] in
theorem reg_g : Ev (COn (mid c) q.g q.domain) := /-impl-/
  h.solves.mono fun h _ hx => h.reg.g _ (Play.Charts.lab _ |>.mpr ⟨hx, trivial⟩)

theorem reg_pull : Ev (COn ↑(mid c - 1) q.pull j.D.wedge) := /-impl-/ by
  evt [h.fixed, h.solves] with hf hs
  have he : q.D = j.D.wedge := by rw [hf.1]; rfl
  exact he ▸ hs.pull_reg

end Companion

namespace Presented

variable (h : Presented v K p)
include h

theorem house : j.base.Host := /-impl-/ h.deck.host

theorem stage : Ev p.Valid := /-impl-/ by
  evt [h.approx.fixed] with hf
  rw [hf.1]
  exact h.house.stage

omit [c.Ready] in
theorem pos : 0 < j.root.L := /-impl-/ h.deck.good.pos

omit [c.Ready] in
theorem soundD : j.D.Sound := /-impl-/ h.deck.sound

omit [c.Ready] in
theorem baseCharts : j.base.Charts (mid c) := /-impl-/ by
  obtain ⟨ha, hb, hc⟩ := h.deck.good.solves.charts
  exact ⟨ha, hb, hc⟩

/-- Reference slots: symbol bounds and convergence (use periodicity). -/
theorem origin (t : ℋ ℝ) :
    ordinary.Sym ⊤ j.base.slots t 1 1 ∧
      ∃ z : Source.Slots c, Cv (j.base.slots t) z ∧ z.pose.Valid := /-impl-/ by
  have hs := h.deck.good.solves
  have hr (u) : CAt (mid c) j.base.slots u := hs.reg.slots u trivial
  obtain ⟨u, hu⟩ := time_jet_limit h.pos (Ev.all hs.periodic.slots)
    (fun _ u => CvJet.fixed (hr u)) t
  exact ⟨(h.deck.clear _).slots _, _, hu.val, h.baseCharts.pose_valid u⟩

end Presented

theorem wm (c : Source.Config) : (watch c : ℕ∞) ≤ mid c := /-impl-/ by
  exact_mod_cast watch_le_mid

/-! ## Reading records via symbols -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {f g : ℋ (E → F)} {u v' : ℋ (CKSpace n s F)}

/-- Through order `n`, regularity and jets on `s` correctly depicted
in the CK record. -/
def Displays (u : ℋ (CKSpace n s F)) (f : ℋ (E → F)) : Prop := /-impl-/
  Ev (Depicts u f ∧ COn n f s)

theorem Displays.sub (h : Displays u f) (h' : Displays v' g) :
    Displays (u - v') (f - g) := /-impl-/ by
  unfold Displays at *
  evt [h, h']
  refine ⟨⟨fun w hw x hx => ?_⟩, fun x hx => (h.2 x hx).sub (h'.2 x hx)⟩
  have hn : (w.length : ℕ∞) ≤ n := by exact_mod_cast hw
  rw [CKSpace.jet_sub, Pi.sub_apply, Pi.sub_apply, h.1.jet w hw hx, h'.1.jet w hw hx]
  exact (pds_sub _ ((h.2 x hx).lower hn) ((h'.2 x hx).lower hn)).symm

/-- Price on record norm ↔ symbol bounds at all points of the region. -/
theorem Displays.bd [Finite ι] (h : Displays u f) {b : ℝ} :
    K.Bd b u ↔ ∀ x : ℋ E, Ev (x ∈ s) → K.g.Sym n f x 1 (k^b) := /-impl-/ by
  unfold Displays at h
  constructor
  · intro hu x hx
    refine .along_mk (fun l hl => (h.and hx).mono fun h => (h.1.2 x h.2).lower hl)
      fun w hw => hu.dom.mono_left ?_
    evt [h, hx]
    rw [← h.1.jet w (by exact_mod_cast hw) hx]
    exact u.bound w x
  · intro hf a ha
    have hb : Ev (∀ w : List ι, w.length ≤ n → ∀ x ∈ s, ‖pds w f x‖ ≤ k^a) :=
      .forall_words fun w hw => Ev.forall_imp.mpr fun x hx =>
        (hf x hx).along_bd w (by exact_mod_cast hw) a ha
    evt [h, hb]
    exact (h.1.norm_le (Real.rpow_nonneg K.pos.le _)).mpr hb

end

omit [c.Ready] in
theorem display {s : Stage} (hs : s.Valid) (he : Ev (p.toStage = s)) (hp : Ev p.Solves) :
    Displays (p.monitor s).1 p.G ∧ Displays (p.monitor s).2 p.slots := /-impl-/ by
  have hw := wm c
  unfold Displays
  rw [← Ev.and_iff]
  evt [hp, he]
  subst s
  have r := hp.monitor hs
  exact ⟨⟨r.field, fun x hx => (hp.G_reg x hx.1).lower hw⟩, ⟨r.slots, hp.reg.slots.lower hw⟩⟩

namespace Companion

variable (h : Companion v K p q)
include h

theorem displays :
    Displays (q.monitor j.base.toStage).1 q.G ∧
      Displays (q.monitor j.base.toStage).2 q.slots := /-impl-/
  display h.house.stage (h.fixed.mono fun h => h.1) h.solves

theorem slots_tiny (t : ℋ ℝ) (b : ℝ) :
    K.g.Sym m (q.slots - p.slots) t 1 (k^b) := /-impl-/
  (h.displays.2.sub h.refl.displays.2).bd.mp (h.silent b).snd _ (Ev.all trivial)

theorem sym_slots (t : ℋ ℝ) :
    K.g.Sym m (q.slots - j.base.slots) t 1 d := /-impl-/
  ((h.slots_tiny t (-((j.order : ℝ)+1)/4)).mono (by dominance only [drift_mag K j])).along_trans
    ((h.slots t).lower le_top)

omit h [c.Ready] in
theorem fee (K : Scale) (j : Job c) : ¬ K.Lo 0 (j.drift K.val) := /-impl-/ by
  dominance only [drift_mag K j]

theorem originCv (t : ℋ ℝ) {z} (hz : Cv (j.base.slots t) z) : Cv (q.slots t) z := /-impl-/
  hz.perturb_bd (Scale.of_dom_bd (h.sym_slots t).val (drift_mag K j).bd) (by price only)

/-- Slot jets converge locally through monitor order. -/
theorem slotsCv {t : ℋ ℝ} {u} (ht : Cv t u) :
    CvJet m q.slots t j.base.slots u := /-impl-/
  (CvJet.fixed ((h.deck.good.solves.reg.slots _ trivial).lower (wm c)) ht).perturb_scale
    (h.sym_slots t) (fee K j)

theorem slotsK (t : ℋ ℝ) : K.g.Sym m q.slots t 1 1 := /-impl-/
  ((h.sym_slots t).mono (by dominance only [fee K j])).along_add
    (((h.origin t).1.lower le_top).of_ordinary)

end Companion

/-! ## Chart comparison -/

/-- Chart comparison of two plays: unit cost on derivatives and
bounds on differences. -/
structure ChartsDelta (G : Gauge) (i : ℕ∞) (x : ℋ (X 4))
    (p q : ℋ (Play c)) (r : ℋ ℝ) : Prop where
  phi : G.Drift i q.phi x 1 1
  psi : G.Drift i q.psi x 1 1
  sub : G.Sym i (q.phi - p.phi) x 1 r
  psi_sub : G.Sym i (q.psi - p.psi) x 1 r

omit [c.Ready] in
/-- Any pair of comparable slot estimates imply a chart estimate. -/
theorem ChartsDelta.pair {G : Gauge} {i : ℕ∞} (x : ℋ (X 4))
    {z : Source.Slots c} {r : ℋ ℝ} (hz : z.pose.Valid)
    (cp : Cv (p.slots (x 0)) z) (cq : Cv (q.slots (x 0)) z)
    (hp : G.Sym i p.slots (x 0) 1 1) (hq : G.Sym i q.slots (x 0) 1 1)
    (he : G.Sym i (q.slots - p.slots) (x 0) 1 r) :
    ChartsDelta G i x p q r := /-impl-/ by
  have hn := Source.Pose.isOpen_valid.mem_nhds hz
  have sp : G.Safe Source.ChartWay.site (p.pose (x 0)) :=
    Cv.safe cp.fst_nhds.fst_nhds hn
  have sq : G.Safe Source.ChartWay.site (q.pose (x 0)) :=
    Cv.safe cq.fst_nhds.fst_nhds hn
  obtain ⟨a, b⟩ := Source.chart_drift (x := x) hq.fst.fst sq
  have pair := fun σ => Source.ChartWay.unit_diff σ (x := x)
    hq.fst.fst sq hp.fst.fst sp he.fst.fst
  exact ⟨a, b, pair .fwd, pair .back⟩

theorem Presented.base_ordinary (h : Presented v K p) (x : ℋ (X 4)) :
    ordinary.Drift ⊤ j.base.phi x 1 1 := /-impl-/ by
  obtain ⟨he, z, hz, hv⟩ := h.origin (x 0)
  exact (ChartsDelta.pair x hv hz hz he he (he.sub he)).phi

namespace Companion

variable (h : Companion v K p q)
include h

theorem chart (x : ℋ (X 4)) : ChartsDelta K.g m x j.base q d := /-impl-/ by
  obtain ⟨he, z, hz, hv⟩ := h.origin (x 0)
  exact ChartsDelta.pair _ hv hz (h.originCv _ hz)
    (he.lower le_top).of_ordinary (h.slotsK _) (h.sym_slots _)

theorem chart_tiny (x : ℋ (X 4)) (b : ℝ) : ChartsDelta K.g m x p q (k^b) := /-impl-/ by
  obtain ⟨-, z, hz, hv⟩ := h.origin (x 0)
  exact ChartsDelta.pair _ hv (h.refl.originCv _ hz) (h.originCv _ hz)
    (h.refl.slotsK _) (h.slotsK _) (h.slots_tiny _ _)

theorem sym_phi (x : ℋ (X 4)) :
    K.g.Sym m (q.phi - j.base.phi) x 1 d := /-impl-/
  (h.chart x).sub

theorem sym_psi (x : ℋ (X 4)) :
    K.g.Sym m (q.psi - j.base.psi) x 1 d := /-impl-/
  (h.chart x).psi_sub

end Companion

/-- At `p` we still have comparison to all orders. -/
theorem Presented.full (h : Presented v K p) (x : ℋ (X 4)) :
    ChartsDelta K.g ⊤ x j.base p d := /-impl-/ by
  obtain ⟨he, z, hz, hv⟩ := h.origin (x 0)
  have hh : K.g.Sym ⊤ j.base.slots (x 0) 1 1 := he.of_ordinary
  have hb := h.slots (x 0)
  exact ChartsDelta.pair _ hv hz (h.refl.originCv _ hz)
    hh ((hb.mono (by dominance only [Companion.fee K j])).along_add hh) hb

/-! ## Polynomial costs -/

namespace Presented

theorem g_poly (h : Presented v K p) :
    ∃ b : ℝ, ∀ x : ℋ (X 4), K.g.Sym (mid c) p.g x 1 (k^b) := /-impl-/ by
  obtain ⟨r, ⟨b, hb⟩, hr⟩ := h.approx.metric
  have hr := hr.mono fun h => h.lower (show mid c ≤ _ by budget c [])
  exact ⟨b, fun x => (Sym.of_cb hr x).mono hb.dom⟩

theorem G_poly (h : Presented v K p) :
    ∃ b : ℝ, ∀ x : ℋ (X 4), K.g.Sym (mid c) p.G x 1 (k^b) := /-impl-/ by
  obtain ⟨b, hb⟩ := h.g_poly
  exact ⟨b, fun x => (hb _).comp ((h.full x).phi.lower le_top).fits_one⟩

end Presented

namespace Companion

variable (h : Companion v K p q) {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge))
include h hx

theorem G_tiny (b : ℝ) : K.g.Sym m (q.G - p.G) x 1 (k^b) := /-impl-/
  (h.displays.1.sub h.refl.displays.1).bd.mp (h.silent b).fst _ (hx.mono fun hx => ⟨hx, trivial⟩)

theorem poly_g (w : List (Fin 4)) (hw : w.length ≤ m) :
    K.Modt (pds w q.g (q.phi x)) := /-impl-/ by
  obtain ⟨b, hb⟩ := h.G_poly
  have hG := (h.G_tiny hx b).along_add ((hb x).lower (wm _))
  have hx : Ev (x = q.psi (q.phi x)) := h.solves.mono fun h => (h.charts.psi_phi x).symm
  have hG' := (hG.along_move hx).comp (h.chart _).psi.fits_one
  have hg : K.g.Sym m q.g (q.phi x) 1 (k^b) := hG'.congr (by
    evt [h.solves] with hs
    filter_upwards with y
    exact congrArg q.g (hs.charts.phi_psi y).symm)
  exact ⟨b, hg.along_bd w (by exact_mod_cast hw)⟩

theorem pull_tiny (hn : n < m) (b : ℝ) :
    K.g.Sym n (q.pull - p.pull) x 1 (k^b) := /-impl-/ by
  obtain ⟨a, ha⟩ := h.G_poly
  specialize ha x
  have hn' : (n : ℕ∞) ≤ m := by exact_mod_cast hn.le
  exact Sym.along_pull_sub ((h.G_tiny hx b).lower hn') (ha.lower (hn'.trans (wm _)))
    (h.chart x).phi (h.refl.chart x).phi (h.chart_tiny x (b-a)).sub.drift
    (by exact_mod_cast hn) (by dominance only)

end Companion

/-! ## Background at unbounded times -/

namespace Presented

variable (h : Presented v K p)
include h

section
omit [c.Ready]

theorem inside {x} (hx : x ∈ j.D.wedge) : x ∈ tube 1 := /-impl-/ by
  have hg := h.deck.nest.sturdy.choose_spec
  exact (tube_mem.mp (hg.bounded hx.1)).trans (by norm_num)

theorem base_in {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge)) :
    Ev (j.base.phi x ∈ tube 1) := /-impl-/
  hx.mono fun hx => (h.baseCharts.phi_tube (by norm_num)).mpr (h.inside hx)

theorem strobe {y : ℋ (X 4)} (hy : Ev (y ∈ tube 1)) :
    ∃ (n : ℋ ℤ), ∃ z ∈ tube 1, Cv (j.echo n y) z := /-impl-/ by
  obtain ⟨n, -, z, hz, he⟩ := (PeriodCompact.tube h.pos _).slip_cv hy
  exact ⟨n, z, hz.1, he⟩

theorem bg_per (n : ℤ) (y : X 4) : j.base.g (j.echo n y) = j.base.g y := /-impl-/
  h.deck.good.solves.periodic.g.int_mul n y

end

theorem lab_origin {y : ℋ (X 4)} (hy : Ev (y ∈ tube 1)) :
    ordinary.Sym (mid c) j.base.g y 1 1 ∧
      ∃ z, Cv (j.base.g y) z ∧ Temporal (unpack z) := /-impl-/
  h.deck.good.lab_origin hy

end Presented

/-! ## Comparison -/

namespace Companion

omit [c.Ready] in
theorem phi_in (h : Companion v K p q) {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge)) :
    Ev (q.phi x ∈ tube 1) := /-impl-/ by
  evt [h.solves, hx] with hq hx
  exact (hq.charts.phi_tube (by norm_num)).mpr (h.inside hx)

variable (h : Companion v K p q) {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge))
include h hx

/-- Effect of the chart change on the fixed reference metric
components. Use periodicity to work at a limit point. -/
theorem delta_chart :
    K.g.Sym m (j.base.g ∘ q.phi - j.base.g ∘ j.base.phi) x 1 d := /-impl-/ by
  obtain ⟨r, z, hz, hcv⟩ := h.strobe (h.base_in hx)
  have hh : CAt (m+1) j.base.g z :=
    (h.deck.good.inner z hz).lower (by budget c [])
  let b : ℋ (X 4) := X.cons (r * j.root.L) 0
  have D := h.chart x
  let f : ℋ (X 4 → X 4) := fun x => j.base.phi x + b
  let g : ℋ (X 4 → X 4) := fun x => q.phi x + b
  have Z : K.g.Sym m (g-f) x 1 d := D.sub.congr (by
    evt []; filter_upwards with x; exact add_sub_add_right_eq_sub _ _ _)
  have F : K.g.Drift m f x 1 1 :=
    ((h.base_ordinary x).of_ordinary.lower le_top).add (Drift.const b)
  have G : K.g.Drift m g x 1 1 := D.phi.add (Drift.const b)
  have hxv : Cv (g x) z :=
    Cv.perturb_bd (x := f x) hcv (Scale.of_dom_bd Z.val (drift_mag K j).bd) (by price only)
  refine (Z.along_sub F G hh hcv hxv).congr ?_
  evt []
  filter_upwards with y
  exact congrArg₂ (· - ·) (h.bg_per r _).symm (h.bg_per r _).symm

/-- To bound a lab-chart metric's deviation from the reference,
compare the pullbacks via a companion chart and the reference chart,
given chart bounds through `l ≥ n+1` (lose one derivative). -/
theorem drop (hn₀ : (n : ℕ∞) ≤ m) {l : ℕ∞} (hn₁ : (n : ℕ∞)+1 ≤ l)
    (hc : ∀ y, ChartsDelta K.g l y j.base q d)
    (b : ℝ) (hb : -((j.order : ℝ)+1)/4 ≤ b)
    {u : ℋ TenF} (he : K.g.Sym n (pullTen q.phi u - j.base.pull) x 1 (k^b)) :
    K.g.Sym n (u - j.base.g) (q.phi x) 1 (k^b) := /-impl-/ by
  have F : K.g.Drift ⊤ j.base.phi x 1 1 := (h.base_ordinary x).of_ordinary
  have hm := (h.lab_origin (h.base_in hx)).1
  have hs : K.g.Dom d (k^b) := by dominance only [drift_mag K j, hb]
  have hd : Ev (Differentiable ℝ q.phi) := h.solves.mono fun hs y =>
    (hs.charts.phi_reg y).diff (by budget c [])
  exact Sym.along_transfer he (((h.delta_chart hx).lower hn₀).mono hs)
    ((hm.lower (hn₀.trans (wm c))).of_ordinary.comp (F.lower le_top).fits_one)
    (hc x).phi (F.lower le_top) (hc x).sub.drift (hc _).psi hd
    (h.solves.mono fun hs => hs.charts.psi_phi)
    (h.solves.mono fun hs => hs.charts.phi_psi)
    hn₁ (by dominance only [hs])

/-- A low-order symbol estimate on perturbation of metric after
insertion transfers to a companion and to lab coordinates. -/
theorem transfer (hn : n < m) (b : ℝ) (hb : -((j.order : ℝ)+1)/4 ≤ b)
    (ha : K.g.Sym n (p.pull - j.base.pull) x 1 (k^b)) :
    K.g.Sym n (q.pull - j.base.pull) x 1 (k^b) ∧
    K.g.Sym n (q.g - j.base.g) (q.phi x) 1 (k^b) := /-impl-/ by
  have he := (h.pull_tiny hx hn b).along_trans ha
  exact ⟨he, h.drop hx (by exact_mod_cast hn.le) (by exact_mod_cast hn) h.chart b hb he⟩

end Companion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
