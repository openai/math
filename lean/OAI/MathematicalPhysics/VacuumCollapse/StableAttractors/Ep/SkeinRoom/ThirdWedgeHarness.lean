module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeShot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst

/-!
# Clear reads on the wedge

ESlow.4 (and preparation towards EAux). Estimate on the wedge:
* reduced operator residual `acc`,
* gauge constraint `con`,
* `test`: constraint wave applied to any one auxiliary (`Lamp`).

Here: aligned spacetime estimates (joint with plot parameters),
low through axis, high at clear points, high on regular parts.
Includes feedback channels — we can estimate exactly in the right
frame (Eulerian at points of the patch). Deep box estimates, split
and sharpening: `Weft`.

Throughout we work as at the end of `Shot`: swatch with 80 ppm
reserve; host, slots, etc. after trim.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

variable [Epoch]

/-! ## Legibility -/

theorem wedge_full {y : ℋ (X 4)} (hy : Ev (y ∈ D.wedge)) : Ev (y ∈ D.full) :=
  hy.mono fun a ↦ a.1

/-- Here we can turn an input split of axis budget l (depth order ≥ l)
into a symbol estimate through k (at price R; see `sym`). -/
structure Readable (l : ℕ) (k : ℕ∞) (y : ℋ (X 4)) : Prop where
  wedge : Ev (y ∈ D.wedge)
  regime : k ≤ l ∨ Clear y

namespace Readable
open scoped EO
variable {l : ℕ} {k : ℕ∞} {y : ℋ (X 4)} {S : Spool}

theorem rem (h : Readable kAux k y) : Readable kRem k y :=
  ⟨h.wedge, h.regime.imp_left fun a ↦ le_trans a (by unfold kAux kRem; enat_omega)⟩

variable [Setup] {n : ℝ} {w : ℋ (ℝ → ℝ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ}
  {pc : ℋ (ℝ → X a)} {p : ℋ (X a)}
  {f g : ℋ (X a → X 4 → E)}
  (hy : Readable l k y) (hs : S.Ok)
  (hf : SplitsPlot K.g S.slow l n w pc f g p ⊤) (hn : l ≤ n)
include hy hs hf hn

theorem sym :
    K.g.Sym k (uncurry f) (p, y)
      (Sum.elim (pc (y 0)) fun _ ↦ S.R) (w (y 0)) := by
  have good := hs.good Setup.rims
  rcases hy.regime with hk | ho
  · exact ((hf y).sym_low good hy.wedge le_rfl hn).lower hk
  rcases ho with ho | ho
  · exact ((hf y).ordinary ho).lower le_top
  simpa using! ((hf y).sym_punct good hy.wedge (d := (1 : ℋ ℝ))
    (.all zero_lt_one) .refl (fun _ ↦ ho.2) ((Nat.cast_nonneg l).trans hn)).lower
      (le_top (a := k))

omit hf in
theorem spatial {f g : ℋ (X 4 → E)} (hspl : Splits K.g S.slow l n w f g) :
    K.g.Sym k f y (fun _ ↦ S.R) (w (y 0)) :=
  (hy.sym hs (pc := fun _ ↦ (0 : X 0)) (p := 0) hspl.plot_const hn).comp
    ((Fits.const 0).prodMk Fits.id)

end Readable

/-! ## The fields -/

/-- Test with a field f in the auxiliary class, with regular part a.
Fixed (i.e., independent of swatch parameters). -/
structure Lamp (S : Spool) where
  w : ℋ (ℝ → ℝ)
  f : ℋ VecF
  a : ℋ VecF
  step : K.g.StepEnv w
  splits : Splits K.g S.slow kAux nAux w f a

/-- Local gauge constraint, as with the other local operators in `Desk`. -/
def gaugeField {c : Source.Config} (d : Desk c) (g : TenF) :=
  d.f.C (g ∘ d.psi) ∘ d.phi

omit [Epoch] in
theorem smooth_C : COn ⊤ Inp.localC Desk.temporalRegion :=
  fun _ h ↦ Inp.localC_cAt (Inp.good_of_temporal h).1

omit [Epoch] in
theorem gauge_smooth : COn ⊤ (fun z ↦ Inp.localC z.1) Desk.dock :=
  fun _ h ↦ (smooth_C _ h.1).chain contDiffAt_fst

namespace Swatch
variable {S : Spool} (P : Swatch S)

/-- Freeze all feedback on the lab (Eulerian) metric. -/
def frozen : ℋ (X P.n → Frozen) := fun q ↦ deck.law.freeze (P.lab q)

/-- Same slots, now with feedback accounted for. -/
def onAir : ℋ (X P.n → Desk cfg) := fun q ↦ { P.desk q with f := P.frozen q }

/-- Constraint, in aligned coordinates (retaining Eulerian components). -/
def con : ℋ (X P.n → VecF) := fun q ↦ deck.law.C (P.lab q) ∘ (P.desk q).phi

/-- Regular part from the local calculation. -/
def conPart : ℋ (X P.n → VecF) := fun q ↦ gaugeField (P.desk q) (P.part q)

/-- Likewise for the constraint wave (includes the constraint feedback). -/
def test (L : Lamp S) : ℋ (X P.n → VecF) :=
  fun q ↦ deck.law.cF (P.lab q) (L.f ∘ (P.desk q).psi) ∘ (P.desk q).phi

def testPart (L : Lamp S) : ℋ (X P.n → VecF) :=
  fun q ↦ (P.desk q).cF (P.part q) L.a

/-- Constraint feedback (ic) on the test, in Eulerian coordinates. -/
def radio (L : Lamp S) : ℋ (X P.n → TenF) :=
  fun q ↦ deck.law.ic (L.f ∘ (P.desk q).psi)

/-- Joint parameter and spacetime estimate at the usual prices. -/
def w4 (k : ℕ∞) (y : ℋ (X 4)) : Watch (X P.n × X 4) (Fin P.n ⊕ Fin 4) :=
  ⟨K.g, k, (P.p, y), P.cost (y 0), ⊤⟩

namespace Body
open scoped ER.PolyEst EvRW
variable [Setup] {P} (h : P.Body 80)
  {y : ℋ (X 4)} {k : ℕ∞}

include h

attribute [local instance] Setup.ready Setup.ladder Setup.stock

/-! ## Local bounds -/

omit h in
private theorem two : 2 ≤ cfg.arity + 1 := by room

theorem posed4 (hy : Ev (y ∈ D.full)) {n : ℕ} (hn : n ≤ cfg.arity + 1) :
    Desk.Posed (P.w4 k y) n (fun z ↦ P.desk z.1) Prod.snd :=
  ((h.lo.posed _ k).desk (tube_dom (hy.mono fun a ↦ a.1))).lower hn

/-- Substitution by chart, works through two physical shifts. -/
theorem front (hy : Ev (y ∈ D.full)) :
    (P.meter (y 0) k).Stride 2 (fun q ↦ (P.desk q).phi) y :=
  ((h.lo.posed _ k).phi (tube_dom (hy.mono fun a ↦ a.1))).lower two

/-- Hence can use regular part and base settings in `DeskAPI`. -/
theorem part_ready (hy : Ev (y ∈ D.zone)) :
    Desk.Ready (P.w4 ⊤ y) (fun z ↦ P.desk z.1) Prod.snd (fun z ↦ P.part z.1) :=
  ⟨h.posed4 (zone_full hy) two, (h.lo.data_stock (zone_full hy)).val,
    (h.lo.part_stock hy).lower two, h.lo.part_temp hy⟩

/-- Free shifts on actual host too, at readable orders, by closeness
to station. To upgrade to `ready` we'll need settings data with feedback. -/
theorem host_stock {n : ℕ} (hy : Readable kRem (k+n) y) (hn : n ≤ kRem) :
    (P.meter (y 0) k).Stock n P.host y := by
  exact (Meter.Pace.perturb (m := P.meter (y 0) k) (n := n) h.ok.one_le
    (hy.spatial Spool.plain_ok rem_depth.le station_split.2)
    ((deck_low (wedge_full hy.wedge)).1.lower (by exact_mod_cast hn))
    (hy.sym h.ok h.to_deck rem_depth.le)
    (chip.small h.ok (by unfold kRem at hn; room) (by norm_num))).stock

/-! ## Access to the reading patch -/

theorem pose_one (t : ℋ ℝ) : Ev (CAt 1 (P.pose P.p) t) :=
  Ev.mono (h.lo.posed t).pose.stock.reg fun a ↦ a.self_of_nhds.lower (by room)

theorem tape_err (t : ℋ ℝ) :
    K.g.Dom (dist (tape 1 (P.pose P.p) t) (tape 1 station.orbit.pose t)) (chip 5 * S.R ^ 1) := by
  have j : (P.meter t).Jet 1 (fun q ↦ P.pose q - station.orbit.pose) t (chip 5 * S.R ^ 1) :=
    Meter.jet h.ok.one_le ((h.lo.slots_close t).fst.fst.lower le_top)
  simp only [dist_eq_norm]
  apply Dom.norm
  obtain ⟨_, r⟩ := Setup.rims.point
  apply Dom.pi
  intro w
  refine (j.view_one w.val w.property).val.congr ?_
  evt [h.pose_one t, r] with f r
  exact congrFun (tape_sub f (r.station_near.reg _ trivial)) w

/-- Meet the condition for rim geometry, by slots closeness. -/
theorem nearby : Ev (Nearby (P.pose P.p)) := by
  suffices e : Ev (∀ t, CAt 1 (P.pose P.p) t ∧
      dist (tape 1 (P.pose P.p) t) (tape 1 station.orbit.pose t) ≤ rimDelta ^ 3) from
    e.mono fun a ↦ ⟨fun t _ ↦ (a t).1, fun t ↦ (a t).2⟩
  refine Ev.forall_iff.mpr fun t ↦ Ev.and (h.pose_one t) ?_
  by_contra! hh
  apply chip.small h.ok (n := 1) (by room) (show 1 ≤ (5 : ℝ) by norm_num)
  have hr : K.g.Dom (1 : ℋ ℝ) ‖rimDelta ^ 3‖ := by
    simpa using (Setup.rims.deltaMag.2.pow 3).dom
  refine hr.trans (Dom.trans (.of_le ?_) (h.tape_err t))
  evt [Ev.not_iff.mpr hh, Setup.rims.deltaPos] with a b
  rw [norm_norm, Real.norm_of_nonneg (by positivity), abs_of_nonneg dist_nonneg]
  exact le_of_not_ge a

/-- So metrics can be read on the patch: it's in our wedge but off the zone. -/
theorem patch : Ev (∀ x ∈ readPatch, x ∈ tube 1 ∧
    (P.desk P.p).psi x ∈ D.wedge \ D.zone) := by
  obtain ⟨r, hr, ha⟩ := Setup.access
  have valid : Ev (∀ t, (P.pose P.p t).Valid) :=
    Ev.forall_iff.mpr fun t ↦ (h.lo.pose t).mem
  evt [ha, h.nearby, valid, sound] with a b c s
  intro x hx
  obtain ⟨y, hy, rfl⟩ :=
    a 100 (by constructor <;> norm_num) x hx _ b (Metric.mem_closedBall_self hr.le)
  refine ⟨(Source.chart_mem_tube (x := y) (c _) (by norm_num)).mpr hy.1.1.1.1, ?_⟩
  change Source.unchart (P.pose P.p) _ ∈ _
  rw [Source.unchart_chart (c _)]
  exact ⟨hy.1.1, fun hz ↦ hy.2 (zone_subset s hz)⟩

/-- And conversely, working with germs in the zone, no feedback. -/
theorem quiet (hy : Ev (y ∈ D.zone)) :
    Ev (∀ᶠ z : X P.n × X 4 in 𝓝 (P.p, y), (P.desk z.1).phi z.2 ∉ readPatch) := by
  have hc := (h.front (k := ⊤) (zone_full hy)).drift.uc.continuous
  evt [h.patch, hy, (h.part_ready hy).cancel, hc] with a b c d
  refine d.eventually (Setup.fir.patch.isOpen_compl.mem_nhds ?_)
  intro hp
  apply (a _ hp).2.2
  exact Set.mem_of_eq_of_mem c.self_of_nhds b

variable {x : ℋ (X 4)}

theorem entry (hx : Ev (x ∈ readPatch)) {l : ℕ} :
    Readable l k ((P.desk P.p).psi x) := by
  have hp : Ev ((P.desk P.p).psi x ∈ D.wedge \ D.zone) := by
    evt [h.patch, hx] with a b
    exact (a x b).2
  exact ⟨hp.mono fun a ↦ a.1,
    .inr (.inl (hp.mono fun a ↦ ⟨a.1, fun b ↦ a.2 b.1⟩))⟩

theorem back (hx : Ev (x ∈ readPatch)) :
    (P.meter (x 0)).Stride 1 (fun q ↦ (P.desk q).psi) x := by
  refine ((h.lo.posed _).psi ?_).lower (by omega)
  apply tube_dom
  evt [h.patch, hx] with a b
  exact (a x b).1

/-- On patch, we can observe lab metric with one free shift. -/
theorem sensor {x : ℋ (X 4)} (hx : Ev (x ∈ readPatch)) :
    (P.w4 ⊤ x).Stock 1 (fun z ↦ P.lab z.1) Prod.snd ∧
      ordinary.Safe {g | Temporal (unpack g)} (P.lab P.p x) := by
  have hr := h.entry (l := kRem) (k := ⊤ + (1 : ℕ)) hx
  have m := h.host_stock (n := 1) hr (by room)
  exact ⟨(h.back hx).stock (g := P.host) m, h.host_temp hr.wedge⟩

/-! ## Feedback -/

section
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : ℋ ((X 4 → ι → ℝ) → X 4 → F)}
  (r : Reader K Δ readPatch L)
include r

omit [Setup] h in
/-- Ordinary output bounds from fixed reader: subpower estimates are
uniform over all possible inputs, so on fixing one successful index,
we have ordinary bounds. -/
private theorem pickup_low (fixed : ∃ M, Ev (L = M)) {f : ℋ (X 4 → ι → ℝ)}
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ readPatch) → ordinary.Dom (f y) 1)
    (w : List (Fin 4)) :
    ordinary.Dom (pds w (L f) x) 1 := by
  obtain ⟨M, he⟩ := fixed
  obtain ⟨b, -, hb⟩ := Dom.uniform_ordinary_one (x := f) (p := fun y ↦ y ∈ readPatch) hf
  have bound : ∃ C, ∀ (u : X 4 → ι → ℝ) x,
      (∀ y ∈ readPatch, ‖u y‖ ≤ b) → ‖pds w (M u) x‖ ≤ C := by
    refine Ev.const_iff.mp (Ev.exists_iff.mpr ⟨K.val * |b|,
      Ev.forall_iff.mpr fun u ↦ Ev.forall_iff.mpr fun x ↦ Ev.imp_iff.mpr fun hu ↦ ?_⟩)
    have s : K.g.Sym ⊤ (L u) x 1 b := r.sym fun y hy ↦
      Dom.of_le ((hu.and hy).mono fun h ↦ (h.1 y h.2.1).trans (le_abs_self _))
    have d : K.g.Dom (pds w (L u) x) b := by simpa [Pi.one_def] using s.bound w le_top
    evt [he, d 1 zero_lt_one] with e h
    simpa [e] using h
  obtain ⟨C, h⟩ := bound
  refine ⟨C, ?_⟩
  evt [he, hb] with e hb
  simpa [e] using h f x hb

variable {f : ℋ (X P.n → X 4 → ι → ℝ)}
omit [Setup]

/-- The channel samples on the patch, only a short span into the past.
It reads parameters with unchanged costs; spacetime price can be just 1.
So in particular we get a free shift. -/
private theorem pickup {w : ℋ (ℝ → ℝ)} (hw : K.g.StepEnv w)
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ readPatch) → P.At4 f y (w (y 0))) :
    (P.meter (x 0) k).Jet 1 (fun q ↦ L (f q)) x (w (x 0)) := by
  let m : Meter P.n := ⟨k, P.p, P.pc (x 0), 1⟩
  have read : P.Joint (x 0) 1 (fun q ↦ L (f q)) x (w (x 0)) := by
    refine r.param (u := f) fun y hy ↦ ?_
    have le := hy.mono fun a ↦ a.2.2
    have dd : K.g.Dom (x 0 - y 0) 1 := Dom.of_ordinary ⟨Δ, by
      evt [hy] with a
      obtain ⟨hl, hr⟩ := a.2
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hr), abs_one, mul_one]
      exact sub_le_comm.mp hl⟩
    refine ⟨fun _ ↦ S.R, ((hf y (hy.mono fun a ↦ a.1)).mono (hw.past le)).cost ?_⟩
    exact Sum.rec (fun i ↦ (h.weight i).short le dd) (fun _ ↦ .refl)
  have j := Meter.jet (m := m) (n := 1) (.all le_rfl) (read.lower le_top)
  refine ⟨j.reg, fun v hv ↦ ?_⟩
  refine ((j.view v hv).mono ?_).cost ?_
  · simpa [m] using Dom.refl
  · exact Sum.rec (fun _ ↦ .refl) (fun _ ↦ h.coverR)

private theorem pickup_stock (fixed : ∃ M, Ev (L = M))
    (hf : ∀ y : ℋ (X 4), Ev (y ∈ readPatch) → (P.w4 ⊤ y).Clean (uncurry f)) :
    (P.meter (x 0)).Stock 1 (fun q ↦ L (f q)) x := by
  have j := h.pickup r (f := f) (x := x) (k := ⊤) .one (fun y hy ↦ (hf y hy).view)
  exact ⟨j.reg, fun w hw ↦ ⟨j.view_one w hw,
    pickup_low r fixed (f := f P.p) (fun y hy ↦ (hf y hy).2) w⟩⟩

end

omit h in
private theorem law_fixed : Ev (deck.law = flatStation.law .inner) := by
  evt [Setup.cvg.period, Setup.cvg.par] with e p
  change (station.law .inner) = _
  rw [Background.law, e, p]

/-- Adding ia to the base setting. -/
private theorem aux_stock (hx : Ev (x ∈ tube 1)) :
    (P.meter (x 0)).Stock 1 (fun q ↦ (P.frozen q).a) x := by
  have base : (P.meter (x 0)).Stock 1 (fun _ ↦ f₀.a) x := by
    apply Watch.Stock.pi
    intro i
    exact ((h.lo.settings_stock _ hx).apply (.a i)).lower (by omega)
  exact base.add (h.pickup_stock Setup.fir.ia
    ⟨_, law_fixed.mono fun a ↦ congrArg Law.ia a⟩
    (f := P.lab) (fun y hy ↦ (h.sensor hy).1.val))

/-- So we can evaluate C on patch, as needed to evaluate ic. -/
private theorem c_sensor (hx : Ev (x ∈ readPatch)) :
    (P.w4 ⊤ x).Clean (fun z ↦ deck.law.C (P.lab z.1) z.2) := by
  obtain ⟨b, t⟩ := h.sensor hx
  have a := h.aux_stock (x := x) (by
    evt [h.patch, hx] with a b; exact (a x b).1)
  let j : ℋ (X P.n × X 4 → Inp ℝ) := fun z ↦
    Inp.mk (P.lab z.1 z.2) (grad4 (P.lab z.1) z.2) 0
      (Data.mk ((P.frozen z.1).a z.2) 0 0 0)
  have hj : (P.w4 ⊤ x).Clean j := by
    apply Watch.Clean.pi
    intro i
    cases i with
    | g i => exact b.val.apply i
    | p k i => exact (b.clean [k] le_rfl).apply i
    | q => exact .const .zero
    | data i =>
      cases i with
      | a i => exact a.val.apply i
      | _ => exact .const .zero
  exact hj.smooth smooth_C (Desk.safe_input hj.safe t)

/-- Have all feedback data on the Eulerian cylinder. -/
theorem feedback {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    (P.w4 ⊤ x).Clean (fun z ↦ (P.frozen z.1).data z.2) := by
  have c := h.pickup_stock Setup.fir.ic ⟨_, law_fixed.mono fun a ↦ congrArg Law.ic a⟩
    (x := x) (f := fun q ↦ deck.law.C (P.lab q)) (fun _ ↦ h.c_sensor)
  have a := h.aux_stock hx
  have e : Ev (P.frozen = fun q ↦
      ⟨(P.frozen q).a, fun _ ↦ 0, -deck.law.ic (deck.law.C (P.lab q))⟩) := by
    evt [Setup.fir.lam, Setup.fir.f, Setup.fir.cap] with lam f cap
    funext q
    simp [frozen, Law.freeze, Law.pre, show deck.law.base.lam = 0 from lam,
      show deck.law.base.f = 0 from f, show deck.law.cap = 0 from cap]
  evrw [e]
  apply Watch.Clean.pi
  intro i
  cases i with
  | a i => exact a.val.apply i
  | da k i => exact (a.clean [k] le_rfl).apply i
  | lam => exact .const .zero
  | f i => exact c.val.neg.apply i

/-! ## Clear reads -/

/-- Can now call `DeskAPI` with feedback data and actual host. -/
theorem ready (hy : Readable kRem (k+2) y) :
    Desk.Ready (P.w4 k y) (fun z ↦ P.onAir z.1) Prod.snd (fun z ↦ P.host z.1) := by
  have hw := wedge_full hy.wedge
  have m := h.posed4 (k := k) hw two
  have g := h.feedback (h.lo.phi_tube hw)
  exact ⟨⟨m.space, m.pose, m.safe⟩,
    ⟨(h.front hw (k := k)).read (g := fun q ↦ (P.frozen q).data) (g.view.lower le_top),
     g.2⟩, h.host_stock hy (by room), h.host_temp hy.wedge⟩

theorem acc_read (hy : Readable kRem (k+2) y) :
    (P.w4 k y).View (uncurry P.acc) 1 :=
  (h.ready hy).F.view

theorem con_read (hy : Readable kRem (k+2) y) :
    (P.w4 k y).View (uncurry P.con) 1 :=
  ((h.ready hy).read gauge_smooth).view

theorem acc_zone (hy : Ev (y ∈ D.zone)) : P.At4 P.accPart y 1 :=
  (h.part_ready hy).F.view

theorem con_zone (hy : Ev (y ∈ D.zone)) : P.At4 P.conPart y 1 :=
  ((h.part_ready hy).read gauge_smooth).view

/-- Additional estimate on one term (`lin`, frozen linearization),
towards `LinCTail`. Two derivatives cost two powers. -/
theorem lin_read (hy : Readable kRem ⊤ y) (hz : Ev (y ∈ D.zone)) : P.At4 P.lin y (S.R^2) := by
  apply (h.part_ready hz).linF (u := fun z ↦ P.rem z.1 - P.part z.1)
  have f := hy.sym h.ok h.lo.rem (rem_depth.le.trans tail_margin)
  have j := Meter.jet (m := P.meter (y 0)) (n := 2) (f := P.rem - P.part)
    h.ok.one_le ((f.sub (h.lo.part hz)).lower le_top)
  simpa [meter] using! j

/-! ### Auxiliary test -/

omit h [Setup] in
private theorem aux_depth : kAux ≤ nAux := by
  rw [nAux, show (0.8 : ℝ) = 4 / 5 by norm_num, div_mul_eq_mul_div,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
  norm_cast
  unfold kAux
  omega

omit h [Setup] in
theorem lamp_split (P : Swatch S) (L : Lamp S) :
    P.Spl kAux nAux L.w (fun _ ↦ L.f) (fun _ ↦ L.a) :=
  L.splits.plot_const

theorem radio (L : Lamp S) (x : ℋ (X 4)) :
    (P.meter (x 0) k).Jet 1 (P.radio L) x (L.w (x 0)) := by
  refine h.pickup Setup.fir.ic L.step (f := fun q ↦ L.f ∘ (P.desk q).psi)
    (fun y hy ↦ (h.back hy).read (g := fun _ ↦ L.f)
      ((h.entry hy).sym h.ok (lamp_split P L) aux_depth))

theorem lamp_read (L : Lamp S) (hy : Readable kAux (k+2) y) :
    (P.meter (y 0) k).Jet 2 (fun _ ↦ L.f) y (L.w (y 0) * S.R^2) :=
  Meter.jet h.ok.one_le (hy.sym h.ok (lamp_split P L) aux_depth)

omit [Setup] in
theorem lamp_zone (L : Lamp S) (hy : Ev (y ∈ D.zone)) :
    (P.meter (y 0)).Jet 2 (fun _ ↦ L.a) y (L.w (y 0) * S.R^2) :=
  Meter.jet h.ok.one_le ((lamp_split P L y).regular hy)

theorem test_zone (L : Lamp S) (hy : Ev (y ∈ D.zone)) :
    P.At4 (P.testPart L) y (L.w (y 0) * S.R^2) :=
  (h.part_ready hy).cF (v := fun _ ↦ L.a) (h.lamp_zone L hy)

omit [Epoch] [Setup] h in
private theorem div_view {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {W : Watch E ι} {j : ℋ (E → Inp ℝ)} {u : ℋ (E → Ten ℝ)}
    {v : ℋ (E → Four (Ten ℝ))} {s : ℋ ℝ}
    (hj : W.Clean j) (ht : ordinary.Safe Desk.temporalRegion (j W.p))
    (hu : W.View u s) (hv : W.View v s) :
    W.View (fun q ↦ (2 * (j q).r) •
      Raw.div (j q).u (Raw.gamma (j q).u (Raw.physD (j q).g (j q).p (j q).z))
        (u q) (v q)) s := by
  have i := (hj.smooth (a := Inp.u) (S := Desk.temporalRegion) (fun _ hz ↦
    (Inp.smooth_u (Inp.good_of_temporal hz).1).lower le_top) ht).view
  have r := (hj.smooth (a := Inp.r) (S := Desk.temporalRegion) (fun _ hz ↦
    (Inp.smooth_r (Inp.good_of_temporal hz)).lower le_top) ht).view
  have h := hj.view
  unfold Watch.View at hu hv h i r ⊢
  polyest [h, i, r, hu, hv]

/-- Full test: frozen wave, minus a multiple of divergence of `radio`.
Two derivatives cost two powers (no such loss needed on second term). -/
theorem test_read (L : Lamp S) (hy : Readable kAux (k+2) y) :
    (P.w4 k y).View (uncurry (P.test L)) (L.w (y 0) * S.R^2) := by
  have r := h.ready hy.rem
  have main := r.cF (v := fun _ ↦ L.f) (h.lamp_read L hy)
  have a := (h.front (wedge_full hy.wedge) (k := k)).pull_jet (g := P.radio L)
    (h.radio L ((P.desk P.p).phi y))
  exact main.sub ((div_view r.clean r.safe_inbox a.val
    (Sym.pi fun i ↦ a.view_one [i] le_rfl)).mono (by
      simpa using! (h.coverR_pow 2).mul_left (L.w (y 0))))

end Body
end Swatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
