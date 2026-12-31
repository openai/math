module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsPlayer

/-!
# Higher products: profile estimates

After `Venue`. Estimates on individual slots in localized cubic and
quartic products, particularly for ADS Xflat higher-degree terms.
We incorporate the dispersion gain or tail bound into the price for
each input (the fee). A tied input carries two fees.

* `Wax.book` and `Wax.nearby`: the rough-calculus hypotheses for
  a profile's participation in these products; localization using
  the around property to control the magnitude on a far tile.
* `Fit`: common estimates on singly and doubly generated voices,
  via `Slots` and `Score`. Applies when such a voice hits the zone.
* Tied then implies attendance: a geometric accessibility condition.
* `northern_cube`, `northern_quarter`: reduces the estimates to the
  playing event case, north, with all voices heard.
* `Cheap`: low-frequency estimates. For instance, in a cubic with
  two such slots one pays by the pointwise bound on the lowest
  frequency and L² costs on the other two.
* `Heard.outer_quarter`: exterior quartic with two rich inputs,
  via angular estimate for ordinary pairs (`Edge`) and using that
  any tie participating must be cheap.

Next: the more delicate cases based at central tiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root

set_option autoImplicit false

public section
noncomputable section
open scoped Ultra.Auction
section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

/-! ## L² bills -/

section
variable {X : Type} [MeasurableSpace X]

structure Bill (R : Hy ℝ → Hy ℝ → Prop) (μ : Hy (Measure X))
    (f : Hy (X → ℝ)) (A : Hy ℝ) : Prop where
  mem : Ev (MemLp f 2 μ)
  paid : R (lpNorm f 2 μ) A

namespace Bill
variable {μ ν : Hy (Measure X)} {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [inst : GRel R b]
  {A B : Hy ℝ} {f g : Hy (X → ℝ)}

include inst

lemma congr (h : Bill R μ f A) (eq : Ev (f = g)) : Bill R μ g A := by
  refine ⟨(h.mem.and eq).mono fun a => a.2 ▸ a.1, ?_⟩
  rcases GRel.either (R := R) with rfl|rfl <;>
    aprice [h.paid, eq.mono fun e => congrArg (lpNorm · 2 μ) e]

lemma mono_measure (h : Bill R μ f A) (l : Ev (ν ≤ μ)) :
    Bill R ν f A := by
  refine ⟨(h.mem.and l).mono fun a => a.1.mono_measure a.2, ?_⟩
  rcases GRel.either (R := R) with rfl|rfl <;>
    aprice [h.paid, (h.mem.and l).mono fun a => ltwo_mono_measure a.1 a.2,
      Ev.of_forall (show 0 ≤ lpNorm f 2 ν from lpNorm_nonneg)]

lemma add (h : Bill R μ f A) (k : Bill R μ g A) : Bill R μ (f+g) A := by
  refine ⟨(h.mem.and k.mem).mono fun a => a.1.add a.2, ?_⟩
  rcases GRel.either (R := R) with rfl|rfl <;>
    aprice [h.paid, k.paid, h.mem.mono fun a => lpNorm_add_le (g := g) a (by norm_num),
      Ev.of_forall (show 0 ≤ lpNorm (f+g) 2 μ from lpNorm_nonneg)]

lemma trans (h : Bill R μ f A) (m : A ≲[b] B) : Bill R μ f B := by
  refine ⟨h.mem, ?_⟩
  rcases GRel.either (R := R) with rfl|rfl <;> aprice [h.paid, m]

lemma of_norm {E : Type} [NormedAddCommGroup E] {f : Hy (X → E)}
    (hf : Ev (MemLp f 2 μ)) {B : Hy ℝ} (m : Ev (lpNorm f 2 μ ≤ B)) (p : R B A) :
    Bill R μ (fun x => ‖f x‖) A := by
  refine ⟨hf.mono fun h => h.norm, ?_⟩
  rcases GRel.either (R := R) with rfl|rfl <;>
    aprice [p, m, hf.mono fun h => lpNorm_norm h.aestronglyMeasurable 2,
      Ev.of_forall (show 0 ≤ lpNorm f 2 μ from lpNorm_nonneg)]

variable [HPeriod] [BaseAPI] {I : Type} [Fintype I]

lemma cyl {u : Hy (CField I)} (h : RBall R 1 u A) :
    Bill R cylVol (fun x => ‖toFn u x‖) A := by
  refine of_norm (h.fits.mono fun t => (CRep.to_fn t).memLp) ?_ h.norm
  filter_upwards [h.fits] with _ t
  simpa only [(CRep.to_fn t).coeff_eq] using lpNorm_le_wnorm_coeff (CRep.to_fn t).memLp

lemma zone {u : Hy (CField I)} (h : RBall R 1 u A) (e : Hy Event) :
    Bill R (zoneVol e) (fun x => ‖toFn u x‖) A :=
  (cyl h).mono_measure (.of_forall Measure.restrict_le_self)

end Bill
end

lemma mag_fold [Period] [RawKit] {p : ℝ} (hp : 0 < p) (u : RawField) (t : ESU) :
    ‖toFn u t‖ + ‖toFn (projectPhase u) t‖ + ‖toFn (p • projectConn u) t‖ =
      fieldMag p u t := by
  rw [← Complex.coe_smul, map_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hp.le]
  rfl

/-! ## Crude bounds and temporal locality -/

variable [Request] [Design] [Scene]

section
variable [RawKit] [RoughAPI] [ConAPI] [BaseAPI] [ExtractionCost] {u : Hy RawField}

lemma conn_bound (h : Motif 2 u) :
    Ev (Continuous (line u)) ∧ ∀ t : Hy ESU, line u t ≲[coarse] 1 := by
  have g := ExtractionCost.conn_smooth.mono_budget (Budget.base_le coarse)
  have m := h.rough₁ ((g.order (n := 0) (by norm_num)).tt le_rfl)
  have k (a : Fin 4) : Motif 2 (frameOp a (projectConn u)) := by
    have r := (Smooth.frameOp a).mul g
    norm_num only [one_mul, add_neg_cancel] at r
    exact (h.rough₁ (r.tt le_rfl)).congr (.of_forall ((rowFin_frameOp a).mul_ap ..))
  exact ⟨(m.cont_sup k).1.mono (·.norm), (m.cont_sup k).2⟩

end

section
variable {I J : Type} [Fintype I] [Fintype J]

structure Local (i : HPane) (u : Hy (CField I)) : Prop where
  ball : OBall coarse 1 u 1
  around : Around u i

namespace Local
variable [GalaxyAPI] {i : HPane} {u : Hy (CField I)}

omit [Fintype I] in
lemma rsmul (h : Local i u) {p : Hy ℝ} (hp : p ≲[coarse] 1) : Local i (p • u) :=
  ⟨by simpa using h.ball.rsmul hp, h.around.smul_real hp⟩

lemma op [BrightSky] [RoughAPI] (h : Local i u) {T : Hy (COp I J)} (d : Deep T)
    (g : Rough .base 1 0 .T .T T) : Local i (T u) := by
  have g := (g.mono_budget (Budget.base_le coarse)).shift.l2
  exact ⟨by simpa using g.ap h.ball, h.around.op d g h.ball⟩

lemma away [BaseAPI] [LocalGeoAPI] [PaneAPI] (h : Local i u)
    (e : Hy Event) (r : Ev (ρ(e) ≤ 1))
    (distant : ¬ arc (mark i) e.center.1 ≲ d ^ (-2 : ℝ)) :
    Bill coarse.Little (zoneVol e) (fun x => ‖toFn u x‖) 1 := by
  obtain ⟨j, n⟩ := ev_exists'.mp (.of_forall (mark_near e.center.1))
  have d : ¬ Halo i j := by
    unfold Halo
    have tr : Ev (arc (mark i) e.center.1 ≤ arc (mark i) (mark j) + 1) := by
      filter_upwards [n] with _ g
      refine (arc_triangle ..).trans (add_le_add le_rfl ?_)
      rw [arc_comm]
      exact g.trans (by linarith only [paneStep_le])
    price [tr, distant, Ev.of_forall (arc_nonneg (mark i) e.center.1)]
  obtain ⟨c, hc, l⟩ := paneFn_lower
  have m : Ev (|c| * lpNorm (toFn u) 2 (zoneVol e) ≤ wnorm 1 (pane j u)) := by
    filter_upwards [n, r, h.ball.fits] with _ hj hr hu
    have rep : CRep (pane j u) _ :=
      (CRep.to_fn hu).scalar (pane_narrow j).per (pane_narrow j).memLp
    refine le_trans ?_ ((lpNorm_le_wnorm_coeff rep.memLp).trans_eq (congrArg _ rep.coeff_eq))
    refine le_trans ?_ (ltwo_mono_measure rep.memLp
      (show zoneVol e ≤ cylVol from Measure.restrict_le_self))
    rw [← ltwo_smul]
    refine ltwo_mono (rep.memLp.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem (measurable_zone e)] with x hx
    rw [Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    gcongr
    refine (l ((arc_triangle x.1 e.center.1 _).trans ?_)).trans (le_abs_self _)
    have a := (show arc x.1 e.center.1 ≤ _ from le_trans (le_max_left _ _) hx)
    linarith only [a, hj, hr, paneStep_le]
  refine Bill.of_norm (h.ball.fits.mono fun hu =>
    (CRep.to_fn hu).memLp.mono_measure Measure.restrict_le_self) (.of_forall le_rfl) ?_
  aprice [m, hc, (h.around j d).norm, Ev.of_forall
    (show 0 ≤ lpNorm (toFn u) 2 (zoneVol e) from lpNorm_nonneg)]

end Local
end

section
variable [RawKit] [RoughAPI] [ConAPI] [BaseAPI] [ExtractionCost]
  [GalaxyAPI] [BrightSky]
variable {i : HPane} {u : Hy RawField} {p : Hy ℝ}

structure Range (p : Hy ℝ) : Prop where
  one : Ev (1 ≤ p)
  stock : p ≲[coarse] 1

omit [RawKit] [RoughAPI] [ConAPI] [BaseAPI] [ExtractionCost] [GalaxyAPI] [BrightSky] in
lemma Range.pos (h : Range p) : Ev (0 < p) := h.one.mono fun g => zero_lt_one.trans_le g

omit [RawKit] [RoughAPI] [ConAPI] [BaseAPI] [ExtractionCost] [GalaxyAPI] [BrightSky] in
lemma range_band [CutAPI] (hp : Ev (p ∈ allBands)) : Range p :=
  ⟨(hp.mono allBands_size).left, by price [hp.mono allBands_size, Ev.of_forall overflow_size]⟩

omit [ConAPI] [BaseAPI] in
lemma Wax.localize (h : Wax 7 i u) (hp : Range p) :
    Local i u ∧ Local i (projectPhase u) ∧ Local i (p • projectConn u) := by
  have g : Local i u := ⟨h.motif.ball, h.around⟩
  exact ⟨g, g.op ExtractionCost.phase_deep ExtractionCost.phase,
    (g.op ExtractionCost.conn_deep (ExtractionCost.conn.order (by norm_num))).rsmul hp.stock⟩

lemma Wax.book (h : Wax 7 i u) (hp : Range p) (e : Hy Event) : Book e p u := by
  obtain ⟨x, y, z⟩ := h.localize hp
  have g : Bill coarse.Bound (zoneVol e) (fieldMag p u) 1 :=
    (((Bill.zone x.ball e).add (Bill.zone y.ball e)).add (Bill.zone z.ball e)).congr
      (hp.pos.mono fun g => funext (mag_fold g u))
  have m := conn_bound (h.motif.lower (by decide))
  exact ⟨hp.pos, by aprice [hp.one], h.motif.conorm, m.1.mono (·.aestronglyMeasurable),
    fun t _ => m.2 t, g.mem, g.paid⟩

variable [LocalGeoAPI] [PaneAPI]

omit [ConAPI] in
lemma Wax.nearby (h : Wax 7 i u) (hp : Range p) {e : Hy Event} (r : Ev (ρ(e) ≤ 1))
    (k : Pays e p u) : arc (mark i) e.center.1 ≲ d ^ (-2 : ℝ) := by
  by_contra a
  obtain ⟨x, y, z⟩ := h.localize hp
  have g : Bill coarse.Little (zoneVol e) (fieldMag p u) 1 :=
    (((x.away e r a).add (y.away e r a)).add (z.away e r a)).congr
      (hp.pos.mono fun g => funext (mag_fold g u))
  exact k (by aprice [show coarse.Little (rent e (fieldMag p u)) 1 from g.paid])
end

/-! ## Bounds in boxes -/

section
omit [Request] [Design] [Scene]
variable [Period] [BaseAPI]
open Front.Tcook

lemma slice_rent {e : Event} (he : 0 < ρ(e)) {f : ESU → ℝ} (hf : Continuous f)
    {C : ℝ} (l : ∀ t, lpNorm (fun q => f (t, q)) 2 area3 ≤ C) :
    rent e f ^ 2 ≤ 8 * ρ(e) * C ^ 2 := by
  let W := {t | arc t e.center.1 ≤ ρ(e)}
  have incl : e.zone ⊆ W ×ˢ Set.univ := by
    intro z hz
    refine ⟨show arc z.1 e.center.1 ≤ ρ(e) from le_trans ((le_max_left ..).trans hz) ?_, trivial⟩
    linarith
  have hm := (memLp_cylVol (p := 2) hf).restrict (s := W ×ˢ Set.univ)
  refine le_trans (pow_le_pow_left₀ lpNorm_nonneg
    (ltwo_mono_measure hm (Measure.restrict_mono incl le_rfl)) _) ?_
  erw [← Measure.prod_restrict, Measure.restrict_univ] at hm ⊢
  rw [lp_two_sq hm.aestronglyMeasurable, integral_prod _ (lp_sq_int hm)]
  have s t : ∫ q, ‖f (t, q)‖ ^ 2 ∂area3 ≤ C ^ 2 := by
    erw [← lp_two_sq (hf.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable]
    exact pow_le_pow_left₀ lpNorm_nonneg (l t) _
  refine (integral_mono (lp_sq_int hm).integral_prod_left (integrable_const _) s).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (arc_mass _ he.le) (sq_nonneg _)

end

section
variable [RawKit]

structure Tuned (p : Hy ℝ) (u : Hy RawField) : Prop extends TokenBound p u where
  cont : Ev (Continuous (fieldMag p u))

lemma Tuned.room [BaseAPI] {p : Hy ℝ} {u : Hy RawField}
    (h : Tuned p u) (hp : Ev (0 < p)) {e : Hy Event} (he : Ev (0 < ρ(e))) :
    rent e (fieldMag p u) ≲[faint] √(ρ(e) * p) := by
  obtain ⟨C, c, _, m⟩ := Budget.uniform faint (fun _ => True)
    (fun t => lpNorm (fun q => fieldMag p u (t, q)) 2 area3)
    (fun _ => √p) (fun t _ => h.slice t)
  have k : Ev (rent e (fieldMag p u) ^ 2 ≤ 8 * ρ(e) * (C * |√p|) ^ 2) := by
    filter_upwards [m, he, h.cont] with _ l r f
    exact slice_rent r f (fun t => (le_abs_self _).trans (l t trivial))
  aprice [k, hp, he, c]
end

/-! ## Single-band prices -/

section
variable [BaseAPI] [TimeAPI] {p : Hy ℝ}

lemma slice_bill {I : Type} [Fintype I] {u : Hy (CField I)} (hp : Ev (0 < p))
    (h : SlotPrice p u) (t : Hy ℝ) :
    Bill faint.Bound area3 (fun q => ‖toFn u (t, q)‖) (√p) := by
  refine Bill.of_norm (h.lit.mono fun g => (g.slice t).memLp) (B := wnorm 1 (atTime u t)) ?_ ?_
  · filter_upwards [h.lit] with _ g
    simpa only [(g.slice t).coeff_eq] using lpNorm_le_wnorm_scoeff (g.slice t).memLp
  · aprice [hp, h.slice t]

lemma tuned [RawKit] {v : Hy RawField} (hp : Ev (0 < p))
    (a : SlotPrice p v) (b : SlotPrice p (projectPhase v))
    (c : SlotPrice p (p • projectConn v)) : Tuned p v := by
  refine ⟨⟨fun t => ?_, fun s => ?_⟩, ?_⟩
  · aprice [a.point t, b.point t, c.point t, hp.mono fun g => mag_fold g v t]
  · exact ((((slice_bill hp a s).add (slice_bill hp b s)).add (slice_bill hp c s)).congr
      (hp.mono fun g => funext fun _ => mag_fold g _ _)).paid
  · filter_upwards [a.lit, b.lit, c.lit, hp] with _ i j k g
    rw [← funext (mag_fold g v)]
    exact (i.cont.norm.add j.cont.norm).add k.cont.norm
end

variable [Pace] [Span] [Kit] [RawKit] [KitSym]

-- We'll use a common context for each of several groups of results.

set_option linter.unusedSectionVars false

variable [GoodSpan] [Timing] [Sparse] [CutAPI] [BandsAPI] [ExtractionBandsAPI]
variable [Stage] [BaseAPI] [TimeAPI] [SlotAPI]

section
variable {p : Hy ℝ} {i : HPane} {x : Hy RunField}

lemma wax_band [RunAPI] [ConAPI] [RoughAPI] [GalaxyAPI] [BrightSky]
    (hp : Ev (1 ≤ p)) (hx : Player i x) : Wax 7 i (band p x) :=
  (ready_inject hx).op (BandsAPI.deep_top hp) (BandsAPI.top hp).rough

lemma tuned_band (hp : Ev (p ∈ dyads)) (hx : Modest x) : Tuned p (band p x) := by
  have j := range_band (hp.mono dyad_band)
  have s := BandsAPI.cut j.one
  apply tuned j.pos
  · refine (hx.price s j.stock .plain).congr ?_
    filter_upwards [hp] with _ t
    rw [band, cutTop_eq t]
    rfl
  · refine (hx.price s.phase j.stock .plain).congr ?_
    filter_upwards [hp, j.one] with _ t p
    rw [band, cutTop_eq t, (cut_laws p).finite.mul_ap]
    rfl
  · refine (hx.price s.conn j.stock .plain).congr ?_
    filter_upwards [hp, j.one] with _ t p
    rw [band, cutTop_eq t, MatOp.smul_ap, (cut_laws p).finite.mul_ap]
    rfl

lemma normal [Mosaic] (hp : Ev (p ∈ allBands)) (nb : p ≲[faint] ceiling(i)) : Ev (p ∈ dyads) := by
  by_contra n
  have g : Ev (p = overflow) := by
    filter_upwards [hp, ev_not.mpr n] with _ t v
    exact (Finset.mem_insert.mp t).resolve_right v
  price [g, nb, ceiling_price i, Ev.of_forall overflow_size]

variable [RunAPI] [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky]
  [ExtractionCost] [BreachAPI]

lemma breach_band (hp : Ev (1 ≤ p)) (hx : Tested i x) (hi : ceiling(i) ≲[faint] p) :
    (∀ e : Hy Event, rent e (fieldMag p (band p x)) ≲[faint] 1) ∧
    (Cultured i x → ∀ t : Hy ESU, Ev (0.1 ≤ |ESU.z t|) →
      fieldMag p (band p x) t ≺[coarse] 1) := by
  let v : Hy RawField := Turn.field .plain x
  let a : Hy (COp RawIx RawIx) := cutTop p
  let b : Hy (COp RawIx Ix.Phase) := projectPhase ⊚ a
  let c : Hy (COp RawIx Ix.a) := p • (projectConn ⊚ a)
  have eq : Ev (∀ t, ‖toFn (a v) t‖ + ‖toFn (b v) t‖ + ‖toFn (c v) t‖ =
      fieldMag p (band p x) t) := by
    obtain ⟨_, u, _⟩ := ExtractionCost.phase.shift.l2
    obtain ⟨_, w, _⟩ := (ExtractionCost.conn.order (n := 0) (by norm_num)).shift.l2
    have f : Ev (Fits 1 v) := (ready_inject hx.toPlayer).motif.conorm.l2
    filter_upwards [u, w, f, hp] with _ u w f g t
    have h := (top_laws g).mbd.maps
    simp only [a, b, c, MatOp.smul_ap, MMaps.mul_ap ⟨_, u⟩ h f, MMaps.mul_ap ⟨_, w⟩ h f]
    exact mag_fold (zero_lt_one.trans_le g) _ _
  have ha : Topper p a := BandsAPI.top hp
  have hb : Topper p b := ha.top_phase
  have hc : Topper p c := ha.top_conn
  have d := hx.breach .plain
  constructor
  · intro e
    exact ((((Bill.zone (d.price ha hi).l2 e).add (Bill.zone (d.price hb hi).l2 e)).add
      (Bill.zone (d.price hc hi).l2 e)).congr (eq.mono fun g => funext g)).paid
  · rintro ⟨q, _, s, w⟩ t g
    have h := eq.mono fun h => h t
    unfold v at h
    aprice [h, d.interior ha hi ⟨_, _, s, w⟩ t g, d.interior hb hi ⟨_, _, s, w⟩ t g,
      d.interior hc hi ⟨_, _, s, w⟩ t g]
end

end

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

set_option linter.unusedSectionVars false

scoped notation "τ(" i "," e ";" p "," q ";" x "," y ")" =>
  Event.token e ceiling(i) p q x y

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]

variable {i : HPane} {e f : Hy Event} {p q : Hy ℝ}

lemma Live.event (h : Live i f p q) : Ev (f ∈ events) :=
  (h.fired.and h.play.tile).mono fun g => (mem_events _).mpr ⟨g.1.dyads.1, g.2⟩

lemma Live.venue (h : Live i f p q) : Venue f := venue_play h.play

lemma Live.lo (h : Live i f p q) : f.k ≲[faint] ceiling(i) := by
  aprice [h.ladder, dims h.play]

/-! ## Tying together -/

variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]

variable {x y : Hy RunField}

lemma Venue.silent (hf : Venue f) (n : ¬ Ev (f ∈ events)) :
    Ev (τ(i, f;p, q;x, y) = 0) := by
  filter_upwards [ev_not.mpr n, hf.tile] with _ g t
  have k : f.k ∉ dyads := fun h => g ((mem_events _).mpr ⟨h, t⟩)
  simp [Event.token, Event.correction, k]

lemma wax_token (hx : Player i x) (hy : Player i y) (hf : Venue f) :
    Wax 7 i τ(i, f;p, q;x, y) := by
  by_cases n : Ev (f ∈ events)
  · exact (stamp hx hy n p q).wax.rsmul (by price [ceiling_price i])
  exact Wax.zero.congr ((hf.silent n).mono Eq.symm)

lemma quiet_token (hx : Tested i x) (hy : Tested i y) (hf : Venue f)
    (k : ¬ Live i f p q) (t : Hy ESU) :
    fieldMag f.k τ(i, f;p, q;x, y) t ≺[coarse] 1 := by
  by_cases n : Ev (f ∈ events)
  · exact faded_token n k hx hy t
  have v : Ev (fieldMag f.k τ(i, f;p, q;x, y) t = 0) := by
    filter_upwards [hf.silent (i := i) (p := p) (q := q) (x := x) (y := y) n] with _ g
    simp [g, fieldMag, realizePhase]
  aprice [v]

lemma Live.score (h : Live i f p q) (hx : Tested i x) (hy : Tested i y) :
    Score i f τ(i, f;p, q;x, y) :=
  ScoreAPI.score hx hy h.event p q

lemma Live.tuned (h : Live i f p q) (hx : Tested i x) (hy : Tested i y) :
    Tuned f.k τ(i, f;p, q;x, y) :=
  ⟨(h.score hx hy).toTokenBound, clear_token h.event⟩

structure Attends (i : HPane) (e f : Hy Event) (p q : Hy ℝ) : Prop
    extends Live i f p q where
  near (he : Playing i e) : ¬ Distant e f

lemma attends (hx : Tested i x) (hy : Tested i y) (hf : Venue f)
    (hit : Hits e f.k τ(i, f;p, q;x, y)) : Attends i e f p q := by
  obtain ⟨t, z, g⟩ := hit
  have h : Live i f p q := by
    by_contra n
    exact g (quiet_token hx hy hf n t)
  refine ⟨h, fun he far => ?_⟩
  obtain ⟨r, d⟩ := far.remote he h.play z
  exact g ((h.score hx hy).remote t r d)

/-! ## Qualifications -/

variable {r : Part} {u : Hy RawField} {a : Hy ℝ}

namespace Voice

lemma range (h : Voice i r u a) : Range r.freq := range_band h.band

lemma wax (h : Voice i r @u @a) : Wax 7 i u := by
  cases h with
  | single hx hp => exact wax_band (range_band hp).one hx.toPlayer
  | duet p q hx hy hf => exact wax_token hx.toPlayer hy.toPlayer hf

lemma book (h : Voice i r u a) (e : Hy Event) : Book e r.freq u := h.wax.book h.range e

lemma conorm (h : Voice i r u a) : Conorm u := h.wax.motif.conorm

lemma playing (h : Voice i r u a) (he : Venue e) (v : Ev (e.tile.factor tT ≠ 0))
    (pay : Pays e r.freq u) : Playing i e :=
  let ⟨_, _, s⟩ := venue_site he
  ⟨he.band, he.tile, v, h.wax.nearby h.range (s.mono (·.hi)) pay⟩

end Voice

/-- Basic qualifications when the profile hits the zone. -/
structure Fit (i : HPane) (e : Hy Event) (r : Part) (u : Hy RawField) (a : Hy ℝ) : Prop
    extends Book e r.freq u where
  low : dust ^ 2 ≲[faint] a
  under (g : ¬ breach i r) : r.freq ≲[faint] ceiling(i)
  tuned (g : ¬ breach i r) : Tuned r.freq u
  cut (b : breach i r) : rent e (fieldMag r.freq u) ≲[faint] 1

lemma fit_band (hx : Tested i x) (hp : Ev (p ∈ allBands)) (low : dust ^ 2 ≲[faint] a)
    {rich : Prop} : Fit i e ⟨p, false, rich⟩ (band p x) a := by
  have n := range_band hp
  have u (g : ¬ breach i ⟨p, false, rich⟩) : p ≲[faint] ceiling(i) := by
    aprice [show ¬ ceiling(i) ≲[faint] p from fun b => g ⟨rfl, b⟩]
  exact ⟨(wax_band n.one hx.toPlayer).book n e, low, u,
    fun g => tuned_band (normal hp (u g)) hx.modest,
    fun b => (breach_band n.one hx b.2).1 e⟩

lemma Live.fit (h : Live i f p q) (hx : Tested i x) (hy : Tested i y)
    (low : dust ^ 2 ≲[faint] a) :
    Fit i e ⟨f.k, true, True⟩ τ(i, f;p, q;x, y) a :=
  ⟨(wax_token hx.toPlayer hy.toPlayer h.venue).book (range_band h.play.band) e,
    low, fun _ => h.lo, fun _ => h.tuned hx hy, fun b => Bool.noConfusion b.1⟩

lemma Voice.fit (h : Voice i r @u @a) (hit : Hits e r.freq u) : Fit i e r u a := by
  have low := h.low
  cases h with
  | single hx hp => exact fit_band hx.toTested hp low
  | duet p q hx hy hf =>
    exact (attends hx.toTested hy.toTested hf hit).toLive.fit hx.toTested hy.toTested low

lemma Central.interior (he : Central i e) (n : Ev (e.flip = false))
    {z : Hy ESU} (hz : Ev (z ∈ e.zone)) : Ev (0.1 ≤ |ESU.z z|) := by
  obtain ⟨_, _, s⟩ := he.site
  filter_upwards [s, n, he.small, hz] with _ s n r hz
  have v : cdist z e.center ≤ 0.001 := le_trans hz (by linarith only [r])
  have w := (s.small (r.1.trans (by norm_num)) v).1
  simp [Event.turn, n] at w
  exact le_trans (by linarith only [w]) (le_abs_self _)

lemma Voice.pure (he : Central i e) (n : Ev (e.flip = false))
    (h : Voice i r @u @a) (hit : Hits e r.freq u) (rich : r.rich) : ¬ breach i r := by
  intro b
  cases h with
  | single hx hp =>
    obtain ⟨t, z, g⟩ := hit
    exact g ((breach_band (range_band hp).one hx.toTested b.2).2 rich t (he.interior n z))
  | duet => exact Bool.noConfusion b.1

lemma Attends.outer (h : Attends i e f p q) (he : Outer i e) :
    f.k * ρ(e) ≲[faint] N ^ Cedge := by
  by_cases t : Together e f
  · exact he.cost h.play t h.toLive.paying.2.left
  price [show ¬ 1 ≺[faint] f.k * ρ(e) from
    fun a => h.near he.toPlaying (distant he.toPlaying h.play t a)]

lemma Voice.outer (he : Outer i e) (h : Voice i r @u @a) (hit : Hits e r.freq u)
    (t : r.tied = true) : r.freq * ρ(e) ≲[faint] N ^ Cedge := by
  cases h with
  | single => exact Bool.noConfusion t
  | duet _ _ hx hy hf => exact (attends hx.toTested hy.toTested hf hit).outer he

end

/-! ## Some receipt arithmetic -/

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

section
variable [Request] [Design] [Scene] [Pace] [Span] [RawKit]

@[expose] def PairFee (i : HPane) (e : Hy Event)
    (r : Part) (x : Hy RawField) (a : Hy ℝ) (s : Part) (y : Hy RawField) (b : Hy ℝ) :=
  Bill faint.Bound (zoneVol e) (fieldMag r.freq x * fieldMag s.freq y)
    (ceiling(i) * min r.freq s.freq * a * b)

@[expose] def WedgeFee (i : HPane) (e : Hy Event)
    (x : Hy RawField) (a : Hy ℝ) (s : Part) (y : Hy RawField) (b : Hy ℝ) :=
  rent e (line x * fieldMag s.freq y) ≲[faint] ceiling(i) * a * b

variable {i : HPane} {e : Hy Event} {r s t u : Part}
variable {x y z w : Hy RawField} {a b c l : Hy ℝ}

lemma PairFee.symm (h : PairFee i e r x a s y b) : PairFee i e s y b r x a := by
  simpa only [PairFee, min_comm, mul_comm, mul_left_comm, mul_assoc]
    using h

lemma PairFee.wedge [LocalGeoAPI] (h : PairFee i e r x a s y b)
    (hx : Book e r.freq x) (hy : Book e s.freq y) :
    WedgeFee i e x a s y b := by
  have g := hx.wedge_compare hy (Bill.mem h)
  unfold WedgeFee
  unfold rent at *
  aprice [g, Bill.paid h, hx.freq, hy.freq]

variable [Stage]

@[expose] def CubeFee (i : HPane) (e : Hy Event)
    (x : Hy RawField) (a : Hy ℝ) (y : Hy RawField) (b : Hy ℝ)
    (z : Hy RawField) (c : Hy ℝ) :=
  ∀ d : Bool, ‖e.cube d x y z‖ ≲[faint] ceiling(i) * a * b * c

lemma CubeFee.rot (h : CubeFee i e y b z c x a) : CubeFee i e x a y b z c := by
  intro d; aprice [h d, Ev.of_forall (congrArg norm (cube_rotate e d x y z))]

lemma CubeFee.rev (h : CubeFee i e z c x a y b) : CubeFee i e x a y b z c := h.rot.rot

lemma CubeFee.swap [RawBasic] (h : CubeFee i e x a z c y b) :
    CubeFee i e x a y b z c := by
  intro d; aprice [h d, Ev.of_forall (congrArg norm (cube_swap e d x y z))]
end

section
variable [Request] [Design] [Scene] [Pace] [Span] [RawKit]

@[expose] def QuarterFee (i : HPane) (e : Hy Event)
    (x : Hy RawField) (a : Hy ℝ) (y : Hy RawField) (b : Hy ℝ)
    (z : Hy RawField) (c : Hy ℝ) (w : Hy RawField) (l : Hy ℝ) :=
  ‖quarter e x y z w‖ ≲[faint] ceiling(i)^2 * a * b * c * l
end

/-! ## A cheap frequency -/

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]

variable {i : HPane} {e : Hy Event} {r s t u : Part}
variable {x y z w : Hy RawField} {a b c l : Hy ℝ}

/-- Very low compared to P on the scale R. -/
@[expose] def Cheap (i : HPane) (e : Hy Event) (r : Part) :=
  (r.freq * ρ(e)) ^ 10 ≲[faint] ceiling(i) * ρ(e)

lemma Cheap.mono (h : Cheap i e s) (p : r.freq ≲[faint] s.freq) : Cheap i e r := by
  unfold Cheap at *
  aprice [h, p]

lemma room (he : Playing i e) : Ev (0 < ρ(e)) ∧ N ≲[faint] ceiling(i)*ρ(e) := by price [dims he, he.gear]

lemma Cheap.unbroken (h : Cheap i e r) (he : Playing i e) : ¬ breach i r := by
  intro b
  unfold Cheap at h
  price [room he, h, b.2]

lemma costly (he : Playing i e) (h : ¬ Cheap i e r) :
    N ^ dFlat ≺[faint] r.freq * ρ(e) := by
  unfold Cheap at h
  price [h, room he]

section
variable [RawKit] [BaseAPI]

namespace Fit

lemma mass (he : Playing i e) (hx : Fit i e r x a) :
    (rent e (fieldMag r.freq x) ≲[faint] √(ρ(e) * r.freq)) ∧
    (rent e (fieldMag r.freq x) ≲[faint] √(ρ(e) * ceiling(i))) := by
  by_cases g : breach i r
  · price [hx.cut g, room he, g.2, hx.freq]
  have h := (hx.tuned g).room hx.freq (room he).1
  price [h, hx.freq, hx.under g, room he]

lemma cap (he : Playing i e) (hx : Fit i e r x a) (cheap : Cheap i e r) :
    rent e (fieldMag r.freq x) ≲[faint] (ρ(e) * ceiling(i)) ^ (0.25:ℝ) := by
  unfold Cheap at cheap
  price [(hx.mass he).1, cheap, room he, hx.freq]

lemma two (hx : Fit i e r x a) (hy : Fit i e s y b) (g : ¬ breach i r) :
    Ev (MemLp (fieldMag r.freq x * fieldMag s.freq y) 2 (zoneVol e)) ∧
    rent e (fieldMag r.freq x * fieldMag s.freq y) ≲[faint]
      r.freq ^ 2 * rent e (fieldMag s.freq y) :=
  hx.toBook.deal hy.toBook (fun t _ => (hx.tuned g).point t)

lemma pair_min (he : Playing i e) (hx : Fit i e r x a) (hy : Fit i e s y b)
    (cheap : Cheap i e r) (p : r.freq ≲[faint] s.freq) :
    PairFee i e r x a s y b := by
  obtain ⟨m, g⟩ := hx.two hy (cheap.unbroken he)
  refine ⟨m, g.trans ?_⟩
  unfold Cheap at cheap
  price [room he, hx.freq, hy.freq, p, (hy.mass he).2, cheap, hx.low, hy.low]

lemma pair (he : Playing i e) (hx : Fit i e r x a) (hy : Fit i e s y b)
    (cheap : Cheap i e r) : PairFee i e r x a s y b := by
  by_cases p : r.freq ≲[faint] s.freq
  · exact hx.pair_min he hy cheap p
  have p' : s.freq ≲[faint] r.freq := by aprice [p]
  exact (hy.pair_min he hx (cheap.mono p') p').symm

variable [Stage] [RawCost] [RawFormAPI]

lemma cube_min (he : Playing i e) (hx : Fit i e r x a)
    (hy : Fit i e s y b) (hz : Fit i e t z c)
    (cap : rent e (fieldMag r.freq x) ≲[faint] (ρ(e) * ceiling(i)) ^ (0.25:ℝ))
    (py : Cheap i e s) (yx : s.freq ≲[faint] r.freq) (yz : s.freq ≲[faint] t.freq) :
    CubeFee i e x a y b z c := by
  obtain ⟨m, g⟩ := hy.two hz (py.unbroken he)
  intro d
  have h := cube_pay (venue_play he) d hx.toBook hy.toBook hz.toBook m
  unfold Cheap at py
  price [h, room he, hx.freq, hy.freq, hz.freq, cap, g, (hz.mass he).2,
    py, yx, yz, hx.low, hy.low, hz.low]

lemma cube [RawBasic] (he : Playing i e) (hx : Fit i e r x a)
    (hy : Fit i e s y b) (hz : Fit i e t z c)
    (cheap : Cheap i e r) (yx : s.freq ≲[faint] r.freq) :
    CubeFee i e x a y b z c := by
  have g := hx.cap he cheap
  by_cases p : s.freq ≲[faint] t.freq
  · exact hx.cube_min he hy hz g (cheap.mono yx) yx p
  have zx : t.freq ≲[faint] r.freq := by aprice [p, yx]
  exact (hx.cube_min he hz hy g (cheap.mono zx) zx (by aprice [p])).swap

end Fit
end

/-! ## The quartic pairing rule

We'll use richness of two slots. This permits a choice of pairing,
connections with phase slots, such that each pair has at least one
rich slot. We code that option as a proposition.
-/

@[expose] def Doubled (α β γ δ : Prop) :=
  ((α ∨ γ) ∧ (β ∨ δ)) ∨ ((α ∨ δ) ∧ (β ∨ γ))

section
variable [RawKit] [Stage] [RawCost] [RawFormAPI]

lemma pay_doubled (he : Playing i e)
    (hx : Book e r.freq x) (hy : Book e s.freq y)
    (hz : Book e t.freq z) (hw : Book e u.freq w)
    (doubled : Doubled r.rich s.rich t.rich u.rich)
    (xz : r.rich ∨ t.rich → WedgeFee i e x a t z c)
    (xw : r.rich ∨ u.rich → WedgeFee i e x a u w l)
    (yz : s.rich ∨ t.rich → WedgeFee i e y b t z c)
    (yw : s.rich ∨ u.rich → WedgeFee i e y b u w l) :
    QuarterFee i e x a y b z c w l := by
  unfold WedgeFee at *
  unfold QuarterFee
  obtain ⟨p, q⟩ := quarter_pay (venue_play he) hx hy hz hw
  rcases doubled with ⟨g, h⟩|⟨g, h⟩
  · aprice [p, xz g, yw h]
  · aprice [q, xw g, yz h]

end

/-! ## Exterior quarters -/

lemma Cultured.angular {x : Hy RunField} (h : Cultured i x) : Edge.Angular i x := by
  obtain ⟨p, _, low, w⟩ := h
  exact w.widen ⟨w.axes.l_lo, w.axes.l_hi, by price [ceiling_price i],
    by price [ceiling_price i]⟩ .rfl (by aprice [low])

variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]

/-- A voice heard at a vertex. -/
structure Heard (i : HPane) (e : Hy Event) (r : Part) (x : Hy RawField) (a : Hy ℝ) : Prop where
  voice : Voice i r x a
  hit : Hits e r.freq x

namespace Heard

lemma fit (h : Heard i e r x a) : Fit i e r x a := h.voice.fit h.hit

lemma book (h : Heard i e r x a) : Book e r.freq x := h.fit.toBook

lemma cheap (he : Outer i e) (h : Heard i e r x a) (tie : r.tied = true) : Cheap i e r := by
  unfold Cheap
  price [h.voice.outer he h.hit tie, he.outer]

variable [Edge.ExteriorAPI]

lemma outer_raw (he : Playing i e) (ext : Ev (¬ e.tile.Active e.k))
    (hx : Voice i r @x @a) (hy : Voice i s @y @b)
    (nx : ¬ r.tied = true) (ny : ¬ s.tied = true) (g : r.rich ∨ s.rich) :
    WedgeFee i e x a s y b := by
  unfold WedgeFee
  cases hx with
  | duet => exact False.elim (nx rfl)
  | single hx hp =>
    cases hy with
    | duet => exact False.elim (ny rfl)
    | single hy hq =>
      exact (Edge.ExteriorAPI.pair he ext (hp.and hq) hx.toTested hy.toTested
        (g.imp Cultured.angular Cultured.angular)).trans (by price [hx.low, hy.low])

lemma outer_pair (he : Outer i e) (ext : Ev (¬ e.tile.Active e.k))
    (hx : Heard i e r x a) (hy : Heard i e s y b) (g : r.rich ∨ s.rich) :
    WedgeFee i e x a s y b := by
  by_cases nx : r.tied = true
  · exact (hx.fit.pair he.toPlaying hy.fit (hx.cheap he nx)).wedge hx.book hy.book
  by_cases ny : s.tied = true
  · exact (hy.fit.pair he.toPlaying hx.fit (hy.cheap he ny)).symm.wedge hx.book hy.book
  exact outer_raw he.toPlaying ext hx.voice hy.voice nx ny g

lemma outer_quarter [RawCost] [RawFormAPI]
    (he : Outer i e) (ext : Ev (¬ e.tile.Active e.k))
    (hx : Heard i e r x a) (hy : Heard i e s y b)
    (hz : Heard i e t z c) (hw : Heard i e u w l)
    (doubled : Doubled r.rich s.rich t.rich u.rich) :
    QuarterFee i e x a y b z c w l :=
  pay_doubled he.toPlaying hx.book hy.book hz.book hw.book doubled
    (hx.outer_pair he ext hz) (hx.outer_pair he ext hw)
    (hy.outer_pair he ext hz) (hy.outer_pair he ext hw)

end Heard

/-! ## Participation rules -/

variable [RawCost] [RawFormAPI]

lemma heard_cube (he : Venue e)
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c)
    (h : Playing i e → Heard i e r x a → Heard i e s y b → Heard i e t z c →
      CubeFee i e x a y b z c) :
    CubeFee i e x a y b z c := by
  intro d
  by_cases g : Ev (e.tile.factor tT = 0)
  · exact pay_eq (g.mono fun v => inert_cube v ..) (by simp only [norm_zero]; aprice [])
  by_cases n : ‖e.cube d x y z‖ ≺[coarse] 1
  · price [n, hx.low, hy.low, hz.low, ceiling_price i]
  have s := ev_not.mpr g
  obtain ⟨v, w, z', p⟩ := cube_life he (hx.book _) (hy.book _) (hz.book _) n
  exact h (p.elim (hx.playing he s) (fun q => q.elim (hy.playing he s) (hz.playing he s)))
    ⟨hx, v⟩ ⟨hy, w⟩ ⟨hz, z'⟩ d

lemma heard_quarter (he : Venue e)
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c) (hw : Voice i u w l)
    (h : Playing i e → Heard i e r x a → Heard i e s y b →
      Heard i e t z c → Heard i e u w l → QuarterFee i e x a y b z c w l) :
    QuarterFee i e x a y b z c w l := by
  by_cases g : Ev (e.tile.factor tT = 0)
  · exact pay_eq (g.mono fun v => inert_quarter v ..) (by simp only [norm_zero]; aprice [])
  by_cases n : ‖quarter e x y z w‖ ≺[coarse] 1
  · unfold QuarterFee
    price [n, hx.low, hy.low, hz.low, hw.low, ceiling_price i]
  obtain ⟨v, t, j, k, p⟩ := quarter_life he (hx.book _) (hy.book _) (hz.book _) (hw.book _) n
  exact h (hz.playing he (ev_not.mpr g) p) ⟨hx, v⟩ ⟨hy, t⟩ ⟨hz, j⟩ ⟨hw, k⟩

/-- The event itself, or its opposite. -/
inductive Face (e : Hy Event) : Hy Event → Prop
  | self : Face e e
  | opp : Face e (opp e)

lemma northern_cube [StageOK] (he : Venue e)
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c)
    (h : ∀ (f : Hy Event), Face e @f → Playing i f → Ev (f.flip = false) →
      ∀ x y z : Hy RawField, Heard i f r x a → Heard i f s y b → Heard i f t z c →
        CubeFee i f x a y b z c) :
    CubeFee i e x a y b z c := by
  by_cases n : Ev (e.flip = false)
  · exact heard_cube he hx hy hz (fun p => h e .self p n x y z)
  obtain ⟨_, i, u⟩ := hx.reflect
  obtain ⟨_, j, v⟩ := hy.reflect
  obtain ⟨_, k, q⟩ := hz.reflect
  intro d
  refine pay_eq ?_ (heard_cube he.opposite i j k (fun p => h _ .opp p (opp_north n) _ _ _) d)
  filter_upwards [cube_mirror he d hx.conorm hy.conorm hz.conorm, u, v, q]
    with _ g a b c
  rwa [← a, ← b, ← c, eq_comm]

lemma northern_quarter (he : Venue e)
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c) (hw : Voice i u w l)
    (h : ∀ (f : Hy Event), Face e @f → Playing i f → Ev (f.flip = false) →
      ∀ x y z w : Hy RawField, Heard i f r x a → Heard i f s y b →
        Heard i f t z c → Heard i f u w l →
        QuarterFee i f x a y b z c w l) :
    QuarterFee i e x a y b z c w l := by
  by_cases n : Ev (e.flip = false)
  · exact heard_quarter he hx hy hz hw (fun p => h e .self p n x y z w)
  obtain ⟨_, i, u⟩ := hx.reflect
  obtain ⟨_, j, v⟩ := hy.reflect
  obtain ⟨_, k, q⟩ := hz.reflect
  obtain ⟨_, l, o⟩ := hw.reflect
  refine pay_eq ?_ (heard_quarter he.opposite i j k l (fun p => h _ .opp p (opp_north n) _ _ _ _))
  filter_upwards [quarter_mirror he hx.conorm hy.conorm hz.conorm hw.conorm, u, v, q, o]
    with _ g a b c d
  rwa [← a, ← b, ← c, ← d, eq_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root
