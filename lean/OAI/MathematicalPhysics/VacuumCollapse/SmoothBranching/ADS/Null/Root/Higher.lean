module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsErgoHSum

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root.Qualifications

/-!
# Higher products

ADS Xflat, particularly "Higher products and mixed scales".
After `Qualifications`, here we treat the more delicate cases based
at core tiles.

* `venue_quarter`, `venue_breach`, `venue_tie`: estimates local
  to a venue. They enable us to estimate the higher-order remainder,
  and will also help with nonprincipal terms in the lower orders.
* `higher`, `higher_d`: gRest, dRest estimates. These are in
  terms of fees on original input players; the fee on a stellar
  player will incorporate the dispersion gain and the tail bound.
* `tie_small`: an L² consequence of the estimates for ties.

## Strategy at core tiles

Thanks to the participation criteria we can estimate to the north.
Then:

* Every high token needed is available in a single larger cell (in
  particular all participating ties at non-cheap frequencies have
  sources nearby).
* Breaching singles cost L²-tame instead; a rich one can't participate.
* In a quarter, pair off to avoid two breaches.
* For a cube involving a breach, use the other two as a pair. For a
  cube involving a tie and another slot no higher: when all are high,
  pair off against the good volume estimate of the tie (using frequency
  mismatch as necessary); otherwise use a cheap slot's pointwise bound,
  interpolating volume on the tie.

The estimates for the high tokens (Core `SessionAPI`) show gain
after splitting into soft, dispersed, and tail inputs. Here we reduce
accordingly, just in those slots; `Heard.open_fee`. Session pairs
inherit the gain, whether both high, one a breach, or one cheap (in
which case there's ample gain even without dispersion).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root

set_option autoImplicit false

public section
noncomputable section
open scoped Ultra.Auction
section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

section

variable [Request] [Design] [Moment] [KitPt]

lemma linear_band (p : ℝ) : Laws (band p) := linear_ap.comp linear_ap

variable [Horizon] [StagePt] [RawKit] [TieSym]

omit [RawKit] in
lemma linear_correction (e : Event) (p q : ℝ) : Laws₂ (e.correction p q) := by
  have h := correction_bilinear e p q
  exact ⟨⟨fun _ _ => h.add_left .., fun _ _ => h.smul_left ..⟩,
    ⟨fun _ _ => h.add_right .., fun _ _ => h.smul_right ..⟩⟩

lemma linear_token (e : Event) (P p q : ℝ) : Laws₂ (e.token P p q) := by
  unfold Event.token
  simp only [← Complex.coe_smul]
  exact ⟨(linear_correction ..).one.smul, (linear_correction ..).two.smul⟩

end

/-! ## The central reduction -/

-- Common context for groups of estimates.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]

variable {i : HPane} {e : Hy Event} {r s t u : Part}
variable {x y z w : Hy RawField} {a b c l : Hy ℝ}

/-- North base in the core. -/
structure North (i : HPane) (e : Hy Event) : Prop extends Central i e where
  north : Ev (e.flip = false)

/-- Nonbreach slot, and too high for cheap estimates. -/
@[expose] def High (i : HPane) (e : Hy Event) (r : Part) :=
  ¬ breach i r ∧ ¬ Cheap i e r

@[expose] def Discounted (a : Hy ℝ) := ¬ 1 ≲[faint] a

variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]

/-- A slot after reduction. The fee always covers a unit for
breaches; in a high slot, we have a token eligible for a gain
when the fee doesn't cover a unit. -/
structure Session (i : HPane) (e : Hy Event) (r : Part)
    (x : Hy RawField) (a : Hy ℝ) : Prop extends Fit i e r x a where
  unit (g : breach i r) : 1 ≲[faint] a
  token (g : High i e r) : Core.Token i (house i e) r.freq x r.tied (Discounted a)

lemma Heard.pure (he : North i e) (h : Heard i e r x a) (rich : r.rich) :
    ¬ breach i r :=
  h.voice.pure he.toCentral he.north h.hit rich

lemma session_easy (he : North i e) (h : Heard i e r x a) (g : ¬ High i e r) :
    Session i e r x a :=
  ⟨h.fit, fun b => h.voice.full (fun rich => h.pure he rich b), fun n => (g n).elim⟩

lemma Heard.open_fee (he : North i e) (h : Heard i e r @x @a) :
    Reduces (Session i e r) x a := by
  by_cases g : High i e r
  case neg => exact Reduces.self (session_easy he h g)
  have fit := h.fit
  have under := fit.under g.1
  have lo := costly he.toPlaying g.2
  rcases h with ⟨v, hit⟩
  -- 'cases' wants bare indices of the inductive type.
  change Voice i r @x @a at v
  cases v with
  | @single x a p hx hp =>
    change p ≲[faint] ceiling(i) at under
    refine hx.open_fee.map (band p) (.of_forall (linear_band p)) ?_
    intro u b hu
    refine ⟨fit_band hu.toTested hp (by price [hu.low]), fun n => (g.1 n).elim, fun _ => ?_⟩
    exact Core.Token.single
      (he.toCentral.ticket (normal hp under) (by aprice [lo]) under)
      hu.toTested (fun d => hu.color.resolve_right d)
  | @duet x y a b f p q hx hy hf =>
    have attend := attends hx.toTested hy.toTested hf hit
    have big : N ^ thicken ≺[faint] f.k * ρ(e) := by price [lo]
    have together : Together e f := by
      by_contra n
      exact attend.near he.toPlaying (distant he.toPlaying attend.play n (by price [big]))
    have home := he.toCentral.home he.north attend.play together big
    refine hx.open_fee.map₂ hy.open_fee (f.token ceiling(i) p q)
      (.of_forall (linear_token ..)) ?_
    intro u v m n hu hv
    refine ⟨attend.toLive.fit hu.toTested hv.toTested (by price [hu.low, hv.low]),
      fun b => (g.1 b).elim, fun _ => ?_⟩
    refine he.toCentral.token attend.toLive home (by aprice [lo]) hu.toTested hv.toTested ?_
    intro d
    by_contra! n
    exact d (by aprice [hu.color.resolve_left n.1, hv.color.resolve_left n.2])

end

/-! ## Session estimates -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

-- Common context for groups of estimates.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]

variable {i : HPane} {e : Hy Event} {r s t u : Part}
variable {x y z w : Hy RawField} {a b c l : Hy ℝ}

lemma pay_one {A B : Hy ℝ} (h : Core.Cost (Discounted a) A B)
    (ha : dust ^ 2 ≲[faint] a) : A ≲[faint] B * a := by
  by_cases g : 1 ≲[faint] a
  · aprice [h.bound, g]
  price [h.improved g, ha]

lemma pay_two {A B : Hy ℝ} (h : Core.Cost (Discounted a ∨ Discounted b) A B)
    (ha : dust ^ 2 ≲[faint] a) (hb : dust ^ 2 ≲[faint] b) :
    A ≲[faint] B * a * b := by
  by_cases g : (1 ≲[faint] a) ∧ (1 ≲[faint] b)
  · aprice [h.bound, g]
  price [h.improved (not_and_or.mp g), ha, hb]

variable [RawKit] [Kit] [Stage] [TieSym] [Front.RakeData]
variable [Core.SessionAPI] [BaseAPI]

lemma North.estimates (he : North i e) : Core.Estimates i (house i e) :=
  Core.SessionAPI.estimates (he.toCentral.valid he.north)

namespace Session

lemma limit (he : North i e) (hx : Session i e r x a) (g : High i e r) :
    Limit e (fieldMag r.freq x) (r.freq ^ 2 * a) faint := by
  intro v hv
  have m := he.estimates.token (hx.token g)
  exact pay_one (m.point ((he.toCentral.zone.and hv).mono fun h => h.1 h.2)) hx.low

lemma volume (he : North i e) (hx : Session i e r x a) (g : High i e r) (tie : r.tied = true) :
    Core.Cost (Discounted a) (rent e (fieldMag r.freq x)) (√(ceiling(i) / r.freq)) := by
  have m := (he.estimates.token (hx.token g)).volume tie
  dsimp only [house] at m
  have j : rent e (fieldMag r.freq x) ≲ lpNorm (fieldMag r.freq x) 2 cylVol := by
    have t : Ev (0 ≤ rent e (fieldMag r.freq x) ∧
        rent e (fieldMag r.freq x) ≤ lpNorm (fieldMag r.freq x) 2 cylVol) :=
      (hx.tuned g.1).cont.mono fun h =>
        ⟨lpNorm_nonneg, ltwo_mono_measure (memLp_cylVol h) Measure.restrict_le_self⟩
    aprice [t]
  exact ⟨by aprice [j, m.bound], fun d => by aprice [j, m.improved d]⟩

lemma cap (he : North i e) (hx : Session i e r x a) (tie : r.tied = true) :
    rent e (fieldMag r.freq x) ≲[faint] (ρ(e) * ceiling(i)) ^ (0.25:ℝ) := by
  by_cases p : Cheap i e r
  · exact hx.toFit.cap he.toPlaying p
  have g : High i e r := ⟨fun h => Bool.noConfusion (tie.symm.trans h.1), p⟩
  price [(hx.volume he g tie).bound, (hx.toFit.mass he.toPlaying).1, room he.toPlaying, hx.freq]

/-- High token pair charged to the first frequency and square-root second. -/
lemma product (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (g : High i e r) (h : High i e s) :
    Bill faint.Bound (zoneVol e) (fieldMag r.freq x * fieldMag s.freq y)
      (r.freq * √s.freq * √(ceiling(i)) * a * b) := by
  refine Bill.mono_measure ?_ (he.toCentral.zone.mono fun z => Measure.restrict_mono z le_rfl)
  constructor
  · filter_upwards [(hx.tuned g.1).cont, (hy.tuned h.1).cont] with _ m n
    exact (memLp_cylVol (m.mul n)).restrict _
  · have m := pay_two (he.estimates.pair_bound (hy.token h) (hx.token g)) hy.low hx.low
    -- orient the product
    have eq : Ev (∀ μ : Measure ESU,
        lpNorm (fieldMag r.freq x * fieldMag s.freq y) 2 μ =
        lpNorm (fieldMag s.freq y * fieldMag r.freq x) 2 μ) :=
      .of_forall (by intro _ _; rw [mul_comm])
    have t : √(if r.tied then (house i e).P else r.freq) ≲[faint] √(ceiling(i)) := by
      by_cases g' : r.tied = true
      · simpa only [ite_eq_left g', house] using
          (show √(ceiling(i)) ≲[faint] √(ceiling(i)) from .rfl)
      simp only [ite_eq_right g']
      price [hx.under g.1, hx.freq]
    aprice [m, t, eq.mono fun h => h (cylVol.restrict (house i e).zone)]

lemma pair_high (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (g : High i e r) (h : High i e s) (p : r.freq ≲[faint] s.freq) :
    PairFee i e r x a s y b :=
  (hx.product he hy g h).trans (by price [p, hy.under h.1, hx.freq, hy.freq])

lemma pair_left (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (g : ¬ breach i r) :
    PairFee i e r x a s y b := by
  by_cases m : Cheap i e r
  · exact hx.toFit.pair he.toPlaying hy.toFit m
  by_cases n : Cheap i e s
  · exact (hy.toFit.pair he.toPlaying hx.toFit n).symm
  by_cases h : breach i s
  · obtain ⟨p, q⟩ := hx.toFit.toBook.deal hy.toFit.toBook (hx.limit he ⟨g, m⟩)
    exact ⟨p, q.trans (by aprice [hx.under g, h.2, hx.freq, hy.freq, hy.cut h, hy.unit h])⟩
  by_cases p : r.freq ≲[faint] s.freq
  · exact hx.pair_high he hy ⟨g, m⟩ ⟨h, n⟩ p
  · exact (hy.pair_high he hx ⟨h, n⟩ ⟨g, m⟩ (by aprice [p])).symm

lemma pair (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (g : ¬ breach i r ∨ ¬ breach i s) : PairFee i e r x a s y b :=
  g.elim (hx.pair_left he hy) (fun h => (hy.pair_left he hx h).symm)

/-! ## Cubic estimates in the north -/

variable [RawBasic] [RawCost] [RawFormAPI]

lemma cube_breach_left (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (hz : Session i e t z c) (h : breach i r) (g : ¬ breach i s) :
    CubeFee i e x a y b z c := by
  intro d
  obtain ⟨m, n⟩ := hy.pair_left he hz g
  have k := cube_pay (venue_play he.toPlaying) d hx.toBook hy.toBook hz.toBook m
  change rent e _ ≲[faint] _ at n
  aprice [k, n, hx.cut h, hx.unit h, h.2, hy.under g, hx.freq, hy.freq, hz.freq]

lemma cube_breach (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (hz : Session i e t z c) (h : breach i r)
    (g : ¬ breach i s ∨ ¬ breach i t) : CubeFee i e x a y b z c :=
  g.elim (hx.cube_breach_left he hy hz h)
    (fun g => (hx.cube_breach_left he hz hy h g).swap)

lemma cube_high (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (hz : Session i e t z c) (tie : r.tied = true)
    (yx : s.freq ≲[faint] r.freq) (yz : s.freq ≲[faint] t.freq)
    (gx : High i e r) (gy : High i e s) (gz : High i e t) :
    CubeFee i e x a y b z c := by
  intro d
  by_cases zx : t.freq ≲[faint] r.freq
  · obtain ⟨m, n⟩ := hy.product he hz gy gz
    have k := cube_pay (venue_play he.toPlaying) d hx.toBook hy.toBook hz.toBook m
    change rent e _ ≲[faint] _ at n
    price [k, n, pay_one (hx.volume he gx tie) hx.low, yx, yz, zx, hx.freq, hy.freq, hz.freq]
  have k := he.estimates.mismatch (he.toCentral.own he.north) d
    (hx.token gx) (hy.token gy) (hz.token gz) (by aprice [zx]) (by aprice [yx, zx])
  dsimp only [house] at k
  price [k, hx.low, hy.low, hz.low]

lemma cube_tie_ord (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (hz : Session i e t z c) (tie : r.tied = true)
    (yx : s.freq ≲[faint] r.freq) (yz : s.freq ≲[faint] t.freq) :
    CubeFee i e x a y b z c := by
  have g : ¬ breach i r := fun b => Bool.noConfusion (tie.symm.trans b.1)
  by_cases u : breach i s
  · exact (hy.cube_breach he hz hx u (.inr g)).rot
  by_cases v : breach i t
  · exact (hz.cube_breach he hx hy v (.inl g)).rev
  by_cases p : Cheap i e s
  · exact hx.toFit.cube_min he.toPlaying hy.toFit hz.toFit (hx.cap he tie) p yx yz
  exact hx.cube_high he hy hz tie yx yz
    ⟨g, fun q => p (q.mono yx)⟩ ⟨u, p⟩ ⟨v, fun q => p (q.mono yz)⟩

lemma cube_tie (he : North i e) (hx : Session i e r x a) (hy : Session i e s y b)
    (hz : Session i e t z c) (tie : r.tied = true) (yx : s.freq ≲[faint] r.freq) :
    CubeFee i e x a y b z c := by
  by_cases p : s.freq ≲[faint] t.freq
  · exact hx.cube_tie_ord he hy hz tie yx p
  · exact (hx.cube_tie_ord he hz hy tie (by aprice [p, yx]) (by aprice [p])).swap

end Session

variable [KitSym] [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [RawCost] [RawFormAPI]

lemma Heard.north_quarter (he : North i e)
    (hx : Heard i e r x a) (hy : Heard i e s y b)
    (hz : Heard i e t z c) (hw : Heard i e u w l)
    (doubled : Doubled r.rich s.rich t.rich u.rich) :
    QuarterFee i e x a y b z c w l := by
  refine (hx.open_fee he).four (hy.open_fee he) (hz.open_fee he) (hw.open_fee he)
    (.of_forall (linear_quarter e)) ?_
  intro _ _ _ _ _ _ _ _ tx ty tz tw
  refine pay_doubled he.toPlaying tx.toBook ty.toBook tz.toBook tw.toBook doubled
    (fun h => (tx.pair he tz (h.imp (hx.pure he) (hz.pure he))).wedge tx.toBook tz.toBook)
    (fun h => (tx.pair he tw (h.imp (hx.pure he) (hw.pure he))).wedge tx.toBook tw.toBook)
    (fun h => (ty.pair he tz (h.imp (hy.pure he) (hz.pure he))).wedge ty.toBook tz.toBook)
    (fun h => (ty.pair he tw (h.imp (hy.pure he) (hw.pure he))).wedge ty.toBook tw.toBook)

lemma Heard.north_tie (he : North i e) (hx : Heard i e r x a) (hy : Heard i e s y b)
    (hz : Heard i e t z c) (tie : r.tied = true) (yx : s.freq ≲[faint] r.freq) :
    CubeFee i e x a y b z c := fun d =>
  (hx.open_fee he).three (hy.open_fee he) (hz.open_fee he) (.of_forall (linear_cube e d))
    fun _ _ _ _ _ _ tx ty tz => tx.cube_tie he ty tz tie yx d

lemma Heard.north_breach (he : North i e) (hx : Heard i e r x a) (hy : Heard i e s y b)
    (hz : Heard i e t z c)
    (h : breach i r ∨ breach i s ∨ breach i t) (rich : r.rich ∨ s.rich ∨ t.rich) :
    CubeFee i e x a y b z c := by
  have p := rich.imp (hx.pure he) (Or.imp (hy.pure he) (hz.pure he))
  intro d
  refine (hx.open_fee he).three (hy.open_fee he) (hz.open_fee he)
    (.of_forall (linear_cube e d)) ?_
  intro _ _ _ _ _ _ tx ty tz
  rcases h with h|h|h
  · exact tx.cube_breach he ty tz h (p.resolve_left (Classical.not_not.mpr h)) d
  · exact (ty.cube_breach he tz tx h (by exact or_comm.mp (p.imp_right fun q =>
      q.resolve_left (Classical.not_not.mpr h)))).rot d
  · exact (tz.cube_breach he tx ty h (p.imp_right fun q =>
      q.resolve_right (Classical.not_not.mpr h))).rev d

end

/-! ## General local bounds -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

-- Common context for groups of estimates.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]

variable {i : HPane} {e : Hy Event} {r s t u : Part}
variable {x y z w : Hy RawField} {a b c l : Hy ℝ}

lemma Base.either (he : Base i e) : Central i e ∨ Outer i e := by
  by_cases h : ρ(e) * ceiling(i) ≲[faint] N ^ (Bcore + 1)
  · exact .inl ⟨he, h⟩
  · exact .inr ⟨he, by price [h]⟩

lemma overflow_stage (he : Playing i e) (k : Ev (e.k = overflow)) :
    Central i e ∨ (Outer i e ∧ Ev (¬ e.tile.Active e.k)) := by
  have high : N ^ Cedge ≺[faint] e.k * ρ(e) := by
    price [k, Ev.of_forall overflow_size, dims he, room he, ceiling_price i]
  refine (based he (by price [high])).either.imp_right (fun g => ⟨g, ?_⟩)
  unfold Tile.Active
  price [g.outer, he.gear, dims he, high]

lemma Face.central {f : Hy Event} (h : Face e @f)
    (he : Central i e) (hf : Playing i f) : Central i f := by
  cases h
  · exact he
  · refine ⟨⟨hf, ?_⟩, he.central⟩
    filter_upwards [he.bound] with _ k
    simp only [den, Event.center, turn_width] at k ⊢
    exact k

variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [Core.SessionAPI] [RawCost] [RawFormAPI]

/-- Overflow partition piece, quartic. -/
lemma venue_quarter [Edge.ExteriorAPI] (he : Venue e) (k : Ev (e.k = overflow))
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c) (hw : Voice i u w l)
    (g : Doubled r.rich s.rich t.rich u.rich) :
    QuarterFee i e x a y b z c w l := by
  apply northern_quarter he hx hy hz hw
  intro f face hf n _ _ _ _ tx ty tz tw
  rcases overflow_stage hf (by cases face <;> exact k) with h|⟨h, p⟩
  · exact tx.north_quarter ⟨h, n⟩ ty tz tw g
  · exact tx.outer_quarter h p ty tz tw g

variable [StageOK]

/-- In the core, a cubic with a breach. -/
lemma venue_breach (he : Central i e)
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c)
    (h : breach i r ∨ breach i s ∨ breach i t) (rich : r.rich ∨ s.rich ∨ t.rich) :
    CubeFee i e x a y b z c :=
  northern_cube (venue_play he.toPlaying) hx hy hz fun _ face hf n _ _ _ tx ty tz =>
    tx.north_breach ⟨face.central he hf, n⟩ ty tz h rich

/-- Cubic with a tie whose frequency is neither the unique lowest
nor higher than the exchange partition frequency. -/
lemma venue_tie (he : Venue e)
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c)
    (tie : r.tied = true) (yx : s.freq ≲[faint] r.freq)
    (xe : r.freq ≲[faint] e.k) :
    CubeFee i e x a y b z c := by
  apply northern_cube he hx hy hz
  intro f face hf n _ _ _ tx ty tz
  by_cases low : Cheap i f r
  · exact tx.fit.cube hf ty.fit tz.fit low yx
  have p : r.freq ≲[faint] f.k := by cases face <;> exact xe
  rcases (based hf (by price [costly hf low, p])).either with h|h
  · exact tx.north_tie ⟨h, n⟩ ty tz tie yx
  · exact (low (tx.cheap h tie)).elim

end

/-! ## Gathering -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

section

lemma pay_mul {x y : Hy ℂ} {A : Hy ℝ} {b : Budget} (hx : ‖x‖ ≲[b] 1)
    (hy : ‖y‖ ≲[b] A) : ‖x*y‖ ≲[b] A := by
  simp only [norm_mul]
  aprice [hx, hy]

lemma pay_scale (c : ℂ) {y : Hy ℂ} {A : Hy ℝ} {b : Budget}
    (hy : ‖y‖ ≲[b] A) : ‖c*y‖ ≲[b] A :=
  pay_mul (by aprice []) hy

lemma pay_div (c : ℂ) {y : Hy ℂ} {A : Hy ℝ} {b : Budget}
    (hy : ‖y‖ ≲[b] A) : ‖y/c‖ ≲[b] A := by
  simp only [div_eq_inv_mul]
  exact pay_scale _ hy

end

-- Common context for groups of estimates.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]

variable {i : HPane} {e : Hy Event} {r s t u : Part}
variable {x y z w : Hy RawField} {a b c l : Hy ℝ}

lemma top_band : Ev (overflow ∈ allBands) := .of_forall (Finset.mem_insert_self ..)

lemma top_range : Range overflow := range_band top_band

lemma pay_top {F : Hy (Event → ℂ)} {A : Hy ℝ}
    (h : ∀ e : Hy Event, Venue e → Ev (e.k = overflow) → ‖F e‖ ≲[faint] A) :
    ‖∑ e ∈ roster overflow, F e‖ ≲[faint] A :=
  pay_total (roster_card top_band) fun e he =>
    h e (venue_roster top_band he) (he.mono fun m => ((roster_iff ..).mp m).1)

variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [Core.SessionAPI] [RawCost] [RawFormAPI]

variable [StageOK]

lemma whole_cubic
    (hx : Whole i must x a) (hy : Whole i must y b) (hz : Whole i any z c) :
    ‖cubic x y z‖ ≲[faint] ceiling(i) * a * b * c := by
  refine Reduces.three hx hy hz (.of_forall linear_cubic) ?_
  rintro x y z a b c ⟨r, tr, hx⟩ ⟨s, ts, hy⟩ ⟨t, _, hz⟩
  have p : Ev (cubic x y z = (∑ e ∈ roster overflow, e.cube false x y z) / 3) := by
    filter_upwards [partition, top_range.one] with _ g pos
    rw [g.cubes pos]; ring
  refine pay_eq p (pay_div _ (pay_top ?_))
  intro e he k
  by_cases yx : s.freq ≲[faint] r.freq
  · exact venue_tie he hx hy hz tr.1 yx (by aprice [hx.band.mono allBands_size, k]) false
  · exact (venue_tie he hy hx hz ts.1 (by aprice [yx])
      (by aprice [hy.band.mono allBands_size, k])).swap.rot false

lemma whole_cubic'
    (hx : Whole i must x a) (hy : Whole i any y b) (hz : Whole i must z c) :
    ‖cubic x y z‖ ≲[faint] ceiling(i) * a * b * c :=
  pay_eq (RawFormAPI.cubic_swap12.mono fun h => h ..)
    ((whole_cubic hx hz hy).trans (by aprice []))

variable [Edge.ExteriorAPI]

lemma voice_quart
    (hx : Voice i r x a) (hy : Voice i s y b) (hz : Voice i t z c) (hw : Voice i u w l)
    (g : Doubled r.rich s.rich t.rich u.rich) :
    ‖rawQuart x y z w‖ ≲[faint] ceiling(i)^2 * a * b * c * l :=
  pay_eq ((partition.and top_range.one).mono fun h => (h.1.quarters h.2 ..).symm)
    (pay_top fun _ he k => venue_quarter he k hx hy hz hw g)

lemma whole_quartic
    (hx : Whole i any x a) (hy : Whole i Part.rich y b)
    (hz : Whole i Part.rich z c) (hw : Whole i any w l) :
    ‖quartic x y z w‖ ≲[faint] ceiling(i)^2 * a * b * c * l := by
  refine Reduces.four hx hy hz hw (.of_forall linear_quartic) ?_
  rintro _ _ _ _ _ _ _ _ ⟨_, _, hx⟩ ⟨_, p, hy⟩ ⟨_, q, hz⟩ ⟨_, _, hw⟩
  unfold quartic quartFourth quartShuffle
  apply pay_div
  refine pay_add (pay_add (pay_add (pay_add (pay_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact (voice_quart hx hy hz hw (.inl ⟨.inr q, .inl p⟩)).trans (by aprice [])
  · exact (voice_quart hx hz hy hw (.inl ⟨.inr p, .inl q⟩)).trans (by aprice [])
  · exact (voice_quart hy hz hx hw (.inl ⟨.inl p, .inl q⟩)).trans (by aprice [])
  · exact (voice_quart hx hw hy hz (.inl ⟨.inr p, .inr q⟩)).trans (by aprice [])
  · exact (voice_quart hy hw hx hz (.inl ⟨.inl p, .inr q⟩)).trans (by aprice [])
  · exact (voice_quart hz hw hx hy (.inl ⟨.inl q, .inr p⟩)).trans (by aprice [])

end

/-! ## Inputs for the nonlinear estimates -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

variable [Request] [Design] [Scene] [Pace] [Span] [Kit] [Front.RakeData]

/-- Ordinary (not necessarily cultured) inputs. -/
@[expose] def Leaf (i : HPane) := Reduces (Author i)

/-- Cultured inputs. -/
@[expose] def Bud (i : HPane) :=
  Reduces (fun x a => Author i x a ∧ Cultured i x)

variable {i : HPane} {x y : Hy RunField} {a b : Hy ℝ}

lemma Bud.leaf (hx : Bud i x a) : Leaf i x a :=
  Reduces.mono hx (fun _ _ => And.left)

variable [Sparse]

lemma leaf_one (h : Tested i x) (m : Reflected x) : Leaf i x 1 :=
  .self (author_one h m)

lemma bud_star {l β : Hy ℝ} (h : Stellar i (l⁻¹ • x) β) (p : Ev (0 < l)) :
    Bud i x (l * (dust + β)) :=
  Reduces.cong (.real (.self ⟨author_star h, h.width⟩) l)
    (p.mono fun g => smul_inv_smul₀ g.ne' _)

variable [RawKit] [Stage] [TieSym] [Mosaic] [CutAPI] [DyadAPI]

omit [Sparse] in
lemma Leaf.inj (hx : Leaf i x a) : Whole i any (injectPair x) a := by
  intro K L l g
  exact hx K (fun v => L (injectPair v)) (l.mono fun t => Laws.comp t linear_ap)
    fun _ _ h => (whole_author h).free K L l g

omit [Sparse] in
lemma Bud.inj (hx : Bud i x a) : Whole i Part.rich (injectPair x) a := by
  intro K L l g
  exact hx K (fun v => L (injectPair v)) (l.mono fun t => Laws.comp t linear_ap)
    fun _ _ ⟨h, c⟩ => Whole.relax (Q := Part.rich) (whole_author h) (fun _ f => f c) K L l g

variable [Tie] [TieFormula] [MosaicOK]

lemma Leaf.join (hx : Leaf i x a) (hy : Leaf i y b) :
    Whole i must (tie (injectPair x) (injectPair y)) (ceiling(i) * a * b) := by
  intro K L l g
  simp only [← mul_assoc]
  refine Reduces.two hx hy
    (L := fun u v => L (tie (injectPair u) (injectPair v))) ?_ ?_
  · filter_upwards [l] with _ l
    exact ⟨l.comp (linear_tie.one.comp linear_ap), l.comp (linear_tie.two.comp linear_ap)⟩
  · intro _ _ _ _ h k
    simpa only [mul_assoc] using whole_duet h k K L l g

lemma Bud.tied_whole (hx : Bud i x a) (hp : Ev (0 ≤ a)) :
    Whole i Part.rich (tied (injectPair x)) (a * (1 + ceiling(i)*a)) :=
  Reduces.weaken (Reduces.blend hx.inj (hx.leaf.join hx.leaf).rich) (by price [hp])

lemma Leaf.deriv_whole (hx : Leaf i x a) (hy : Leaf i y 1) (hp : Ev (0 ≤ a)) :
    Whole i any (tieDeriv (injectPair x) (injectPair y)) (1 + ceiling(i)*a) := by
  refine Reduces.add (Reduces.weaken hy.inj (by price [hp]))
    (Reduces.smul (hx.join hy).free 2 ?_)
  price [hp]

end

/-! ## Nonlinear remainder -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [Core.SessionAPI] [RawCost] [RawFormAPI]
variable [Edge.ExteriorAPI] [StageOK] [DyadAPI] [Tie] [TieFormula]

variable {i : HPane} {x y t : Hy RunField} {a : Hy ℝ}

lemma higher (hx : Bud i x a) (hp : Ev (0 ≤ a)) (ht : Leaf i t 1) :
    ‖gRest (injectPair x) (injectPair t)‖ ≲[faint] a * price (ceiling(i)) a := by
  have xx := hx.leaf.join hx.leaf
  have xt := hx.leaf.join ht
  have v := hx.tied_whole hp
  have t' := hx.leaf.deriv_whole ht hp
  unfold gRest price
  refine pay_add (pay_add ?_ ?_) ?_
  · exact pay_scale _ ((whole_cubic xx xx t').trans (by price [hp]))
  · exact pay_scale _ ((whole_cubic' xx hx.leaf.inj xt).trans (by price [hp]))
  · exact pay_scale _ ((whole_quartic v.free v v t').trans (by price [hp]))

lemma higher_d (hx : Bud i x a) (hp : Ev (0 ≤ a)) (hy : Leaf i y 1) (ht : Leaf i t 1) :
    ‖dRest (injectPair x) (injectPair y) (injectPair t)‖ ≲[faint] price (ceiling(i)) a := by
  have xx := hx.leaf.join hx.leaf
  have xy := hx.leaf.join hy
  have xt := hx.leaf.join ht
  have yt := hy.join ht
  have x' := hx.leaf.inj
  have v := hx.tied_whole hp
  have t' := hx.leaf.deriv_whole ht hp
  have y' := hx.leaf.deriv_whole hy hp
  unfold dRest price
  refine pay_add (pay_add (pay_add (pay_add (pay_add (pay_add ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact pay_scale _ ((whole_cubic xy xx t').trans (by price [hp]))
  · exact pay_scale _ ((whole_cubic xx xx yt.free).trans (by price [hp]))
  · exact pay_scale _ ((whole_cubic' xy x' xt).trans (by price [hp]))
  · exact pay_scale _ ((whole_cubic' xx hy.inj xt).trans (by price [hp]))
  · exact pay_scale _ ((whole_cubic' xx x' yt).trans (by price [hp]))
  · exact pay_scale _ ((whole_quartic y' v v t').trans (by price [hp]))
  · exact pay_scale _ ((whole_quartic v.free v v yt.free).trans (by price [hp]))

end

/-! ## L² gain on the correction -/

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

lemma l2_by_mag [Period] [BaseAPI] [RawKit]
    {u : RawField} (h : Fits 1 u) {p : ℝ} (hp : 0 < p)
    (m : Continuous (fieldMag p u)) :
    0 ≤ wnorm 1 u ∧
    wnorm 1 u ≤ √(Fintype.card RawIx) * lpNorm (fieldMag p u) 2 cylVol := by
  have g := CRep.to_fn h
  have b := wnorm_coeff_le g.memLp
  rw [g.coeff_eq] at b
  refine ⟨wnorm_nonneg .., b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine ltwo_mono (memLp_cylVol m) (.of_forall fun x => ?_)
  unfold fieldMag
  exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _))
    (by positivity)) (le_abs_self _)

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]

variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]

variable {i : HPane} {e : Hy Event} {p q : Hy ℝ} {x y : Hy RunField}

lemma Live.mass (h : Live i e p q) (hx : Tested i x) (hy : Tested i y) :
    OBall faint 1 τ(i, e;p, q;x, y) (√(e.k * ρ(e))) := by
  have f := (wax_token (p := p) (q := q) hx.toPlayer hy.toPlayer h.venue).motif.conorm.l2
  refine RBall.iff.mpr ⟨f, ?_⟩
  have k := (range_band h.play.band).pos
  have j := h.tuned hx hy
  aprice [((f.and k).and j.cont).mono fun z => l2_by_mag z.1.1 z.1.2 z.2,
    (h.score hx hy).volume]

lemma correction_quiet (he : Venue e) (n : ¬ Live i e p q)
    (hx : Player i x) (hy : Player i y) :
    Moot (e.correction p q x y) := by
  by_cases g : Ev (e ∈ events)
  · exact (stamp hx hy g p q).quiet n
  refine RBall.zero.congr ?_
  filter_upwards [he.silent (i := i) (p := p) (q := q) (x := x) (y := y) g, recovery i e p q x y] with _ a b
  rw [← b, a, smul_zero]

lemma correction_small (he : Venue e) (hx : Tested i x) (hy : Tested i y) :
    OBall faint 1 (e.correction p q x y) (ceiling(i) ^ (1.5:ℝ) * dust) := by
  by_cases h : Live i e p q
  · refine (((h.mass hx hy).rsmul (a := ceiling(i)) .rfl).congr (recovery ..)).trans ?_
    have a := h.paying.2.left
    unfold Tile.Active at a
    price [a, h.lo, h.play.gear, dims h.play, ceiling_price i]
  · have g := correction_quiet he h hx.toPlayer hy.toPlayer
    exact RBall.iff.mpr ⟨g.fits, by price [g.norm, ceiling_price i]⟩

lemma tie_small [Tie] [TieFormula] [DyadAPI] (hx : Tested i x) (hy : Tested i y) :
    OBall faint 1 (tie (injectPair x) (injectPair y)) (ceiling(i) ^ (1.5:ℝ) * dust) := by
  refine RBall.congr ?_ (script.mono fun h => (h x y).symm)
  unfold concert
  exact RBall.hsum_card allBands_card fun _ hk =>
    RBall.hsum_card (roster_card hk) fun _ he =>
      RBall.hsum_card allBands_card fun _ _ =>
        RBall.hsum_card allBands_card fun _ _ =>
          correction_small (venue_roster hk he) hx hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root
