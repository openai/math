module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root.Isolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Opening

/-!
# Matching to the principal terms

ADS Xray (summation) and Xflat (core interactions).

`total_trilinear`, `total_four` and `totalF` say that, up to errors
we can pay for (with dispersion gains), we get just the principal
terms. They concern respectively:

* A: the trilinear interaction, with the Hessian-correction
  terms already added in;
* B and C: the exchanges (cubic with one correction;
  two corrections through the Hessian);
* a correction against the source.

There is also a core or exterior estimate for the quartic vertex
and higher products; see the file `Higher` instead.

Here are the local versions: `localA`, `localB`, `localC`, `localF`.
For orientation:

* The principal terms are at individual tiles and bands and
  selected by flags, see `Register` and `Both`.
* In ray regimes, we use diagonal capture (`Diag.ReadAPI`),
  which gives exactly the right terms. To use it we smooth the
  wall sign (`Edge.WallAPI`).
* Otherwise, the flags are usually off; if on, the principal
  terms are negligible by halo violation (`Diag.ExclusionAPI`).
  If the raw terms aren't already cheap to discard, we handle them
  instead by:
  * the exterior bound for A (inactive);
  * the bounds similar to higher products (breaches, or wrong
    order on B);
  * core estimates (`Core.SessionAPI`).
* We open up the soft and dispersed pieces locally
  (e.g. see `pay_cost₃`), so always get to use parity on the
  way in.

Summation here uses the subpower number of terms. We also give
the precise algebra behind the match, for instance summing out
the frequency vote.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root

set_option autoImplicit false

public section
noncomputable section
open scoped Ultra.Auction
section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

open Null.Diag

section

variable [Request] [Design] [Moment] [KitPt] [StagePt] [Horizon] [TieSym] [RawKit]

lemma linear_A (e : Event) (p q : ℝ) (d : Bool) : Laws₃ (blockA e p q d) := by
  unfold blockA
  simp only [← Complex.coe_smul]
  have c := linear_cube e d
  have t := linear_correction e p q
  exact
    ⟨((c.one.comp (linear_band _)).smul.add (linear_cbra.two.comp (linear_ap.comp linear_ap))),
     ((c.two.comp (linear_band _)).smul.add (linear_cbra.one.comp t.one)),
     ((c.three.comp (linear_band _)).smul.add (linear_cbra.one.comp t.two))⟩

lemma linear_B (e : Event) (p q : ℝ) (f : Event) (r s : ℝ) (d : Bool) :
    Laws₄ (blockB e p q f r s d) := by
  unfold blockB
  have c := linear_cube e d
  have t := linear_correction f r s
  exact ⟨c.two.comp (linear_band _), c.three.comp (linear_band _), c.one.comp t.one, c.one.comp t.two⟩

omit [RawKit] in
lemma linear_C (e : Event) (p q : ℝ) (f : Event) (r s : ℝ) :
    Laws₄ (blockC e p q f r s) := by
  unfold blockC
  have t := linear_correction e p q
  have u := linear_correction f r s
  exact ⟨linear_cbra.two.comp (linear_ap.comp t.one), linear_cbra.two.comp (linear_ap.comp t.two),
    linear_cbra.one.comp u.one, linear_cbra.one.comp u.two⟩

end

/-! ## Clipping the principal terms -/

section

/-- Binary flag to put a principal term on an interaction. -/
@[expose] def clip (b : Prop) (m : ℂ) : ℂ := by
  classical
  exact if b then m else 0

variable [Request] [Design] [Scene] [Mosaic] [UIdx]

@[expose] def Register (e : Event) (p q : ℝ) := e ∈ events ∧ Keep e p q

/-- Clip flag for pairs (B and C). -/
@[expose] def Both (mask : Event → Event → Prop)
    (e : Event) (p q : ℝ) (f : Event) (r s : ℝ) :=
  Register e p q ∧ Register f r s ∧ mask e f

end

section

variable {b : Hy Prop} {x y : Hy ℂ} {d : Budget} {c : Hy ℝ}

lemma clip_on (h : Ev b) (p : ‖x - y‖ ≲[d] c) :
    ‖x - clip b y‖ ≲[d] c :=
  pay_eq (h.mono fun h => by simp only [clip, ite_eq_left h]) p

lemma clip_off (h : ¬ Ev b) (p : ‖x‖ ≲[d] c) :
    ‖x - clip b y‖ ≲[d] c :=
  pay_eq ((ev_not.mpr h).mono fun h => by simp only [clip, ite_eq_right h, sub_zero]) p

lemma pay_sub {E : Type} [SeminormedAddCommGroup E] {x y : Hy E}
    (hx : ‖x‖ ≲[d] c) (hy : ‖y‖ ≲[d] c) : ‖x - y‖ ≲[d] c := by
  simp only [sub_eq_add_neg]
  exact pay_add hx (by simpa only [norm_neg] using hy)

lemma clip_split (p : ‖x‖ ≲[d] c) (q : Ev b → ‖y‖ ≲[d] c) :
    ‖x - clip b y‖ ≲[d] c := by
  by_cases h : Ev b
  · exact clip_on h (pay_sub p (q h))
  exact clip_off h p

end

section

-- Common context for the geometry

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}

lemma keep_info (h : Playing i e) (k : Ev (Keep e p q)) :
    RayLine i e ∧ Ev (e.tile.Active e.k ∧ e.k ≤ min p q) := by
  have low := k.left
  unfold Low at low
  have bands : Ev (e.tile.G * N ^ (-0.04:ℝ) ≤ p ∧ e.tile.G * N ^ (-0.04:ℝ) ≤ q) :=
    k.mono fun t => by
      have b := Finset.mem_product.mp (Finset.mem_filter.mp t.2).1
      exact ⟨(Finset.mem_filter.mp b.1).2.1, (Finset.mem_filter.mp b.2).2.1⟩
  have g := dims h
  refine ⟨⟨h, .inl (by price [g, low])⟩, ?_⟩
  unfold Tile.Active
  price [low, g, bands]

lemma saved (b : Ev (Register e p q)) : Saved e p q :=
  ⟨b.left, b.right⟩

variable [Kit] [Stage] [KitSym] [RawKit] [BandsAPI] [ExtractionBandsAPI]
variable [BaseAPI] [TimeAPI] [SlotAPI]

lemma flags (h : Playing i e) : Ev (Register e p q) ↔ Ev (Keep e p q) := by
  refine ⟨fun k => k.right, fun k => Ev.and ?_ k⟩
  have low := k.left
  unfold Low at low
  have b := normal (i := i) h.band (by price [low, dims h, h.gear])
  exact (b.and h.tile).mono fun g => (mem_events _).mpr g

lemma both_flags {mask : Hy (Event → Event → Prop)}
    (he : Playing i e) (hf : Playing i f) (m : Ev (mask e f)) :
    Ev (Both mask e p q f r s) ↔ Ev (Keep e p q ∧ Keep f r s) := by
  unfold Both
  rw [ev_and, ev_and, flags he, flags hf, ev_and]
  exact and_congr_right fun _ => and_iff_left m

end

/-! ## From gains to fees -/

section

lemma Cost_capture [Request] [Design] [Scene] {x y : Hy ℂ}
    {v : Hy ℝ} {b g : Prop} (c : Capture x y v b g) (h : ¬ b) :
    Core.Cost g ‖x‖ v :=
  ⟨c.bound h, c.cheap h⟩

variable [Request] [Design] [Scene] [Pace] [Span] [Sparse] [Kit] [Front.RakeData]
variable {i : HPane} {x y z t : Hy RunField} {A B C D v : Hy ℝ} {flag : Hy Prop}

lemma pay_cost₃ {L : Hy (RunField → RunField → RunField → ℂ)} (l : Ev (Laws₃ L))
    (c : ∀ {x y z : Hy RunField},
      Tested i x → Tested i y → Tested i z →
      Core.Cost (Lively i x ∨ Lively i y ∨ Lively i z) ‖L x y z‖ v)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) :
    ‖L x y z‖ ≲[faint] v * A * B * C := by
  apply hx.open_fee.three hy.open_fee hz.open_fee l
  intro x y z _ _ _ hx hy hz
  have u := c hx.toTested hy.toTested hz.toTested
  by_cases g : Lively i x ∨ Lively i y ∨ Lively i z
  · price [u.improved g, hx.low, hy.low, hz.low]
  push Not at g
  obtain ⟨nx, ny, nz⟩ := g
  aprice [u.bound,
    hx.color.resolve_left nx,
    hy.color.resolve_left ny,
    hz.color.resolve_left nz]

lemma pay_read₃ {L : Hy (RunField → RunField → RunField → ℂ)} (l : Ev (Laws₃ L))
    {M : Hy (RunField → RunField → RunField → ℂ)} {keep : Prop} (k : Ev flag ↔ keep)
    (c : ∀ {x y z : Hy RunField},
      Tested i x → Tested i y → Tested i z →
      Capture (L x y z) (M x y z) v keep
        (Lively i x ∨ Lively i y ∨ Lively i z))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) :
    ‖L x y z - clip flag (M x y z)‖ ≲[faint] v * A * B * C := by
  by_cases b : keep
  · have u := (c hx.toTested hy.toTested hz.toTested).kept b
    exact clip_on (k.mpr b) (by price [u, hx.low, hy.low, hz.low])
  exact clip_off (k.not.mpr b)
    (pay_cost₃ l (fun x y z => Cost_capture (c x y z) b) hx hy hz)

lemma pay_cost₄ {L : Hy (RunField → RunField → RunField → RunField → ℂ)} (l : Ev (Laws₄ L))
    (c : ∀ {x y z t : Hy RunField},
      Tested i x → Tested i y → Tested i z → Tested i t →
      Core.Cost (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t) ‖L x y z t‖ v)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖L x y z t‖ ≲[faint] v * A * B * C * D := by
  apply hx.open_fee.four hy.open_fee hz.open_fee ht.open_fee l
  intro x y z t _ _ _ _ hx hy hz ht
  have u := c hx.toTested hy.toTested hz.toTested ht.toTested
  by_cases g : Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t
  · price [u.improved g, hx.low, hy.low, hz.low, ht.low]
  push Not at g
  obtain ⟨nx, ny, nz, nt⟩ := g
  aprice [u.bound,
    hx.color.resolve_left nx,
    hy.color.resolve_left ny,
    hz.color.resolve_left nz,
    ht.color.resolve_left nt]

lemma pay_read₄ {L : Hy (RunField → RunField → RunField → RunField → ℂ)} (l : Ev (Laws₄ L))
    {M : Hy (RunField → RunField → RunField → RunField → ℂ)} {keep : Prop} (k : Ev flag ↔ keep)
    (c : ∀ {x y z t : Hy RunField},
      Tested i x → Tested i y → Tested i z → Tested i t →
      Capture (L x y z t) (M x y z t) v keep
        (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖L x y z t - clip flag (M x y z t)‖ ≲[faint] v * A * B * C * D := by
  by_cases b : keep
  · have u := (c hx.toTested hy.toTested hz.toTested ht.toTested).kept b
    exact clip_on (k.mpr b) (by price [u, hx.low, hy.low, hz.low, ht.low])
  exact clip_off (k.not.mpr b)
    (pay_cost₄ l (fun x y z t => Cost_capture (c x y z t) b) hx hy hz ht)

end

/-! ## Smoothing through the wall

We'll use the wall estimate for A as is. For B, however,
the individual events don't have the mirror parity, so we
pair up mirror events at the source of the correction.
-/

section

variable [Request] [Design] [Moment] [Horizon] [StagePt] [RawKit]

lemma trim_exact {e : Event} {C : ℝ} (s : Site C e) (h : ρ(e) ≤ 0.01) :
    e.cube false = e.cube true := by
  have t : e.tri false = e.tri true := by
    unfold Event.tri
    funext x y z
    congr 1
    funext p
    by_cases n : e.weight p = 0
    · simp [n]
    have b := (s.small h ((s.support n).trans (by linarith))).1
    have g : 0.4 ≤ |ESU.z p| := by
      unfold Event.turn at b
      split at b
      · exact b.trans (neg_le_abs _)
      · exact b.trans (le_abs_self _)
    have a : 1 ≤ 2 * |ESU.z p| / hWall e.k - 1 :=
      le_sub_iff_add_le.mpr ((le_div_iff₀ s.sign.wall.1).mpr (by linarith only [g, s.sign.wall.2]))
    simp only [trimming, Bool.false_eq_true, ↓reduceIte, Real.smoothTransition.one_of_one_le a]
  unfold Event.cube
  rw [t]

end

section

variable [Request] [Design] [Scene] [RawKit]
variable {p q : Hy ℝ} {u v : Hy RawField}

variable [BaseAPI]

lemma Tuned.slice_bill (h : Tuned p u) (t : Hy ℝ) :
    Bill faint.Bound area3 (fun y => fieldMag p u (t, y)) √p := by
  refine ⟨?_, h.slice t⟩
  filter_upwards [h.cont] with _ c
  exact memLp_area3 (c.comp (continuous_const.prodMk continuous_id))

lemma Tuned.duo (h : Tuned p u) (k : Tuned p v) (e : Ev (p = q)) (r : Ev (0 ≤ p)) :
    TokenBound q (u + v) := by
  constructor
  · intro z
    have l : Ev (0 ≤ fieldMag q (u + v) z ∧
        fieldMag q (u + v) z ≤ fieldMag p u z + fieldMag p v z) := by
      filter_upwards [e, r] with _ g d
      rw [← g]
      exact ⟨mag_nonneg d _ _, mag_add d ..⟩
    aprice [h.point z, k.point z, l, e]
  · intro t
    have g := (h.slice_bill t).add (k.slice_bill t)
    have a := g.paid
    refine (Budget.Bound.trans ?_ a).trans (by aprice [e])
    have le {a b : Hy ℝ} (h : Ev (0 ≤ a)) (m : Ev (a ≤ b)) : a ≲[faint] b := by aprice [h, m]
    apply le (.of_forall lpNorm_nonneg)
    filter_upwards [g.mem, r, e] with _ m d g
    rw [← g]
    apply ltwo_mono m
    refine .of_forall fun y => ?_
    rw [Real.norm_of_nonneg (mag_nonneg d ..)]
    exact (mag_add d ..).trans (le_abs_self _)

end

-- Shared context for groups of estimates

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [KitCost] [KitBasic] [StageOK] [RawCost] [RawFormAPI]
variable [Edge.WallAPI]

variable {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
variable {x y z t : Hy RunField} {A B C D : Hy ℝ}

lemma RayLine.dyad (h : RayLine i e) : Ev (e.k ∈ dyads) :=
  normal (i := i) h.band (by price [h.casewise, dims h.toPlaying, h.gear])

lemma RayLine.smooth (h : RayLine i e) {u : Hy RawField}
    (hu : TokenBound e.k u)
    (v : Ev (reflectState .wall u = u ∧ ∃ v₀, cut e.k v₀ = u))
    (a : Slate e p q) (o : Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) :
    ‖e.cube false u (band p x) (band q y) - e.cube true u (band p x) (band q y)‖ ≲[faint]
      ceiling(i) * N ^ (-10 * nullGain) := by
  by_cases l : e.k ≲[faint] N ^ (2*Cedge)
  · exact Edge.WallAPI.trim h.toPlaying l hu v (a.first.and (a.second.and o)) hx.toTested hy.toTested
  obtain ⟨_, _, s⟩ := h.site
  have r : Ev (ρ(e) ≤ 0.01) := by price [h.casewise, dims h.toPlaying, l]
  refine pay_eq (y := 0) ?_ (by simp only [norm_zero]; aprice [])
  filter_upwards [s, r] with _ s r
  rw [trim_exact s r, sub_self]

lemma smoothA (a : Slate e p q) (h : RayLine i e) (o : Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) :
    ‖blockA e p q false x y z - blockA e p q true x y z‖ ≲[faint]
      ceiling(i) * A * B * C := by
  have v := hx.writeBand a.band |>.and (show Ev (∃ v, cut e.k v = band e.k x) from
    h.dyad.mono fun g => ⟨injectPair x, by rw [band, cutTop_eq g]⟩)
  have b := h.smooth (tuned_band h.dyad hx.modest).toTokenBound v a o hy hz
  simp only [blockA, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  price [b, vote_size e.k p q, hx.low, hy.low, hz.low]

lemma duo_tuned (g : Ev (f ∈ events)) (r s : Hy ℝ)
    (hz : Author i z C) (ht : Author i t D) :
    Tuned f.k τ(i, f;r, s;z, t) :=
  ⟨(ScoreAPI.score hz.toTested ht.toTested g r s).toTokenBound, clear_token g⟩

lemma smoothB (a : Slate e p q) (b : Slate f r s) (k : Ev (e.k = f.k))
    (h : RayLine i e) (o : Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖(blockB e p q f r s false x y z t + blockB e p q (opp f) r s false x y z t) -
      (blockB e p q f r s true x y z t + blockB e p q (opp f) r s true x y z t)‖ ≲[faint]
      ceiling(i)^2 * A * B * C * D := by
  have g : Ev (f ∈ events) := by
    filter_upwards [h.dyad, b.tile, k] with _ d b i
    exact (mem_events _).mpr ⟨i ▸ d, b⟩
  have g' : Ev (opp f ∈ events) := g.mono fun h => (mem_events _).mpr ((mem_events f).mp h)
  let u : Hy RawField := τ(i, f;r, s;z, t) + τ(i, opp f;r, s;z, t)
  have tu : TokenBound e.k u :=
    (duo_tuned g r s hz ht).duo (duo_tuned g' r s hz ht)
      (k.mono Eq.symm) ((range_band b.band).pos.mono le_of_lt)
  have v : Ev (reflectState .wall u = u ∧ ∃ v, cut e.k v = u) := by
    filter_upwards [token_reflect hz.motif.conorm ht.motif.conorm f ceiling(i) r s, k,
      hz.mirror, ht.mirror] with _ a b m n
    rw [m, n] at a
    constructor
    · unfold u
      rw [a, map_add, MirrorOK.state.inv, add_comm]
    · obtain ⟨v, d⟩ := token_range f ceiling(i) r s z t
      obtain ⟨w, r⟩ := token_range (opp f) ceiling(i) r s z t
      exact ⟨v+w, by unfold u; rw [b, map_add, d, ← r]; rfl⟩
  have m := h.smooth tu v a o hx hy
  have eq (d : Bool) : Ev (blockB e p q f r s d x y z t + blockB e p q (opp f) r s d x y z t =
      ceiling(i) • e.cube d u (band p x) (band q y)) := by
    filter_upwards [normalizeB i e p q f r s d x y z t,
      normalizeB i e p q (opp f) r s d x y z t] with _ j l
    rw [j, l, ← smul_add]
    exact congrArg _ ((linear_cube e d).one.map_add ..).symm
  refine pay_eq (((eq false).and (eq true)).mono fun h => congrArg₂ (· - ·) h.1 h.2) ?_
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
  price [m, hx.low, hy.low, hz.low, ht.low]

end

/-! ## Payment in the core -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

open Null.Diag

-- Common context for groups of estimates

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [KitCost] [KitBasic] [StageOK] [RawCost] [RawFormAPI]
variable [Core.SessionAPI]

variable {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
variable {x y z t : Hy RunField} {A B C D : Hy ℝ}

lemma CoreLine.turn (c : CoreLine i e) : CoreLine i (opp e) :=
  ⟨Face.central .opp c.toCentral (opp_play c.toPlaying), c.near, c.high⟩

lemma Live.turn (j : Live i e p q) : Live i (opp e) p q :=
  ⟨opp_play j.play, j.fired.mono fun h => ⟨h.dyads, h.factor, h.ties⟩⟩

lemma Joint.turn (j : Joint i e f) : Joint i (opp e) (opp f) := by
  refine ⟨j.left.turn, j.right.turn, j.size, ?_⟩
  filter_upwards [j.together] with _ h
  change cdist ((opp e).turn e.tile.center) ((opp f).turn f.tile.center) ≤ _
  rw [opp_turn, opp_turn]
  exact (turn_dist ⟨0, e.tile, true⟩ e.center f.center).trans_le h

lemma CoreLine.pass (c : CoreLine i e) (b : Ev (p ∈ allBands))
    (l : e.k ≲[faint] p) (h : p ≲[faint] ceiling(i)) :
    Core.Band (house i e) p :=
  c.toCentral.ticket (normal b h) (by aprice [c.high, l]) h

lemma Joint.peer (j : Joint i e f) (n : Ev (e.flip = false)) :
    Core.Home (house i e) f :=
  j.left.toCentral.home n j.right.toPlaying j.together (by price [j.size, j.left.high])

lemma triple (c : CoreLine i e) (a : Slate f r s)
    (l : e.k ≲[faint] f.k) (g : Live i f r s) :
    Core.Band (house i e) f.k ∧ Core.Band (house i e) r ∧ Core.Band (house i e) s := by
  have d := g.ladder
  have b := dims g.play
  exact ⟨c.pass a.band l g.lo, c.pass a.first (by aprice [b, d, l]) (by aprice [d]),
    c.pass a.second (by aprice [b, d, l]) (by aprice [d])⟩

lemma core_venue (c : CoreLine i e) (a : Slate e p q)
    (o : Ev (e.k ≤ min p q)) (h : Ev (max p q ≤ e.tile.G)) :
    Core.Band (house i e) e.k ∧ Core.Band (house i e) p ∧ Core.Band (house i e) q := by
  have b := dims c.toPlaying
  have g := c.gear
  refine ⟨c.pass a.band .rfl ?_, c.pass a.first ?_ ?_, c.pass a.second ?_ ?_⟩ <;> aprice [b, g, h, o]

lemma overshoot (a : Slate e p q) (c : CoreLine i e) (h : ¬ Ev (max p q ≤ e.tile.G)) :
    (ceiling(i) ≲[faint] p) ∨ (ceiling(i) ≲[faint] q) := by
  aprice [h, c.gear, dims c.toPlaying, (range_band a.first).one, (range_band a.second).one]

lemma northernA (a : Slate e p q)
    (c : CoreLine i e) (act : Ev (e.tile.Active e.k))
    (o : Ev (e.k ≤ min p q)) (l : Ev (max p q ≤ e.tile.G)) (n : Ev (e.flip = false))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) :
    ‖blockA e p q false x y z‖ ≲[faint] ceiling(i) * A * B * C := by
  obtain ⟨k, u, v⟩ := core_venue c a o l
  exact pay_cost₃ (.of_forall (linear_A ..))
    ((North.estimates ⟨c.toCentral, n⟩).blockA_bound (c.toCentral.own n) k u v
      (act.and (o.and l)) · · · false)
    hx hy hz

lemma no_tieA (h : ¬ Ev (Fired e p q)) (x y z : Hy RunField) :
    Ev (blockA e p q false x y z =
      vote e.k p q • e.cube false (band e.k x) (band p y) (band q z)) := by
  filter_upwards [ev_not.mpr h] with _ h
  rw [blockA, correction_zero h, cbra_zero_left, add_zero]

lemma coreA (a : Slate e p q)
    (c : CoreLine i e) (act : Ev (e.tile.Active e.k)) (o : Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C)
    (rich : Cultured i x ∨ Cultured i y ∨ Cultured i z) :
    ‖blockA e p q false x y z‖ ≲[faint] ceiling(i) * A * B * C := by
  by_cases l : Ev (max p q ≤ e.tile.G)
  · by_cases n : Ev (e.flip = false)
    · exact northernA a c act o l n hx hy hz
    exact pay_eq (wallA a hx hy hz false)
      (northernA a.turn c.turn act o l (opp_north n) hx hy hz)
  have t := venue_breach c.toCentral (.single hx a.band) (.single hy a.first) (.single hz a.second)
    (.inr ((overshoot a c l).imp (fun g => ⟨rfl, g⟩) fun g => ⟨rfl, g⟩)) rich false
  refine pay_eq (no_tieA (fun g => l (g.mono fun h => h.ties.2.2.1)) x y z) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  aprice [vote_size e.k p q, t]

lemma cube_to_B (d : Bool)
    (g : CubeFee i e τ(i, f;r, s;z, t) (C*D) (band p x) A (band q y) B) :
    ‖blockB e p q f r s d x y z t‖ ≲[faint] ceiling(i)^2 * A * B * C * D := by
  refine pay_eq (normalizeB i e p q f r s d x y z t) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  aprice [g d]

lemma northernB (a : Slate e p q) (b : Slate f r s) (k : Ev (e.k = f.k))
    (j : Joint i e f) (g : Live i f r s) (o : Ev (e.k ≤ min p q))
    (l : Ev (max p q ≤ e.tile.G)) (n : Ev (e.flip = false))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) (d : Bool) :
    ‖blockB e p q f r s d x y z t‖ ≲[faint] ceiling(i)^2 * A * B * C * D := by
  obtain ⟨_, u, v⟩ := core_venue j.left a o l
  obtain ⟨m, w, h⟩ := triple j.left b (by aprice [k]) g
  exact pay_cost₄ (.of_forall (linear_B ..))
    ((North.estimates ⟨j.left.toCentral, n⟩).blockB_bound (j.left.toCentral.own n)
      (j.peer n) m u v w h ((k.and o).mono fun h => h.1.symm.trans_le h.2) · · · · d)
    hx hy hz ht

lemma coreB (a : Slate e p q) (b : Slate f r s) (k : Ev (e.k = f.k))
    (j : Joint i e f) (g : Live i f r s) (o : Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) (d : Bool) :
    ‖blockB e p q f r s d x y z t‖ ≲[faint] ceiling(i)^2 * A * B * C * D := by
  by_cases l : Ev (max p q ≤ e.tile.G)
  · by_cases n : Ev (e.flip = false)
    · exact northernB a b k j g o l n hx hy hz ht d
    exact pay_eq (wallB a b hx hy hz ht d)
      (northernB a.turn b.turn k j.turn g.turn o l (opp_north n) hx hy hz ht d)
  exact cube_to_B d
    (venue_breach j.left.toCentral (.duet r s hz ht b.toVenue)
      (.single hx a.first) (.single hy a.second)
      (.inr ((overshoot a j.left l).imp (fun g => ⟨rfl, g⟩) fun g => ⟨rfl, g⟩))
      (.inl trivial))

lemma northernC (a : Slate e p q) (b : Slate f r s)
    (j : Joint i e f) (g : Live i f r s) (l : Live i e p q) (n : Ev (e.flip = false))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖blockC e p q f r s x y z t‖ ≲[faint] ceiling(i)^2 * A * B * C * D := by
  obtain ⟨k, u, v⟩ := triple j.left a .rfl l
  obtain ⟨m, w, h⟩ := triple j.left b (by aprice [j.size]) g
  exact pay_cost₄ (.of_forall (linear_C ..))
    ((North.estimates ⟨j.left.toCentral, n⟩).blockC_bound (j.left.toCentral.own n)
      (j.peer n) k m u v w h j.size)
    hx hy hz ht

lemma coreC (a : Slate e p q) (b : Slate f r s)
    (j : Joint i e f) (g : Live i f r s) (l : Live i e p q)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖blockC e p q f r s x y z t‖ ≲[faint] ceiling(i)^2 * A * B * C * D := by
  by_cases n : Ev (e.flip = false)
  · exact northernC a b j g l n hx hy hz ht
  exact pay_eq (wallC a b hx hy hz ht)
    (northernC a.turn b.turn j.turn g.turn l.turn (opp_north n) hx hy hz ht)

end

/-! ## Local estimates

We consider two cases for an interaction:

* A ray payment applies (possibly after smoothing). In this case
  we use diagonal capture.
* Otherwise we pay separately for the clipped principal term and
  the raw term. If the clip flag is on and **all** events are
  playing, then a ray payment would apply; so the principal term
  is handled by exclusion.
-/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

lemma pay_split {E : Type} [SeminormedAddCommGroup E] {x y z : Hy E}
    {b : Budget} {c : Hy ℝ} (h : ‖x - y‖ ≲[b] c) (g : ‖y - z‖ ≲[b] c) :
    ‖x - z‖ ≲[b] c :=
  pay_eq (.of_forall (sub_add_sub_cancel x y z).symm) (pay_add h g)

open Null.Diag

-- Common context for groups of estimates

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [KitCost] [KitBasic] [StageOK] [RawCost] [RawFormAPI]
variable [Core.SessionAPI]
variable [ReadAPI] [Edge.WallAPI] [ExclusionAPI]

variable {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
variable {x y z t : Hy RunField} {A B C D : Hy ℝ}

lemma rayA (a : Slate e p q)
    (h : RayLine i e) (act : Ev (e.tile.Active e.k)) (o : Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) :
    ‖blockA e p q false x y z - clip (Register e p q) (traceA e p q x y z)‖ ≲[faint]
      ceiling(i) * A * B * C :=
  pay_split (smoothA a h o hx hy hz)
    (pay_read₃ (.of_forall (linear_A ..)) (flags h.toPlaying)
      (ReadAPI.a (h.read (a.first.and a.second)) act o) hx hy hz)

lemma zeroA (a : Slate e p q)
    (h : ¬ Ev (e.k ≤ min p q)) (x y z : Hy RunField) :
    Ev (blockA e p q false x y z = 0) := by
  have n : ¬ Ev (Fired e p q) := by
    refine fun g => h ?_
    filter_upwards [g, (range_band a.band).one] with _ g b
    linarith only [g.ties.2.1, b]
  filter_upwards [no_tieA n x y z, ev_not.mpr h] with _ g b
  rw [g, vote, ite_eq_right (mt le_min_iff.mpr b), zero_smul]

lemma exteriorA [Edge.ExteriorAPI] (a : Slate e p q)
    (h : Playing i e) (ext : ¬ Ev (e.tile.Active e.k)) (o : Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C)
    (rich : Cultured i x ∨ Cultured i y ∨ Cultured i z) :
    ‖blockA e p q false x y z‖ ≲[faint] ceiling(i) * A * B * C := by
  have c := Edge.ExteriorAPI.vertex h (ev_not.mpr ext) (a.first.and (a.second.and o))
    hx.toTested hy.toTested hz.toTested
    (rich.imp Cultured.angular (Or.imp Cultured.angular Cultured.angular))
  refine pay_eq (no_tieA (fun g => ext (g.mono fun h => h.ties.1)) x y z) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  price [c, hx.low, hy.low, hz.low, vote_size e.k p q]

/-- A: matched trilinear interaction. -/
theorem localA [Edge.ExteriorAPI] (a : Slate e p q)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C)
    (rich : Cultured i x ∨ Cultured i y ∨ Cultured i z) :
    ‖blockA e p q false x y z - clip (Register e p q) (traceA e p q x y z)‖ ≲[faint]
      ceiling(i) * A * B * C := by
  by_cases r : RayLine i e ∧ Ev (e.tile.Active e.k ∧ e.k ≤ min p q)
  · exact rayA a r.1 r.2.left r.2.right hx hy hz
  apply clip_split
  · by_cases n : ‖blockA e p q false x y z‖ ≺[coarse] 1
    · price [n, hx.low, hy.low, hz.low, ceiling_price i]
    have h := neededA a hx hy hz n
    have o : Ev (e.k ≤ min p q) := by
      by_contra b
      aprice [n, (zeroA a b x y z).mono norm_eq_zero.mpr]
    by_cases act : Ev (e.tile.Active e.k)
    · have c := (classify h act).resolve_right fun ray => r ⟨ray, act.and o⟩
      exact coreA a c act o hx hy hz rich
    exact exteriorA a h act o hx hy hz rich
  · intro k
    have n : ¬ Playing i e := fun h => r (keep_info h k.right)
    price [ExclusionAPI.a (saved k) n hx.toTested hy.toTested hz.toTested,
      hx.low, hy.low, hz.low, ceiling_price i]

/-- Force through an individual correction. -/
theorem localF [DyadAPI] (a : Slate e p q) {F : Hy RawField} (g : GoodForce F)
    (hx : Author i x A) (hy : Author i y B) :
    ‖cbra (e.correction p q x y) F - clip (Register e p q) (traceF e p q F x y)‖ ≲[faint]
      ceiling(i) * m * dust * A * B := by
  by_cases r : RayLine i e
  · have h := ReadAPI.force (r.read (a.first.and a.second)) g hx.toTested hy.toTested
    have f := flags (p := p) (q := q) r.toPlaying
    by_cases k : Ev (Keep e p q)
    · exact clip_on (f.mpr k) (by price [h.kept k, hx.low, hy.low])
    exact clip_off (f.not.mpr k) (by price [h.cheap k trivial, hx.low, hy.low])
  apply clip_split
  · price [not_not.mp (mt (neededF a g hx hy) r), hx.low, hy.low]
  · intro k
    have n : ¬ Playing i e := fun h => r (keep_info h k.right).1
    price [ExclusionAPI.force (saved k) n g hx.toTested hy.toTested,
      hx.low, hy.low, ceiling_price i]

/-- C: two corrections through the Hessian. -/
theorem localC [KernelAPI] [ThroughAPI] (a : Slate e p q) (b : Slate f r s)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖blockC e p q f r s x y z t -
      clip (Both MaskC e p q f r s) (traceC e p q f r s x y z t)‖ ≲[faint]
      ceiling(i)^2 * A * B * C * D := by
  by_cases w : RayLine i e ∧ RayLine i f ∧ Ev (MaskC e f)
  · obtain ⟨u, v, m⟩ := w
    exact pay_read₄ (.of_forall (linear_C ..)) (both_flags u.toPlaying v.toPlaying m)
      (ReadAPI.c (u.read (a.first.and a.second)) (v.read (b.first.and b.second)) m) hx hy hz ht
  apply clip_split
  · by_cases n : ‖blockC e p q f r s x y z t‖ ≲[faint] ceiling(i)^2 * N ^ (-10 * nullGain)
    · price [n, hx.low, hy.low, hz.low, ht.low]
    obtain ⟨l, g, d⟩ := neededC a b hx hy hz ht n
    exact coreC a b (d.resolve_right w) g l hx hy hz ht
  · intro k
    have m := saved k.left
    have g := saved k.right.left
    have n : ¬ (Playing i e ∧ Playing i f) := fun h =>
      w ⟨(keep_info h.1 m.keep).1, (keep_info h.2 g.keep).1, k.right.right⟩
    price [ExclusionAPI.c m g k.right.right n hx.toTested hy.toTested hz.toTested ht.toTested,
      hx.low, hy.low, hz.low, ht.low, ceiling_price i]

lemma wrong_order (a : Slate e p q) (b : Slate f r s) (k : Ev (e.k = f.k))
    (o : ¬ Ev (e.k ≤ min p q))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) (d : Bool) :
    ‖blockB e p q f r s d x y z t‖ ≲[faint] ceiling(i)^2 * A * B * C * D := by
  have v := Voice.duet r s hz ht b.toVenue
  have m : f.k ≲[faint] e.k := by aprice [k]
  have j : p ≲[faint] f.k ∨ q ≲[faint] f.k := by
    aprice [o, k, (range_band a.first).one, (range_band a.second).one]
  apply cube_to_B
  rcases j with j|j
  · exact venue_tie a.toVenue v (.single hx a.first) (.single hy a.second) rfl j m
  exact (venue_tie a.toVenue v (.single hy a.second) (.single hx a.first) rfl j m).swap

lemma clippedB (a : Slate e p q) (b : Slate f r s) (k : Ev (e.k = f.k))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D)
    (d : Bool) (req : RayLine i e → Ev (e.k ≤ min p q) → d = true) :
    ‖blockB e p q f r s d x y z t -
      clip (Both MaskB e p q f r s) (traceB e p q f r s x y z t)‖ ≲[faint]
      ceiling(i)^2 * A * B * C * D := by
  by_cases w : Ev (e.k ≤ min p q) ∧ RayLine i e ∧ RayLine i f ∧ Ev (MaskB e f)
  · obtain ⟨o, u, v, m⟩ := w
    rw [req u o]
    exact pay_read₄ (.of_forall (linear_B ..)) (both_flags u.toPlaying v.toPlaying m)
      (ReadAPI.b (u.read (a.first.and a.second)) (v.read (b.first.and b.second)) m o) hx hy hz ht
  apply clip_split
  · by_cases o : Ev (e.k ≤ min p q)
    case neg => exact wrong_order a b k o hx hy hz ht d
    by_cases n : ‖blockB e p q f r s d x y z t‖ ≺[coarse] 1
    · price [n, hx.low, hy.low, hz.low, ht.low, ceiling_price i]
    obtain ⟨g, l⟩ := neededB a b k hx hy hz ht n
    exact coreB a b k (l.resolve_right fun r => w ⟨o, r⟩) g o hx hy hz ht d
  · intro k
    have m := saved k.left
    have g := saved k.right.left
    have n : ¬ (Playing i e ∧ Playing i f) := by
      rintro ⟨h, l⟩
      obtain ⟨u, o⟩ := keep_info h m.keep
      exact w ⟨o.right, u, (keep_info l g.keep).1, k.right.right⟩
    price [ExclusionAPI.b m g k.right.right n hx.toTested hy.toTested hz.toTested ht.toTested,
      hx.low, hy.low, hz.low, ht.low, ceiling_price i]

/-- B: cubic with a correction. Group the mirror pair of source
events of the correction. -/
theorem localB (a : Slate e p q) (b : Slate f r s) (k : Ev (e.k = f.k))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖(blockB e p q f r s false x y z t -
       clip (Both MaskB e p q f r s) (traceB e p q f r s x y z t)) +
     (blockB e p q (opp f) r s false x y z t -
       clip (Both MaskB e p q (opp f) r s) (traceB e p q (opp f) r s x y z t))‖ ≲[faint]
      ceiling(i)^2 * A * B * C * D := by
  have h (d : Bool) (req : RayLine i e → Ev (e.k ≤ min p q) → d = true) :=
    pay_add (clippedB a b k hx hy hz ht d req) (clippedB a b.turn k hx hy hz ht d req)
  by_cases g : RayLine i e ∧ Ev (e.k ≤ min p q)
  case neg => exact h false fun r o => (g ⟨r, o⟩).elim
  exact pay_eq (.of_forall (by intro; abel)) (pay_add (smoothB a b k g.1 g.2 hx hy hz ht)
    (h true fun _ _ => rfl))

end

/-! ## Summation with the clips -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

open Null.Diag

/-- Type of summands in `concert`. -/
abbrev Notes (E : Type*) := Event → ℝ → ℝ → E

variable [Request] [Design] [Scene] [Mosaic] [UIdx]

lemma gather_clip (f : Notes ℂ) :
    gather f = concert fun e p q => clip (Register e p q) (f e p q) := by
  classical
  let s := allBands.biUnion roster
  have sub : events ⊆ s := by
    intro e he
    obtain ⟨k, t⟩ := (mem_events _).mp he
    exact Finset.mem_biUnion.mpr ⟨_, dyad_band k, (roster_iff ..).mpr ⟨rfl, t⟩⟩
  have disj : Set.PairwiseDisjoint (allBands : Set ℝ) roster := by
    intro k _ k' _ n
    refine Finset.disjoint_left.mpr fun e h h' => n ?_
    exact (((roster_iff ..).mp h).1).symm.trans ((roster_iff ..).mp h').1
  rw [gather, concert, ← Finset.sum_biUnion disj]
  rw [← Finset.sum_subset ((Finset.filter_subset Low events).trans sub)]
  · refine Finset.sum_congr rfl fun e he => ?_
    have u : hardPairs e.tile.G ⊆ allBands ×ˢ allBands := by
      intro x hx
      have b := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_product.mpr
        ⟨dyad_band (Finset.mem_filter.mp b.1).1, dyad_band (Finset.mem_filter.mp b.2).1⟩
    obtain ⟨m, l⟩ := Finset.mem_filter.mp he
    rw [← Finset.sum_product', ← Finset.sum_subset u]
    · exact Finset.sum_congr rfl fun x hx => by simp [clip, Register, Keep, m, l, hx]
    · intro x _ n
      simp [clip, Register, Keep, n]
  · intro e _ n
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [clip, ite_eq_right]
    exact fun g => n (Finset.mem_filter.mpr ⟨g.1, g.2.1⟩)

@[expose] def concert₂ (F : Notes (Notes ℂ)) : ℂ := concert fun e p q => concert (F e p q)

lemma gather₂_clip (mask : Event → Event → Prop) (F : Notes (Notes ℂ)) :
    gather₂ mask F = concert₂ fun e p q f r s =>
      clip (Both mask e p q f r s) (F e p q f r s) := by
  classical
  rw [gather₂, gather_clip, concert₂]
  congr 1
  funext e p q
  rw [gather_clip]
  by_cases g : Register e p q
  · simp only [Both, clip, g, true_and, ↓reduceIte, ite_and]
  simp [Both, g, clip, concert]

lemma concert_add (f g : Notes ℂ) :
    concert f + concert g = concert fun e p q => f e p q + g e p q := by
  simp only [concert, Finset.sum_add_distrib]

lemma concert_sub (f g : Notes ℂ) :
    concert f - concert g = concert fun e p q => f e p q - g e p q := by
  simp only [concert, Finset.sum_sub_distrib]

lemma concert₂_sub (f g : Notes (Notes ℂ)) :
    concert₂ f - concert₂ g =
      concert₂ fun e p q j r s => f e p q j r s - g e p q j r s := by
  simp only [concert₂, concert_sub]

lemma concert_opp (f : Notes ℂ) :
    concert (fun e p q => f (opp e) p q) = concert f := by
  simp only [concert, sum_roster, opp, Bool.not_false, Bool.not_true, add_comm]

lemma swap_notes_sum {I : Type} (s : Finset I) (f : I → Notes ℂ) :
    ∑ i ∈ s, concert (f i) = concert fun e p q => ∑ i ∈ s, f i e p q := by
  unfold concert
  rw [Finset.sum_comm]
  iterate 3
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]

lemma swap_notes (f : Notes (Notes ℂ)) :
    concert₂ f = concert fun j r s => concert fun e p q => f e p q j r s := by
  rw [concert₂, concert]
  simp only [swap_notes_sum]
  simp only [concert]

lemma notes_congr {f g : Notes ℂ}
    (h : ∀ e p q, e.k ∈ allBands → f e p q = g e p q) :
    concert f = concert g := by
  unfold concert
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun e he =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => h e p q ?_
  rwa [((roster_iff ..).mp he).1]

lemma map_notes {E : Type} [AddCommGroup E] [Module ℂ E] {F : E → ℂ}
    (l : Laws F) (g : Notes E) :
    F (concert g) = concert fun e p q => F (g e p q) := by
  simp only [concert, l.map_sum]

lemma concert_by_band (f : ℝ → Notes ℂ) :
    concert (fun e p q => f e.k e p q) =
      ∑ k ∈ allBands, ∑ p ∈ allBands, ∑ q ∈ allBands, ∑ e ∈ roster k, f k e p q := by
  rw [concert]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ h =>
    by rw [((roster_iff ..).mp h).1]

lemma concert_only {k : ℝ} (hk : k ∈ allBands) (f : Notes ℂ) :
    concert (fun e p q => if e.k = k then f e p q else 0) =
      ∑ p ∈ allBands, ∑ q ∈ allBands, ∑ e ∈ roster k, f e p q := by
  rw [concert_by_band (fun j e p q => if j = k then f e p q else 0),
      Finset.sum_eq_single_of_mem _ hk]
  · simp
  · intro j _ n
    simp [n]

end

/-! ## Reassembling the trilinear interaction -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

lemma vote_total (k p q : ℝ) :
    vote k p q + vote p k q + vote q k p = 1 := by
  unfold vote
  grind

scoped notation "inj(" x ")" => injectPair x
scoped notation "link(" x "," y ")" => tie (injectPair x) (injectPair y)

variable [Request] [Design] [Scene] [Mosaic] [Kit] [Stage] [TieSym] [Tie] [RawKit]

section

variable [UIdx]

@[expose] def ballot (x y z : RunField) : ℂ :=
  ∑ k ∈ allBands, ∑ p ∈ allBands, ∑ q ∈ allBands,
    vote k p q • (3 * cubic (band k x) (band p y) (band q z))

omit [Mosaic] [TieSym] [Tie] in
lemma ballot_sum [CutAPI]
    (h : ∀ a b c, cubic a b c = cubic b a c) (t : ∀ a b c, cubic a b c = cubic a c b)
    (x y z : RunField) :
    ballot x y z + ballot y x z + ballot z x y = 3 * cubic inj(x) inj(y) inj(z) := by
  rw [← all_bands x, ← all_bands y, ← all_bands z]
  unfold ballot
  conv_lhs =>
    enter [1, 2]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, linear_cubic.one.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    enter [2]
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, linear_cubic.two.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, linear_cubic.three.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h (band p y), h (band q z), t _ (band q z),
    ← add_smul, ← add_smul, vote_total, one_smul]

variable [CutAPI] [Horizon]

lemma split_A (hp : Partition) (st : Script) (x y z : RunField) :
    ballot x y z + cbra link(y, z) (opK inj(x)) =
      concert fun e p q => blockA e p q false x y z := by
  have eq : ballot x y z = concert fun e p q =>
      vote e.k p q • e.cube false (band e.k x) (band p y) (band q z) := by
    rw [concert_by_band (fun k e p q =>
      vote k p q • e.cube false (band k x) (band p y) (band q z))]
    unfold ballot
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.smul_sum, hp.cubes (allBands_size hk).1]
  rw [eq, st, map_notes linear_cbra.one, concert_add]
  rfl

omit [RawKit] [CutAPI] in
lemma split_C (st : Script) (x y z t : RunField) :
    cbra link(z, t) (opK link(x, y)) = concert₂ fun e p q f r s => blockC e p q f r s x y z t := by
  rw [st, st, map_notes (linear_cbra.two.comp linear_ap), concert₂]
  congr 1
  funext e p q
  rw [map_notes linear_cbra.one]
  rfl

lemma split_B (hp : Partition) (st : Script) (x y z t : RunField) :
    3 * cubic link(z, t) inj(x) inj(y) = concert₂ fun e p q f r s =>
      if e.k = f.k then blockB e p q f r s false x y z t else 0 := by
  rw [st, map_notes linear_cubic.one.mul, swap_notes]
  apply notes_congr
  intro f r s k
  rw [concert_only k (fun e p q => blockB e p q f r s false x y z t), ← all_bands x, ← all_bands y,
      linear_cubic.two.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [linear_cubic.three.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (hp.cubes (allBands_size k).1 ..).symm

end

end

/-! ## Global estimates -/

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

section

variable [Request] [Design] [Scene] [Pace] [Sparse] [Mosaic] [MosaicOK] [DyadAPI] [CutAPI]
variable {F : Hy (Notes ℂ)} {A : Hy ℝ}

lemma pay_notes (h : ∀ (e : Hy Event) (p q : Hy ℝ), Slate e p q → ‖F e p q‖ ≲[faint] A) :
    ‖concert F‖ ≲[faint] A :=
  pay_concert fun _ _ _ a b c => h _ _ _ ⟨a, b, c⟩

lemma pay_notes_mirror (h : ∀ (e : Hy Event) (p q : Hy ℝ), Slate e p q →
    ‖F e p q + F (opp e) p q‖ ≲[faint] A) :
    ‖concert F‖ ≲[faint] A := by
  have eq : Ev (concert F = (concert (fun e p q => F e p q + F (opp e) p q)) / 2) := by
    apply Ev.of_forall
    intro; rw [← concert_add F (fun e p q => F (opp e) p q), concert_opp]; ring
  exact pay_eq eq (pay_div _ (pay_notes h))

end

open Null.Diag

-- Common context for groups of estimates

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [KitCost] [KitBasic] [StageOK] [RawCost] [RawFormAPI]
variable [Core.SessionAPI]
variable [ReadAPI] [Edge.WallAPI] [ExclusionAPI]
variable [Tie] [TieFormula] [DyadAPI]

variable {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
variable {x y z t : Hy RunField} {A B C D : Hy ℝ}

theorem totalF {F : Hy RawField} (g : GoodForce F) (hx : Author i x A) (hy : Author i y B) :
    ‖cbra link(x, y) F - principalF F x y‖ ≲[faint] ceiling(i) * m * dust * A * B := by
  have eq : Ev (cbra link(x, y) F - principalF F x y = concert fun e p q =>
      cbra (e.correction p q x y) F - clip (Register e p q) (traceF e p q F x y)) := by
    filter_upwards [script] with _ st
    rw [st, map_notes linear_cbra.one, principalF, gather_clip, concert_sub]
  exact pay_eq eq (pay_notes fun _ _ _ a => localF a g hx hy)

lemma totalA [Edge.ExteriorAPI]
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C)
    (rich : Cultured i x ∨ Cultured i y ∨ Cultured i z) :
    ‖ballot x y z + cbra inj(x) (opK link(y, z)) - principalA x y z‖ ≲[faint]
      ceiling(i) * A * B * C := by
  have eq : Ev (ballot x y z + cbra inj(x) (opK link(y, z)) - principalA x y z =
      concert fun e p q =>
      blockA e p q false x y z - clip (Register e p q) (traceA e p q x y z)) := by
    have s := symmetricK (ready_inject hx.toPlayer).motif.ball.fits
      (tie_small hy.toTested hz.toTested).fits
    filter_upwards [partition, script, s] with _ h st s
    rw [s, split_A h st, principalA, gather_clip, concert_sub]
  exact pay_eq eq (pay_notes fun _ _ _ a => localA a hx hy hz rich)

lemma totalC [KernelAPI] [ThroughAPI]
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖cbra link(z, t) (opK link(x, y)) - principalC x y z t‖ ≲[faint]
      ceiling(i)^2 * A * B * C * D := by
  have eq : Ev (cbra link(z, t) (opK link(x, y)) - principalC x y z t =
      concert₂ fun e p q f r s =>
      blockC e p q f r s x y z t -
        clip (Both MaskC e p q f r s) (traceC e p q f r s x y z t)) := by
    filter_upwards [script] with _ st
    rw [split_C st, principalC, gather₂_clip, concert₂_sub]
  refine pay_eq eq ?_
  unfold concert₂
  exact pay_notes fun _ _ _ a => pay_notes fun _ _ _ b => localC a b hx hy hz ht

lemma totalB
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖3 * cubic link(z, t) inj(x) inj(y) - principalB x y z t‖ ≲[faint]
      ceiling(i)^2 * A * B * C * D := by
  have eq : Ev (3 * cubic link(z, t) inj(x) inj(y) - principalB x y z t =
      concert₂ fun e p q f r s =>
      (if e.k = f.k then blockB e p q f r s false x y z t else 0) -
        clip (Both MaskB e p q f r s) (traceB e p q f r s x y z t)) := by
    filter_upwards [partition, script] with _ h st
    rw [split_B h st, principalB, gather₂_clip, concert₂_sub]
  refine pay_eq eq ?_
  unfold concert₂
  refine pay_notes fun e p q a => pay_notes_mirror fun f r s b => ?_
  by_cases k : Ev (e.k = f.k)
  · refine pay_eq ?_ (localB a b k hx hy hz ht)
    filter_upwards [k] with _ k
    rw [ite_eq_left k, ite_eq_left (show e.k = (opp f).k from k)]
  refine pay_eq (y := 0) ?_ (by simp only [norm_zero]; aprice [])
  filter_upwards [ev_not.mpr k] with _ n
  simp [opp, n, clip, Both, MaskB]

theorem total_trilinear [Edge.ExteriorAPI]
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C)
    (rich : Cultured i x ∨ Cultured i y ∨ Cultured i z) :
    ‖gThree inj(x) inj(y) inj(z) -
      (principalA x y z + principalA y x z + principalA z x y)‖ ≲[faint]
      ceiling(i) * A * B * C := by
  refine pay_eq ?_ (pay_add (pay_add (totalA hx hy hz rich)
    ((totalA hy hx hz (by tauto)).trans (by aprice [])))
    ((totalA hz hx hy (by tauto)).trans (by aprice [])))
  filter_upwards [RawFormAPI.cubic_swap01, RawFormAPI.cubic_swap12] with _ a b
  rw [gThree, ← ballot_sum a b]
  abel

theorem total_four [KernelAPI] [ThroughAPI]
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    ‖gFour inj(x) inj(y) inj(z) inj(t) -
      2 * (principalB x y z t + principalB z t x y + principalC x y z t)‖ ≲[faint]
      ceiling(i)^2 * A * B * C * D := by
  refine pay_eq ?_ (pay_scale 2 (pay_add
    (pay_add (totalB hx hy hz ht) ((totalB hz ht hx hy).trans (by aprice [])))
    (totalC hx hy hz ht)))
  filter_upwards [RawFormAPI.cubic_swap01, RawFormAPI.cubic_swap12] with _ a b
  rw [gFour, b inj(x), a inj(x)]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root
