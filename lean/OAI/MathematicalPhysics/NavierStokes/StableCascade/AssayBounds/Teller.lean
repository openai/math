module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Squall
import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The remaining charges

With Squall for k, we finish paying Main by invoking the chamber
probes for all other columns. Especially:

* x: split the offset into the narrow field and the post-cut dilation
  change (which appears also in a late regular field and cavity fees).
* Clock: the speed channel doesn't itself command a matching time
  shift in the exterior history. Add a compensation to produce the
  pure clock response; subtract it via the Fire price.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField RegularStages Ball FrameRegistration Tests Set
open PressureLaw (cost)
open scoped FastCol DelayedFeedback.FastGL

noncomputable section

variable [Scale] [Params]

/-! ## Offset and dilation -/

lemma sigma_null {k} [Beacon] (h : k = 0) : (Beacon.beat k).sigma = 0 := by
  rw [h, map_zero]; rfl

section
wvariable Registry

/-- Faded-in dilation specimen term. -/
def trailing (e : 𝓡) := apron (-(e • Registry.specimen))

wvariable HarmonicTransfer.FarApart Registry.Law

lemma tail_moon {e : 𝓡} (he : ‖e‖ ≤ shadow) :
    Moon (trailing e) (-2 * e) (postCenter e) e where
  off := apron_off _
  norm := MCad.norm_le fun t => by
    rw [trailing, fade_apply, MCad.neg_apply, MCad.smul_apply]
    have p := (MCad.norm_apply_le Registry.specimen t).trans Registry.Law.specimen_norm
    split <;> trop [he, p, taper_norm t]
  visc := by trop [he]
  clip _ ht := by rw [post_center, ite_eq_right ht, Pi.zero_apply]
  center := MCad.norm_le fun t => by
    rw [post_center]
    have p := (MCad.norm_apply_le Registry.Z t).trans Registry.Law.Z_norm
    split <;> trop [he, p]
  len := by trop [he]

end

section
wvariable Tests.Instrument Width.Poly
variable {c : Row}

lemma offset_x (hk : c.k = 0) : c.offset = Tests.offset c.x := by
  rw [Case.offset, hk, map_zero, map_zero, sub_zero]

wvariable Tests.Offer

lemma offset_star (hk : c.k = 0) (hx : ‖c.x‖ ≤ 1) :
    Star c.offset.2 ∧ ‖c.offset.1‖ ≤ shadow := by
  refine ⟨⟨offset_off, ?_, ?_⟩, ?_⟩
  · rw [offset_x hk]; exact Offer.weighted _ hx
  · rw [offset_x hk]; exact Offer.avoid _
  · rw [offset_x hk]; exact Offer.scalar _ hx

wvariable Registry Score Beacon

lemma feed_x {f} (look : ∀ t, lookFeed f t = pane c t)
    (hk : c.k = 0) (hj : c.j = 0) (hd : c.d = 0) :
    f = dilation (trailing c.offset.1) c.offset.1 + narrow c.offset.2 := by
  rw [feed_split (a := trailing _) (b := c.offset.2) look hd hj,
    sigma_null hk, zero_add, mul_zero]
  rw [hk, map_zero, zero_sub]
  refine ⟨fun t => ?_, fun _ _ => rfl⟩
  rw [fade_apply _ cut, MCad.zero_apply, smul_zero, ite_self, add_zero, smul_zero, add_zero]
  rfl

end

/-! ## Speed and exterior channels -/

/-- Send a child-time exterior field to the clipped parent-time cavity. -/
def compress : Fields →L[𝓡] Fields :=
  MCad.segment 1 Age.last ∘L MCad.retime (-(Age.n ^ 2)) (Age.n ^ 2)

lemma compress_apply (j t) :
    compress j t = if t ∈ PortObservation.cavity then j (Age.up t) else 0 := by
  have e : -(Age.n ^ 2) + Age.n ^ 2 * t = Age.up t := by
    rw [Age.up, IV.Age.Clock.up, mul_comm (t - 1), mul_sub, mul_one, add_comm, sub_eq_add_neg]
  rw [compress, ContinuousLinearMap.comp_apply, MCad.segment_apply,
    MCad.retime_apply, max_eq_left (sq_nonneg _), e]

lemma compress_flare {j : Fields} (h : ∀ t ∈ Age.life, ‖j t‖ ≤ height maskJ t.col) :
    Flare (compress j) where
  off _ ht := by rw [compress_apply, ite_eq_right ht, Pi.zero_apply]
  bound t := by
    rw [compress_apply]
    split
    next ht =>
      have s := (Age.good.up_lifespan t).mpr ht
      refine (h _ s).trans ?_
      conv_rhs => rw [← Age.good.dn_up t]
      exact height_receive (Age.slow_of_life s).moderate
    · rw [norm_zero]; exact (height_pos ..).le

lemma cut_late {a t : Tm} {x : FieldsAt} (ha : a ≤ 1) (hx : t < 1 → x = 0) :
    Mask.cut a Age.last t x = Mask.cut 1 Age.last t x := by
  rcases lt_or_ge t 1 with h | h
  · simp [Mask.cut, hx h]
  · simp [Mask.cut, h, ha.trans h]

/-- Cavity feed snapshot: speed contribution with exterior entry set to j. -/
abbrev stream [Score] (d : MCad 𝓡) (t : Tm) (j : FieldsAt) : FeedAt 𝓡 FieldsAt :=
  let w := lag d t • Score.H' t
  ((resize w, w), (d (Age.up t), 0, 0), lag d t • (-HarmonicTransfer.Slot.boost), j, 0)

wvariable Registry Beacon Score Tests.Instrument Width.Poly
variable {c : Row}

/-- When k, x vanish, the Main feed formula reduces to speed and exterior. -/
lemma pane_rest (hk : c.k = 0) (hx : c.x = 0) (t) :
    pane c t = if t ∈ PortObservation.cavity then stream c.d t (c.j (Age.up t)) else 0 := by
  have eo : c.offset = 0 := by rw [offset_x hk, hx, map_zero]
  simp only [pane, Tangent.main, Tangent.wide, eo, Prod.fst_zero, Prod.snd_zero,
    sigma_null hk, mul_zero, MCad.zero_apply, Mask.cut, ite_self, zero_smul, sub_zero, add_zero]
  rw [hk, map_zero, MCad.zero_apply, zero_add]
  -- The narrow and wide clips can both be tightened to cavity times.
  have w (ht : t < 1) : lag c.d t • Score.H' t = 0 := by
    rw [lag, ite_eq_right ht.not_ge, zero_smul]
  rw [Mask.feed, cut_late right_one.le w,
    cut_late (by norm_num) (fun ht => by rw [w ht, map_zero])]
  simp only [Mask.cut, PortObservation.cavity, mem_Ico]
  split <;> rfl

lemma feed_j {f} (look : ∀ t, lookFeed f t = pane c t)
    (hk : c.k = 0) (hx : c.x = 0) (hd : c.d = 0) :
    f = singular (compress c.j) := by
  apply feedReads.ext
  intro t
  rw [look, pane_rest hk hx, hd, look_singular, compress_apply]
  simp only [stream, lag_zero, zero_smul, map_zero, MCad.zero_apply]
  split <;> rfl

lemma feed_zero {f} (look : ∀ t, lookFeed f t = pane c t)
    (hk : c.k = 0) (hx : c.x = 0) (hd : c.d = 0) (hj : c.j = 0) :
    f = 0 := by
  rw [feed_j look hk hx hd, hj, map_zero]
  rfl

/-! ## Billing all but clock (and k, handled in Squall) -/

wvariable Sea Cuts Weight Anchor

namespace Slip
variable {T : Response} {m : (ControllerOperation.Meter Width.panel).X}
  {v : (CascadeTransport.Direct .pass).X} {f : Feed.X} {B b' : PortObservation.Tape}
  (r : Slip T m c v f B b')
include r

lemma pure (hk : c.k = 0) (hb : c.b = 0) : v = 0 :=
  r.hush (by rw [hk]; exact fun _ _ => MCad.zero_apply _) hb

/-- When k, packet and lever-u vanish, only climate remains. -/
lemma probe (hk : c.k = 0) (hb : c.b = 0) (hu : c.u = 0) :
    drift T f = B := by
  rw [← r.out, r.pure hk hb, hu, map_zero]
  rfl

wvariable HarmonicTransfer.FarApart

lemma pay_u (h : Column purse c .U) :
    Take collected B (award c.u) ∧ Glow G B collected.outer := by
  have k := h.k0 (by simp)
  have e := feed_zero r.look k (h.x0 (by simp)) (h.d0 (by simp)) (h.j0 (by simp))
  rw [← r.out, r.pure k (h.b0 (by simp)), e]
  obtain ⟨t, g⟩ := r.wet.lion h.u
  exact ⟨t.collect, g.mono (by trop [])⟩

lemma pay_b (h : Column purse c .B) :
    Take collected B := by
  have e := feed_zero r.look (h.k0 (by simp)) (h.x0 (by simp)) (h.d0 (by simp)) (h.j0 (by simp))
  rw [← r.out, h.u0 (by simp), map_zero, e]
  have ash : Ash 0 0 :=
    ⟨fun _ _ => MCad.zero_apply _, by trop [], by trop []⟩
  exact (r.wet.ash (r.parcel h) ash).1.collect

wvariable Deck

lemma pay_j {n} (h : Column purse c (.J n)) :
    Take (fare (.J n)) B := by
  have k := h.k0 (by simp)
  rw [← r.probe k (h.b0 (by simp)) (h.u0 (by simp)),
    feed_j r.look k (h.x0 (by simp)) (h.d0 (by simp))]
  have flare := compress_flare (fun t _ => h.j t)
  change Take { collected with outer := (Kind.J n).jFee } _
  rw [Kind.jFee]
  split_ifs with deep
  swap
  · obtain ⟨_, fire⟩ := Deck.fire flare
    exact (r.wet.fire fire).collect
  have s : ShortFlare (compress c.j) := by
    refine ⟨n.val + 1, deep.trans (Nat.le_succ _), ?_⟩
    intro t ht
    rw [compress_apply, h.window rfl _ ((Age.good.up_window _ t).not.mpr ht),
      ite_self, Pi.zero_apply]
  obtain ⟨_, fire⟩ := Deck.quick flare s
  apply (r.wet.short fire).mono <;> trop []

wvariable Tests.Offer Registry.Law Weight.OK

/-- The x column pays via Sun and Moon (`feed_x`). -/
lemma pay_x (h : Column purse c .X) :
    Take collected B ∧ Glow G B collected.outer := by
  have k := h.k0 (by simp)
  obtain ⟨star, ee⟩ := offset_star k h.x
  rw [← r.probe k (h.b0 (by simp)) (h.u0 (by simp)),
    feed_x r.look k (h.j0 (by simp)) (h.d0 (by simp)), drift_add]
  obtain ⟨t, g⟩ := r.wet.moon (tail_moon ee)
  obtain ⟨u, f⟩ := r.wet.sun (Deck.sun star)
  exact ⟨(t.add u).collect, (g.add f (fun t => (G_pos t).le)).mono (by trop [])⟩

end Slip
end

/-! ## Clock -/

noncomputable section

wvariable Score

/-- Exterior field for matching a clock shift on the supplied singular history. -/
def compensation (d : MCad 𝓡) : Fields :=
  compress (MCad.overlay (MCad.prim 0 Age.C.last d) Score.J')

variable (d : MCad 𝓡)

lemma comp_at {t} (ht : t ∈ PortObservation.cavity) :
    compensation d t =
      MCad.ii 0 (Age.up t).col d • Score.J' (Age.up t) := by
  rw [compensation, compress_apply, ite_eq_left ht, MCad.overlay_apply,
    MCad.traces_prim _ _ _ _ (life_range ((Age.good.up_lifespan t).mpr ht))]

lemma comp_flare [HarmonicTransfer.FarApart] [Score.Valid] (h : ‖d‖ ≤ 1) :
    Flare (-boostK⁻¹ • compensation d) := by
  rw [compensation, ← map_smul]
  refine compress_flare fun t ht => le_trans ?_ (one_le_height ..)
  rw [MCad.smul_apply, MCad.overlay_apply, MCad.traces_prim _ _ _ _ (life_range ht)]
  have n := (Age.slow_of_life ht).norm_col
  have b := (MCad.ii _ _).le_of_opNorm_le (MCad.opNorm_ii_le 0 t.col) d
  rw [sub_zero] at b
  have j := (MCad.norm_apply_le Score.J' t).trans Score.Valid.J'_norm
  trop [b, n, h, j]

/-- Pure clock feed formula, in terms of the child-time speed input. -/
def Sundial (f : Feed.X) : Prop :=
  ∀ t, lookFeed f t = if t ∈ PortObservation.cavity then stream d t (compensation d t) else 0

-- Match to the Clock criterion, which uses parent-time speed and its primitive.
lemma Sundial.clock {d} {f : Feed.X} (s : Sundial d f) :
    Clock f f.2.1.1 ∧ ∀ t ∈ PortObservation.cavity, shift f.2.1.1 t = lag d t := by
  have on t (ht : t ∈ PortObservation.cavity) := (s t).trans (ite_eq_left ht)
  have rate t (ht : t ∈ PortObservation.cavity) : f.2.1.1 t = d (Age.up t) :=
    congrArg (fun z => z.2.1.1) (on t ht)
  have wait t (ht : t ∈ PortObservation.cavity) : shift f.2.1.1 t = lag d t :=
    (lag_shift rate ht).symm
  have start := on 1 ⟨le_rfl, Age.good.one_lt_last⟩
  refine ⟨?_, wait⟩
  exact {
    rate := rfl
    visc := congrArg (fun z => z.2.1.2) start
    length := congrArg (fun z => z.2.2.2.2) start
    off t ht :=
      let e := (s t).trans (ite_eq_right ht)
      ⟨congrArg (fun z => z.1.2) e, congrArg (fun z => z.2.1.1) e,
        congrArg (fun z => z.2.2.1) e, congrArg (fun z => z.2.2.2.1) e⟩
    narrow t := by
      change (lookFeed f t).1.1 = resize (lookFeed f t).1.2
      rw [s t]
      split
      · rfl
      · exact (map_zero _).symm
    regular t ht := by
      rw [wait t ht]
      exact congrArg (fun z => z.1.2) (on t ht)
    center t ht := by
      rw [wait t ht, neg_smul, ← smul_neg]
      exact congrArg (fun z => z.2.2.1) (on t ht)
    singular t ht := by
      rw [wait t ht, lag, ite_eq_left ht.1,
        div_mul_cancel₀ _ Age.C.good.sq_pos.ne', ← comp_at d ht]
      exact congrArg (fun z => z.2.2.2.1) (on t ht)
  }

wvariable Registry Beacon Tests.Instrument Width.Poly

/-- Adding the compensation makes an exact clock probe. -/
lemma rises {c : Row} {f}
    (look : ∀ t, lookFeed f t = pane c t)
    (hk : c.k = 0) (hx : c.x = 0) (hj : c.j = 0) :
    Sundial c.d (f + singular (compensation c.d)) := by
  intro t
  rw [feedReads.add, look, pane_rest hk hx, look_singular]
  split
  · rw [hj, MCad.zero_apply]
    simp only [stream, Prod.mk_add_mk, add_zero, zero_add]
  next ht => rw [zero_add, compensation, compress_apply, ite_eq_right ht]; rfl

end

noncomputable section
variable [Scale] [Params]

lemma singular_smul (z : 𝓡) (a) : singular (z • a) = z • singular a :=
  Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm
    (Prod.ext (smul_zero _).symm (Prod.ext rfl (smul_zero _).symm)))

wvariable Score.Valid Deck HarmonicTransfer.FarApart Registry Beacon Tests.Instrument Width.Poly Sea

/-- For R, take the exact clock response as correction. Removing it
from the Main output leaves the cost of the negative compensation. -/
lemma pay_R {T m c v f B b'} (r : Slip T m c v f B b')
    (h : Column purse c .R) :
    ∃ C : PortObservation.Tape, EqOn C 0 PortObservation.cavityᶜ ∧
      (∀ t ∈ PortObservation.cavity, C t = lag c.d t • b' t) ∧ Take collected (B - C) := by
  have k := h.k0 (by simp)
  obtain ⟨probe, wait⟩ := (rises r.look k (h.x0 (by simp)) (h.j0 (by simp))).clock
  obtain ⟨off, bell⟩ := r.clock _ _ probe
  refine ⟨_, off, fun t ht => ?_, ?_⟩
  · rw [bell t ht, wait t ht]

  · obtain ⟨_, fire⟩ := Deck.fire (comp_flare _ h.d)
    have remainder := (r.wet.fire fire).collect_smul
    rw [singular_smul, drift_smul, neg_smul, smul_neg,
      smul_inv_smul₀ boost_ne] at remainder
    rw [← r.probe k (h.b0 (by simp)) (h.u0 (by simp)),
      drift_add, ← sub_sub, sub_self, zero_sub]
    exact remainder

/-! ## Cash -/

wvariable Registry.Law Beacon.Price
  PortObservation.Reads PortObservation.Sharp Priced
    Tests.Meter Insertion Cuts.OK Tests.Offer Weight.OK

lemma cash [HarmCol] [HarmColShift] : Cash where
  price := pose_fee
  quiet q _ hw := hush q _ _ _ _ hw
  pay {_ _ c _ _ _ _} r := {
    pay := by
      intro l h
      have z (hl : l ≠ .U) : award c.u = 0 := by
        funext t
        rw [award, h.u0 hl, map_zero, MCad.zero_apply, Pi.zero_apply]
      by_cases hl : l = .R
      · subst l
        rw [z (by simp)]
        obtain ⟨C, o, e, p⟩ := pay_R r h
        exact ⟨C, o, e, p, by simp⟩
      refine ⟨0, fun _ _ => by simp, fun t _ => ?_, ?_⟩
      · simp [lag_zero, h.d0 hl]
      rw [sub_zero]
      by_cases hu : l = .U
      · subst l; exact ⟨(r.pay_u h).1, by simp⟩
      rw [z hu]
      cases l with
      | K => exact ⟨(r.pay_k h).1, fun _ => (r.pay_k h).2⟩
      | X => exact ⟨(r.pay_x h).1, by simp⟩
      | B => exact ⟨r.pay_b h, by simp⟩
      | J => exact ⟨r.pay_j h, by simp⟩
      | U => contradiction
      | R => contradiction
    glow := by
      rintro (h | h | ⟨x, u, k, j, d, -, b⟩)
      · exact (r.pay_x h).2
      · exact (r.pay_u h).2
      · exact r.glow_k ⟨x, u, j, d⟩ k b }

end

public theorem cashier [HarmCol] [HarmColShift] :
    WStep (Deck HarmonicTransfer.FarApart Width.Poly
      Beacon.Price Score.Valid Registry.Law
      Priced Tests.Meter Insertion Offer Cuts.OK Weight.OK
      Sea PortObservation.Sharp PortObservation.Reads) (: Cash) := by
  filter_upwards
  intros
  exact cash

end StableCascade.AssayBounds

end OAI.MathematicalPhysics.NavierStokes
