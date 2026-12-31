module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Vestibule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Bat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Plain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Landing a correction in the annulus

Build the arena layout and its various regularity, stability and
localization guarantees. We take an outfit (pictures, albums in all
G bands) to supply Wx flight rules, and work before solver prerequisites.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

noncomputable section
open scoped XPay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open Therapy Campaign Geo T.Glide ZoomCalc Set

/-! ## Fine aperture masks -/

variable [Zoom]

private theorem scaled (d : Dial K) (b : Ann K) (y t : K) {c : ℝ} (hc : 0 < c) :
    ({ d with Δ := K.real c * d.Δ} : Dial K).Ap b t y ↔ d.Ap b (t * K.real c) y := by
  refine or_congr_right ?_
  constructor
  · rintro ⟨i, v, m, n⟩
    refine ⟨i, v, m, fun r hr => ?_⟩
    have a := n _ (div_pos hr hc)
    rw [map_div₀] at a
    simpa [Dial.edge, ← mul_assoc, div_mul_cancel₀ _ (kpos hc).ne'] using a
  · rintro ⟨i, v, m, n⟩
    refine ⟨i, v, m, fun r hr => ?_⟩
    simpa [Dial.edge, ← mul_assoc] using n _ (mul_pos hr hc)

variable [Request] [Design] [Forecast]
variable {i : Issue} {R : Reel i.y}

private theorem aperture [VisorTheory] {y : Slip} {s : Studio y} {p : ℝ} (h : s.b.Regular p)
    {a r : ℝ} (hr : 0 < r) (lt : r < a) :
    ∃ m : s.FilterGlass y.nextDialPrices.Δ,
      (∀ q, s.ap a q → m.val (q 3) = 1) ∧
      (∀ q, m.val (q 3) ≠ 0 → s.ap r q) := by
  have d := (show Size _ y.nextDial.Δ from ⟨(ranges y).delta_pos, (ranges y).delta⟩).scale (sub_pos.mpr lt)
  have cp := kpos (sub_pos.mpr lt)
  have dp : 0 < y.nextDialPrices.Δ := by
    change 0 < y.f * Dial.room y.page; xpay y.pos []
  obtain ⟨f, v⟩ := VisorTheory.visor
    (d := { y.nextDial with Δ := K.real (a-r) * y.nextDial.Δ }) h dp d.pos d.exactp.low
    (div_pos (kpos hr) cp).le
  refine ⟨⟨_, v.uniform.lifts, v.uniform.hol, fun z => Reel.Aligned.paid (v.range z), v.turn⟩, ?_, ?_⟩
  · intro q hit
    refine v.on ?_
    rw [scaled _ _ _ _ (sub_pos.mpr lt), add_mul, div_mul_cancel₀ _ cp.ne', one_mul, map_sub, add_sub_cancel]
    exact hit
  · intro q nf
    have z := v.support nf
    rw [scaled _ _ _ _ (sub_pos.mpr lt), div_mul_cancel₀ _ cp.ne'] at z
    exact z

theorem beats (i : Issue) : Beats (pace i) where
  same a := ⟨0, by rw [zero_add], .inr ⟨rfl, Rotate.Iso.az_zero.symm⟩⟩
  az := by
    rintro a b φ ⟨d, -, (⟨-, rfl⟩|⟨-, rfl⟩)⟩
    · exact ⟨_, _, Rotate.Iso.az_zero.symm⟩
    · exact ⟨_, _, rfl⟩

theorem cheap (i : Issue) : 1000000*i.cost ≤ i.y.nextDialPrices.W := by
  change _ ≤ Depth.W i.y.x
  xpay i.y.pos []

theorem breadth (y : Slip) : K.real 1.3 * y.nextDial.W < top y := by
  have g : (1.3:ℝ) < c 42 := by xpay []
  simpa [top, Dial.Hdiam, ← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)] using mul_lt_mul_of_pos_right
    (K.real_strictMono g) (show 0 < y.nextDial.W from mon_pos _)

/-- Starting geometry and pose rules. -/
structure Landing [Camera] (i : Issue) (R : Reel i.y) : Prop
    extends (arena i R).Ready (pace i) i.cost where
  cover : (arena i R).Coverage (seats i R)
  first : (R.p 0).diam = i.d.W
  flight : Wx.Flightplan i.y i.ann R.a

theorem landing [Camera] [VisorTheory] [Fares]
    (o : Wx.Outfit i.y i.ann R.p R.a) (reg : i.ann.Regular i.cost) :
    Landing i R := by
  have h : R.Aligned i.ann := ⟨fun j => (o.ready j).toValid, o.valid, o.fee, o.ann, o.dial⟩
  have f : (R.p 0).diam = i.d.W := by
    change (R.p 0).ℓ ^ 2 = mon i.y.nextDialPrices.W
    rw [o.length, pow_two, ← (ranges i.y).ink0, two_mul, mon_add]
  obtain ⟨r, v⟩ := h.ready reg (cheap i) (beats i) (by
      change _ * (R.p 0).diam < _
      rw [f]
      exact breadth _)
    (fun _ _ _ hn => aperture reg ((by norm_num : (0:ℝ) < 550).trans_le hn.1))
  exact ⟨r, v, f, o.fly⟩

/-! ## Width and location rules -/

variable {x x' p : Pt} {u v : Play.Beat}

/-- Depth stability width in the bay. -/
abbrev sway (i : Issue) := 2*i.y.nextDialPrices.δ

theorem infield (hx : x ∈ bay i) : i.h.level x ∈ Wx.field i.y :=
  Fuzzy.trans_right hx (by
    have g : 0 < 2*i.y.nextDial.Hdiam := (ranges i.y).top_pos
    linarith only [g])

theorem inbay (hx : x ∈ hall i) : x ∈ bay i := by
  change Fuzzy |i.ann.level x| _
  rw [abs_of_pos ((ranges _).level hx.1).pos]
  exact hx.1.2

theorem hall_halo (hx : x ∈ hall i) : halo i x :=
  Fuzzy.trans_right (inbay hx) (by
    have g : 0 < 2*i.y.nextDial.Hdiam := (ranges i.y).top_pos
    linarith only [g])

variable [Camera]

theorem lit_last (h : Landing i R) (hx : i.h.level x ∈ Wx.field i.y) :
    x ∈ lit i R (number u) (Band.last _) := by
  refine ((h.flight.ladder (number_bounds u)).patch ..).mpr ⟨hx, ?_⟩
  intro j e
  have d : ink i.y j = ink' i.y (Band.last _) := by unfold ink ink'; rw [e]
  rw [h.inkEnd] at d
  exact False.elim ((h.stretch j).not_ge ((h.ink_max j).trans d.ge))

namespace Landing

variable (h : Landing i R)
include h

theorem ladder (u) : Wx.Ladder i.y i.ann R.a (number u) :=
  h.flight.ladder (number_bounds _)

theorem plan (u) (j) : Wx.Plan i.y i.ann ((arena i R).scope u j) :=
  (h.ladder u).plan ⟨j, rfl⟩

theorem represents (hx : i.h.level x ∈ Wx.field i.y) :
    ∃ p ∈ i.ann.pocketBand, i.ann.pocketChart p = x := by
  obtain ⟨p, hp, e⟩ := lit_last h (u:=0) hx
  exact ⟨p, (h.plan 0 _).band hp, e⟩

theorem tube (hx : i.h.level x ∈ Wx.field i.y) : x ∈ i.ann.tube := by
  obtain ⟨p, hp, rfl⟩ := h.represents hx
  exact h.regular.toCharted.into (q := i.ann.pocket p) hp

/-! Perturbing across masks -/

theorem tall_low : Low (sway i) (top i.y) := h.tall.low.mono h.wδ.le

theorem sway_pos : 0 < sway i :=
  (mul_pos (by norm_num) (h.ink'_pos.trans_le (h.ink_max 0)))

theorem drift (d : x' ∈ disc (Wx.tiny i.y) x) :
    High (sway i + i.cost) (x'-x) :=
  High.mono d (by
    unfold sway Wx.tiny
    linarith only [h.wδ, h.cheap, h.regular.width])

theorem mobile (d : x' ∈ disc (Wx.tiny i.y) x) :
    High (sway i) (i.h.level x'-i.h.level x) :=
  Door.high_level h.regular (h.drift d)

theorem field_disc (hx : i.h.level x ∈ Wx.field i.y)
    (d : x' ∈ disc (Wx.tiny i.y) x) : i.h.level x' ∈ Wx.field i.y :=
  (h.plan 0 (Band.last _)).level ((h.plan 0 (Band.last _)).wide (lit_last h hx) d)

theorem retain {a} (hx : i.h.level x ∈ Wx.field i.y) (ok : admits i a x) (d : x' ∈ disc (Wx.tiny i.y) x) :
    admits i a x' :=
  ok.perturb h.regular h.sway_pos.le h.delta_pos.le
    (h.delta.low.mono (by unfold sway; linarith only [h.min_gap, h.wδ, h.ink0, h.ink_pos 0]))
    (h.drift d) (h.tube (h.field_disc hx d))

theorem hall_disc (hx : x ∈ hall i) : disc (Wx.tiny i.y) x ⊆ hall i :=
  fun _ d => ⟨⟨hx.1.1.perturb_right h.lipSize.exactp.low (h.mobile d),
    hx.1.2.perturb h.tall_low (h.mobile d)⟩, h.retain (infield (inbay hx)) hx.2 d⟩

theorem elsewhere (hx : x ∉ hall i) : (hall i)ᶜ ∈ Cal.hood x :=
  ⟨Wx.tiny i.y, fun _ d k => hx (h.hall_disc k (by rw [disc_eq d]; exact mem_disc_self))⟩

theorem grown {u} {B : Type} [Zero B] [Arcs B] {X : Sky → Pt → B}
    (m : Active i R (number u) X) (n : ∀ a x, x ∉ hall i → X a x = 0)
    (z) : Hol (Function.uncurry X) (disc (whisper i.y) z) := by
  intro g hg k
  have reach : MapsTo g delta (disc (Wx.tiny i.y) z) :=
    fun _ ht => High.mono (k ht) (by
      have a := h.sway_pos
      unfold sway at a
      unfold Wx.tiny whisper
      linarith only [a])
  by_cases hz : z.2 ∈ hall i
  · have t := (h.plan u (Band.last _)).visits (.const z.1 (lit_last h (infield (inbay hz))))
    exact m.trip ⟨_, rfl⟩ (t.nudge hg.fst hg.snd reach)
  · refine (Arc.const 0).congr (fun t ht => (n _ _ fun hxt => hz (h.hall_disc hxt ?_)).symm)
    rw [disc_eq (show (g t).2 ∈ disc _ z.2 from High.snd (reach ht))]
    exact mem_disc_self

theorem admits_iff {a} (hp : p ∈ i.ann.pocketBand) :
    admits i a (i.ann.pocketChart p) ↔ (arena i R).ap a p :=
  Dial.admit_pocket h.regular hp

theorem below_iff {j} (hp : p ∈ i.ann.pocketBand) :
    below i R (number u) j (i.ann.pocketChart p) ↔ (arena i R).Down u j p :=
  (h.ladder u).below_iff hp j

theorem layout : Layout i R i.cost where
  toReady := h.toReady
  cover := h.cover
  hotter e := by
    rintro x ⟨b, a, ⟨z, q, d⟩, g⟩
    exact ⟨b, a.mono h.delta_pos.le
      (K.real_strictMono.monotone (Studio.alpha_strict.antitone e)),
      ⟨z, q, h.enlarge e d⟩, g⟩
  mono e m := m.mono (h.flight.nested (number_mono.monotone e))
  hot hp g := by
    refine ⟨inbay (h.sees hp), (h.admits_iff (h.band hp)).mpr g.1,
      (h.below_iff (h.band hp)).mpr g.2, Fuzzy.of_le ?_⟩
    exact (neg_nonpos.mpr (h.pos _).le).trans
      ((ranges i.y).level (h.sees hp).1).pos.le
  sleeve q :=
    let b := h.band q.watch.1
    ⟨h.sees q.watch.1, (h.admits_iff b).mpr q.ap, q.occupied,
      ⟨_, ⟨h.onField q.watch.1.1, q.lit⟩, rfl⟩, (h.below_iff b).mpr q.roof⟩
  grown := h.grown
  outside := h.elsewhere

end Landing

/-!
## The two horizons

* The cold region: our edits aren't supported here.
  It has to be shielded against inputs from outside;
  the G scallops are important for this.
* The recovery floor: it only has to stay put with respect
  to gentle motions (ordinary small perturbations and a
  pocket variant).
-/

def cool (i : Issue) (R : Reel i.y) (u : Play.Beat) : Set Pt :=
  {x | i.h.level x ∈ Wx.field i.y ∧
    ¬ (admits i (Studio.alpha u) x ∧ below i R (number u) 0 x)}

/-- Scanned floor used for recovery. -/
def watch (i : Issue) (u : Play.Beat) :=
  Therapy.floor i (Studio.basal i.y u)

omit [Camera] in
theorem no_heat (m : x ∈ cool i R u) (k : x ∈ openSet i R u) : False :=
  m.2 ⟨k.2.1, k.2.2.1⟩

namespace Landing

variable (h : Landing i R)
include h

theorem cold (hp : p ∈ (arena i R).zone) (n : p ∉ (arena i R).hot u) :
    i.ann.pocketChart p ∈ cool i R u :=
  ⟨infield (inbay (h.sees hp)),
    fun g => n ⟨(h.admits_iff (h.band hp)).mp g.1, (h.below_iff (h.band hp)).mp g.2⟩⟩

theorem cool_disc (m : x ∈ cool i R u) : disc (Wx.tiny i.y) x ⊆ cool i R u := by
  intro y d
  have f := h.field_disc m.1 d
  exact ⟨f, fun g => m.2 ⟨h.retain f g.1 (by rw [disc_eq d]; exact mem_disc_self),
    ((h.ladder u).wide m.1 y d).mp g.2⟩⟩

theorem basal_low : Low (sway i) (Studio.basal i.y u) :=
  (h.lsize.scale (Studio.base_pos _)).exactp.low

theorem watch_disc (m : x ∈ watch i u) : disc (Wx.tiny i.y) x ⊆ watch i u :=
  fun _ d => ⟨h.hall_disc m.1 d, m.2.perturb_right h.basal_low (h.mobile d)⟩

omit h [Camera] in
theorem guard (m : x ∈ cool i R u)
    (g : Wx.Gates i.y i.ann R.a (number u) x x') : x' ∈ cool i R u :=
  ⟨g.child, fun e => m.2 ⟨(g.admit _).mpr e.1, g.post _ e.2⟩⟩

theorem echoes (m : x ∈ cool i R u) {c}
    (e : Earlier i.ann i.y c) (f : Wx.follows c x x') : x' ∈ cool i R u :=
  guard m ((h.ladder u).earlier e f)

theorem moves (m : x ∈ cool i R u) {j k}
    (f : Swoop ((R.a j).coil k).wing x' x) : x' ∈ cool i R u :=
  guard m ((h.ladder u).swoop f)

/-! ### The short slots

In this motion test we only need pairs at depth of price `2 δ`.
Then the very first G roof is out of the way.
-/

abbrev short (i : Issue) (p : Pt) := Price (sway i) (p 2)

private theorem tiny_depth (dp : short i p) {k : K} (b : Size i.y.nextDialPrices.W k) :
    |p 2| ≤ k := by
  have e := ((Price.high dp h.wδ).abs_lt b.exactp.low).le
  rwa [abs_of_pos b.pos] at e

private theorem band_short (dp : short i p) : p ∈ i.ann.pocketBand :=
  band_of_high h.regular (Price.high dp (lt_trans (by
    have w := h.cheap
    have a : 0 < i.y.nextDialPrices.W := h.ink0 ▸ mul_pos (by norm_num) (h.ink_pos 0)
    linarith only [a, w]) h.wδ))

private theorem short_level (dp : short i p) :
    i.h.level (i.ann.pocketChart p) = p 2 :=
  Door.level_chart h.regular (h.band_short dp)

private theorem short_bay (dp : short i p) : i.ann.pocketChart p ∈ bay i := by
  change Fuzzy _ _
  rw [h.short_level dp]
  exact Fuzzy.of_le (h.tiny_depth dp h.tallSize)

private theorem short_below (dp : short i p) :
    below i R (number u) 0 (i.ann.pocketChart p) :=
  (h.below_iff (h.band_short dp)).mpr <| h.small (Fuzzy.of_le
    ((le_abs_self _).trans (h.tiny_depth dp
      ((show Size _ _ from ⟨h.pos _, h.ink0 ▸ h.price 0⟩).scale (by norm_num)))))

variable {q : Pt}
abbrev shift (i : Issue) (p q : Pt) := Price (0.8*i.y.nextDialPrices.δ) (q-p)

private theorem short_ap {a} (dp : short i p) (dq : short i q) (e : shift i p q)
    (ap : admits i a (i.ann.pocketChart p)) :
    admits i a (i.ann.pocketChart q) :=
  (h.admits_iff (h.band_short dq)).mpr <|
    Dial.Ap.perturb ((h.admits_iff (h.band_short dp)).mp ap)
      h.delta_pos.le h.delta.low <|
      (Price.apply e 3).high (by
        change i.y.f * Dial.room i.y.page < 0.8*(i.y.f * db i.y.page)
        xpay i.y.pos [])

theorem cool_pocket (dp : short i p) (dq : short i q)
    (m : i.ann.pocketChart p ∈ cool i R u) (e : shift i p q) :
    i.ann.pocketChart q ∈ cool i R u := by
  have e' : shift i q p := by simpa using Price.neg e
  exact ⟨infield (h.short_bay dq), fun g =>
    m.2 ⟨h.short_ap dq dp e' g.1, h.short_below dp⟩⟩

theorem watch_pocket (dp : short i p) (dq : short i q)
    (m : i.ann.pocketChart p ∈ watch i u) (e : shift i p q)
    (e' : High (sway i) (q 2-p 2)) :
    i.ann.pocketChart q ∈ watch i u := by
  rw [← h.short_level dq, ← h.short_level dp] at e'
  exact ⟨⟨⟨m.1.1.1.perturb_right h.lipSize.exactp.low e',
    m.1.1.2.perturb h.tall_low e'⟩, h.short_ap dp dq e m.1.2⟩,
    m.2.perturb_right h.basal_low e'⟩

end Landing

/-! ## Entrance and exit regions -/

section
omit [Camera]

theorem incoming (hx : x ∈ hall i) : x ∈ Bat.main i := by
  have g : Bat.floor i ≤ lip i.y := mul_le_mul_of_nonneg_right
    (by norm_num [map_ofNat]) (ranges _).lpos.le
  exact ⟨⟨hx.1.1.trans_left g, hx.1.2⟩, by simpa only [map_ofNat] using! hx.2⟩

theorem outgoing (u) (ap : i.d.Admit i.ann 550 x)
    (lo : Fuzzy (1e-18*i.d.Ldiam) (i.h.level x))
    (hi : Fuzzy (i.h.level x) (2*i.d.Hdiam)) : x ∈ watch i u := by
  have gl : lip i.y ≤ 1e-18*i.d.Ldiam :=
    mul_le_mul_of_nonneg_right (by norm_num [map_ofNat]) (ranges _).lpos.le
  have a := K.real_strictMono.monotone
    (show Studio.base u ≤ 1e-18 by unfold Studio.base; linarith only [u.property.2])
  norm_num [map_ofNat] at a
  have gr : Studio.basal i.y u ≤ 1e-18*i.d.Ldiam :=
    mul_le_mul_of_nonneg_right (by convert a using 1; norm_num) (ranges _).lpos.le
  exact ⟨⟨⟨lo.trans_left gl, hi⟩, by rw [map_ofNat]; exact ap⟩, lo.trans_left gr⟩

end

namespace Landing

variable (h : Landing i R)
include h

theorem hold (hp : p ∈ (arena i R).zone) (n : p ∉ (arena i R).hot u) :
    i.ann.pocketChart p ∈ Bat.hold i := by
  refine ⟨incoming (h.sees hp), ?_⟩
  refine or_iff_not_imp_left.mpr ?_
  intro shallow ap
  have hit : admits i (Studio.alpha u) (i.ann.pocketChart p) :=
    ap.mono h.delta_pos.le (by
      rw [← map_ofNat K.real 970]
      exact K.real_strictMono.monotone ((Studio.alpha_ok u).2.trans (by norm_num)))
  refine n ⟨(h.admits_iff (h.band hp)).mp hit, h.small (Fuzzy.of_le ?_)⟩
  have e := lt_of_not_ge (mt Fuzzy.of_le shallow)
  rw [h.layout.level_eq hp, ← h.first] at e
  exact e.le.trans (mul_le_mul_of_nonneg_right (by norm_num [map_ofNat]) (h.pos 0).le)

theorem release (m : x ∈ openSet i R u) :
    i.d.Admit i.ann 800 x ∧
    Fuzzy (-(2*i.d.Hdiam)) (i.h.level x) ∧ Fuzzy (i.h.level x) (9*i.d.W) := by
  obtain ⟨bay, ap, ⟨_, _, low⟩, -⟩ := m
  have d := (h.ladder u).upper low
  constructor
  · exact ap.mono h.delta_pos.le (by
      rw [← map_ofNat K.real 800]
      exact K.real_strictMono.monotone (le_trans (by norm_num) (Studio.alpha_low u)))
  · refine ⟨(Fuzzy.neg bay).trans_right (neg_abs_le _), ?_⟩
    rw [← h.first]
    exact Fuzzy.of_le (d.trans (mul_le_mul_of_nonneg_right (by norm_num) (h.pos _).le))

theorem track (hp : p ∈ (arena i R).zone) : p ∈ Bat.track i :=
  ⟨h.band hp, h.onField hp.1⟩

end Landing

/-! Price of the cosmological coefficient in the arena. -/

theorem Landing.cosm_price (h : Landing i R)
    (pr : Price (-(i.y.x/(i.y.page.v 245 : ℝ)^80)) i.h.lam) :
    Price (-(Studio.fee i.y)) ((arena i R).cosm i.h.lam) := by
  have m : Price (-i.cost + -i.cost) i.ann.pocketUnit := by
    rw [Spine.pocketUnit, div_eq_mul_inv]
    exact h.regular.len.val.mul h.regular.a.inv
  rw [Studio.cosm, sq]
  refine ((m.mul m).mul pr).mono ?_
  rw [Studio.fee, ink', Band.scope_zero, show (1e8:ℝ) = 100000000 by norm_num]
  xpay i.y.pos []

/-! ## The bat charge -/

abbrev mission (b : Bat i) : Clinic.Mission i := ⟨b.g, fun a p k => (b.j a p k).re⟩

abbrev Charge (R : Reel i.y) (b : Bat i) (z : Slip) (venue : Field) :=
  b.Charged z venue (R.down 1)

omit [Camera] [Request] [Design] [Forecast] [Zoom] in
theorem number_zero : number 0 = 1 := by simp [number]

omit [Camera] [Request] [Design] [Forecast] [Zoom] in
theorem number_one : number 1 = 1.2 := by norm_num [number]

namespace Charge
variable {b : Bat i} {z : Slip} {venue : Field}
variable (c : Charge R b z venue)
include c

omit [Camera] in
theorem gauge : Gauge i z R venue (number 0) (mission b).g where
  symm := c.g_fit.symm
  real := c.g_fit.real
  width := c.g_fit.joint
  active := number_zero.symm ▸ c.g_test
  close := price_pi_iff.mpr c.g_fit.price
  deck := by
    rintro _ a φ ⟨d, rfl, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩
    · rw [Rotate.Iso.pull_ident]; exact c.g_fit.beat t a
    · exact c.g_fit.shift t a

variable (h : Landing i R)
include h

theorem jet : (h.window u).Reg b.j := by
  have m : (h.window u).free.Reg b.j :=
    h.free_of_active (c.j_lifts.mono (fun _ k => ⟨trivial, h.track k.2⟩)) (by
      intro j a g w st
      obtain ⟨_, t, k⟩ :=
        (h.flight.nested (number_bounds u).1).probe ⟨j, rfl⟩ w
      exact c.j_arc t k (fun _ d => h.track (st d)))
  refine ⟨m.lifts, m.hol, ?_⟩
  intro a a' v t p hp
  have p1 := h.track hp
  have p2 := h.track ((h.deck_zone t).mpr hp)
  obtain ⟨φ, ⟨d, rfl, s⟩, g⟩ := h.spin t
  rcases s with ⟨k, rfl⟩|⟨k, rfl⟩
  · rw [c.j_beat p1 k]
    exact c.j_deck p2 p1 ((g.pos p1.1).trans (Rotate.Iso.pos_ident _)) _
  · exact (c.j_shift p1 p2 k (g.pos p1.1).symm _).symm

theorem aim : (h.window u).Reg (mission b).aim :=
  .pi fun _ => ((c.jet h).apply _).re

end Charge

end

/-!
# Funding estimates: using the earlier oracle and raw receipts

Some parts of funding the counter do not depend on compiling
particular programs for the ERA. We collect them here.
-/

section

open Therapy ZoomCalc Set Play T.Glide E E.Engine
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-- Crude accuracy relative to the bare operators. -/
abbrev crude (y : Slip) : ℝ := y.f * y.page.v 233.46

/-- Tone fee for optics. -/
abbrev center (y : Slip) : ℝ := y.f * y.page.v 223

/-- Legacy rate context. -/
structure Tariff (i : Issue) (z : Slip) (r : Oracle) : Prop
    extends Campaign.Legacy i z r where
  rates : RangeOK i.y z
  distance_base : r.base ≤ Therapy.distance z
  absorb : center i.y ≤ Therapy.distance z - 10000*r.w
  cheap : 100*r.w ≤ buffer i.y
  capacity : 10000*buffer i.y ≤ Therapy.distance z
  crude : center i.y ≤ Grade.crude i.y
  scan : hall i ⊆ {x | Campaign.halo i x}

variable {i : Issue} {z : Slip} {r : Oracle}

theorem tariff (pages : i.y.page.Next z.page) (rate : z.x = i.y.f)
    (h : Campaign.Legacy i z r)
    (scan : hall i ⊆ {x | Campaign.halo i x}) : Tariff i z r where
  toLegacy := h
  rates := rangeOK _ _ pages rate
  distance_base := by rw [h.base]; xpay i.y.pos [pages, rate]
  absorb := by rw [h.width]; xpay i.y.pos [pages, rate]
  cheap := by rw [h.width]; xpay i.y.pos []
  capacity := by xpay i.y.pos [pages, rate]
  crude := by xpay i.y.pos []
  scan := scan

theorem fee_center (y : Slip) : vacuumFee y ≤ center y := by xpay y.pos []

theorem fee_ingress (y : Slip) : vacuumFee y ≤ ingress y := by xpay y.pos []

theorem whistle (y : Slip) : Ark.pay y ≤ center y := by xpay y.pos []

/-! ## Bare estimates -/

variable {R : Reel i.y} {g : Field} {s : ℝ}

namespace Tariff

variable (t : Tariff i z r)
include t

theorem plain {p} (hp : Ark.Plain i.y p) (x) : (x, p) ∈ r.Ω := by
  rw [t.aperture]; exact hp

theorem nominal (a) (x) (hx : x ∈ hall i) :
    r.venue a x = Studio.reference i.ann a x :=
  Matrix.ext (t.venue_exact a x (t.scan hx))

theorem lambda_price : Price (-r.w) (i.h.lam : KC) := t.lambda ▸ t.valid.lambda

variable [RawTheory]
variable (h : Gauge i z R r.venue s g)

include h

omit [RawTheory] in
theorem regular : UniformZ r.w (Function.uncurry g) := t.width.symm ▸ h.width

theorem ready (a l) : r.Ready l a (g a) where
  symm := h.symm _
  width := (t.regular h).freeze a
  price := (h.close.apply a).mono <| le_trans (by
    cases l
    · exact t.valid.large
    all_goals exact le_rfl) t.distance_base

omit h in
theorem venue_ready (a) : r.Ready .bare a (r.venue a) where
  symm := t.venue_symm _
  width := ⟨(t.venue_width.freeze a).lifts, fun x => (t.valid.patch a x).hol⟩
  price := by simp

theorem patch (a x) : Raw.Patch r.w (g a) x := by
  let u := t.ready h a .bare
  rw [← add_sub_cancel (r.venue a) (g a)]
  refine Raw.patch_add (t.valid.patch a x)
    ((u.width.sub (t.venue_ready a).width).hol x)
    (fun y _ => (h.symm a y).sub (t.venue_symm a y))
    (fun y _ => u.price.apply y) ?_
  change _ < 10^6*r.w; linarith only [t.valid.pos]

theorem E_venue (a x) :
    Price (center i.y) (Raw.E i.h.lam (g a) x - Raw.E i.h.lam (r.venue a) x) :=
  (Raw.E_sub (t.patch h a x) (t.valid.patch a x) t.lambda_price
    (fun y _ => (h.close.apply a).apply y)).mono t.absorb

omit h t [Request] [Design] [Forecast] [RawTheory] in
theorem neg {f x} (patch : Raw.Patch r.w f x) : (f x).det.re < 0 := by
  simpa using patch.pos

omit h t [Request] [Design] [Forecast] [RawTheory] in
private theorem det_ne {m : KM} (neg : m.det.re < 0) : m.det ≠ 0 :=
  fun e => (by simp [e] at neg)

omit h t in
private theorem status_aux (F : Field)
    (ready : ∀ a, r.Ready .bare a (F a)) (patch : ∀ a x, Raw.Patch r.w (F a) x) :
    (arena i R).Status F where
  neg _ _ _ := neg (patch _ _)
  ok a _ _ :=
    ⟨fun j k => ⟨_, (uniform_matrix.mp (ready a).width j k).hol _⟩,
      .of_forall (ready a).symm, det_ne (neg (patch _ _))⟩

theorem status : (arena i R).Status g :=
  status_aux _ (fun a => t.ready h a _) (t.patch h)

omit h in
theorem venue_status : (arena i R).Status r.venue :=
  status_aux _ t.venue_ready t.valid.patch

omit [RawTheory] in
theorem close :
    Paid (arena i R).zone (10000*buffer i.y)
      ((arena i R).atPt (g-r.venue)) := by
  exact fun _ _ _ => ((h.close.apply _).apply _).mono t.capacity

omit t h [RawTheory] [Request] [Design] [Forecast] in
theorem form (g : Fr) (p : K4) :
    Score.form (dye g)⁻¹ p = (quadForm g p : KC) := by
  let c := algebraMap K KC
  have cast : (dye g)⁻¹ = c.mapMatrix g⁻¹ := by
    change (c.mapMatrix g)⁻¹ = _
    rw [Matrix.inv_def, Matrix.inv_def g, ← c.map_det, ← c.map_adjugate]
    apply Matrix.ext; intro i j
    change Ring.inverse (c g.det) * c _ = c (_ * _)
    simp [Ring.inverse_eq_inv']
  rw [cast]
  change _ = c (quadForm g p)
  simp only [Score.form, quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change c _ * c _ * c _ = _
  ring

theorem Q_lip {g' q} (h' : Gauge i z R r.venue s g') (d : Price q (g-g')) (a) :
    Raw.PriceOn r.Ω (q-buffer i.y) (Score.Q (g a) - Score.Q (g' a)) :=
  fun w hw => (t.valid.lip_Q (t.ready h a _) (t.ready h' a _) (d.apply a) w hw).mono
    (by linarith only [t.cheap])

theorem Q_venue {p} (hp : Ark.Plain i.y p) (a) {x} (hx : x ∈ hall i) :
    Price (center i.y) (Score.Q (g a) (x, p) - (quadForm (i.ann.gCart x) p : KC)) := by
  have d := (t.valid.lip_Q (t.ready h a _) (t.venue_ready a) (h.close.apply a)
    (x, p) (t.plain hp _)).mono (show center i.y ≤ _ from by
      linarith only [t.absorb, t.valid.pos])
  rw [Pi.sub_apply, Score.Q, Score.Q, t.nominal a x hx] at d
  rw [← form]; exact d

/-- Given the crude optical estimate on a scan, tone for taking readings. -/
theorem tone [Geo.Camera] {w} (l : Layout i R w) (a)
    {J : OH} (d : Raw.PriceOn r.Ω (Grade.crude i.y) (J - Score.Q (g a)))
    {p} (hp : p ∈ (arena i R).zone) :
    Ark.Tone i.y i.ann p (fun q => J (i.ann.pocketChart p, q)) (center i.y) := by
  intro v hv
  have venue := t.Q_venue h hv a (l.sees hp)
  have k := ((d _ (t.plain hv ((arena i R).b.pocketChart p))).mono t.crude).add venue
  rw [Pi.sub_apply, sub_add_sub_cancel] at k
  exact k

/-- Venue vacuum fee from entrance. -/
theorem vacuum {F : Field}
    (d : Price (Grade.crude i.y) (F - (fun a => Raw.E i.h.lam (g a))))
    (start : Paid (hall i) (ingress i.y) F) :
    Paid (hall i) (vacuumFee i.y) (fun a => Raw.E i.h.lam (r.venue a)) := by
  intro a x hx
  have left := ((d.apply a).apply x).mono t.crude
  have fee := left.add (t.E_venue h a x)
  rw [Pi.sub_apply, Pi.sub_apply, sub_add_sub_cancel] at fee
  simpa using ((start a x hx).mono (fee_ingress i.y)).sub (fee.mono (fee_center i.y))

end Tariff

theorem Therapy.Fit.receives {u} (h : Fit i R (number u) g) :
    (arena i R).Receives (pace i) u g where
  lifts := h.width.lifts.mono (subset_univ _)
  probe _ _ _ p _ := h.active ⟨_, rfl⟩ p
  move a c φ d x _ := by
    rw [h.deck d, Rotate.Iso.pull, Rotate.Iso.mat_unmat]
  color a x _ := Matrix.ext (h.real a x)
  symm a x _ := h.symm a x

theorem Therapy.Fit.quality [RawTheory] (h : Fit i R s g) :
    (arena i R).Quality g where
  symm a _ _ := .of_forall (h.symm a)
  nice a _ _ j k := ⟨_, (uniform_matrix.mp (h.width.freeze a) j k).hol _⟩

/-!
## Using a receipt

Keep the recovery payment possibly smaller than the receipt-world
earning limit (for our use with the previous layer's recovery).
Matches, on the other hand, are used on a localized view and for
the full limit there.
-/

open Raw

section
omit [Request] [Design] [Forecast]

variable {ι : Type} [Finite ι]

def Stamp (q : Score.Receipt ι) (W : Score.World) (l : Layer) : Layer :=
  more (q.step W) (fun _ => l)

namespace Stamp

variable [RawTheory]
variable {W : Score.World} {l : Layer} {q q' : Score.Receipt ι} {U : Set K4}

theorem recover (ok : W.OK) (clean : q.Clean W U)
    {e} (he : e ≤ W.e) (prev : l.Rec U e W.gain) :
    (Stamp q W l).Rec U e W.gain :=
  Raw.rec_more ((clean.recovers ok).weaken he le_rfl ok.lt) (fun _ => prev)

theorem motion (m : q.Match q' W U)
    (lip : l.Lip l W.Λ U W.e W.gain)
    (light : l.Light l U W.Ω Score.Q W.e W.gain) :
    (Stamp q W l).Lip (Stamp q' W l) W.Λ U W.e W.gain ∧
    (Stamp q W l).Light (Stamp q' W l) U W.Ω Score.Q W.e W.gain :=
  ⟨Raw.lip_more m.vac (fun _ => lip), Raw.light_more m.opt (fun _ => light) m.vac (fun _ => lip)⟩

theorem weaken {V} (k : W.Refines V) : Stamp q W l ≤ Stamp q V l := by
  rintro _ _ _ ⟨_, _, _, h⟩
  exact ⟨_, _, _, {h with vac := h.vac.weaken k, opt := h.opt.weaken k}⟩

end Stamp

end

/-- Price availability. -/
structure Reserve (i : Issue) (z : Slip) (W : Score.World) : Prop where
  pay : ceiling z + 5000*buffer i.y ≤ W.e
  gain : 5000*buffer i.y ≤ W.gain
  lambda : W.Λ = i.h.lam

structure Coverage (i : Issue) (z : Slip) (W : Score.World)
    {ι : Type} [Finite ι] (l : Layer) (U : Set K4) (j k : Score.Receipt ι) : Prop
    extends Reserve i z W where
  view {p} : Ark.Plain i.y p → ∀ x ∈ U, (x, p) ∈ W.Ω
  lip : l.Lip l W.Λ U W.e W.gain
  light : l.Light l U W.Ω Score.Q W.e W.gain
  agreement : j.Match k W U

variable {u : Play.Beat} {w : ℝ}

theorem Layout.watch_iff [Geo.Camera] (h : Layout i R w) {p}
    (hp : p ∈ (arena i R).zone) :
    i.ann.pocketChart p ∈ watch i u ↔ p ∈ (arena i R).watch u := by
  constructor
  · intro k
    exact ⟨hp, by rw [← h.level_eq hp]; exact k.2⟩
  · intro k
    exact ⟨h.sees hp, by rw [h.level_eq hp]; exact k.2⟩

theorem buffer_nonneg (y : Slip) : 0 ≤ buffer y := by xpay y.pos []

theorem RangeOK.high {y} (_ : RangeOK y z) :
    Grade.high z.year + 5000*buffer y ≤ ceiling z := by
  rename_i t
  have b : 10000*buffer y ≤ media y := t.ok.b
  unfold Grade.high ceiling
  linarith only [b, t.cost, buffer_nonneg y]

variable [RawTheory] {W : Score.World} {ι : Type} [Finite ι]
variable {l : Layer} {j k : Score.Receipt ι}
variable {f f' e e' : Ext.MF} {H H' : OH}

/-- Recovery payment at one sky. -/
theorem Layout.restore [Geo.Camera] (h : Layout i R w) (t : RangeOK i.y z)
    (stamp : Stamp j W l f e H)
    (ok : W.OK) (res : Reserve i z W)
    (clean : j.Clean W (watch i u))
    (recovers : l.Rec (watch i u) (ceiling z) W.gain)
    {q} (hq : q ≤ high z.year)
    (small : PriceOn ((arena i R).watch u) (q-buffer i.y) (e ∘ i.ann.pocketChart)) :
    PriceOn ((arena i R).watch u) (q+3000*buffer i.y)
      (Raw.div f e ∘ i.ann.pocketChart) := by
  have fee : ceiling z ≤ W.e := by linarith only [buffer_nonneg i.y, res.pay]
  have m : PriceOn (watch i u) (q-buffer i.y) e := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := h.represent hx.1
    exact small p ((h.watch_iff hp).mp hx)
  intro p hp
  refine (Stamp.recover ok clean fee recovers stamp m _ ((h.watch_iff hp.1).mpr hp)).mono ?_
  exact le_min (by linarith only [hq, t.high, buffer_nonneg i.y])
    (by linarith only [res.gain, buffer_nonneg i.y])

namespace Coverage

variable {U : Set K4}
variable (c : Coverage i z W l U j k)
include c

theorem earnings (m : Stamp j W l f e H) (n : Stamp k W l f' e' H')
    {q} (hq : q ≤ ceiling z) (p : PriceOn U q (f-f')) :
    PriceOn U (q+5000*buffer i.y)
      (e-e' - (Raw.E i.h.lam f - Raw.E i.h.lam f')) ∧
    PriceOn W.Ω (q+5000*buffer i.y) (H-H' - (Score.Q f - Score.Q f')) := by
  obtain ⟨lip, light⟩ := Stamp.motion c.agreement c.lip c.light
  have fee : q+5000*buffer i.y ≤ min W.e (q+W.gain) :=
    le_min (by linarith only [hq, c.pay]) (by linarith only [c.gain])
  rw [sub_sub_sub_comm, sub_sub_sub_comm H, ← c.lambda]
  exact ⟨fun x hx => (lip m n p x hx).mono fee, fun v hv => (light m n p v hv).mono fee⟩

variable {g' : Field} {a : Sky}
variable (t : Tariff i z r)
variable (b : Gauge i z R r.venue s g) (b' : Gauge i z R r.venue s g')
variable (m : Stamp j W l (g a) e H) (n : Stamp k W l (g' a) e' H')
include t b b' m n

theorem through {q} (hq : q ≤ ceiling z) (d : Price q (g-g')) :
    PriceOn U (q+5000*buffer i.y)
      (e-e' - (Raw.E i.h.lam (g a) - Raw.E i.h.lam (g' a))) ∧
    ∀ x ∈ U, ∀ p, Ark.Plain i.y p → Price (q-buffer i.y) ((H-H') (x, p)) := by
  obtain ⟨l, h⟩ := c.earnings m n hq (fun x _ => (d.apply a).apply x)
  refine ⟨l, fun x hx p hp => ?_⟩
  have fee : q-buffer i.y ≤ q+5000*buffer i.y := by linarith only [buffer_nonneg i.y]
  simpa using ((h _ (c.view hp x hx)).mono fee).add (t.Q_lip b b' d a _ (t.plain hp x))

theorem leak (wide : ∀ x ∈ U, disc r.w x ⊆ U) (eqn : EqOn (g a) (g' a) U) :
    PriceOn U (ceiling z) (e-e') ∧
    ∀ x ∈ U, ∀ p, Ark.Plain i.y p → Price (ceiling z) ((H-H') (x, p)) := by
  have zero {q} : PriceOn U q (g a - g' a) :=
    fun x hx => by simp [eqn hx]
  obtain ⟨l, h⟩ := c.earnings m n le_rfl zero
  have fee : ceiling z ≤ ceiling z + 5000*buffer i.y := by linarith only [buffer_nonneg i.y]
  constructor
  · intro x hx
    have d (q) : PriceOn (disc r.w x) q (g a - g' a) :=
      fun y hy => zero y (wide x hx hy)
    have quiet := Raw.E_sub (t.patch b a x) (t.patch b' a x) t.lambda_price
      (d (ceiling z + 10000*r.w))
    rw [add_sub_cancel_right] at quiet
    simpa using ((l x hx).mono fee).add quiet
  · intro x hx p hp
    simpa [Score.Q, eqn hx] using (h _ (c.view hp x hx)).mono fee

end Coverage

/-! ## Bare exchange through scalar extension -/

omit [RawTheory]

theorem exchange [F.PouchTheory] [Cal.ZoomTheory] {y : Slip} {s : Studio y} {D}
    (h : s.Ready D w) : Studio.Swap h := by
  have nice {g : Grade.MF} {p} (k : HolAt g p) : Cal.niceM g p := by
    obtain ⟨w, m⟩ := k
    exact fun i j => ⟨w, fun _ e f => (m e f).entry i j⟩
  apply h.swap
  · intro Λ g p reg neg
    exact Plain.E_map Λ reg neg
  · intro g f p gnice fnice _
    funext i
    exact (EE.Spot.scalarMap_algebraMap K KC).divDen_map (nice gnice) (nice fnice) i

end

/-!
## Filling the clinic

Now assume the era supplies official receipts for the clinic's
runs and certain additional guarantees, including:

* the receipts clear on the recovery floors, and the previous layer
  recovers well there;
* for two acceptable runs, agreeing on the marker throughout the cold
  region (respectively, globally), their receipts match on that region
  (respectively, globally);
* accuracy and regularity for reading optics.

We establish funding. The vacuum fee is based solely on the entrance
agreement and raw estimates. The optical measurements are throughout
compared in reals; for the actual agreement on exit we need their
reality. The full run density (not only the mean) should also meet
the target. Thus we recover one last time.
-/

namespace Clinic

open Therapy ZoomCalc Set Play T.Glide Campaign Geo E E.Engine Raw

variable [Request] [Design] [Forecast] [Zoom] [E.Size]

variable {i : Issue} (o : Clinic i) (z : Slip) (R : Reel i.y)

abbrev goal (z : Slip) := 9.67*z.year.P 2

abbrev entry (b : Bat i) : File i.y := (b.g, 0)

structure Offered (b : Bat i) : Prop extends Charge R b z o.venue where
  light : b.Light z (o.out (entry b)).eff (o.measure (entry b))

variable [Camera] (h : Landing i R)

structure Vault (i : Issue) where
  radio : Oracle
  world : Score.World
  layer : Sky → Raw.Layer
  bill : File i.y → Sky → Score.Receipt (Keys i.y)

abbrev Passes (v : Vault i) (x : File i.y) (a : Sky) :=
  let O := o.out x
  Raw.Pass ((v.bill x a).step v.world) (fun _ => v.layer a) (x.1 a) (O.eff a) (O.J a) (O.y a) (O.F a) (O.H a)

abbrev PocketComparison (x y : File i.y) (a p q) :=
  ∀ k, Price (q-media i.y) (o.measure x a p k-o.measure y a p k) ∧
    Price (q+100*media i.y)
      (o.measure x a p k-o.measure y a p k - shot i ((o.out x).J - (o.out y).J) a p k)

structure ClearView : Prop where
  focus {u x} : o.Patient z R (number u) x → (h.window u).Reg (o.measure x)
  real {u x} : o.Patient z R (number u) x → ∀ a, ∀ p ∈ (arena i R).zone, ∀ k,
    star (o.measure x a p k) = o.measure x a p k
  compare {u x y} : o.Patient z R (number u) x → o.Patient z R (number u) y →
    ∀ a, ∀ p ∈ (arena i R).zone, ∀ {q},
      (∀ v, Ark.Plain i.y v → Price q (((o.out x).J - (o.out y).J) a (i.ann.pocketChart p, v))) →
      o.PocketComparison x y a p q

/-- Guarantees for the receipt layer and density. -/
structure Backing (v : Vault i) : Prop
    extends o.Permits, Tariff i z v.radio where
  reserve : Reserve i z v.world
  same : o.venue = v.radio.venue
  loss : Price (-(Studio.fee i.y)) ((arena i R).cosm i.h.lam)
  ok : v.world.OK
  tolerates : goal z ≤ ceiling z - v.world.w
  width_room : Wx.tiny i.y ≤ v.radio.w
  recovers (u a) : (v.layer a).Rec (watch i u) (ceiling z) v.world.gain
  passes {u x} : o.Patient z R (number u) x → ∀ a, o.Passes v x a
  fit {u x} : o.Patient z R (number u) x → Fit i R (number u) (o.out x).eff
  accurate {u x} : o.Patient z R (number u) x →
    Price (Grade.crude i.y) ((o.out x).eff - (fun a => Raw.E i.h.lam (x.1 a)))
  clean {u x} : o.Patient z R (number u) x → ∀ a, (v.bill x a).Clean v.world (watch i u)
  covered {u x y} : o.Patient z R (number u) x → o.Patient z R (number u) y →
    ∀ {U}, (U = univ ∨ U = cool i R u) →
      (∀ a θ, ∀ p ∈ U, x.2 a (θ, p) = y.2 a (θ, p)) →
      ∀ a, ∃ W, v.world.Refines W ∧ Coverage i z W (v.layer a) U (v.bill x a) (v.bill y a)

variable {o z R}
variable {x y : File i.y} {u : Play.Beat} {v : Vault i} {b : Bat i}

omit [Camera] in
theorem lamp_price {a p q}
    (g : Price q (o.measure x a p - b.j a p)) :
    Price q (o.report (mission b) x a p) :=
  price_pi_iff.mpr fun k => by simpa [report, mission] using (g.apply k).re

omit [Request] [Design] [Forecast] [Camera] [E.Size] in
private theorem castback {x : KC} (e : star x = x) : (x.re : KC) = x := by
  ext
  · simp
  · have g := congrArg KC.im e
    simp at g ⊢
    linarith only [g]

variable (e : o.Offered z R b) (back : o.Backing z R v)
variable {h} (view : o.ClearView z R h)

namespace ClearView

include e view

theorem cast (px : o.Patient z R (number u) x) {p} (hp : p ∈ (arena i R).zone) (a k) :
    (o.report (mission b) x a p k : KC) = o.measure x a p k - b.j a p k := by
  simp only [report, KC.ofK_sub, castback (view.real px a p hp k),
    castback (e.j_real (h.track hp) a k)]

theorem lens
    (px : o.Patient z R (number u) x) (py : o.Patient z R (number u) y)
    {q} (d : PlainPaid i q ((o.out x).J - (o.out y).J)) :
    o.Lens R (mission b) q x y where
  price a p hp := price_pi_iff.mpr fun k => by
    simpa [report] using
      (view.compare px py a p hp (d a _ (h.sees hp)) k).1.re
  linear a p hp k := by
    simp only [Pi.sub_apply, KC.ofK_sub,
      view.cast e px hp, view.cast e py hp, sub_sub_sub_cancel_right]
    exact (view.compare px py a p hp (d a _ (h.sees hp)) k).2

end ClearView

namespace Backing

include back

section
omit [Camera]

theorem pledge (p : o.Patient z R (number u) x) :
    Gauge i z R v.radio.venue (number u) x.1 :=
  back.same ▸ p.gauge

theorem stamp (p : o.Patient z R (number u) x) (a) :
    Stamp (v.bill x a) v.world (v.layer a) (x.1 a) ((o.out x).eff a) ((o.out x).J a) :=
  ⟨_, _, _, back.passes p a⟩

theorem local_lip [RawTheory] (px : o.Patient z R (number u) x)
    (py : o.Patient z R (number u) y)
    (eq : x.2 = y.2) {q} (hq : q ≤ ceiling z) (d : Price q (x.1-y.1)) (a) (p) :
    Price (q + 5000*buffer i.y)
      (((o.out x).eff - (o.out y).eff -
        (Studio.vacuum i.h.lam x.1 - Studio.vacuum i.h.lam y.1)) a p) ∧
    ∀ v, Ark.Plain i.y v →
      Price (q-buffer i.y) (((o.out x).J - (o.out y).J) a (p, v)) := by
  obtain ⟨_, r, c⟩ := back.covered px py (.inl rfl) (by intros; rw [eq]) a
  obtain ⟨m, n⟩ := c.through back.toTariff (back.pledge px) (back.pledge py)
    (Stamp.weaken r _ _ _ (back.stamp px a)) (Stamp.weaken r _ _ _ (back.stamp py a)) hq d
  exact ⟨m p trivial, n p trivial⟩

end

include e
variable (h)
include h

theorem first (u : Play.Beat) : o.Live z R (mission b) u (entry b) :=
  Live.mono h.layout back.toPermits (show 0 ≤ u from u.property.1)
    (Live.entry back.toPermits (Charge.gauge e.toCharged))

variable [RawTheory]

theorem leak (s : o.Live z R (mission b) u x)
    {p} (m : p ∈ cool i R u) (a) :
    Price (ceiling z) ((o.out x).eff a p - (o.out (entry b)).eff a p) ∧
    ∀ v, Ark.Plain i.y v →
      Price (ceiling z) (((o.out x).J - (o.out (entry b)).J) a (p, v)) := by
  have t := back.first h e u
  obtain ⟨_, r, c⟩ := back.covered s.toPatient t.toPatient (.inr rfl)
    (fun _ _ _ m => by_contra fun n => no_heat m (s.support n)) a
  obtain ⟨f, j⟩ := c.leak back.toTariff (back.pledge s.toPatient) (back.pledge t.toPatient)
    (Stamp.weaken r _ _ _ (back.stamp s.toPatient a))
    (Stamp.weaken r _ _ _ (back.stamp t.toPatient a))
    (fun _ m _ d => h.cool_disc m (High.mono d back.width_room))
    (fun _ m => by_contra fun n => no_heat m (s.edit n))
  exact ⟨f p m, j p m⟩

variable {h}
include view

theorem cold (s : o.Live z R (mission b) u x)
    {p} (hp : p ∈ (arena i R).zone) (n : p ∉ (arena i R).hot u) (a) :
    Price (high z.year + 3000*buffer i.y) ((o.out x).eff a (i.ann.pocketChart p)) ∧
    Price (high z.year) (o.report (mission b) x a p) := by
  have r := back.rates
  have optical : high z.year ≤ ceiling z - media i.y := by
    unfold high ceiling
    have ok : 10000*buffer i.y ≤ media i.y := r.ok.b
    linarith only [ok, r.cost, buffer_nonneg i.y]
  have full : ceiling z ≤ 9.9*z.year.P 2 := by
    unfold ceiling
    have ok : 10000*buffer i.y ≤ media i.y := r.ok.b
    linarith only [ok, r.cost, buffer_nonneg i.y]
  have physical : high z.year + 3000*buffer i.y ≤ ceiling z := by
    linarith only [r.high, buffer_nonneg i.y]
  have highle : high z.year ≤ ceiling z := by
    linarith only [physical, buffer_nonneg i.y]
  obtain ⟨f, j⟩ := back.leak h e s (h.cold hp n) a
  have m := h.hold hp n
  constructor
  · simpa using (f.add ((e.light.hold.vac a m).mono full)).mono physical
  refine lamp_price (price_pi_iff.mpr fun k => ?_)
  have l := (view.compare s.toPatient (back.first h e u).toPatient a p hp j k).1.mono optical
  simpa using l.add
    (((e.light.hold.optic a (h.band hp) m).apply k).mono (highle.trans full))

theorem credit (s : o.Live z R (mission b) u x) :
    (o.counter z R (mission b)).Credit h.toReady (stake i z) u x where
  metric := s.gauge.receives
  close := by
    change Paid _ _ ((arena i R).atPt (x.1 - o.venue))
    rw [back.same]
    exact back.close (back.pledge s.toPatient)
  good := back.status (back.pledge s.toPatient)
  residual := (back.fit s.toPatient).receives
  quality := (back.fit s.toPatient).quality
  focus := (Window.Reg.pi (fun _ => ((view.focus s.toPatient).apply _).re)).sub
    (Charge.aim e.toCharged h)
  recovers q hq small a _ m :=
    h.layout.restore back.rates (back.stamp s.toPatient a) back.ok back.reserve
      (back.clean s.toPatient a) (back.recovers u a) hq.2 (small a) _ m
  cold a _ k := (back.cold e view s k.1.1 k.2 a).1
  cold_light a _ k := (back.cold e view s k.1.1 k.2 a).2

theorem funded :
    o.Funded z R (mission b) h.layout where
  toPermits := back.toPermits
  fee_paid := by
    rw [back.same]
    have m := (back.first h e 0).toPatient
    exact back.vacuum (back.pledge m) (back.accurate m)
      (fun a _ g => e.light.main.vac a (incoming g))
  lambda := back.loss
  nominal := by rw [back.same]; exact back.nominal
  venue := by rw [back.same]; exact back.venue_status
  credit := back.credit e view
  lip px py eq hq d :=
    ⟨fun a p _ => (back.local_lip px.toPatient py.toPatient eq hq d a p).1,
      fun a p _ => (back.local_lip px.toPatient py.toPatient eq hq d a p).2⟩
  lens px py := view.lens e px.toPatient py.toPatient

/-- Obtaining fuel and meeting the extended target at full roof. -/
theorem succeeds [Cal.ZoomTheory] [F.PouchTheory] [ArcTheory] [TransferTheory]
    [FilterTheory] [ElemTheory] [Locate] [StaffTheory] [PocketTheory] [Room.Radial.Theory]
    [IntegrationTheory] [GenericAPI.BoundTheory]
    (th : Therapy o z R) :
    ∃ x, o.Live z R (mission b) 1 x ∧
      (∀ a, Above (watch i 1) (goal z) ((o.out x).F a)) ∧
      (∀ a, ∀ p ∈ i.ann.pocketBand, i.ann.pocketChart p ∈ watch i 1 →
        Price (goal z) (o.measure x a p - b.j a p)) := by
  obtain ⟨x, s, f, j⟩ := (back.funded e view).reach back.rates th (exchange _)
    (Charge.gauge e.toCharged)
    (fun a _ m => e.light.main.vac a (incoming (h.sees m.1)))
    (fun a _ m => lamp_price (e.light.main.optic a (h.band m.1) (incoming (h.sees m.1))))
  refine ⟨x, s, fun a => ?_, fun a p hp m => ?_⟩
  · have low : ceiling z ≤ v.world.e := by
      linarith only [back.reserve.pay, buffer_nonneg i.y]
    have prev := ((back.clean s.toPatient a).recovers back.ok).weaken low le_rfl back.ok.lt
    have d : PriceOn (watch i 1) (goal z) ((o.out x).eff a) := by
      intro _ m
      obtain ⟨p, hp, rfl⟩ := h.represent m.1
      exact f a p ((h.layout.watch_iff hp).mp m)
    have r := Raw.Pass.price_A (back.passes s.toPatient a) prev
      (fun _ => back.recovers 1 a) d
    rwa [min_eq_left back.tolerates] at r

  · have zone := (h.scan_iff hp).mp m.1
    refine price_pi_iff.mpr fun k => ?_
    rw [Pi.sub_apply, ← view.cast e s.toPatient zone]
    exact ((j a p ((h.layout.watch_iff zone).mp m)).apply k).ofK

end Backing
end Clinic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
