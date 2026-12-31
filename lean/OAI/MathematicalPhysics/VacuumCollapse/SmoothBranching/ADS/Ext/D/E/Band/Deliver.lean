module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Wheel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Delivery at the start of axial acquisition

ADS dann. What the incoming records already earn on E apertures.
In particular for the first choke we need certain through-axial
prices. To track this, we can compare solves at the bat's
warm soft metric and with reserve waves. We can even withdraw a
reserved date 0 cohort without disturbing this comparison in price.
See `Thaw`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine Campaign

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! ## Depth geometry -/

def hatch (b : Book) : Set K4 :=
  {X | Fuzzy (-(2 * b.dial.Hdiam)) (b.ann.level X) ∧
    Fuzzy (b.ann.level X) (9 * b.dial.W) ∧ b.dial.Admit b.ann 620 X}

/-- Toward the exterior of our aperture, with a lower trip door. -/
def side (b : Book) : Set K4 :=
  {X | X ∈ zone b ∧ ¬ b.dial.Admit b.ann 790 X}

theorem zone_field {X} (hx : X ∈ zone b) :
    b.ann.level X ∈ G.Wx.field b.yr := by
  change Fuzzy |b.ann.level X| (2.5*b.dial.Hdiam)
  rw [abs_of_pos (zone_bounds hx).1]
  exact hx.2.1.trans_right (mul_le_mul_of_nonneg_right (by norm_num) b.yr.nextScale.Hdiam_pos.le)

variable {x y : K}

private theorem large_W (b : Book) (r : ℝ) (hr : 0 < r) :
    ExactPrice (largeCost b) (K.real r * b.dial.W) ∧ 0 < K.real r * b.dial.W := by
  have pos : 0 < K.real r := map_zero K.real ▸ K.real_strictMono hr
  refine ⟨?_, mul_pos pos b.yr.nextScale.W_pos⟩
  simpa only [zero_add] using! (ExactPrice.real hr.ne').mul b.yr.nextScale.W

/-- Even a small positive standard multiple of W is well beyond
our fund. -/
theorem Mark.not_W (h : Mark b x) (r : ℝ) (hr : 0 < r) :
    ¬ Fuzzy (K.real r * b.dial.W) x :=
  fun g => g.low (large_W b r hr).2.le (large_W b r hr).1.low h.earn

private theorem nine (b : Book) :
    ExactPrice (largeCost b) (9*b.dial.W) ∧ 0 < 9*b.dial.W := by
  simpa only [map_ofNat] using large_W b 9 (by norm_num)

private theorem high_depth (hx : Price (2*b.d) x) :
    Fuzzy (-(2*b.dial.Hdiam)) x ∧ Fuzzy x (9*b.dial.W) := by
  have p := hx.high (show largeCost b < 2*b.d by linarith only [d_pos b,large_d b])
  constructor
  · have := p.abs_lt (twice_H b).low
    rw [abs_of_pos (mul_pos (by norm_num : (0:K) < 2) b.yr.nextScale.Hdiam_pos)] at this
    exact .of_le (abs_lt.mp this).1.le
  · have := p.abs_lt (nine b).1.low
    rw [abs_of_pos (nine b).2] at this
    exact .of_le (abs_lt.mp this).2.le

private theorem casework_hatch : casework b ⊆ hatch b :=
  fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.mono b.yr.nextScale.Δ_pos.le (by norm_num)⟩

private theorem hatch_price {X} (hx : X ∈ hatch b) :
    Price (largeCost b) (b.ann.level X) := by
  rcases le_total 0 (b.ann.level X) with i|i
  · exact hx.2.1.price i (nine b).1.price
  · simpa using (hx.1.neg.price (neg_nonneg.mpr i) (twice_H b).neg.neg.price).neg

private theorem nine_trip (b : Book) : Fuzzy (1e-25*b.dial.Ldiam) (9*b.dial.W) :=
  (trip_floor b).trans (high_depth (floor_mark b).cost.price).2

private theorem hatch_closed : Closed b .full (hatch b)ᶜ := by
  intro x y hx t hy
  refine hx ⟨?_, ?_, (t.ap (by norm_num) (by norm_num)).mpr hy.2.2⟩
  · exact (t.start_full.trans_left (neg_le_abs _)).neg |>.trans_right (by simp)
  · rcases le_total (b.ann.level x) (9*b.dial.W) with j|j
    · exact .of_le j
    · exact (t.before ((nine_trip b).trans_right j)).trans hy.2.1

private theorem side_closed : Closed b .full (side b) :=
  zone_closed.inter (Closed.not_admit (by norm_num) (by norm_num))

namespace Shelter
variable {a : Atlas b} (h : Shelter a)
include h

theorem jamb_hatch : jamb a ⊆ hatch b := by
  intro x hx
  obtain ⟨lo,hi,ad⟩ := mem_jamb.mp hx
  exact ⟨lo, Fuzzy.trans hi (high_depth h.edge_fund.left.cost.price).2,
    ad.mono b.yr.nextScale.Δ_pos.le (by norm_num)⟩

private theorem hatch_wide : WideZ (hatch b) :=
  ⟨radius b, fun _ hx _ s =>
    ⟨h.lower_width ((twice_H b).neg.low.mono (small_cost b)) hx.1 s,
     h.upper_width ((nine b).1.low.mono (small_cost b)) hx.2.1 s,
     h.admit_of_near (hatch_price hx) hx.2.2 s⟩⟩

private theorem side_wide : WideZ (side b) := by
  refine ⟨radius b, ?_⟩
  intro _ hx _ s
  have g := h.zone_width hx.1 s
  exact ⟨g, fun hy => hx.2 (h.admit_of_near (zone_bounds g).2.1 hy (High.sub_symm s))⟩

end Shelter

/-! ## Pocket slides and charged targets -/

/-- Pocket in the zone. -/
structure Quay (b : Book) (p : K4) : Prop where
  band : p ∈ b.ann.pocketBand
  zone : b.ann.pocketChart p ∈ zone b

namespace Shelter
variable {a : Atlas b} (h : Shelter a) {p : K4}
include h

theorem level (hp : Quay b p) : b.ann.level (b.ann.pocketChart p) = p 2 :=
  Door.level_chart h.regular hp.band

theorem shift (hp : Quay b p) (t z) : Quay b (slide t z p) := by
  have pb : slide t z p ∈ b.ann.pocketBand :=
    (Geo.Peer.of_slide ..).mem hp.band
  refine ⟨pb,?_⟩
  have hp' := hp.zone
  simp only [zone, Set.mem_ofPred_eq, Door.level_chart h.regular pb,
    Dial.admit_pocket h.regular pb]
  simp only [zone, Set.mem_ofPred_eq, h.level hp, Dial.admit_pocket h.regular hp.band] at hp'
  simpa [slide] using hp'

end Shelter

theorem volume_year (i : G.Issue) : (volume i).yr = i.y := rfl

theorem volume_field {i : G.Issue} (x : K) (h : x ∈ G.Wx.field (volume i).yr) :
    x ∈ G.Wx.field i.y :=
  (congrArg (fun y => x ∈ G.Wx.field y) (volume_year i)).mp h

section
variable {i : G.Issue} {bat : Bat i} {z : Slip} {venue down}
variable {a : Atlas (volume i)} (h : Shelter a) (c : bat.Charged z venue down)
variable {p : K4} (hp : Quay (volume i) p)
include h hp

theorem Shelter.track : p ∈ Bat.track i :=
  ⟨hp.band, volume_field _ (h.level hp ▸ zone_field hp.zone)⟩

include c

variable (small : Fuzzy (p 2) (3e-6*i.d.W))
include small

theorem j_still (A : Air) (s : K) : bat.j (A + Pi.single 1 s) p = bat.j A p := by
  let A' := A + Pi.single (1 : Fin 3) s
  have g := c.j_axis (h.track hp) small (A 0) (A' 1) (A 1) (A 2)
  have e : ![A 0,A' 1,A 2] = A' := by
    ext i
    fin_cases i <;> simp [A']
  rwa [e, show ![A 0,A 1,A 2] = A by ext i; fin_cases i <;> rfl] at g

theorem j_still_slide (A : Air) (θ) : bat.j A p = bat.j A (slide 0 θ p) := by
  let s := θ*i.ann.pocketUnit/3
  let r : Sky := Pi.single 1 s
  have er : r.turn = Geo.wheel i.ann 0 θ := by simp [Sky.turn, Geo.wheel, r, s]
  have ec : r.turn.pos (i.ann.pocketChart p) = i.ann.pocketChart (slide 0 θ p) := by
    rw [er]
    exact (Geo.Spring.slide_chart h.regular hp.band 0 θ).symm
  rw [←c.j_shift (h.track hp) (h.track (h.shift hp 0 θ))
    (by simp [r]) ec, add_comm]
  exact (j_still h c hp small A s).symm

end

/-! ## Getting on board -/

variable [E.Size] [Socket] {o : Office b} {z : Slip}

def Seats {b : Book} (Y : Page b) := seat (Function.uncurry (total Y))

abbrev meltCost (b : Book) := b.f * b.page.v 233.52

/-- Estimates from undoing some G changes, and even (for ray tests)
some heater waves. -/
structure Thaw (o : Office b) (Y₀ : Page b) : Prop where
  core (a c θ) {X} : X ∈ fund o.a → Price (meltCost b)
    (Seats Y₀ (a + Pi.single 1 c, θ, X) 0 - Seats Y₀ (a, θ, X) 0)
  exact (a c θ) {X} : X ∈ fund o.a → ¬b.dial.Admit b.ann 790 X →
    Seats Y₀ (a + Pi.single 1 c, θ, X) 0 = Seats Y₀ (a, θ, X) 0
  ray (d) {l : Label b.page} : CartInt l → l.1.Single →
    l.1.point.node.date.val = 0 → Price (meltCost b) (Seats Y₀ d l)

/-- Once the arm has been supplied. -/
structure Boarded {i : G.Issue} (bat : Bat i) (z : Slip) (o : Office (volume i))
    (s : Office.Seed (volume i)) (k : Page (volume i)) : Prop where
  yard : Yard o z
  arm : Arm bat z o s k
  charged : ∃ down, bat.Charged z o.oracle.venue down
  identity : o.Identity s
  ember {e : Age} : Running (volume i) e → e.stage = .cut →
    (o.idle (.active 1.2)).space ≤ (o.hearth e).space

/-! ## Comparing solves -/

omit [Socket] in
theorem Fees.fit (f : Fees o z) : budget b ≤ z.x * z.page.v 225 := by
  rw [f.x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (f.next.le 225)) (f_pos b).le)
  eprice [b.yr.pos]

abbrev joined (b : Book) := b.f * b.page.v 233.74
abbrev thawed (b : Book) := b.f * b.page.v 233.53
abbrev blanked (b : Book) := b.f * b.page.v 233.47

omit [Socket] in
theorem Fees.board (f : Fees o z) :
    budget b ≤ blanked b ∧
    opening b ≤ blanked b - 10^5 * o.oracle.w ∧
    blanked b ≤ thawed b ∧
    thawed b ≤ joined b ∧
    joined b ≤ b.f * b.page.v 234 ∧
    meltCost b ≤ thawed b - 10^5 * o.oracle.w := by
  rw [f.width]
  eprice [b.yr.pos]

abbrev AtCut (o : Office b) := (o.hearth (Age.cut 0))

section Comparing
variable (h : Yard o z)

local notation "hh" => AtCut o
local notation "ff" => o.rig.furnace Ret.full
local notation "Good" => Hearth.Paid hh ff Load.full

namespace Yard
include h

theorem cut_lit : (hh).Lit ff .full :=
  (h.full opening_cut rfl).forge.lit .full

variable [BoilerTheory] {k k' : Page b} {p : ℝ}

theorem stability_plate (g : Good k) (g' : Good k') (s : Price p (k - k')) :
    Price (p - 10^5 * o.oracle.w) (plate o k - plate o k') :=
  ⟨s.1.mono (by linarith only [h.pos]), (h.cut_lit.stability g g' s).y⟩

private theorem cold (g : Good k) : Good (k.1,0) :=
  ⟨g.metric, h.cut_lit.zero_feedback.seed, .zero⟩

private theorem cold_plate (g : Good k) : (plate o (k.1,0)).2 = 0 :=
  h.cut_lit.zero_y (h.cold g) rfl

theorem cash_plate (g : Good k) (s : Price p k.2) :
    Price (p - 10^5 * o.oracle.w) (plate o k).2 := by
  have e : Price p (k - (k.1,0)) :=
    ⟨show Price _ (k.1-k.1) by simp, show Price _ (k.2-0) by simpa⟩
  simpa [h.cold_plate g] using (h.stability_plate g (h.cold g) e).2

theorem total_width (g : Good k) :
    UniformZ o.oracle.w (Function.uncurry (total (plate o k))) :=
  (UniformZ.matrix fun i j => h.cut_lit.full.width (g.metric.1 i j)).add'
    (UniformZ.matrix fun i j => h.cut_lit.full.width ((h.cut_lit.ticket g).graded.y.has i j))

omit [BoilerTheory] in
theorem meet_plate (g : Good k) (g' : Good k') {U} (cl : Closed b .full U) (w : WideZ U)
    (soft : ∀ a, Set.EqOn (k.1 a) (k'.1 a) U) (seed : Same U k.2 k'.2) :
    Same U (plate o k).2 (plate o k').2 := by
  have box := (h.full opening_cut rfl).solve g g'
  intro a θ X hx
  have t := box.parallel (k := 0) cl w (.inl rfl) (soft a) fun θ x hx =>
    by rw [add_zero]; exact seed a θ x hx
  simpa only [add_zero] using! t.y θ X hx

theorem stability_seats [FourierTheory] (g : Good k) (g' : Good k') (s : Price (thawed b) (k-k')) :
    Price (meltCost b) (Seats (plate o k) - Seats (plate o k')) := by
  have t := (h.stability_plate g g' s).mono h.fees.board.2.2.2.2.2
  unfold Seats
  rw [← seat_sub]
  refine price_seat_global ((h.total_width g).sub' (h.total_width g')).lifts ?_
  rintro ⟨a,z⟩
  dsimp only [Function.uncurry, Pi.sub_apply, total, inert, Pi.add_apply]
  rw [add_sub_add_comm]
  exact (t.1 a z.2).add (t.2 a z)

omit [BoilerTheory] in
theorem meet_seats (g : Good k) (g' : Good k') {U} (cl : Closed b .full U) (w : WideZ U)
    (soft : ∀ a, Set.EqOn (k.1 a) (k'.1 a) U) (seed : Same U k.2 k'.2) :
    ∀ a θ, ∀ x ∈ U, Seats (plate o k) (a,θ,x) = Seats (plate o k') (a,θ,x) := by
  intro a θ x hx
  unfold Seats
  rw [seat_slice, seat_slice]
  apply congrArg
  funext z
  dsimp only [slice, Function.uncurry, total, inert, Pi.add_apply]
  exact congrArg₂ (·+·) (soft a hx) (h.meet_plate g g' cl w soft seed _ _ _ hx)

end Yard

end Comparing

section Arrival

variable {i : G.Issue} {bat : Bat i} {o : Office (volume i)} {s : Office.Seed (volume i)}
variable {k : Page (volume i)} (h : Boarded bat z o s k)

namespace Boarded
include h

local notation "b₀" => volume i
local notation "ff" => o.rig.furnace Ret.full

theorem paid {e} (r : Running b₀ e) (t : e.stage = .cut) :
    (o.hearth e).Paid ff .full k := by
  have g := h.arm.paid
  have j := h.ember r t
  exact {
    metric := ⟨fun m n => j _ (g.metric.1 m n), g.metric.2⟩
    wave := ⟨fun m n => j _ (g.wave.has m n), g.wave.mean, g.wave.sliced⟩
    price := g.price
  }

private theorem base : (AtCut o).Paid ff .full k := h.paid opening_cut rfl

/-- Compare against cold metric and against warm. -/
theorem prices :
    Price (budget b₀) (k.1 - o.oracle.venue) ∧
    Price (blanked b₀) k.2 ∧
    Price (joined b₀) (k - (bat.h,s)) := by
  obtain ⟨d,c⟩ := h.charged
  obtain ⟨u,_,v,w,x,_⟩ := h.yard.fees.board
  have j : Price (joined b₀) (k - (bat.g,s)) := h.arm.price
  have p := j.mono (v.trans w)
  refine ⟨(p.1.mono u).sub_trans ?_, ?_, j.sub_trans ?_⟩
  · exact fun a => (c.g_fit.price a).mono h.yard.fees.fit
  · simpa only [sub_add_cancel] using
      (show Price (blanked b₀) (k.2-s) from p.2).add h.identity.price
  · exact ⟨fun a => (c.price a).mono x, show Price _ (s-s) by simp⟩

theorem mount [BoilerTheory] : Mount o z (plate o k) := by
  have v := (h.yard.full opening_cut rfl).solve h.base h.base
  have m := v.moves h.arm.moving.1 h.arm.moving.2
  have r := v.real h.arm.real.1 h.arm.real.2
  refine {
    moves := ⟨h.arm.moving.1, m.y⟩
    real := ⟨h.arm.real.1, r.y⟩
    legal := ?_
    peak := fun a _ => h.arm.vac a
  }
  intro e run cut
  have g := h.paid run cut
  exact ⟨g.metric.1, fun a => (g.metric.2 a).symm, h.prices.1,
    (((h.yard.full run cut).forge.lit .full).ticket g).graded.y,
    (h.yard.cash_plate h.base h.prices.2.1).mono h.yard.fees.board.2.1⟩

private theorem blank_hatch {a θ X} (nz : s a (θ,X) ≠ 0) : X ∈ hatch b₀ :=
  have j := h.identity.spot nz
  ⟨(high_depth j.2).1, (high_depth j.2).2, j.1.mono (b₀).yr.nextScale.Δ_pos.le (by norm_num)⟩

theorem supported [BoilerTheory] : Within (hatch b₀) (plate o k - (bat.g,0)) := by
  have a := h.arm.support.mono casework_hatch
  have seed : Same (hatch b₀)ᶜ k.2 0 := by
    intro v θ x hx
    have e : s v (θ,x) = 0 := by_contra fun nz => hx (h.blank_hatch nz)
    exact (sub_eq_zero.mp (a.2 v (θ,x) hx)).trans e
  have agree := h.yard.meet_plate h.base (h.yard.cold h.base)
    hatch_closed h.yard.shelter.hatch_wide.compl (fun _ _ _ => rfl) seed
  rw [h.yard.cold_plate h.base] at agree
  exact ⟨a.1, fun v z hz => sub_eq_zero.mpr (agree v z.1 z.2 hz)⟩

theorem started [BoilerTheory] {Y e} (valid : Valid o z (plate o k) e Y) :
    Within (hatch b₀) (Y - (bat.g,0)) ∧ Price (opening b₀) (Y.1 - bat.g) := by
  obtain ⟨_,u,v,w,_⟩ := h.yard.fees.board
  have p : opening b₀ ≤ joined b₀ := by linarith only [u,v,w,h.yard.pos]
  exact ⟨(valid.touch.mono h.yard.shelter.jamb_hatch).sub_trans h.supported,
    valid.funds.1.sub_trans (h.arm.price.1.mono p)⟩

/-- The axial comparison for the incoming jet is direct at a
sufficiently shallow pocket. -/
theorem axial {p} (hp : Quay b₀ p) (small : Fuzzy (p 2) (3e-6*i.d.W)) (A : Air) (u : K) :
    Price (peak z) (axis o .full (plate o k) (A + Pi.single 1 u) p -
      axis o .full (plate o k) A p) := by
  obtain ⟨_,c⟩ := h.charged
  intro j
  refine (h.arm.aim _ hp.band hp.zone j).sub_trans ?_
  rw [j_still h.yard.shelter c hp small]
  exact (h.arm.aim A hp.band hp.zone j).sub_symm

private theorem side_match :
    (∀ a, Set.EqOn (k.1 a) (bat.h a) (side b₀)) ∧ Same (side b₀) k.2 s := by
  obtain ⟨_,c⟩ := h.charged
  have a := h.arm.support
  have gap : side b₀ ⊆ (casework b₀)ᶜ :=
    fun _ hx hoc => hx.2 (hoc.2.2.mono (b₀).yr.nextScale.Δ_pos.le (by norm_num))
  refine ⟨fun v x hx => ?_, fun v θ x hx => sub_eq_zero.mp (a.2 v (θ,x) (gap hx))⟩
  have k : k.1 v x = bat.g v x := sub_eq_zero.mp (a.1 v x (gap hx))
  exact k.trans (c.same (.inr ⟨volume_field _ (zone_field hx.1),
    fun hc => hx.2 (hc.mono (b₀).yr.nextScale.Δ_pos.le (by norm_num))⟩) v)

/-- Premises for incoming mode estimates. Two comparison solves:
   * warm, using bat h;
   * warm, but also withdrawing selected cohorts.
-/
structure Simulations (bat : Bat i) (o : Office (volume i)) (s s' : Office.Seed (volume i)) :
    Prop where
  drop : Price (thawed (volume i)) (s - s')
  original : (AtCut o).Paid (o.rig.furnace .full) .full (bat.h,s)
  reduced : (AtCut o).Paid (o.rig.furnace .full) .full (bat.h,s')
  warm (a c θ) {X} : X ∈ fund o.a →
    Seats (plate o (bat.h,s)) (a + Pi.single 1 c, θ, X) 0 =
      Seats (plate o (bat.h,s)) (a, θ, X) 0
  clear (d) {l : Label (volume i).page} : CartInt l → l.1.Single →
    l.1.point.node.date.val = 0 → Seats (plate o (bat.h,s')) d l = 0

theorem thaw [BoilerTheory] [FourierTheory] {s'} (g : Simulations bat o s s') :
    Thaw o (plate o k) := by
  have p := h.prices.2.2.mono h.yard.fees.board.2.2.2.1
  have v (d l) : Price (meltCost b₀)
      (Seats (plate o k) d l - Seats (plate o (bat.h,s)) d l) :=
    h.yard.stability_seats h.base g.original p d l
  constructor
  · intro a c θ X hx
    have v₁ := v (a + Pi.single 1 c, θ, X) 0
    rw [g.warm a c θ hx] at v₁
    exact Price.sub_trans v₁ (Price.sub_symm (v (a,θ,X) 0))
  · intro a c θ X hx ha
    have hX : X ∈ side b₀ := ⟨h.yard.shelter.fund_zone hx, ha⟩
    have w := h.yard.meet_seats h.base g.original side_closed h.yard.shelter.side_wide
      h.side_match.1 h.side_match.2
    rw [w _ _ _ hX, w _ _ _ hX]
    exact g.warm a c θ hx
  intro d l hl hs hd
  have p' : Price (thawed b₀) (k - (bat.h,s')) :=
    p.sub_trans ⟨show Price _ (bat.h - bat.h) by simp, g.drop⟩
  simpa [g.clear d hl hs hd] using h.yard.stability_seats h.base g.reduced p' d l

end Boarded
end Arrival

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
