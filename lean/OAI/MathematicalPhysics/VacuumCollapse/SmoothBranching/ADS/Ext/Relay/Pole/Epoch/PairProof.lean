module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.EpochPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch.Yarn

/-!
# Polar year comparisons

At each end the pulse is not fixed across years, nor is
the ruling. Rather the venues and bookings pay enough to
carry the markers across the necessary haul; the roll is
just given by tile height (using, in both caps, the fixed
height coordinate of the venue). This is **weak clearance**.

Here for the single-layer obligations. Including certification
of time and tile variation (valuation unchanged, through the
haze); these will also help with mixed probes.

See `Stagecast.Era`; ADS rgeo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.Brace RealArith
open Ultra ZoomCalc Stage Silo Stave Spark Set ZoomCalc.Cart DSL
open scoped Matrix

section
open scoped VBrace
variable [Zoom]

/-! ## Location -/

structure LotBox (H : Hall K) (x : V4 K) : Prop where
  height : 2.95 ≤ |x 3|
  x1 : |x 1| ≤ 0.001
  x2 : |x 2| ≤ 0.001
  radius : Hall.radius x ∈ Icc 2.99 3.01
  scaled : H.R x ∈ Icc 0.115 0.117

theorem radius_eq (x : V4 K) : Hall.radius x = gloss.radius x := by
  rw [Hall.radius,Hall.length,Sizes.dot3,Tools.radius]
  simp only [sq]
  rfl

theorem RadiusBox.lotBox {B β} (t : Lode.Temper B β) {x : V4 K} (hx : RadiusBox x)
    (H : Hall K) (e : B.s = H.s) : LotBox H (B.cart gloss x) := by
  have q := distance_in t hx.height
  have r : Hall.radius (B.cart gloss x) = B.r (x 1) :=
    (radius_eq _).trans (B.radius_cart _ ((by brace : (0:K) ≤ 2.99).trans q.1))
  have u :
      2.95 ≤ |B.cart gloss x 3| ∧ |B.cart gloss x 1| ≤ 0.001 ∧ |B.cart gloss x 2| ≤ 0.001 := by
    have c : (bitSign B.south : K) = 1 ∨ bitSign B.south = (-1 : K) := by
      cases B.south <;> simp [bitSign]
    rcases c with c|c
    all_goals vbrace expanding [Bay.cart,Bay.cartesian] [q,hx.side,t.ee,c] t.small_e
  exact {
    height := u.1
    x1 := u.2.1
    x2 := u.2.2
    radius := r.symm ▸ q
    scaled := by
      rw [Hall.R,r,Bay.r,add_sub_cancel_left,← e,mul_div_cancel_left₀ _ t.s.ne']
      exact run_in t hx.height
  }

theorem LotBox.cone {H x} (h : LotBox H x) {μ} (hm : μ ≤ 0.01)
    {ξ : KV 3} (u : ξ ⬝ᵥ ξ = 1) : ¬ H.Cone μ x ξ := by
  rintro ⟨_,c⟩
  have l : Hall.length ξ = 1 := by
    rw [Hall.length,u]
    exact K.sqrt_one
  have i : |Hall.inclination x ξ| ≤ 0.01 := by
    rw [Hall.inclination,l,Hall.pPhi]
    vbrace [u,h.x1,h.x2,h.radius]
  unfold Hall.signal at c
  rcases min_le_iff.mp (max_le_iff.mp c).2 with g | g
  · exact g.not_gt (by brace [i,h.scaled,hm])
  · exact (max_le_iff.mp g).1.not_gt (by brace [h.scaled,hm])

theorem south_eq {b c : Bool} {x y : V4 K} (e : x = y)
    (p : 0 < bitSign b * x 3) (q : 0 < bitSign c * y 3) :
    b = c := by
  subst y
  cases b <;> cases c <;> try rfl
  all_goals simp [bitSign] at p q
  · exact (q.not_ge p.le).elim
  · exact (p.not_ge q.le).elim

/-! ## At the haze -/

variable [Request] [Design] [Forecast]
variable {B : Bay K} {A : Almanac K} {m : Weft.Pattern K} {k : Kit K} {f : Half K}
  {β w : ℝ} {a : Coord K} {i : Bool}

namespace Mug

variable (h : Mug β w B A k m f)
include h

theorem lotBox (p : 0 < f.ink a) (H : Hall K) (e : B.s = H.s) :
    LotBox H (f.win.pos a) := by
  have u := cushion_cabin (h.protect p)
  rw [h.pos_ink p, h.physical u]
  exact (h.box u).lotBox h.temper H e

theorem z_deck (p : 0 < f.ink a) : B.cap gloss (f.win.pos a) ∈ deck := by
  rw [h.pos_ink p, ← h.vector]
  have aux {c x : V4 K} (u : c ∈ cushion) (e : size (x - line c) ≤ 1/10^18) : x ∈ deck := by
    have r : line c 1 = c 1 := rfl
    have l : Pole.a (line c) ≤ 1.1 := by brace [a_line c,u]
    change |x 1| ≤ _ ∧ _
    vbrace [a_lip x (line c), e, l, r, u]
  exact aux (h.protect p) (h.chamber.err (cushion_cabin (h.protect p)))

theorem flag_ink (p : 0 < f.flag a) : 0 < f.ink a :=
  lit_one (h.ink_check (.inl (.inr p)))

theorem haze_ink (p : 0 < f.haze i a) : 0 < f.ink a :=
  lit_one (h.ink_check (.inl (.inl ⟨i,p⟩)))

theorem light_ink (p : 0 < f.light a) : 0 < f.ink a :=
  lit_one (h.ink_light p)

theorem mark_ink (p : 0 < f.mark i a) : 0 < f.ink a :=
  h.flag_ink (lit_one (h.flag_mark p))

theorem sep (p : 0 < f.ink a) : ExactPrice 0 (f.shot.separation a) :=
  (h.calibrated (h.protect p)).separation

theorem time_le (p : 0 < f.ink a) : 2 ≤ |f.guide.heading a 0| := by
  have t := (h.firesAt (cushion_cabin (h.protect p))).time
  rw [h.guide]
  exact t.1.trans ((le_abs_self _).trans (by rw [abs_mul,Sizes.sign,mul_one]))

variable [Geod.LensTheory]

theorem shot_head (p : 0 < f.ink a) : f.shot.head 0 a = k.fan.guide.heading a :=
  (h.token (h.protect p)).facts.head

theorem shot_time (p : 0 < f.ink a) : ExactPrice 0 (f.shot.time a) := by
  rw [Lens.Shot.time,h.shot_head p,← h.guide]
  exact h.time (cushion_cabin (h.protect p))

theorem head_track (p : 0 < f.ink a) :
    f.shot.head 0 a = (k.fan.track (B.normCoord gloss a)).2.2.2 := by
  simp only [h.shot_head p,Fan.track,Fan.extras,h.bay,h.positive.param_normCoord]

theorem shot_head_price [GenericTheory] (p : 0 < f.ink a) :
    Price 0 (f.shot.head 0 a) := by
  have e := (h.firesAt (cushion_cabin (h.protect p))).extras
  rw [h.head_track p]
  exact (Cart.price_size.mp ((show Price 0 (100:K) by zprice []).of_le
    (Cart.size_nonneg _) e)).snd

theorem shot_norm (p : 0 < f.ink a) :
    ExactPrice (-2*β) (f.shot.norm a) := by
  have t := h.token (h.protect p)
  have g : f.shot.gradient a = k.fan.grad a := by
    rw [Lens.Shot.gradient,t.tile,t.facts.core]
    rfl
  have z : f.shot.chart.pos a = _ := h.pos_ink p
  rw [Lens.Shot.norm,g,t.g,z]
  exact (h.firesAt (cushion_cabin (h.protect p))).grad

end Mug

end

/-! ## Single year tests -/

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom] [Yard] [PiecerAll] [Dressed]

variable {r : Take}

omit [Block] in
theorem Ours.surveyed {z} (h : Ours z r) (v) : r.Surveyed v := by
  let r' := {r with crop := Crop.lite}
  have h' : Ours z r' := ⟨h.role,h.color,h.year⟩
  exact .inl ⟨fun b => (h.half b v).trans (h'.half b v).symm,
    (h.band v).trans (h'.band v).symm⟩

variable [Grain]

namespace Supplied
variable {β w : ℝ} {z : Brochure}
variable (f : Supplied β w z) (h : Ours z r)
include f h

theorem signed {b v a} (q : 0 < (r.half b v).ink a) :
    0 < bitSign b * (r.half b v).win.pos a 3 :=
  (f.mug h b v).signed q

theorem lotBox {b v a} (q : 0 < (r.half b v).ink a) :
    LotBox r.b.hall ((r.half b v).win.pos a) :=
  (f.mug h b v).lotBox q _ (by rw [h.year]; rfl)

theorem cut [Geod.LensTheory] (b i) (v : K → K) (a : Label) :
    Cut 0 i (fun t => r.half b (v t)) a where
  norm p := by
    refine ⟨-2*β, fun t ht => ?_, fun u => (lt_irrefl _ u).elim⟩
    have m := f.mug h b (v t)
    exact m.shot_norm (m.mark_ink (lit (p t ht)))
  time p := by
    refine ⟨0, fun t ht => ?_, fun u => (lt_irrefl _ u).elim⟩
    have m := f.mug h b (v t)
    exact m.shot_time (m.light_ink (lit (p t ht)))
  rate u := (lt_irrefl _ u).elim
  tilt u := (lt_irrefl _ u).elim
  gain u := (lt_irrefl _ u).elim

theorem splendid [Geod.LensTheory] (t : Toll) :
    Splendid (r.costume t) :=
  fun v _ b a _ => f.cut h b r.short v a

end Supplied
end

section
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook]
  [Bell] [Geod.RoundTheory] [Grain] [Yard]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

namespace Lot
variable {p : Province} {u : Stagebill} (L : Lot p u)
include L

theorem cone_width :
    u.b.hall.coneWidth u.b.slip.X 0.03 ≤ 0.01 := by
  rw [L.event.hall,Hall.coneWidth,Hall.aperture,L.depot.eta_eq]
  have e : K.real Aperture.eta < 1 / 1000 := by
    simpa only [map_div₀,map_one,map_ofNat] using K.real_strictMono
      (Aperture.tiny.trans (by norm_num : (1e-9:ℝ) < 1/1000))
  have x : ExactPrice (-u.b.slip.x) u.b.slip.X := L.leaflet.exactPrice
  have t : High 0 ((2 - 0.03) / u.b.slip.X) := by zprice [x, u.b.slip.pos]
  have t' : |(2 - 0.03) / u.b.slip.X| ≤ 0.001 :=
    ((t.abs_lt (show Low 0 (0.001:K) by zprice [])).trans_eq (by norm_num)).le
  brace [e,t']

variable [PiecerAll] [Dressed] {r : Take} (h : Ours u.b r)
include h

theorem cone {b v a} (q : 0 < (r.half b v).ink a) {ξ : KV 3} (t : ξ ⬝ᵥ ξ = 1) :
    ¬ r.b.hall.Cone (r.b.hall.coneWidth r.b.slip.X 0.03) ((r.half b v).win.pos a) ξ :=
  (L.lotBox h q).cone (by rw [h.year]; exact L.cone_width) t

omit [PiecerAll] [Dressed] in
theorem places {x} (m : LotBox r.b.hall x) : r.Places x := by
  have e : r.b.hall = p.hall := by rw [h.year,L.event.hall]
  have n : 2 * r.b.hall.d ^ s 612 < r.b.hall.level x := by
    apply lt_of_not_ge
    rw [e]
    intro c
    have w : p.hall.d ^ s 612 ≤ p.hall.d ^ s 603 := pow_le_pow_of_le_one L.depot.d_pos.le
      (L.depot.d_small.trans (by norm_num))
      ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
    obtain ⟨_,z,_⟩ := L.depot.main_tiny' (c.trans (by gcongr))
    exact z.not_gt (by brace [m.height])
  refine {
    region := ?_
    level := ?_
    off := ?_
    rim := by rw [h.role]; intro t; cases t
  }
  · rw [h.role]
    exact ⟨n.not_ge, by brace [m.scaled], m.height⟩
  · apply le_trans _ n.le
    rw [e]; exact mul_nonneg (by norm_num) (pow_nonneg L.depot.d_pos.le _)
  · rw [e]
    apply le_of_not_gt
    intro c
    obtain ⟨_,z⟩ := L.depot.satellite_tiny ((show (-1 : K) ≤ 0 by brace).trans c.le)
    exact z.not_gt (by brace [m.height])

theorem roleAt [Geod.LensTheory] (t : Toll) : r.RoleAt t where
  surveyed _ := h.surveyed
  places b v _ q := L.places h (L.lotBox h ((L.mug h b v).haze_ink (lit q)))
  clad := by rw [h.rank]; intro t; exact absurd t (by decide)
  splendid _ _ := L.splendid h t

end Lot

variable [Margin] [Rider] [Province.Trust] [Cash] [Cellar]
variable [Warden.DriftTheory] [Warden.LowTheory]

theorem years [PiecerAll] [Dressed] [Geod.LensTheory] :
    Role.pole.Years :=
  fun _ _ hp h _ _ r b => (lot hp h).roleAt (.of_plays r b.plays b.eq) _

end

/-! ## The roll through pose tests

Unfolding the shift on theta gives exact accord. For the
spark test the glaze on each end is enough, even without
a comparison of pose bases.
-/

section
variable [Zoom] [Grain]

def bond (y : Brochure) (i : Bool) : Bond K where
  weak := true
  roll _ l := Wing.sign i * ((capBay y i).tile l / (book y).leaflet.tau cell)

omit [Block] in
theorem roll_wide (y : Brochure) (i) (u) :
    UniformZ u (Function.uncurry (bond y i).roll) := by
  simp only [bond,Bay.tile,div_eq_mul_inv]
  constructor
  · exact (LiftsOn.const _).mul (((LiftsOn.id.snd.apply 1).mul (.const _)).mul (.const _))
  · intro _
    exact (Hol.const _).mul (((Hol.id.snd.apply 1).mul (.const _)).mul (.const _))

variable [Yard] [PiecerAll] [Dressed]
  {β w w' : ℝ} {y z : Brochure} {r r' : Take}
  (f : Supplied β w y) (g : Supplied β w' z)
  (h : Ours y r) (h' : Ours z r')
  (i : Bool)

namespace Supplied
include f h

theorem agree (d : Take) (t v w) :
    r.Agree d v w i (bond y i).roll (rhyme t) (rhyme t) := by
  intro e c c' _ _ _
  rw [f.theta_rhyme h,f.theta h]
  simp only [bond,rhyme,tile_jump,sub_self,mul_zero]

include g h'

theorem concord : r.Concord r' i (bond y i).roll :=
  fun _ _ _ _ s s' => ⟨_,_,f.spin h s,g.spin h' s',f.agree h i _ _ _ _⟩

theorem sync (eq : capBay y i = capBay z i)
    (j e) (v : K → K) (a b : Label)
    (ta : Arc (fun t => (r.half e (v t)).fringe.tile (a t).1))
    (tb : Arc (fun t => (r'.half i (v t)).fringe.tile (b t).1)) :
    Sync 0 ((bond y i).pull v) j e
      (fun t => r.half e (v t)) (fun t => r'.half i (v t)) a b where
  ring u := by cases u
  chime u := by cases u
  sep _ p _ := by
    refine ⟨0, fun t ht => ?_, fun e => (lt_irrefl _ e).elim⟩
    have m := f.mug h e (v t)
    exact m.sep (m.light_ink (lit (p t ht)))
  phase _ _ := by
    simp only [fun t => (f.mug h e t).tile] at ta
    simp only [fun t => (g.mug h' i t).tile] at tb
    simp only [slip,f.theta h,Bond.pull,bond,eq,div_eq_mul_inv]
    exact ((Arc.const _).mul (ta.mul (.const _))).sub
      ((Arc.const _).mul (tb.mul (.const _)))

theorem sparkles (eq : capBay y i = capBay z i) (t : Toll) :
    Sparkles (r.costume t) (r'.costume t) i (bond y i) :=
  fun v _ e _ _ p q => f.sync g h h' i eq _ e v _ _ p.stamp.2 q.stamp.2

end Supplied
end

/-! ## Hauling in a snapshot

Assume the track has drifted little. Here `p` is a width
paying pitch and fees for **the first pen only**.
-/

section
variable [Zoom]
omit [Block]

open Paint

section
omit [Request] [Design] [Forecast]

theorem near_one_move {x y : K} (p : NearOne x) (d : High 0 (y-x)) : NearOne y := by
  intro t ht
  obtain ⟨u,a,b⟩ := exists_between ht
  have e := d.abs_lt (ExactPrice.real (sub_pos.mpr a).ne').low
  rw [map_sub, abs_of_pos (sub_pos.mpr (K.real_strictMono a))] at e
  exact (sub_le_sub_iff_right _).mp ((show K.real t - x ≤ -(K.real u - K.real t) by
    rw [neg_sub]; gcongr; exact p u b).trans (abs_lt.mp e).1.le)

theorem lit_near_one {x : K} (p : NearOne x) : 0 < x :=
  lit ⟨1/2, by norm_num, p _ (by norm_num)⟩

end

/-- At one cap: earlier wave (`g`); current pen (`f`);
inputs for weak clearance. -/
structure Ladder (p β w w' : ℝ) (B : Bay K) (A A' : Almanac K)
    (m m' : Weft.Pattern K) (k k' : Kit K) (f g : Half K) : Prop where
  left : Mug β w B A k m f
  right : Mug β w' B A' k' m' g
  slope : SizeLip (1/B.p^105) k.fan.track berth
  drift {c} : c ∈ berth → High (4*p) (k'.fan.track c - k.fan.track c)
  pitch : ExactPrice p (A.leaflet.tau cell)
  beta : β ≤ p
  narrow : Low p A.width.narrow
  pole : Low p A.width.pole

namespace Ladder
variable {p β w w' : ℝ} {B : Bay K} {A A' : Almanac K}
  {m m' : Weft.Pattern K} {k k' : Kit K} {f g : Half K}
  (s : Ladder p β w w' B A A' m m' k k' f g)
include s

variable {a b b' : Coord K} {i : Bool}

theorem nn : 0 ≤ p := s.left.temper.beta.trans s.beta

/-- Test the left marker on the right label. Endpoint cutoff
is on plateau; only launch factors matter. Not comparing the
launch factors from different years! -/
theorem on_lamp (q : 0 < g.light b) :
    f.mark i b =
    trim gloss B A 43.5 0.418 (B.normLabel b.1 1) (B.normLabel b.1 2) := by
  have t := (s.right.light_edge q).reach
  unfold Kit.reach at t
  rw [s.left.mark,coat,trimPlus,fall_one (t.trans (by brace)),mul_one]
  rfl

variable [ArcTheory] [ElemTheory]

theorem mark_move (e : High (4*p) (a-b)) : High 0 (f.mark i a - f.mark i b) := by
  have u : Swirl (around (p+β) b) p (B.normCoord gloss) :=
    ⟨B.hol_normCoord _,fun q => s.left.temper.normCoord q⟩
  have g : Glide (around (p+β) b) B A (B.normCoord gloss) :=
    ⟨u.mono s.nn, fun _ q => .of_high s.left.temper.coin_h.price s.narrow s.pole
      ((u.atIdx 1).moves q)⟩
  rw [s.left.mark]
  exact (Glide.coatQuiet (a := id) g (by brace) (by brace) (by brace)).moves
    (e.mono (by rarith [s.beta,s.nn]))

variable [GenericTheory] [IntegrationTheory]

theorem match_scaled (hb : 0 < g.ink b) {c} (hc : c ∈ cabin)
    (eq : k.fan.Z c = B.cap gloss (g.win.pos b)) :
    High (4*p) (c - B.normCoord gloss b) := by
  have h := bunk_subset (cushion_subset (s.right.protect hb))
  apply (s.left.chamber.high_iff hc (berth_cabin h)).mp
  rw [eq,s.right.pos_ink hb, ← s.right.vector]
  exact (s.drift h).fst

theorem match_norm (ha : 0 < f.ink a) (hb : 0 < g.ink b)
    (e : f.win.pos a = g.win.pos b) :
    High (4*p) (B.normCoord gloss a - B.normCoord gloss b) := by
  apply s.match_scaled hb (cushion_cabin (s.left.protect ha))
  rw [← e,s.left.pos_ink ha,s.left.vector]

theorem match_label (ha : 0 < f.ink a) (hb : 0 < g.ink b)
    (e : f.win.pos a = g.win.pos b) :
    High (4*p) (a - b) := by
  simpa only [s.left.positive.param_normCoord] using s.left.temper.param (s.match_norm ha hb e)

/-- Even off paint, match with a nearby ruling. -/
theorem exists_label (hb : 0 < g.ink b) :
    ∃ a, f.win.pos a = g.win.pos b ∧ High (4*p) (a-b) := by
  obtain ⟨c,hc,z⟩ : ∃ c ∈ cabin, k.fan.Z c = B.cap gloss (g.win.pos b) :=
    ⟨_, s.left.chamber.spec (deck_hold (s.right.z_deck hb))⟩
  have d := s.match_scaled hb hc z
  have h := disc_to_bunk (s.right.protect hb) (d.mono (by rarith [s.nn]))
  have r := s.left.positive.normCoord_param c
  refine ⟨B.param gloss c, ?_, ?_⟩
  · rw [s.left.pos_bunk (by rwa [r]), s.left.physical (by rwa [r]), r,z,
      s.right.pos_ink hb, ← s.right.vector]
    exact (s.right.physical (cushion_cabin (s.right.protect hb))).symm
  · simpa only [s.left.positive.param_normCoord] using s.left.temper.param d

theorem haul (q : 0 < g.light b) (q' : 0 < g.light b') (l : b.1 = b'.1)
    (e : f.win.pos a = g.win.pos b) (n : NearOne (f.mark i a)) :
    ∃ a', f.win.pos a' = g.win.pos b' ∧ NearOne (f.mark i a') := by
  obtain ⟨a',e',d⟩ := s.exists_label (s.right.light_ink q')
  refine ⟨a',e',near_one_move ?_ (s.mark_move d)⟩
  rw [s.on_lamp q', ← l, ← s.on_lamp (i := i) q]
  exact near_one_move n (s.mark_move (s.match_label
    (s.left.mark_ink (lit_near_one n)) (s.right.light_ink q) e).sub_symm)

theorem match_track (ha : 0 < f.ink a) (hb : 0 < g.ink b)
    (e : f.win.pos a = g.win.pos b) :
    High (4*p) (k.fan.track (B.normCoord gloss a) - k'.fan.track (B.normCoord gloss b)) := by
  have x := bunk_subset (cushion_subset (s.left.protect ha))
  have y := bunk_subset (cushion_subset (s.right.protect hb))
  have c : Price 0 (1/B.p^105) := by zprice [s.left.temper.grain]
  exact (high_by (s.match_norm ha hb e) c (s.slope _ x _ y)).sub_trans
    (s.drift y).sub_symm

theorem dir [Geod.LensTheory] (ha : 0 < f.ink a) (hb : 0 < g.ink b)
    (e : f.win.pos a = g.win.pos b) :
    Price (4*p) (f.shot.dir a - g.shot.dir b) := by
  have d : Price (4*p) (f.shot.head 0 a - g.shot.head 0 b) := by
    rw [s.left.head_track ha,s.right.head_track hb]
    exact (s.match_track ha hb e).snd.snd.snd.price
  have x := s.left.shot_time ha
  have y := s.right.shot_time hb
  have t : Price (4*p) (f.shot.time a - g.shot.time b) := d.apply 0
  have u : Price (4*p) ((f.shot.time a)⁻¹ - (g.shot.time b)⁻¹) := by
    rw [inv_sub_inv x.ne_zero y.ne_zero, ← neg_sub]
    zprice [x,y,t]
  rw [Lens.Shot.dir,Lens.Shot.dir,← sub_add_sub_cancel _
    ((f.shot.time a)⁻¹ • g.shot.head 0 b), ← smul_sub, ← sub_smul]
  zprice [d,x,u,s.right.shot_head_price hb]

/-- Slip itself is high-priced, not just modulo integers. -/
theorem slip_high (ha : 0 < f.ink a) (hb : 0 < g.ink b)
    (e : f.win.pos a = g.win.pos b) :
    High p (slip i f (fun l => Wing.sign i * (B.tile l / A.leaflet.tau cell)) a b) := by
  have d : High (4*p) (a.1 1 - b.1 1) := (s.match_label ha hb e).fst.apply 1
  rw [slip,s.left.theta, ← mul_sub, ← sub_div,Bay.tile,Bay.tile, ← sub_div]
  have t : Price 0 (Wing.sign i : K) := by cases i <;> simp [Wing.sign] <;> zprice []
  zprice [t,d,s.left.temper.cost,s.pitch,s.beta,s.nn]

end Ladder

end

/-! ## Pairing across years

Ladder for each shared cap. Opposite caps never have
to meet on either light or mast.
-/

variable [Yard] [Grain] [Bell]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Width charged against. -/
def currentPitch (z : Brochure) : ℝ := z.slip.year.pen cell 20000

namespace Patron
variable {t : Toll} {u : Stagebill} {k : Crop} (h : Patron t u k)
include h
omit [Yard] [Grain]

theorem cap_pitch : t.cap ≤ currentPitch u.b := by
  unfold currentPitch
  rarith [h.pitch,h.cap_le,h.charge_pos]

theorem bill_pitch : bill u ≤ currentPitch u.b := by
  unfold currentPitch
  rarith [h.pitch,h.bill_charge,h.bill_nn]

theorem move_pitch : 4*currentPitch u.b < u.b.slip.x * u.b.slip.page.v 210 := by
  have a := h.capital.moveFee_pitch cell
  have b : moveFee u.b.slip ≤ u.b.slip.x * u.b.slip.page.v 210 :=
    mul_le_mul_of_nonneg_left (by eprice []) u.b.slip.pos.le
  unfold currentPitch
  rarith [a,b,h.pitch,h.charge_pos]

end Patron

structure Neighbor (u v : Stagebill) : Prop where
  left : Supplied spin (base u) u.b
  right : Supplied spin (base v) v.b
  hall : u.b.hall = v.b.hall
  drift (i) : DriftYear u.b v.b i

namespace Neighbor

variable {u v : Stagebill} {r r' : Take} {t : Toll}
variable (n : Neighbor u v)
include n

omit [Bell] [AlmanacTables] in
theorem bay (i) : capBay u.b i = capBay v.b i := by rw [capBay,capBay,n.hall]

variable [PiecerAll] [Dressed]
variable (h : Booked u r t) (h' : Ours v.b r')
include h h'

theorem ladder (i w) :
    Ladder (currentPitch u.b) spin (base u) (base v) (capBay u.b i) (book u.b) (book v.b)
      (pattern u.b.toTicket) (pattern v.b.toTicket) (kit u.b i w) (kit v.b i w)
      (r.half i w) (r'.half i w) where
  left := n.left.mug h.toOurs i w
  right := by rw [n.bay]; exact n.right.mug h' i w
  slope := by
    rw [capBay, ← (n.left.pack i w).bay]
    exact (n.left.pack i w).lip
  drift c := ⟨_,h.move_pitch,(n.drift i).price w c⟩
  pitch := n.left.leaflet.knob ..
  beta := h.spin_bill.trans h.bill_pitch
  narrow := h.low_narrow.mono h.bill_pitch
  pole := h.low_pole.mono h.bill_pitch

theorem which {i j w a b} (x : 0 < (r.half j w).ink a)
    (y : 0 < (r'.half i w).ink b)
    (e : (r.half j w).win.pos a = (r'.half i w).win.pos b) : j = i :=
  south_eq e (n.left.signed h.toOurs x) (n.right.signed h' y)

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem rolled (i j s s' w) :
    Rolled t.cap s s' j (r.half j w) (r'.half i w) ((bond u.b i).roll w) where
  phase x y e := by
    have p := (n.left.mug h.toOurs j w).mark_ink (lit x)
    have q := (n.right.mug h' i w).haze_ink (lit y)
    have ji := n.which h h' p q e
    subst j
    refine ⟨0,IntK.zero,?_⟩
    rw [sub_zero]
    exact ((n.ladder h h' i w).slip_high p q e).mono h.cap_pitch
  agree _ y _ y' e := by
    have m := n.right.mug h' i w
    rw [m.unique_ink (m.haze_ink (lit y')) (m.haze_ink (lit y)) e, sub_self]
    exact IntK.zero

theorem holds (s i w) :
    Holds s (fun j => r.half j w) (r'.half i w) := by
  rintro b b' l x y ⟨j,a,e,p⟩
  have ji := n.which h h' ((n.left.mug h.toOurs j w).mark_ink (lit_near_one p))
    ((n.right.mug h' i w).light_ink (lit x)) e
  subst j
  exact ⟨i,(n.ladder h h' i w).haul (lit x) (lit y) l e p⟩

variable [Geod.LensTheory]

theorem weak {fee} (c : 0 ≤ fee) (i j w) :
    Weak fee (currentPitch u.b) (r.half j w) (r'.half i w) where
  sep x _ _ := by
    have m := n.left.mug h.toOurs j w
    exact (m.sep (m.light_ink (lit x))).low.mono c
  dir x y e := by
    have p := (n.left.mug h.toOurs j w).light_ink (lit x)
    have q := (n.right.mug h' i w).light_ink (lit y)
    have ji := n.which h h' p q e
    subst j
    exact (n.ladder h h' i w).dir p q e

theorem pledge (i) : Pledge (r.costume t) (r'.costume t) i (bond u.b i) where
  strong e := by cases e
  weak _ := by
    have p : (r.costume t).gear.pitch = currentPitch u.b := by
      change (r.gear t).pitch = _
      rw [h.gear]
      rfl
    have f : 0 ≤ t.charge / 10^51 := div_nonneg h.charge_pos.le (by norm_num)
    rw [p]
    exact n.weak h h' (add_nonneg f f) i
  tiled _ := h.tiled
  roll _ := roll_wide _ i _
  rolled _ j := n.rolled h h' i j r.short r'.short
  holds _ := n.holds h h' r.short i

theorem duet (i) : r.Duet r' t i (bond u.b i) where
  pledge := n.pledge h h' i
  concord _ := n.left.concord n.right h.toOurs h' i
  sparkles _ _ _ _ := n.left.sparkles n.right h.toOurs h' i (n.bay i) t

end Neighbor

end

/-! ## Closing -/

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook]
  [Geod.RoundTheory]
variable [Margin] [Rider] [Province.Trust] [Cash] [Cellar]
variable [Warden.DriftTheory] [Warden.LowTheory]

variable [PiecerAll] [Dressed] [ArcTheory] [ElemTheory] [GenericTheory]
  [IntegrationTheory] [Geod.LensTheory]

theorem duets [AlmanacTables] [Zoom] [Desk] [Calendar] :
    Role.pole.Duets := by
  intro p g hp hg d a d' b t vs ha hb ra rb
  have x : Ours (g.day d).b a := .of_plays ha ra.plays ra.eq
  have y : Ours (g.day d').b b := .of_plays hb rb.plays rb.eq
  rcases vs with ⟨_,c,_⟩ | ⟨_,rfl,rfl,_⟩
  · rw [x.cell,y.cell] at c
    exact (lt_irrefl _ c).elim
  · have L := lot hp hg.y
    have n : Neighbor g.y g.z := {
      left := L.toSupplied
      right := (lot hp hg.z).toSupplied
      hall := hg.y.hall.trans hg.z.hall.symm
      drift := Cellar.year hp hg
    }
    exact fun i => ⟨_,fun _ f _ => n.duet (L.booked ha f) y i⟩

theorem pair : Pole.Pair where
  years := by intro _ _ _ _; exact years
  duets := by intro _ _ _ _; exact duets

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Pole.Epoch.pair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch
