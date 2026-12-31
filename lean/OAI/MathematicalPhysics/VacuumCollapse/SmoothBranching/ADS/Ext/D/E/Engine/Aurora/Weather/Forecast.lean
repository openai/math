module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Icefield
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesTravel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Angle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Kinematics of earlier chords

Swoops through later packets; for Doppler tests, ADS dann.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc T.Glide Place
open scoped Matrix

open Geo

variable [Request] [Design] [Forecast] [Zoom]

open DSL Campaign

variable {b : Book} {a : Atlas b} {e : Reel} {c : Skein}

/-! ### Lane width -/

structure Squall (a : Atlas b) (e : Reel) (c : Skein) : Prop extends Gust b e where
  dawn : Dawn a
  old : Earlier b.ann b.yr c
  holds (v) : ∃ w, c.Holds w ∧ e.rule () v = Silo.Tabs.ruling w

theorem Gust.wind (g : Gust b e) (d : Dawn a) : ∃ c, Squall a e c := by
  obtain ⟨c,h,k⟩ := g.shape
  exact ⟨c,g,d,h,k⟩

def lane (b : Book) (c : Skein) := 2.1*b.d - 2*c.fee

open Classical in
def echo (b : Book) (c : Skein) := if c.k = 0 then 0.8*b.d else 2*tilt b

namespace Squall

variable (s : Squall a e c)
include s

theorem fee : 10 * tilt b ≤ c.fee ∧ c.fee ≤ b.d := by
  have m := s.old.spun
  have i := m.pattern.fee_ge
  rw [s.old.pitch] at i
  have j := m.cut_ge
  rw [s.old.cut] at j
  refine ⟨?_,?_⟩
  · exact i
  · exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp j

theorem flat (z : c.k = 0) : c.diam = b.dial.Ldiam ∧ c.fee = b.d := by
  rcases s.old.shapes with ⟨a,b,_⟩ | ⟨_,_,k⟩ | ⟨_,_,k⟩
  · exact ⟨a,b⟩
  all_goals rw [z] at k; norm_num at k

theorem bent (z : c.k ≠ 0) : ExactPrice 0 c.k := by
  rcases s.old.shapes with ⟨_,_,k⟩ | ⟨_,_,k⟩ | ⟨_,_,k⟩
  · exact (z k).elim
  · exact k ▸ two
  · exact k ▸ ExactPrice.one

theorem fee_pos : 0 < c.fee := s.old.spun.pattern.fee_pos

theorem lane_pos : 0 < lane b c := by unfold lane; karith [s.dawn.dp,s.fee]

theorem warp (v) : e.warp () v = c.wing.warp := by
  obtain ⟨_,⟨_,_,rfl⟩,hv⟩ := s.holds v
  rw [Palette.warp,hv]
  rfl

theorem light (v) : (e.chart () v).light = c.wing.chart.light := by
  obtain ⟨_,⟨_,_,rfl⟩,hv⟩ := s.holds v
  rw [Palette.chart,hv]
  rfl

theorem cheap {r} (h : lane b c ≤ r) (v l) : Pulse.Cheap r e () v l := by
  have slack : c.slack ≤ tilt b := by
    rw [show tilt b = _ from s.old.pitch.symm]
    exact s.old.spun.ζ_lo.trans s.old.spun.ζ_hi
  have roll : hush b < tilt b ∧ 100 * tilt b < b.d :=
    by constructor <;> karith [s.dawn.roll]

  have gap : c.cut ≤ 2.1*b.d - c.slack := by
    rw [show c.cut = 2*b.d from s.old.cut]
    karith [slack,roll,s.dawn.dp]
  have u : c.toCoil.Clear (2.1*b.d) :=
    ⟨s.old.spun.cut_ge.trans gap,s.old.spun.gap.low.mono gap⟩
  unfold lane at h
  have j : c.slack ≤ r := by karith [s.dawn.dp,roll,slack,s.fee,h]
  have k : c.slack ≤ r - e.band := by karith [s.dawn.dp,roll,slack,s.band,s.fee,h]
  have f := s.old.spun.fine
  constructor
  · intro w; rw [s.warp]
    exact ((f.g l).hol w).mono (disc_anti k)
  · intro w; unfold Pulse.light; rw [s.warp,s.light]
    exact ((f.light u l).hol w).mono (disc_anti h)
  · intro side w; rw [s.warp]
    cases side
    · exact ((f.plus l).hol w).mono (disc_anti j)
    · exact ((f.minus l).hol w).mono (disc_anti j)

theorem tuned : c.toCoil.Tuned := s.old.spun.toTuned

variable [ChartTheory]

theorem vision : ∃ q η cost, Palette.Vision q η cost e := by
  obtain ⟨_,_,_,_,_,qe,-⟩ := s.weather
  exact ⟨_,_,_,qe.vision⟩

theorem legal (v) : (e.chart () v).Legal := by
  obtain ⟨_,_,_,m⟩ := s.vision
  exact ((m.chart ()).rich v).toLegal

theorem stretch (v r) : ExactPrice c.fee
    ((e.warp () v).stretch ((e.warp () v).bend r)) := by
  obtain ⟨_,_,_,m⟩ := s.vision
  have k := ((m.warp ()).rich v).slope_dif r
  rw [← inv_inv ((e.warp () v).stretch _), ← k,s.warp]
  simpa using (s.tuned.fine.slope r).inv

end Squall

/-! ### Arrow reading at a visible point -/

/-- Velocity direction information before passage to the frame. -/
structure Rush (b : Book) (c : Skein) (p v : KV 4) : Prop where
  time : v 0 ∈ Set.Icc 0.97 1.03
  angle : v 3 ∈ Set.Icc 0.97 1.03
  radial : Price c.fee (v 2)
  flat : c.k = 0 → (b.ann.gPocket p *ᵥ v) 1 = 0
  bent : c.k ≠ 0 → ExactPrice (tilt b) ((b.ann.gPocket p *ᵥ v) 1)
  null : v ⬝ᵥ (b.ann.gPocket p *ᵥ v) = 0
  depth : b.ann.level (b.ann.pocketChart p) ≤ 3 * c.diam

namespace Squall
open Geo.Knot

variable (s : Squall a e c)
include s

variable [Jump] [MeridianTheory] [PocketTheory] [G.Travel]

theorem rush {p y r} (i : Knot.Site c.toCoil y r)
    (h : Peer c.b p (c.pocket r)) (l : 0 < c.wing.chart.light r) :
    Rush b c p (arrow c.toCoil y r) where
  time := i.t_range
  angle := i.y_range
  radial := i.radial
  null := by rw [← s.old.ann]; exact i.null h
  flat z := by rw [← s.old.ann,i.axial h,i.safe.q,z,zero_mul,zero_mul,neg_zero]
  bent z := by
    rw [← s.old.ann,i.axial h,i.safe.q,s.old.dial]
    simpa using! (((s.bent z).mul (Dawn.pi b)).mul (normZ_price (i.valid.close_center _))).neg
  depth := by
    rw [← s.old.ann,Cove.level i.valid.regular (h.mem i.band), h.depth, Coil.pocket_depth]
    exact le_trans (le_abs_self _) ((G.Travel.spin s.tuned).depth l).1

variable [ChartTheory] [ArcTheory] [StaffTheory]

theorem rushes {p} (hp : p ∈ b.ann.pocketBand) {v}
    (hv : Visible ((e.chart () v).pad (b.ann.pocketChart p))) :
    ∃ u, Rush b c p u ∧ ∃ z : K, ExactPrice c.fee z ∧
      e.velocity () v (b.ann.pocketChart p) = z • (JC b p *ᵥ u) := by
  obtain ⟨w,hw,o⟩ := s.holds v
  have wc : e.chart () v = w.chart := congrArg Ruling.chart o
  obtain ⟨r,pos,l⟩ := Tether.bright_lift (w := w) (z := b.ann.pocketChart p) (wc ▸ s.legal v)
    (visible_iff.mp (wc ▸ hv))
  have l := visible_iff.mpr l
  obtain ⟨y,hy,hr⟩ := wavy s.tuned hw l.pos
  have k : p ∈ c.b.pocketBand := by rwa [s.old.ann]
  have pc : w.chart.pos r = c.b.pocketChart p := by rwa [s.old.ann]
  have pe : (e.chart () v).pos r = b.ann.pocketChart p := by rwa [wc]
  have peer := Knot.peer s.tuned hw ⟨_,hy,hr⟩ k pc
  refine ⟨_, s.rush ⟨⟨s.tuned,hy⟩,hr⟩ peer (by rw [← Knot.light hw]; exact l.pos),?_⟩
  have ep := (s.stretch v r).mul (exact_sign (c := c.toCoil))
  rw [add_zero] at ep
  refine ⟨_,ep,?_⟩
  obtain ⟨_,_,_,m⟩ := s.vision
  rw [← pe,m.velocity_pos (by rw [wc]; exact l.pos)]
  change _ • difZ (e.chart () v).pos r _ = _
  rw [wc,difZ_pos s.tuned hw hy hr k pc,s.old.ann,s.dawn.jc_eq,
    arrow,Matrix.mulVec_smul]
  conv => rhs; rw [smul_smul,mul_assoc,sign_mul_sign,mul_one]
  conv => rhs; rw [Matrix.smul_mulVec]
  rfl

end Squall

/-! ### Flight on the lane -/

omit [Request] [Design] [Forecast] in
theorem flies {F : Type} [AddCommGroup F] [Prices F] [Arcs F]
    [Module K F] [Cart F] [ArcTheory] {w y z : K} {f : K → F} {p q r}
    (h : Hol f (disc r w))
    (hp : ∀ t ∈ disc r w, Price p (difZ f t 1))
    (hy : y ∈ disc r w) (hz : z ∈ disc r w) (hd : High q (y-z)) :
    High (p+q) (f y - f z) := by
  refine h.high_sub_of_difZ ?_ hy hz hd
  intro t ht u hu
  rw [show u = u • (1:K) by simp, (h.at_disc ht).difZ_dir_smul]
  simpa using hu.smul (hp t ht)

/-- A path in the band throughout a lane. -/
structure Flight (b : Book) (e : Reel) (c : Skein)
    (v : KV 3) (l : Launch K) (w : K) (p : K → KV 4) : Prop where
  hol : Hol p (disc (lane b c) w)
  band {t} : t ∈ disc (lane b c) w → p t ∈ b.ann.pocketBand
  flap {t} : t ∈ disc (lane b c) w → Price c.fee (difZ p t 1)
  flapx {t} : t ∈ disc (lane b c) w → Price (2*c.fee) (difZ p t 1 2)
  position {t} : t ∈ disc (lane b c) w → b.ann.pocketChart (p t) = stop e v l t
  light {t} : t ∈ disc (lane b c) w → Visible (Pulse.light e () v l t)

variable {v : KV 3} {l : Launch K} {w : K}

namespace Squall
open Geo.Knot G.Wx

variable (s : Squall a e c)
include s

variable [ArcTheory] [ChartTheory]

theorem persistence (h : Visible (Pulse.light e () v l w))
    {t} (ht : t ∈ disc (lane b c) w) : Visible (Pulse.light e () v l t) := by
  have y := ((s.cheap le_rfl v l).light w).high_sub_disc
    (fun z _ => show Price 0 (Pulse.light e () v l z) from
      Price.one.of_le ((s.legal v).light _).1 ((s.legal v).light _).2)
    ht mem_disc_self (mem_disc.mp ht)
  rw [zero_add,sub_self] at y
  obtain ⟨m,mp,k⟩ := visible_iff.mp h
  have pos := half_pos mp
  have low := y.abs_lt (ExactPrice.real pos.ne').low
  have r : 0 < K.real (m/2) := by simpa using K.real_strictMono pos
  rw [abs_of_pos r,abs_lt] at low
  refine visible_iff.mpr ⟨_,pos,?_⟩
  rw [map_div₀,map_ofNat] at low ⊢
  linarith only [k,low.1]

theorem fly [G.Travel] (h : Visible (Pulse.light e () v l w)) :
    ∃ p, Flight b e c v l w p := by
  have wav {t} (ht : t ∈ disc (lane b c) w) : c.Wavy (here c.toCoil l t) := by
    have k := (s.persistence h ht).pos
    rw [Pulse.light,s.light,s.warp] at k
    exact s.tuned.lit.wavy k
  have pl : c.Pure l := by
    obtain ⟨_,hy,r⟩ := wav mem_disc_self
    exact ⟨_,hy,r.1⟩
  have g := G.Travel.spin s.tuned
  have sub : disc (lane b c) w ⊆ {t | Price 0 t} := by
    intro t ht
    have z := g.slope (wav ht)
    rwa [here, DSL.Warp.unbend, s.tuned.warp_legal.slope_aff] at z
  have r := (g.hol pl).2.mono sub
  obtain ⟨_,y,i⟩ := s.holds v
  obtain ⟨z,x,rfl⟩ := as_knot s.tuned y
  let p (t) := slide (-z) (-x) (ride c.toCoil l t)
  have flap {t} (ht : t ∈ disc (lane b c) w) :
      difZ p t 1 = difZ (ride c.toCoil l) t 1 := by
    unfold p slide
    rw [(((r.at_disc ht).hasDifZ 1).add (.const _)).difZ,add_zero]
  refine ⟨p,{
    hol := r.add (.const _)
    flap := fun ht => by rw [flap ht]; exact (g.speed pl (sub ht)).1
    flapx := fun ht => by rw [flap ht]; exact (g.speed pl (sub ht)).2.2
    band := fun ht => ?_
    position := fun ht => ?_
    light := s.persistence h
  }⟩
  · rw [← s.old.ann]
    exact (Peer.of_slide ..).mem (g.band (wav ht))
  rw [← s.old.ann,stop,s.warp,Palette.chart,i]
  exact (Knot.pos s.tuned z x (wav ht)).symm

end Squall

namespace Flight

variable {p : K → KV 4} (f : Flight b e c v l w p) (s : Squall a e c)
    {t} (ht : t ∈ disc (lane b c) w)
include f s ht

section
variable [ChartTheory]

theorem seen : Visible ((e.chart () v).pad (stop e v l t)) := by
  rw [stop,(s.legal v).pad_at (f.light ht).pos]
  exact f.light ht

theorem jet : difZ (stop e v l) t 1 = e.velocity () v (stop e v l t) := by
  obtain ⟨_,_,_,m⟩ := s.vision
  have u := m.velocity_dif (f.light ht).pos
  dsimp only [DSL.Warp.unbend] at u
  rw [((m.warp ()).rich v).slope_aff] at u
  exact u

end

variable [ArcTheory]

theorem reach : p t ∈ box (pane b) (p w) := by
  have px := flies (f.hol.apply 2)
    (fun _ hu => by rw [(f.hol.at_disc hu).difZ_apply]; exact f.flapx hu)
    ht mem_disc_self (mem_disc.mp ht)
  have py := flies f.hol (fun _ => f.flap) ht mem_disc_self (mem_disc.mp ht)
  have budget : b.tz < b.d ∧ 10*b.band < b.d :=
    by constructor <;> karith [s.dawn.roll]
  unfold lane at px py
  intro i
  fin_cases i
  · exact (py.apply 0).mono (by simp [pane]; karith [budget,s.fee,s.dawn.dp])
  · exact (py.apply 1).mono (by simp [pane]; karith [budget,s.fee,s.dawn.dp])
  · exact px.mono (by simp [pane]; karith [budget])
  · exact (py.apply 3).mono (by simp [pane]; karith [budget,s.fee])

theorem dust : p t ∈ box (frost b (Weather.dust b)) (p w) := by
  have budget : Weather.dust b < b.tz ∧ Weather.dust b < b.band :=
    by constructor <;> karith [s.dawn.roll]
  exact fun i => (f.reach s ht i).mono (by fin_cases i <;> simp [pane,frost,budget.1.le,budget.2.le])

theorem hit (h : lit b (stop e v l t)) : b.Shutter (p w) := by
  obtain ⟨q,hq,i⟩ := h
  have peer := Peer.of_chart s.dawn.regular (f.band ht) (s.dawn.band hq)
    ((f.position ht).trans i.symm)
  exact s.dawn.frost_lit (s.dawn.peer hq peer) (fun i => by simpa using (f.dust s ht i).neg)

theorem seen_lit (hw : b.Shutter (p w)) : b.Shutter (p t) :=
  s.dawn.frost_lit hw (f.dust s ht)

omit ht in
theorem stop_hol : Hol (stop e v l) (disc (lane b c) w) := by
  refine (((Spring.chart s.dawn.regular).hol _ (f.band mem_disc_self)).comp
    f.hol ?_).congr (fun _ => f.position)
  exact fun _ h => disc_anti (by karith [s.dawn.wp]) (s.dawn.dust_wide _ (f.dust s h))

theorem chart_flap :
    difZ b.ann.pocketChart (p t) (difZ p t 1) = difZ (stop e v l) t 1 := by
  refine (((f.hol.at_disc ht).hasDifZ 1).comp
    (show HolAt b.ann.pocketChart _ from
      ⟨_,(Spring.chart s.dawn.regular).hol _ (f.band ht)⟩)).difZ.symm.trans ?_
  exact difZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ _)
    (fun _ hy => f.position (disc_subset ht hy))) _

theorem low_fee [StaffTheory] : Price 0 (difZ (stop e v l) t 1) := by
  rw [← f.chart_flap s ht, ← jac_mulVec
    (show HolAt b.ann.pocketChart (p t) from
      ⟨_,(Spring.chart s.dawn.regular).hol _ (f.band ht)⟩)]
  have u : 2*b.w < 10*tilt b := by karith [s.dawn.roll]
  exact ((s.dawn.jc_price (f.band ht)).mulVec (f.flap ht)).mono (by karith [s.fee,u])

end Flight

/-! ### Resonance loss

On a chord interaction at `p` write the (properly normalized)
velocity in the approximately-standard frame as `j`. Then:

* time and angle still order one, positive;
* axial component zero in the flat-pitch case, exact pitch price
  otherwise;
* radial component bounded at price fee.

Thus by nullness the price of the time-angle difference is
governed by **twice** the pitch price in the bent case. For flat
pitch it's tiny. In either case, after the lamp corrections
(order h²), the difference has exact price. This is `echo`.
-/

namespace Squall

variable (s : Squall a e c)
include s

variable [OrthoTheory] {p} (hp : p ∈ b.ann.pocketBand)
include hp

open Geo.Meridian

theorem find_frame (u : KV 4) : ∃ j, Bulb b p *ᵥ j = u := by
  let F := Bulb b p
  let R := mink * (Fᵀ * b.ann.gPocket p)
  have m : R * F = 1 := by
    dsimp only [R,F,Bulb]
    rw [mul_assoc, (s.dawn.ortho_ok hp).basis]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [mink,Matrix.mul_apply,Fin.sum_univ_four]
  rw [mul_eq_one_comm] at m
  exact ⟨R *ᵥ u, by rw [Matrix.mulVec_mulVec,m,Matrix.one_mulVec]⟩

structure Tint (b : Book) (c : Skein) (X j : KV 4) : Prop where
  full : Price 0 j
  radial : Price c.fee (j 2)
  angle : ExactPrice 0 (j 3)
  forward : ExactPrice 0 (j 0 + j 3)
  flat : c.k = 0 → j 1 = 0
  bent : c.k ≠ 0 → ExactPrice (tilt b) (j 1)
  null : (j 0-j 3)*(j 0+j 3) = j 1^2+j 2^2
  depth : b.ann.level X ≤ 3 * c.diam

section
variable {j : KV 4} (r : Rush b c p (Bulb b p *ᵥ j))
include r

omit r in
theorem ax :
    Bulb b p 1 1 * ((b.ann.gPocket p *ᵥ Bulb b p *ᵥ j) 1) = j 1 := by
  have f := s.dawn.ortho_ok hp
  have w : ((Bulb b p)ᵀ *ᵥ b.ann.gPocket p *ᵥ Bulb b p *ᵥ j) 1 = j 1 := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Bulb,f.basis]
    simp [mink]
    rfl
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at w
  simpa [Bulb,f.ez _ (show (0:Fin 4) ≠ 1 from by decide), f.ez 2 (by decide),
    f.ez 3 (by decide)] using w

theorem rad : Price c.fee (j 2) := by
  have f := s.dawn.ortho_ok hp
  have z := r.radial
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Bulb,f.et_x,f.ez 2 (by decide),f.ey] at z
  have g := (s.dawn.bulb_diag hp 2).1
  change Price _ (Bulb b p 2 2 * _) at z
  simpa [mul_div_cancel_left₀ _ g.ne_zero] using z.div g.low

omit r in
theorem sm (i k : Fin 4) (hk : i ≠ k) (hj : |j k| ≤ 2) :
    |ortho (b.ann.gPocket p) i k * j k| ≤ 0.02 := by
  have m := (s.dawn.ortho_ok hp).bound i k
  simp [hk] at m
  rw [abs_mul]
  exact (mul_le_mul m hj (abs_nonneg _) (by norm_num)).trans (by norm_num)

omit r in
theorem leads (i : Fin 4)
    (h : ortho (b.ann.gPocket p) i i * j i ∈ Set.Icc 0.93 1.07) :
    j i ∈ Set.Icc 0.9 1.1 := by
  have m := (s.dawn.ortho_ok hp).bound i i
  rw [Matrix.one_apply_eq,abs_le] at m
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < ortho (b.ann.gPocket p) i i by karith [m])
    <;> karith [m,h.1,h.2]

theorem fore : j 0 ∈ Set.Icc 0.9 1.1 ∧ j 3 ∈ Set.Icc 0.9 1.1 := by
  have f := s.dawn.ortho_ok hp
  have y := r.angle
  have t := r.time
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Bulb,f.et_y,f.ez 3 (by decide)] at y
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Bulb,f.ez 0 (by decide)] at t
  have jr : |j 2| ≤ 2 := by
    simpa using (((s.rad hp r).high s.fee_pos).abs_lt two.low).le
  have jy : j 3 ∈ Set.Icc 0.9 1.1 := by
    apply s.leads hp
    constructor <;> karith [y,abs_le.mp (s.sm hp 3 2 (by decide) jr)]
  refine ⟨s.leads hp 0 ?_, jy⟩
  have jb : |j 3| ≤ 2 := by rw [abs_le]; constructor <;> karith [jy.1,jy.2]
  constructor <;> karith [t,abs_le.mp (s.sm hp 0 2 (by decide) jr),
    abs_le.mp (s.sm hp 0 3 (by decide) jb)]

theorem make_tint : Tint b c (b.ann.pocketChart p) j := by
  obtain ⟨t,y⟩ := s.fore hp r
  have z (h : c.k = 0) : j 1 = 0 := by rw [← s.ax hp (j := j),r.flat h,mul_zero]
  have k (h : c.k ≠ 0) : ExactPrice (tilt b) (j 1) := by
    rw [← s.ax hp (j := j)]
    simpa using (s.dawn.bulb_diag hp 1).1.mul (r.bent h)
  have et := Knot.near_one t
  have ey := Knot.near_one y
  have rad := s.rad hp r
  refine ⟨?_,rad,ey,⟨et.price.add ey.price, ?_⟩,z,k,?_,r.depth⟩
  · intro i
    fin_cases i
    · exact et.price
    · by_cases h : c.k = 0
      · change Price _ (j 1); rw [z h]; exact Price.zero
      · exact (k h).price.mono (by karith [s.dawn.roll])
    · exact rad.mono s.fee_pos.le
    · exact ey.price
  · apply ExactPrice.one.low.of_abs_le
    rw [abs_one]; exact le_trans (by karith [t.1,y.1]) (le_abs_self _)
  · have n := r.null
    rw [← Matrix.vecMul_transpose _ j, ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Bulb,(s.dawn.ortho_ok hp).basis] at n
    simp [mink, Matrix.mulVec,dotProduct,Fin.sum_univ_four] at n
    karith [n]

end
end Squall

namespace Squall
variable (s : Squall a e c)
include s

theorem hues : 0 < tint b ∧ tint b < tilt b ∧ 10*tilt b < b.d :=
  by refine ⟨?_,?_,?_⟩ <;> karith [s.dawn.roll]

theorem echo_le : echo b c ≤ 0.8*b.d := by unfold echo; split <;> karith [s.hues]

section
variable {X j} (h : Tint b c X j)
include h

theorem shade : Shade b X j (echo b c + tint b) where
  full := h.full
  axial := by
    by_cases z : c.k = 0
    · rw [h.flat z]; exact Price.zero
    rw [echo,ite_eq_right z]
    exact (h.bent z).price.mono (by karith)
  next := h.radial.mono (by
    unfold echo
    split
    · rename_i z; rw [(s.flat z).2]; karith [s.hues]
    · karith [s.hues,s.fee])
  cost := by karith [s.echo_le,s.hues]
  door v := by
    by_cases z : c.k = 0
    · rw [← (s.flat z).1]; exact h.depth
    · rw [echo, ite_eq_right z] at v; exfalso; karith [s.hues,v]

/-- The lamp-corrected longitudinal difference. Includes
correction by either k or its reciprocal. -/
theorem tone {m : K} (hm : ExactPrice (0.8*b.d) (1-m)) :
    ExactPrice (echo b c) (j 0 - m * j 3) := by
  rw [show j 0 - m * j 3 =
    (j 1^2+j 2^2)/(j 0+j 3)+(1-m)*j 3 by
      rw [← h.null,mul_div_cancel_right₀ _ h.forward.ne_zero]; ring, echo]
  have u : ExactPrice (0.8*b.d) ((1-m)*j 3) := by simpa using hm.mul h.angle
  by_cases z : c.k = 0
  · rw [ite_eq_left z,h.flat z,zero_pow (by decide),zero_add,add_comm]
    refine u.add (((h.radial.pow 2).div h.forward.low).high ?_)
    rw [(s.flat z).2]
    push_cast
    karith [s.dawn.dp]
  rw [ite_eq_right z]
  have k : ExactPrice (2*tilt b) (j 1^2) := by simpa using (h.bent z).pow 2
  have v := (k.add ((h.radial.pow 2).high (by push_cast; karith [s.fee,s.hues]))).div h.forward
  rw [sub_zero] at v
  exact v.add (u.price.high (by karith [s.hues]))

theorem beam_exact : ExactPrice (echo b c) (beam a j) := s.tone h s.dawn.gap

theorem chip_exact : ExactPrice (echo b c) (j 0 - j 3 / a.lamp.k) := by
  rw [div_eq_inv_mul]
  refine s.tone h ?_
  rw [show 1-a.lamp.k⁻¹ = -((1-a.lamp.k)/a.lamp.k) by
    have := s.dawn.k.ne_zero; field_simp; ring]
  simpa using (s.dawn.gap.div s.dawn.k).neg

end

end Squall

/-! ### Prices of Doppler speed -/

/-- Dot the velocity with any turns-frequency. -/
def speed (e : Reel) (v : KV 3) (X r : KV 4) := r ⬝ᵥ e.velocity () v X

/-- Target speed budget (negative price) for pulse harmonic one. -/
def breeze (b : Book) (c : Skein) :=
  2.4*b.d + b.clock - echo b c - c.fee

/-- Hard speed price as a function of the sheet cost. -/
def roar (b : Book) (c : Skein) (u : ℝ) :=
  -u + echo b c - 3*b.d + c.fee

namespace Squall
variable [ChartTheory] [Jump] [MeridianTheory] [PocketTheory] [G.Travel]
    [OrthoTheory] [ArcTheory] [StaffTheory]
    (s : Squall a e c)
    {p} (hp : b.Shutter p)
    (hv : Visible ((e.chart () v).pad (b.ann.pocketChart p)))
include s hp hv

theorem read :
    ∃ j, Tint b c (b.ann.pocketChart p) j ∧ ∃ z : K, ExactPrice c.fee z ∧
      ∀ r, speed e v (b.ann.pocketChart p) r = z * (r ⬝ᵥ pin b p j) := by
  have i := s.dawn.band hp
  obtain ⟨u,h,z,g,k⟩ := s.rushes i hv
  obtain ⟨j,rfl⟩ := s.find_frame i u
  exact ⟨j,s.make_tint i h,z,g,fun r => by rw [speed,k,dotProduct_smul]; rfl⟩

theorem roar_exact {r u} (h : Focused a (b.ann.pocketChart p) r u) :
    ExactPrice (roar b c u) (speed e v (b.ann.pocketChart p) r) := by
  obtain ⟨_,_,g,y,x,r,low⟩ := h
  obtain ⟨j,h,z,k,i⟩ := s.read hp hv
  rw [i,mul_comm]
  exact (s.dawn.pin_exact (s.dawn.band hp) g y x r low (s.shade h)
    (by karith [s.hues]) (s.beam_exact h)).mul k

theorem roar_tilt {r r' u reserve} (h : Tilted a (b.ann.pocketChart p) r r' u reserve) :
    ExactPrice (roar b c u) (speed e v (b.ann.pocketChart p) r) ∧
    Price (roar b c u + reserve) (speed e v (b.ann.pocketChart p) r') := by
  obtain ⟨_,_,g,y,x,r,low,t⟩ := h
  refine ⟨s.roar_exact hp hv ⟨_,_,g,y,x,r,low⟩,?_⟩
  obtain ⟨j,h,z,k,i⟩ := s.read hp hv
  rw [i]
  exact (k.price.mul (s.dawn.pin_price (s.dawn.band hp) g y x t (s.shade h)
    (by karith [s.hues]) (s.beam_exact h).price)).mono (by unfold roar; karith)

theorem breeze_exact {u : Azure} (hu : u.Valid a) {η : K} {m} (hη : ExactPrice m η) :
    ExactPrice (m - breeze b c)
      (speed e v (b.ann.pocketChart p) (η • u.r (b.ann.pocketChart p))) := by
  obtain ⟨j,h,z,k,i⟩ := s.read hp hv
  have t := (s.dawn.rate_price (s.dawn.band hp)).mul (s.chip_exact h)
  have g := t.add ((s.dawn.pure_slope hp hu h.full).high (by karith [s.echo_le,s.hues]))
  rw [add_comm _ (_ - _), sub_add_cancel] at g
  have y := g.mul s.dawn.M
  rw [div_mul_cancel₀ _ s.dawn.M.ne_zero] at y
  rw [i,smul_dotProduct,smul_eq_mul]
  convert k.mul (hη.mul y) using 1
  unfold breeze
  karith

end Squall

end

/-!
# The weather tests

We now apply the kinematics and loss computation. This also proves
the full weather law for ADS dann.
-/

section

open ZoomCalc T.Glide Place
open scoped Matrix

open Geo

variable [Request] [Design] [Forecast] [Zoom]

open DSL Campaign

variable {b : Book} {a : Atlas b} {e : Reel} {c : Skein}
    {p : KV 4} {v : KV 3}

/-! ### The weather in the aperture

We require weather compatibility of earlier palette coefficients
through broad poses. This gives visibility and velocity control on
a whole dust box. In particular, compatibility with completely
uncontrolled sky poses forces consistency on the nose.
-/

theorem vacant (b : Book) : b.yr.nextDialPrices.W < b.d := by
  change Depth.W b.yr.x < _
  eprice [b.yr.pos]

theorem Dawn.pose (d : Dawn a) (hp : b.Shutter p) {X}
    (hx : Arc X) (path : Set.MapsTo X delta (box (frost b (dust b)) p)) :
    PoseLegit b.yr X ∧ Price (2*b.d) (X 0 2) := by
  have base := path zero_mem_delta
  have y := (d.frost_lit hp base).depth
  refine ⟨⟨y.mono (by karith [vacant b,d.dp]),hx,?_⟩,y⟩
  have k : G.Wx.kappa b.yr (X 0 2) ≤ 2*b.d := G.Wx.kappa_le ..
  have m : 2*over b.yr < dust b ∧ 0 < over b.yr := by
    rw [show over b.yr = hush b by rfl]
    constructor <;> karith [d.roll]
  intro t ht i
  rw [show X t i - X 0 i = X t i - p i - (X 0 i - p i) by ring]
  refine ((path ht i).sub (base i)).mono ?_
  fin_cases i <;> simp [poseWidths,frost] <;> karith [m,k]

omit [Request] [Design] [Forecast] in
theorem unchange [ArcTheory] {F : KV 3 → KC} (h : ∀ x : K → KV 3, Arc (F ∘ x)) :
    F v = F 0 := by
  classical
  by_contra ne
  obtain ⟨r,k⟩ := exists_exact (sub_ne_zero.mpr ne)
  let x : K → KV 3 := fun t => if t = 0 then 0 else v
  have y : ∀ t ∈ delta, Price r ((F ∘ x) t - F 0) := by
    intro t _
    by_cases t0 : t = 0
    · simp [x,t0]
    simpa [x,t0] using k.price
  have ht : mon 1 ∈ delta := mem_delta.mpr ((Price.mon _).high zero_lt_one)
  apply k.low
  simpa [x,(mon_pos 1).ne'] using
    ((h x).sub (.const (F 0))).high_sub y ht zero_mem_delta

/-- A multiplier has through-weather at dust width, rather than blank. -/
structure Over (b : Book) (p : KV 4) (F : KV 3 → KV 4 → KC) : Prop where
  sky (v : KV 3) : F v (b.ann.pocketChart p) = F 0 (b.ann.pocketChart p)
  box (v : KV 3) : Hol (F v ∘ b.ann.pocketChart) (box (frost b (dust b)) p)

def flag (e : Reel) (n : ℕ) (v : KV 3) (X : KV 4) : KC :=
  flare n ((e.chart () v).pad X)

namespace Squall

variable (s : Squall a e c) [ArcTheory] [ChartTheory] (hp : b.Shutter p)
include s hp

theorem markers :
    (∀ n, Over b p (flag e n)) ∧
    (∀ n i, Over b p (fun v X => flag e n v X * (e.velocity () v X i : KC))) := by
  obtain ⟨_,_,_,_,P,h,r,w,k⟩ := s.weather
  have env (z) (hz : P z) : Over b p (fun v X => z () (v,X)) := by
    constructor
    · intro v
      obtain ⟨m,d⟩ := s.dawn.pose hp (Arc.const p) (fun _ _ => mem_box_self)
      exact unchange (F := fun x => z () (x,b.ann.pocketChart p)) (k z hz _ m d)
    · intro v X arc path
      obtain ⟨m,d⟩ := s.dawn.pose hp arc path
      exact k z hz X m d (fun _ => v)
  have y := h.access r w
  exact ⟨fun n => env _ (y.marked n),fun n i => env _ (y.velocity n i)⟩

/-- Visible somewhere throughout box. -/
theorem weatherproof
    (hv : ∃ q ∈ box (frost b (dust b)) p, Visible ((e.chart () v).pad (b.ann.pocketChart q))) :
    (∀ q ∈ box (frost b (dust b)) p, Visible ((e.chart () v).pad (b.ann.pocketChart q))) ∧
    e.velocity () v (b.ann.pocketChart p) = e.velocity () 0 (b.ann.pocketChart p) ∧
    Hol (e.velocity () v ∘ b.ann.pocketChart) (box (frost b (dust b)) p) := by
  obtain ⟨q,hq,n,h⟩ := hv
  obtain ⟨m,k⟩ := s.markers hp
  have ok : flag e (n+1) v (b.ann.pocketChart q) = 1 := flare_next h
  have ok' (u) (hu : u ∈ box (frost b (dust b)) p) :
      flag e (n+1) v (b.ann.pocketChart u) ≠ 0 := by
    intro bad
    have q1 := boxScale_mem_disc.mpr hq
    have u1 := boxScale_mem_disc.mpr hu
    have x := (hol_box_iff.mp ((m (n+1)).box v)).high_sub_disc
      (fun _ _ => flare_price _ _) q1 u1
      (by rw [← sub_add_sub_cancel _ (boxScale (frost b (dust b)) p)]
          exact High.add q1 (by simpa using High.neg u1))
    exact ExactPrice.one.low (by simpa [ok,bad] using x)
  have f (u) (hu) : flag e (n+2) v (b.ann.pocketChart u) = 1 :=
    flare_next (ok' u hu)
  refine ⟨fun u hu => ⟨_,ok' u hu⟩,funext fun i => ?_,?_⟩
  · have z := (k (n+2) i).sky v
    rw [← (m _).sky v,f _ mem_box_self] at z
    simpa using z
  · intro X arc path
    apply arc_pi_iff.mpr
    intro i
    refine (((k (n+2) i).box v) arc path).re.congr ?_
    intro t ht
    simp [f _ (path ht)]

end Squall

/-! ### Clearing probes -/

structure Search (e : Reel) (ζ : K → KC) (m : K) : Prop where
  uniform : UniformZ e.band ζ
  support (x : K) : ζ x ≠ 0 → x ∈ Set.Icc (1/2) 2
  nz : m ≠ 0

variable {ζ : K → KC} {m : K}

omit [Request] [Design] [Forecast] in
theorem Search.can {A : Type} [Arcs A] (z : Search e ζ m)
    {f : A → K} {U : Set A} {r x0}
    (h : Hol f U) (k : ∀ t ∈ U, ExactPrice r (f t))
    (d : ∀ t ∈ U, High (r + e.band) (f t - x0)) :
    Hol (fun t => ζ (f t / m)) U := by
  by_cases hm : ExactPrice r m
  · simp_rw [div_eq_mul_inv]
    refine (z.uniform.hol (x0*m⁻¹)).comp (h.mul (.const _)) ?_
    intro t ht
    rw [mem_disc, ← sub_mul]
    exact ((d t ht).mul_price hm.inv.price).mono (by karith)
  refine (Hol.const 0).congr fun t ht => Eq.symm (by_contra fun bad => hm ?_)
  have y := Knot.near_one (z.support _ bad)
  simpa [div_div_eq_mul_div, (k _ ht).ne_zero] using (k t ht).div y

namespace Squall
variable (s : Squall a e c) [ChartTheory]
include s

section lifts
variable {A R : Type} [Reps A R] {U : Set A} {v : A → KV 3} {X : A → KV 4}

theorem speed_lift {r : A → KV 4} (hv : LiftsOn v U) (hx : LiftsOn X U) (hr : LiftsOn r U) :
    LiftsOn (fun i => speed e (v i) (X i) (r i)) U := by
  obtain ⟨_,_,_,h⟩ := s.vision
  have y := (h.velocity_lifts ()).comp (hv.pair hx) (fun _ _ => trivial)
  exact LiftsOn.sum (s := Finset.univ) (fun j _ => (hr.apply j).mul (y.apply j))

theorem probe_lift (n) (z : Search e ζ m) {r : A → K}
    (hv : LiftsOn v U) (hx : LiftsOn X U) (hr : LiftsOn r U) :
    LiftsOn (fun i => probe e n ζ m (v i) (X i) (r i)) U := by
  obtain ⟨_,_,_,_,_,h,-⟩ := s.weather
  have y := (h.chart ()).pad.lifts.comp (hv.pair hx) (fun _ _ => trivial)
  exact ((flare_uniform n).lifts.comp y (fun _ _ => trivial)).mul
    (z.uniform.lifts.comp (hr.div (.const _) (fun _ _ => z.nz)) (fun _ _ => trivial))

end lifts

variable [ArcTheory]

theorem probe_clear (hp : b.Shutter p) (n) (z : Search e ζ m) {r : KV 4 → KV 4} {d : ℝ}
    (hr : Hol (r ∘ b.ann.pocketChart) (box (frost b (dust b)) p))
    (read : ∀ q ∈ box (frost b (dust b)) p,
      ∀ v, Visible ((e.chart () v).pad (b.ann.pocketChart q)) →
        ExactPrice d (speed e v (b.ann.pocketChart q) (r (b.ann.pocketChart q)))) :
    Clear b p (fun v X => probe e n ζ m v X (speed e v X (r X))) := by
  have f := (s.markers hp).1 n
  constructor
  · intro v
    unfold probe speed
    have y := f.sky v
    unfold flag at y
    rw [← y]
    by_cases l : flare n ((e.chart () v).pad (b.ann.pocketChart p)) = 0
    · rw [l,zero_mul,zero_mul]
    rw [(s.weatherproof hp ⟨p,mem_box_self,n,l⟩).2.1]
  · intro v
    have sub := s.dawn.blank_dust p
    by_cases l : ∃ q ∈ box (frost b (dust b)) p, Visible ((e.chart () v).pad (b.ann.pocketChart q))
    case neg =>
      refine (Hol.const 0).congr (fun q hq => ?_)
      dsimp only [Function.comp_apply]
      rw [probe,show flare n _ = 0 from by_contra fun bad => l ⟨q,sub hq,n,bad⟩,zero_mul]
    obtain ⟨k,_,y⟩ := s.weatherproof hp l
    have hh := hr.dotZ y
    have vel := fun q h => read q h v (k q h)
    refine ((f.box v).mono sub).mul
      (z.can (x0 := speed e v (b.ann.pocketChart p) (r (b.ann.pocketChart p)))
        (hh.mono sub) (fun _ h => vel _ (sub h)) ?_)
    intro q hq
    have budget : dust b + hush b < b.blank := by karith [s.dawn.roll]
    refine (hh.price_sub_box (q := hush b) (fun q h => (vel q h).price)
      (sub hq) mem_box_self (fun i => ?_)).high (by karith [s.band])
    exact (hq i).price.mono (by fin_cases i <;> simp [frost] <;> karith [budget])

end Squall

/-! ### Beat criterion

We need analyticity after linear demodulation along the lane. We
can establish it at a narrower width r by a Taylor estimate on the
phase to be demodulated at lane width. The pure pulse case uses the
actual lamp phase, the hard case an ambient linear phase.
-/

omit [Request] [Design] [Forecast] in
theorem plus_disc (w : K) (r) :
    Set.MapsTo (fun δ => w+δ) (disc r 0) (disc r w) :=
  fun δ h => by simpa [mem_disc] using h

omit [Request] [Design] [Forecast] in
theorem demodulate [ElemTheory] [ArcTheory] {F : K → KC} {g : K → K} {w d L r u}
    (m : L ≤ r) (cost : 0 < d + 2*r - L)
    (h : Hol g (disc L w))
    (hp : ∀ t ∈ disc L w, Price d (difZ g t 1))
    (base : difZ g w 1 = u)
    (hf : Hol (fun t => KC.wave (-g t) * F t) (disc r w)) :
    Hol (fun δ => KC.wave (-(u*δ)) * F (w+δ)) (disc r 0) := by
  have move (t) (ht : t ∈ disc L w) :=
    (flies h hp ht mem_disc_self ht).price
  have ph : Hol (fun t => KC.wave (g t - u*(t-w))) (disc r w) := by
    refine (hol_wave (g w)).comp
      ((h.mono (disc_anti m)).sub ((Hol.const u).mul (Hol.id.sub (.const _)))) ?_
    intro t ht
    have hw := h.at_disc mem_disc_self
    have v : difZ g w (t-w) = u*(t-w) := by
      simpa [base,mul_comm] using hw.difZ_dir_smul (t-w) 1
    have rem := (h.sub (.const (g w))).price_sub_difZ_disc move
      (disc_anti m ht) (mem_disc.mp ht).price
    rw [sub_self,sub_zero,hw.difZ_sub (.const _),difZ_const,sub_zero,v] at rem
    dsimp only
    rw [mem_disc,sub_right_comm]
    exact rem.high (by karith [cost])
  refine ((ph.mul hf).comp ((Hol.const w).add Hol.id) (plus_disc w r)).congr ?_
  intro δ _
  dsimp only
  rw [← mul_assoc, ← KC.wave_add]
  congr 2
  ring

theorem Squall.steps [ChartTheory] [ArcTheory] [G.Travel]
    (s : Squall a e c)
    {Y : KV 4 → KC} {u : KV 3 → KV 4 → K} {r z : ℝ}
    (m : lane b c ≤ r)
    (step : ∀ v l w p, Flight b e c v l w p →
      (∃ t ∈ disc (lane b c) w, Y (stop e v l t) ≠ 0) →
      let U := u v (stop e v l w)
      Low (-z) U ∧ Hol (fun δ => KC.wave (-(U*δ)) * Y (stop e v l (w+δ))) (disc r 0)) :
    Tests e r z u Y := by
  intro v l w n g
  obtain ⟨p,f⟩ := s.fly ⟨n,g⟩
  by_cases y : ∃ t ∈ disc (lane b c) w, Y (stop e v l t) ≠ 0
  · exact Or.inl (step v l w p f y)
  push Not at y
  refine Or.inr (fun δ h => ?_)
  dsimp only
  rw [y _ (disc_anti m (plus_disc _ _ h)),mul_zero]

/-! ### Pulse transmission -/

namespace Squall
variable (s : Squall a e c)
include s

theorem strong : lane b c + 0.2*b.d < breeze b c := by
  unfold lane breeze echo
  have k : 0 < b.clock ∧ 100*tilt b < b.d := by constructor <;> karith [s.dawn.roll]
  by_cases z : c.k = 0
  · rw [ite_eq_left z, (s.flat z).2]; karith [k,s.dawn.dp]
  · rw [ite_eq_right z]; karith [k,s.fee_pos,s.dawn.dp]

theorem short_band : e.band < 0.001*b.d := by karith [s.band,s.dawn.roll]

variable [ChartTheory] [Jump] [MeridianTheory] [PocketTheory] [G.Travel]
    [OrthoTheory] [ArcTheory] [StaffTheory] [ElemTheory]

theorem pure_test {u : Azure} (hu : u.Valid a) {η} (snow : Snow b η) :
    ∃ r z k, TestsPure e a η r z k := by
  let D := tag η - breeze b c
  let r := -D - 0.05*b.d
  have cost : 0 < D + 2*r - lane b c := by
    unfold r D
    karith [s.strong,s.dawn.dp,snow.tag_bounds]
  have m : lane b c ≤ r := by unfold r at *; karith [cost,s.dawn.dp]
  let freq := fun X => η • u.r X
  let k := fun v X => speed e v X (freq X)
  have lk : Lifts (Function.uncurry k) :=
    s.speed_lift LiftsOn.id.fst LiftsOn.id.snd ((LiftsOn.const _).smul
      (hu.wideGrad.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)))
  refine ⟨r,-D,k,{
    gap := by unfold r; karith [s.short_band,s.dawn.dp]
    cheap := s.cheap m
    lifts := lk
    probe := ?_
    tests := ?_
  }⟩
  · intro n ζ y hy supp nz
    have z : Search e ζ y := ⟨hy,supp,nz⟩
    refine ⟨s.probe_lift n z LiftsOn.id.fst LiftsOn.id.snd lk, fun p hp =>
      s.probe_clear hp n z (r := freq) (d := D) ?_ ?_⟩
    · obtain ⟨f,g⟩ := s.dawn.cart_dust hp
      exact (Hol.const η).smul ((hu.wideGrad.hol _).comp f g)
    · exact fun _ h _ y => s.breeze_exact (s.dawn.frost_lit hp h) y hu snow.exact
  intro Y hy
  apply s.steps m
  rintro v l w p f ⟨t,ht,hit⟩
  have hw := f.hit s ht (hy.support _ hit)
  have uval (t) (ht : t ∈ disc (lane b c) w) :
      ExactPrice D (k v (stop e v l t)) := by
    have z := f.seen s ht
    rw [← f.position ht] at z ⊢
    exact s.breeze_exact (f.seen_lit s ht hw) z hu snow.exact
  let g := fun t => η * a.lamp.χ (p t)
  have gdiff (t) (ht : t ∈ disc (lane b c) w) :
      difZ g t 1 = k v (stop e v l t) := by
    have z := ((f.hol.at_disc ht).hasDifZ 1).comp (s.dawn.chiAt _)
    unfold g k speed freq
    rw [((HasDifZ.const η).mul z).difZ,hu.grad _ (f.seen_lit s ht hw),
      f.chart_flap s ht,f.jet s ht,f.position ht,smul_dotProduct]
    simp
  rw [neg_neg]
  refine ⟨(uval _ mem_disc_self).low,demodulate (F := Y ∘ stop e v l) (g := g) m cost
    ?_ (fun t ht => (gdiff t ht).symm ▸ (uval t ht).price) (gdiff _ mem_disc_self) ?_⟩
  · exact (Hol.const η).mul ((s.dawn.chi_hol (p w)).comp f.hol (fun _ ht =>
      disc_anti (by karith [s.dawn.wp]) (s.dawn.dust_wide _ (f.dust s ht))))
  refine Hol.mono (((hy.box _ hw).comp f.hol (fun _ h => f.reach s h)).congr ?_) (disc_anti m)
  intro t ht
  dsimp only [Function.comp_apply,g]
  rw [f.position ht]

end Squall

/-! ### Hard transmission -/

namespace Squall

variable (s : Squall a e c)
include s

theorem quick : lane b c < 0.01*flash b := by
  unfold lane
  karith [s.dawn.roll,s.fee_pos]

theorem fast {u} (h : 0.98*flash b ≤ u) : roar b c u ≤ -(0.9*flash b) := by
  unfold roar
  karith [s.echo_le,s.dawn.roll,s.fee,h]

theorem spread [PocketTheory] [StaffTheory] [MeridianTheory] [ArcTheory] [OrthoTheory]
    (hp : b.Shutter p) {k u} (h : u ≤ 1.02*flash b)
    (f : Focused a (b.ann.pocketChart p) k u) :
    Price (-(1.05*flash b)) k := by
  obtain ⟨nz,_,price⟩ := s.dawn.axesOK (s.dawn.band hp)
  have z := price.transposeZ.mulVec (s.dawn.focused_rim hp f).1
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr nz), Matrix.transpose_one, Matrix.one_mulVec] at z
  exact z.mono (by unfold shellPrice; karith [s.dawn.roll,h])

variable [ChartTheory] [Jump] [MeridianTheory] [PocketTheory] [G.Travel]
    [OrthoTheory] [ArcTheory] [StaffTheory]

theorem probe_hush (n) (z : Search e ζ m)
    (hp : b.Shutter p) {r r' u vV w}
    (h : Tilted a (b.ann.pocketChart p) r r' u vV) (pay : w + hush b ≤ vV) :
    Hol (fun t => probe e n ζ m v (b.ann.pocketChart p)
      (speed e v (b.ann.pocketChart p) (r+t • r'))) (disc (-w) (0:K)) := by
  set X := b.ann.pocketChart p
  by_cases k : flag e n v X = 0
  · unfold flag at k
    simp only [probe,k,zero_mul]
    exact Hol.const _
  obtain ⟨d,e'⟩ := s.roar_tilt hp ⟨_,k⟩ h
  simp only [speed,add_dotProduct,smul_dotProduct,smul_eq_mul]
  have mv (t) (ht : t ∈ disc (-w) (0:K)) :
      High (roar b c u + hush b) (t * speed e v X r') := by
    rw [mem_disc,sub_zero] at ht
    exact (ht.mul_price e').mono (by karith [pay])
  refine (Hol.const _).mul (z.can (x0 := speed e v X r)
    ((Hol.const _).add (Hol.id.mul (.const _)))
    (fun t ht => d.add ((mv t ht).mono (by karith [s.dawn.roll]))) ?_)
  intro t ht
  simpa [speed] using (mv t ht).mono (add_le_add_right s.band.le (roar b c u))

variable [ElemTheory]

theorem hard_test {I R : Type} [Reps I R] {g : Lightbox b I} (ex : Exposure a g) :
    ∃ r z k, TestsEH e a g r z k := by
  let r := 0.8*flash b
  have large := s.quick
  have pos : 0 < flash b := by karith [large,s.lane_pos]
  have m : lane b c ≤ r := by unfold r; karith [large,pos]
  let k := fun v X i => speed e v X (g.grad X i)
  have lk : LiftsOn (fun z : KV 3 × KV 4 × I => k z.1 z.2.1 z.2.2)
      {z | z.2.2 ∈ g.grid} :=
    s.speed_lift LiftsOn.id.fst LiftsOn.id.snd.fst
      (ex.lifts.comp LiftsOn.id.snd (fun _ h => ⟨trivial,h⟩))
  refine ⟨r,0.9*flash b,k,{
    gap := by unfold r; karith [s.short_band,s.dawn.roll]
    cheap := s.cheap m
    lifts := lk
    probe := ?_
    tests := ?_
  }⟩
  · intro n ζ x h supp nz
    have z : Search e ζ x := ⟨h,supp,nz⟩
    refine ⟨s.probe_lift n z LiftsOn.id.fst LiftsOn.id.snd.fst lk,?_,?_⟩
    · intro p i hp hi
      obtain ⟨vel,_,_,read⟩ := ex.box _ _ hp hi
      exact s.probe_clear hp n z (r := fun X => g.grad X i) vel
        (fun q hq _ y => s.roar_exact (s.dawn.frost_lit hp hq) y (read q hq).2)
    · intro v X i _ _ _ _ hi ht pay
      obtain ⟨p,hp,rfl⟩ := ex.view _ _ hi
      refine ⟨_,s.probe_hush (v := v) n z hp ht pay,?_⟩
      intro t _ i' _ y
      unfold k; rw [y]
  intro i Y hy
  apply s.steps m
  rintro v l w p f ⟨t,ht,hit⟩
  have vue := hy.support _ hit
  have hw := f.hit s ht (ex.view _ _ vue)
  rw [← f.position ht] at vue
  obtain ⟨_,u,range,kVue⟩ := ex.box _ _ (f.seen_lit s ht hw) vue
  obtain ⟨vs,focus⟩ := kVue (p w) (fun j => by simpa using (f.dust s ht j).neg)
  have seen := f.seen s mem_disc_self
  rw [← f.position mem_disc_self] at seen
  have low := (s.roar_exact hw seen focus).low.mono (s.fast range.1)
  have pr := s.spread hw range.2 focus
  rw [f.position mem_disc_self] at low pr vs
  let X := stop e v l w
  let L : KV 4 →ₗ[K] K := ⟨⟨dotProduct (g.grad X i),dotProduct_add _⟩,by
    intro z y
    exact dotProduct_smul z (g.grad X i) y⟩
  have gh := ((f.stop_hol s).sub (Hol.const X)).linear L
  have gd (t) (ht : t ∈ disc (lane b c) w) :
      difZ (fun y => L (stop e v l y-X)) t 1 =
        g.grad X i ⬝ᵥ difZ (stop e v l) t 1 := by
    rw [((((f.stop_hol s).at_disc ht).hasDifZ 1).sub (.const X) |>.linear L).difZ, sub_zero]; rfl
  refine ⟨low,demodulate (F := Y ∘ stop e v l) (d := -(1.05*flash b)) m
    (by unfold r; karith [large,pos]) gh ?_ ?_ ?_⟩
  · intro t ht
    rw [gd t ht]
    simpa using pr.dotZ (f.low_fee s ht)
  · rw [gd w mem_disc_self,f.jet s mem_disc_self]; rfl
  refine (hy.hol X vs).comp ((f.stop_hol s).mono (disc_anti m)) ?_
  intro t ht
  exact (flies (f.stop_hol s) (fun _ hy => f.low_fee s hy) (disc_anti m ht) mem_disc_self
    (mem_disc.mp ht)).mono (by unfold r; karith [pos])

end Squall

/-! ### Assembly -/

omit [Zoom] in
theorem forecast
    [ChartTheory] [Jump] [MeridianTheory] [PocketTheory] [G.Travel]
    [OrthoTheory] [ArcTheory] [StaffTheory] [ElemTheory] [AzureTheory]
    [TransferTheory] [FilterTheory] [Pane.Factory] [ClockTheory] [GraftTheory] [Locate] :
    AuroraWeatherTheory where
  law d := by
    obtain ⟨_,hu⟩ := AzureTheory.extend d.regular d.wp d.field.clear
    exact {
      axesOK _ h := d.axesOK h
      west _ _ := fun h q => ⟨_,d.west_fix h q⟩
      axes _ t z hp := d.axes_az hp t z
      ice := Icefield.exists_ice d hu
      compass := d.compass hu
      tempo _ := d.tempo
      testsPure _ _ g h := by obtain ⟨_,s⟩ := g.wind d; exact s.pure_test hu h
      testsEH _ _ _ _ _ g h := by obtain ⟨_,s⟩ := g.wind d; exact s.hard_test h
    }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.forecast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather
