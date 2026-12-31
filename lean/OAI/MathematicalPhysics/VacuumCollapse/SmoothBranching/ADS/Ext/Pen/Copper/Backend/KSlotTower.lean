module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotCopper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerKeyPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KSep

/-!
# Waveform classes on spots: the slot backend

We set about proving `CopperTheory` (bchirp, especially slots, dormant
waves, forest).

* Prepare for using the chirp pairing at an active ticket. The one-point
  class is expressed via admission to the post grammar in the chart at
  fixed strip offset.
* Configure micro frequencies with a price hierarchy. Use these as keys
  to define a cloud. This is how we will handle waves seeing the fine
  slotting. The key offsets involve the launch mesh, and we have the
  needed width near bright spots even though there needn't be a global one.
* Our notion of `Wave` is that of this cloud, expressed in affine rather
  than slope coordinates. These are the dormant waves. Show the widths
  we have at lit points, and also compatibility with a notion of
  agreement: even though to synthesize a wave one can query distant
  points on the ruling, we'll know (in the case needed) that it respects
  agreements in the post grammar in the same grade.
* Set up local multipliers of our class: `Fires`. We can e.g. use phase
  of a small real multiplier, with no lifting or smoothness conditions
  on the multiplier needed.

This is still **without** the hard representatives themselves; see
later files for attaching these and going to the full grammar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We work in one context throughout.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open DSL ZoomCalc ChirpPair

variable [Zoom]

/-- Fix the input for this whole argument, including APIs needed. -/
class Context where
  t : Tune
  σ : Type
  β : Type
  ρ : Type
  [fin : Finite ρ]
  staff : Staff
  r : Rig t σ β ρ staff
  o : Setup t σ β ρ staff
  B : Score.Board t σ β ρ
  J : B.Page
  input : Input r o B J ⟨o.gear, fun b v => (r.snap (b,v)).stave, fun b v => o.mast (b,v)⟩
  [arcAPI : ArcTheory]
  [elemAPI : ElemTheory]
  [transferAPI : TransferTheory]
  [filterAPI : FilterTheory]
  [genericAPI : GenericTheory]
  [itgAPI : IntegrationTheory]
  [hullAPI : HullTheory]
  [sepAPI : Hull.SepTheory]
  [staveAPI : Stave.Theory]
  [shadeAPI : Stave.ShadeTheory]
  [spotAPI : SpotTheory]
  [chartAPI : ChartTheory]
  [retAPI : RetTheory]
  [pairAPI : PairTheory]
  [cloudAPI : CloudTheory]

attribute [scoped instance] Context.fin Context.genericAPI
  Context.arcAPI Context.elemAPI Context.itgAPI Context.hullAPI
  Context.sepAPI Context.staveAPI Context.shadeAPI Context.spotAPI
  Context.chartAPI Context.retAPI Context.pairAPI Context.cloudAPI
  Context.transferAPI Context.filterAPI

variable [Context]
open Context

/-- A setting for waveform classes: a wing and a movement ticket
that can move arbitrarily on that wing. -/
structure Port where
  e : Bool
  q : Ticket t.Color B.cap
  active : q.Active (r.seat.wing e)

abbrev Tk := Ticket t.Color B.cap
abbrev Deg := MI σ
abbrev Lane := staff.Lane
abbrev Case := Score.Cases β ρ
abbrev Spec := ρ → K
abbrev Clk := Clocks t.key

/-- The "launch" coordinates of the pairing: passive parameters,
strip offset, actual launch. -/
abbrev X := Tent t.key ρ
/-- Plus the slope. -/
abbrev Single := OnePt X
/-- Also a second slope (or the clock time, at the cloud level). -/
abbrev Double := TwoPt X
/-- Spot with continuous passive parameters. -/
abbrev Cell := Clk × Spec × Spot
/-- Also record scenario, for full profile readings. -/
abbrev Point := β × Cell
abbrev Prof := Profile t β ρ
/-- Profiles before introducing absolute mask time. -/
abbrev Panel := Case → Clk → K → Coord K → KC

abbrev scene : Tile.Scene β ρ := ⟨o.gear, fun b v => (r.snap (b,v)).stave, fun b v => o.mast (b,v)⟩

abbrev fee := r.key.w

theorem sound : r.Sound o B := input.sound
theorem post : B.At (Set.Iic r.seat.packet) J := input.post
theorem valid : o.gear.Valid := sound.aligned.valid
theorem com : r.Commission o B := sound.commission
theorem veiled : r.Veiled o.u := sound.veiled

theorem down : MI.Down B.D := (post.theory.sound 0).down
theorem zeroD : 0 ∈ B.D := down.zero

theorem qual (b) : Stave.Quality o.gear (fun v => (r.snap (b,v)).nom)
    (fun v => (r.snap (b,v)).stave) := (sound.good b).stave

theorem badged : o.mill.Badged r.key o.gear := sound.aligned.badged

theorem family (b) : Snap.SpotFamily r.key o.gear (fun v => r.snap (b,v)) :=
  SpotTheory.family badged (fun _ => sound.mill _) (qual b)

theorem spot (c) : (r.snap c).SpotAPI r.key o.gear :=
  (family c.1).at_snap c.2

theorem rich (c) : (r.snap c).stave.Rich o.gear (r.snap c).nom :=
  (spot c).rich

theorem booked (q : Tk) : B.sub o.book (J q) :=
  fun _ hd _ hf => post.theory.mono (fun _ => Nat.zero_le _) hd (input.holds hd hf)

/-! ## Ports -/

namespace Port
variable (p : Port)

abbrev G := J p.q
abbrev A := p.G.base
abbrev wing (c) := (r.snap c).wing p.e
abbrev pal := r.palette o p.e

theorem good : DSL.Sound B.D (t.cut (Set.Iic r.seat.packet)) p.G :=
  post.theory.sound p.q

theorem wing_rich (c) : (p.wing c).Rich o.gear (r.snap c).nom :=
  (rich c).pen p.e

theorem wing_qual (b) : Wing.Quality o.gear (fun v => p.wing (b,v)) :=
  (qual b).wing p.e

theorem varies (b) : Wing.Varies o.gear (fun v => (r.snap (b,v)).nom)
    (fun v => p.wing (b,v)) :=
  (qual b).varies p.e

theorem stocked : Wing.Stocked o.air o.gear (fun b v => (r.snap (b,v)).nom)
    (fun b v => p.wing (b,v)) :=
  com.stocked.wing p.e

theorem air (f) (h : o.air f) : p.A f :=
  booked p.q zeroD (sound.air h)

theorem vigil : B.Vigil p.G := post.vigil_at p.q

theorem basis : BasisSet p.A :=
  p.good.basisSet (fun _ => p.vigil.uniform zeroD)

theorem quality : p.pal.Quality o.gear.b o.gear.b o.gear.cost :=
  sound.palette_quality p.e

theorem vision : p.pal.Vision o.gear.b o.gear.b o.gear.cost :=
  ChartTheory.vision p.quality

theorem installed : ∃ W, o.band + o.gear.cost ≤ W ∧ p.pal.Installed W p.A :=
  (com.installed p.e).imp fun _ h => ⟨h.1, h.2.mono p.air⟩

theorem access : p.pal.Access p.A :=
  p.installed.elim fun _ h => ChartTheory.access p.quality p.basis h.2

theorem act : p.pal.Active p.A B.D (t.cut (Set.Iic r.seat.packet)) p.G where
  sound := p.good
  base := id
  hol hd hf b z := ⟨_, (p.vigil.uniform hd hf b).hol z⟩
  edge ho := post.theory.edge_active p.active
    ⟨le_refl r.seat.packet, by rw [com.edges]; exact ho⟩

/-- Width in the strip offset. Bigger ticket means we may already
have spent more width. -/
def u : ℝ := o.offset p.q - o.gear.offset

theorem base_le : o.u ≤ p.u := le_sub_iff_add_le.mpr (sound.offset_low p.q)

theorem offset_le : o.gear.offset ≤ p.u := sound.le_base.trans p.base_le

theorem u_le : p.u ≤ fee 0 :=
  (sub_le_self _ valid.offset_nonneg).trans <|
  (sound.offset_high p.q).trans (valid.cap_le.trans badged.b)

/-! ## Pairing request

Program inputs here are one-point profiles at a frugal degree,
or ones accessible along either side.
-/

abbrev leg (b v) := (p.wing (b,v)).leg

def sketch : ChirpPair.Request σ β X :=
  p.pal.request (fee 300) p.u B.D p.G p.leg o.U o.mill.B (¬ o.noPay) (fun _ _ => False)

def req : ChirpPair.Request σ β X :=
  { p.sketch with
    Program := fun d f => p.sketch.Ret d f ∧ (d ∈ o.frugal ∨ p.sketch.Accessible f) }

theorem license : Palette.License p.req where
  ret _ _ h := h.1
  access _ hd h h' _ _ := by
    rcases h.2 with h1 | h1
    · exact .inr (h'.2.resolve_left (fun h2 => sound.frugal h1 h2 hd))
    · exact .inl h1

theorem rig : p.pal.Rig (fee 300) p.u B.D p.G p.leg o.gear.cost o.U := by
  obtain ⟨_, hw, hi⟩ := p.installed
  exact RetTheory.rig {
    shape := com.nonneg
    out := com.band
    probe := hw
    width := by
      change 16 * o.gear.b + 4 * (o.band + _) ≤ _
      penfee [badged.b, com.entry, valid.cost_le]
    offset := by penfee [p.u_le]
    quality := p.quality
    basis := p.basis
    installed := hi
    g_price b v := (p.wing_rich (b,v)).g_price
    L_price b v := (p.wing_rich (b,v)).leg_price
    dif_leg b v := (p.wing_rich (b,v)).dif_leg
    L b := (p.wing_qual b).leg
    L_admit := p.stocked.leg.mono p.air
  } p.act

theorem setup : p.req.Setup o.band o.gear.cost (fee 300) (fee 1000 / 2) :=
  p.rig.setup (by
    change fee 300 + 4 * (o.band + _) < _
    penfee [com.entry, valid.cost_le, badged.b]) (by
    rw [neg_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact badged.B) p.license

theorem pair : p.req.Result (fee 1000 + 2 * fee 300) := by
  have h := PairTheory.pair p.setup
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

end Port

/-! ## Changing coordinates

We use several layouts for discs/boxes. Some helpers for rearranging products.
-/

section
omit [Context]
variable {A E : Type} [Sub A] [Sub E] [Prices A] [Prices E] {p : ℝ}

abbrev Near (p : ℝ) (x y : A) : Prop := y ∈ disc p x

variable {x y : A} {z z' : A × E}

theorem near (h : y ∈ disc p x) : Near p x y := h
theorem Near.fst (h : Near p z z') : Near p z.1 z'.1 := (mem_disc.mp h).fst
theorem Near.snd (h : Near p z z') : Near p z.2 z'.2 := (mem_disc.mp h).snd
theorem Near.pair {u v : E} (h : Near p x y) (g : Near p u v) : Near p (x,u) (y,v) :=
  (mem_disc.mp h).pair (mem_disc.mp g)
theorem Near.mono {q} (h : Near p x y) (hq : q ≤ p) : Near q x y := disc_anti hq h
end

section
omit [Context]
variable {A E F R S T : Type}
  [Sub A] [Prices A] [Arcs A] [Reps A R]
  [Sub E] [Prices E] [Arcs E] [Reps E S]
  [Sub F] [Prices F] [Arcs F] [Reps F T]

structure Easy (f : A → E) : Prop where
  lifts : Lifts f
  hol (s : Set A) : Hol f s
  maps {p} {x y} : Near p x y → Near p (f x) (f y)

theorem easyId : Easy (fun x : A => x) :=
  ⟨.id, fun _ => .id, id⟩

theorem Easy.pair {f : A → E} {g : A → F} (h : Easy f) (k : Easy g) :
    Easy (fun x => (f x, g x)) :=
  ⟨h.lifts.pair k.lifts, fun _ => (h.hol _).pair (k.hol _),
    fun e => (h.maps e).pair (k.maps e)⟩

theorem Easy.fst {f : A → E × F} (h : Easy f) : Easy (fun x => (f x).1) :=
  ⟨h.lifts.fst, fun _ => (h.hol _).fst, fun e => (h.maps e).fst⟩

theorem Easy.snd {f : A → E × F} (h : Easy f) : Easy (fun x => (f x).2) :=
  ⟨h.lifts.snd, fun _ => (h.hol _).snd, fun e => (h.maps e).snd⟩

theorem Easy.pre {p} {g : E → F} {f : A → E} (h : Easy f) (u : UniformZ p g) :
    UniformZ p (fun x => g (f x)) :=
  u.comp ⟨h.lifts, fun _ => h.hol _⟩ fun _ _ => h.maps

theorem here {D : Type} [AddCommGroup D] [Prices D] [PriceGroup D] {p} {x : D} :
    Near p x x := mem_disc_self

theorem Easy.const {D : Type} [AddCommGroup D] [Prices D] [PriceGroup D] [Arcs D] [Reps D S]
    (d : D) : Easy (fun _ : A => d) :=
  ⟨.const d, fun _ => .const d, fun _ => here⟩

end

abbrev Horizontal := Clk × Spec × Coord K
abbrev Place := K × Horizontal

def Panel.showAt (Y : Panel) (b : β) (z : Place) : KC :=
  Y (b, z.2.2.1) z.2.1 z.1 z.2.2.2

def Panel.expand (Y : Panel) : Prof :=
  arrange fun c θ x => Y c θ x.z x.a

namespace Port
variable (p : Port)

/-- Single uses slope; place uses affine coordinate. -/
def locate (c : Case) (θ : Clk) (z : K) (a : Coord K) : Single :=
  ((θ, c.2, z, a.1), (p.wing c).warp.slope a)

def openAt (b : β) (x : Single) : Place :=
  let v := x.1.2.1
  (x.1.2.2.1, x.1.1, v,
    (p.wing (b,v)).warp.unbend (x.1.2.2.2, x.2))

theorem open_locate (c θ z a) :
    p.openAt c.1 (p.locate c θ z a) = (z, θ, c.2, a) :=
  congrArg (fun d => (z, θ, c.2, d)) ((p.wing_rich c).warp.unbend_bend a)

theorem locate_open (b : β) (x : Single) :
    p.locate (b,x.1.2.1) x.1.1 x.1.2.2.1 (p.openAt b x).2.2.2
      = x :=
  Prod.ext rfl ((p.wing_rich _).warp.slope_aff _ _)

def widen (b : β) (x : Horizontal) : Horizontal :=
  (x.1, x.2.1, (p.wing (b,x.2.1)).warp.unbend x.2.2)

theorem widen_uniform (b) : UniformZ o.gear.b (p.widen b) :=
  UniformZ.id.fst.pair (easyId.snd.pre (p.vision.warp b).unbend)

theorem widen_maps {d : ℝ} (hd : 0 ≤ d) {b} {x y : Horizontal} (h : Near (d + o.gear.b) x y) :
    Near d (p.widen b x) (p.widen b y) :=
  (h.fst.mono (le_add_of_nonneg_right sound.fee)).pair
    (near ((p.vision.warp b).maps_unbend hd _ h.snd))

theorem horizontal_easy : Easy (fun x : Single => Tent.noOffset x) :=
  easyId.fst.fst.pair (easyId.fst.snd.fst.pair (easyId.fst.snd.snd.snd.pair easyId.snd))

theorem open_uniform (b) : UniformZ o.gear.b (p.openAt b) :=
  UniformZ.id.fst.snd.snd.fst.pair (horizontal_easy.pre (p.widen_uniform b))

theorem open_hol (b z) : Hol (p.openAt b) (Tent.box (fee 300) p.u z) :=
  Hol.id.fst.snd.snd.fst.pair <|
    ((p.widen_uniform b).hol (Tent.noOffset z)).comp (horizontal_easy.hol _) fun _ h =>
      disc_anti (by penfee [badged.b]) h.1

theorem open_maps {b z} :
    Set.MapsTo (p.openAt b) (Tent.box (fee 300) p.u z)
      (disc p.u (p.openAt b z).1 ×ˢ disc (fee 299) (p.openAt b z).2) :=
  fun z' h => ⟨h.2, p.widen_maps (b := b) (x := Tent.noOffset z) (y := Tent.noOffset z')
    (show 0 ≤ fee 299 by penfee []) ((near h.1).mono (by penfee [badged.b]))⟩

/-- Read panel in slope coordinates. -/
def unpack (Y : Panel) (b : β) (x : Single) : KC :=
  Y.showAt b (p.openAt b x)

theorem unpack_locate (Y : Panel) (c θ z a) :
    p.unpack Y c.1 (p.locate c θ z a) = Y c θ z a := by
  rw [unpack, open_locate]
  rfl

/-! ## Retarded coefficients in affine coordinates -/

def Ret (d : Deg) (Y : Panel) : Prop := p.req.Ret d (p.unpack Y)

/-- Condition for the post grammar at a fixed strip offset. -/
def Admit (d : Deg) (Y : Panel) (z : K) : Prop :=
  p.pal.Admits (p.G d) (fun b x => Y.showAt b (z,x))

theorem admit_iff (d Y z) :
    p.Admit d Y z ↔ p.pal.Admits (p.G d) (p.pal.sectionAt z (p.unpack Y)) := by
  have h : p.pal.sectionAt z (p.unpack Y) = (fun b x => Y.showAt b (z,x)) :=
    funext fun b => funext fun x => p.unpack_locate Y (b,x.2.1) x.1 z x.2.2
  rw [h]; rfl

theorem ret_intro {d} {Y : Panel}
    (ha : ∀ z, p.Admit d Y z)
    (hl : Hull.Good Y.showAt)
    (hh : ∀ b z x, Hol (Y.showAt b) (disc p.u z ×ˢ disc (fee 299) x)) :
    p.Ret d Y :=
  ⟨fun b => (p.open_uniform b).lifts.post (hl b),
    fun b _ => (hh b _ _).comp (p.open_hol ..) p.open_maps,
    fun z => (p.admit_iff ..).mp (ha z)⟩

theorem ret_flat {Y : Coat β ρ} {d}
    (hd : d ≤ fee 299)
    (ha : p.pal.Allows p.A Y) (hu : ∀ b, UniformZ d (Y b)) :
    p.Ret 0 (fun c _ _ a => Y c.1 (c.2,a)) := by
  refine p.ret_intro (fun _ => Palette.Admits.inert ha (fun _ => id)) ?_ ?_
  · exact fun b => LiftsOn.id.snd.snd.post (hu b).lifts
  · intro b _ x
    exact ((hu b).hol x.2).comp Hol.id.snd.snd <| fun y h => ((near h.2).mono hd).snd

namespace Ret
variable {p} {d d' : Deg} {Y Z : Panel}

theorem mul (hy : p.Ret d Y) (hz : p.Ret d' Z) (hd : d+d' ∈ B.D) :
    p.Ret (d+d') (Y * Z) :=
  p.setup.mul hd hy hz

theorem smul (hy : p.Ret d Y) (hd : d ∈ B.D) (c : KC) :
    p.Ret d (c • Y) :=
  (p.setup.stable hd).smul c hy

theorem admit (hy : p.Ret d Y) (z : K) : p.Admit d Y z :=
  (p.admit_iff ..).mpr (hy.3 z)

end Ret

theorem ret_mesh (i j) : p.Ret 0 (fun c _ _ a => (p.wing c).mesh a.1 i j) :=
  p.ret_flat (by penfee [badged.b]) ((p.stocked.mesh i j).mono p.air) fun b =>
    (easyId.fst.pair easyId.snd.fst).pre <|
      (((p.varies b).mesh.apply i).apply j).ofK

theorem hasDif_knit (c l u i) :
    HasDifZ (fun a => (p.wing c).knit a i) l u (∑ j, u j * (p.wing c).mesh l i j) := by
  have h := (p.wing_rich c).smooth.knit.holAt l
  have e : u = ∑ j, u j • Pi.single j (1 : K) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  refine ((h.hasDifZ u).apply i).congr_value ?_
  conv => lhs; rw [e, h.difZ_dir_sum]
  simp only [Finset.sum_apply, h.difZ_dir_smul]
  rfl

end Port

/-! ## Lanes -/

def lane (i : Lane) : ChirpPair.Interval :=
  ⟨Badge.center i, Badge.step staff.lanes⟩

theorem step_pos : 0 < Badge.step staff.lanes := by
  unfold Badge.step; positivity

theorem step_le : Badge.step staff.lanes ≤ 1/32 :=
  one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_left (by positivity)))

theorem step_price : ExactPrice 0 (Badge.step staff.lanes) := by
  unfold Badge.step
  rw [← Nat.cast_add_one]
  zprice [Nat.succ_ne_zero staff.lanes]

def scale (t : K) : K := 32 * ((staff.lanes : K) + 1) * t

theorem lane_scale (i : Lane) (v : K) :
    scale ((lane i).time v) = 32 * ((i.val : K) + 1) + v := by
  show _ * (Badge.center i + Badge.step staff.lanes * v) = _
  unfold Badge.center Badge.step
  field_simp

theorem lane_ok (i) : (lane i).Valid where
  step := step_price
  inner := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := abs_lt.mp (show |v| < 8 from hv)
    have hi : (i.val : K) + 1 ≤ staff.lanes := by exact_mod_cast i.isLt
    have hnon : 0 ≤ (i.val : K) := Nat.cast_nonneg _
    have h : StrictMono scale := fun _ _ e => mul_lt_mul_of_pos_left e (by positivity)
    constructor <;> apply h.lt_iff_lt.mp <;> rw [lane_scale] <;>
      unfold scale <;> linarith only [hv', hi, hnon]

theorem lane_disjoint {i j t} (hi : t ∈ (lane i).region) (hj : t ∈ (lane j).region) :
    i = j := by
  rcases hi with ⟨v, hv, e⟩
  rcases hj with ⟨u, hu, f⟩
  have g := congrArg scale (e.trans f.symm)
  rw [lane_scale, lane_scale] at g
  have hv' := abs_lt.mp (show |v| < 8 from hv)
  have hu' := abs_lt.mp (show |u| < 8 from hu)
  refine Fin.ext (le_antisymm (Nat.le_of_lt_succ ?_) (Nat.le_of_lt_succ ?_))
  · exact_mod_cast show (i.val : K) < (j.val : K) + 1 from by linarith only [g, hv', hu']
  · exact_mod_cast show (j.val : K) < (i.val : K) + 1 from by linarith only [g, hv', hu']

theorem lane_inj : Function.Injective lane := by
  intro i j e
  have h : (lane i).time 0 ∈ (lane i).region :=
    ⟨0, by show |(0 : K)| < 8; norm_num, rfl⟩
  exact lane_disjoint h (by rwa [← e])

/-! ## Cloud keys

Keys involve

* frequency for slotting the slope,
* mesh frequencies (with launch-dependent offsets),
* the extra-angle frequency (with rotation offset).

The multiplicity on the last is an ordinary integer, also used
as the weight. On the others we want even hyperinteger multiplicities
of price zero, to be able to synthesize smooth periodic cutoffs.
-/

abbrev Freq := ChirpPair.Key β X

def rotation (i : Lane) (b : β) : K :=
  (r.veil (b,0) 0).ψ (staff.batch i).2

def Port.key (p : Port) (i : Lane) (k : K) (l : Fin 3 → K) (n : ℤ) : Freq where
  freq := k * o.mill.slot + ((∑ j, l j * o.mill.off j) + (n : K) * o.mill.ψ)
  offset b x :=
    (∑ j, l j * (p.wing (b,x.2.1)).knit x.2.2.2 j) + (n : K) * rotation i b
  weight := n

def Modest (k : K) : Prop := IntK k ∧ Price 0 k

namespace Modest

theorem zero : Modest 0 := ⟨.zero, .zero⟩

theorem add {x y} (h : Modest x) (g : Modest y) : Modest (x+y) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

theorem int (n : ℤ) : Modest n := ⟨.intCast _, by zprice []⟩

structure Clear (a b : ℝ) (x : K) (off : Prop) : Prop where
  span : a ≤ b
  price : Price (-b) x
  zero : off → x = 0
  low : ¬off → Low (-a) x

theorem clear {x a y} (h : Modest x) (g : ExactPrice (-a) y) :
    Clear a a (x*y) (x = 0) where
  span := le_rfl
  price := (h.2.mul g.price).mono (zero_add _).ge
  zero hx := by rw [hx, zero_mul]
  low hx := by
    have hx' : Low 0 x := by
      refine (by zprice [] : Low 0 (1 : K)).of_abs_le ?_
      rw [abs_one]
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · exact le_trans (by linarith only [h.1.add_one_le .zero hneg]) (neg_le_abs x)
      · exact le_trans (by simpa using IntK.zero.add_one_le h.1 hpos) (le_abs_self x)
    exact (hx'.mul g.low).mono (zero_add _).le

theorem Clear.add {x a b y c d p q} (h : Clear a b x p) (g : Clear c d y q) (gap : d < a) :
    Clear c b (x+y) (p ∧ q) where
  span := g.span.trans (gap.le.trans h.span)
  price := h.price.add (g.price.mono (neg_le_neg (gap.le.trans h.span)))
  zero hp := by rw [h.zero hp.1, g.zero hp.2, add_zero]
  low hp := by
    by_cases hx : p
    · rw [h.zero hx, zero_add]
      exact g.low fun hy => hp ⟨hx, hy⟩
    · exact ((h.low hx).add (g.price.high (neg_lt_neg gap))).mono
        (neg_le_neg (g.span.trans gap.le))

end Modest

namespace Port
variable (p : Port)

theorem freq_ext {k k' : Freq} (a : k.freq = k'.freq) (b : k.offset = k'.offset)
    (c : k.weight = k'.weight) : k = k' := by
  cases k; cases k'; congr

theorem key_zero (i) : p.key i 0 0 0 = 0 := by
  apply freq_ext
  · change _ = (0 : K)
    simp [key]
  · funext b x
    change _ = (0 : K)
    simp [key]
  · rfl

theorem key_add (i k l n k' l' n') :
    p.key i (k+k') (l+l') (n+n') = p.key i k l n + p.key i k' l' n' := by
  apply freq_ext
  · change _ = (p.key i k l n).freq + (p.key i k' l' n').freq
    simp only [key, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    ac_rfl
  · funext b x
    change _ = (p.key i k l n).offset b x + (p.key i k' l' n').offset b x
    simp only [key, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    ac_rfl
  · rfl

def Keys (i : Lane) : Set Freq :=
  {f | ∃ k l n, Modest k ∧ (∀ j, Modest (l j)) ∧ p.key i k l n = f}

theorem keys_price {i f} (h : f ∈ p.Keys i) :
    Price (-fee 100000) f.freq ∧ (f ≠ 0 → Low (-fee 50000) f.freq) := by
  obtain ⟨k,l,n,hk,hl,rfl⟩ := h
  have h0 : ExactPrice (-fee 80000) (o.mill.off 0) := badged.off 0
  have h1 : ExactPrice (-fee 70000) (o.mill.off 1) := badged.off 1
  have h2 : ExactPrice (-fee 60000) (o.mill.off 2) := badged.off 2
  have h01 := ((hl 0).clear h0).add ((hl 1).clear h1) (by penfee [])
  have h012 := h01.add ((hl 2).clear h2) (by penfee [])
  have hψ := h012.add ((Modest.int n).clear badged.ψ) (by penfee [])
  have c : Modest.Clear (fee 50000) (fee 100000) (p.key i k l n).freq
      (k = 0 ∧ ((l 0 = 0 ∧ l 1 = 0) ∧ l 2 = 0) ∧ (n : K) = 0) := by
    simp only [key, Fin.sum_univ_three]
    exact (hk.clear badged.slot).add hψ (by penfee [])
  refine ⟨c.price, fun hf => c.low ?_⟩
  rintro ⟨rfl, ⟨⟨e0,e1⟩,e2⟩, en⟩
  have el : l = 0 := by funext j; fin_cases j <;> assumption
  exact hf (by rw [el, Int.cast_eq_zero.mp en, p.key_zero])

theorem dif_key {u} (hu : u ∈ p.req.dirs) (i k l n b x) :
    difZ ((p.key i k l n).offset b) x u =
      ∑ j, l j * ∑ m, u.2.2.2 m * (p.wing (b,x.2.1)).mesh x.2.2.2 j m := by
  let c := (b,x.2.1)
  let F (x : X) j := l j * (p.wing (b,x.2.1)).knit x.2.2.2 j
  let D j := l j * ∑ m, u.2.2.2 m * (p.wing c).mesh x.2.2.2 j m
  have hF (j) : HasDifZ (fun x => F x j) x u (D j) := by
    refine ((p.hasDif_knit c x.2.2.2 u.2.2.2 j).const_smul (l j)).congr_line ?_
    refine Filter.Eventually.of_forall fun t => ?_
    show _ = l j * (p.wing (b,x.2.1 + t • u.2.1)).knit _ j
    rw [hu.2, smul_zero, add_zero]
    rfl
  have h : HasDifZ (fun x => ∑ j, F x j) x u (∑ j, D j) :=
    HasDifZ.sum fun j _ => hF j
  exact ((h.add (.const ((n : K) * rotation i b))).congr_value (add_zero _)).difZ

theorem ret_dif_key {u} (hu : u ∈ p.req.dirs) (i k l n) :
    p.req.Ret 0 (fun b z => (difZ ((p.key i k l n).offset b) z.1 u : K)) := by
  let M (j m) : FieldOn β Single :=
    fun b z => (p.wing (b,z.1.2.1)).mesh z.1.2.2.2 j m
  have hm (j m) : p.req.Ret 0 (M j m) := p.ret_mesh j m
  have s := p.setup.stable zeroD
  have h : p.req.Ret 0 (∑ j, (l j : KC) • ∑ m, (u.2.2.2 m : KC) • M j m) :=
    s.sum fun j _ => s.smul _ (s.sum fun m _ => s.smul _ (hm j m))
  refine Eq.mpr (congrArg (p.req.Ret 0) ?_) h
  funext b z
  simp only [p.dif_key hu, KC.ofK_sum, KC.ofK_mul, Finset.sum_apply, Pi.smul_apply]; rfl

def thread (b : β) (x : X) : Fin 3 → K :=
  (p.wing (b,x.2.1)).knit x.2.2.2

theorem thread_uniform (b) : UniformZ o.gear.b (p.thread b) :=
  (easyId.snd.fst.pair easyId.snd.snd.snd).pre (p.wing_qual b).knit

theorem keys_offset {i f} (h : f ∈ p.Keys i) (b) : UniformZ o.gear.b (f.offset b) := by
  obtain ⟨k,l,n,_,_,rfl⟩ := h
  suffices e : UniformZ o.gear.b (fun x => ∑ j, l j * p.thread b x j) from
    e.add' (.const ((n : K) * rotation i b))
  exact UniformZ.sum' (f := fun x j => l j * p.thread b x j)
    fun j _ => (UniformZ.const _).mul' ((p.thread_uniform b).apply j)

theorem keys_hol {i f} (h : f ∈ p.Keys i) (b x) {w} (hw : fee 100000 ≤ w)
    (hd : Set.MapsTo (p.thread b) (disc w x) (disc 0 (p.thread b x))) :
    Hol (f.wave b) (disc w (x, 0)) := by
  let rad (z : X × K) := f.offset b z.1 + f.freq * z.2
  have hr : UniformZ w rad :=
    ((p.keys_offset h b).mono' (by penfee [hw, badged.b])).pre_fst.add'
      ((UniformZ.const _).mul' UniformZ.id.snd)
  refine (UniformZ.wave.hol (rad (x,0))).comp (hr.hol _) ?_
  intro y hy
  rw [mem_disc]
  simp only [rad]
  rw [add_sub_add_comm, ← mul_sub]
  refine High.add ?_ (((p.keys_price h).1.mul_high (mem_disc.mp (near hy).snd)).mono
    (by penfee [hw]))
  obtain ⟨k,l,n,_,hl,rfl⟩ := h
  have hd' := mem_disc.mp (hd (near hy).fst)
  simp only [key, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  exact .sum fun j _ => ((hl j).2.mul_high (hd'.apply j)).mono (zero_add _).ge

theorem compact_cell (A : Type) {R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R] (q : ℝ) :
    ∃ s : Set A, CompactZ s ∧ ∀ ⦃x⦄, Price q x → x ∈ s := by
  let m : MeasureZ A := boxZ (Cart.const (-mon (q-1))) (Cart.const (mon (q-1)))
  refine ⟨_, m.compact_set, fun x hx i => ?_⟩
  rw [Cart.coord_const, Cart.coord_const]
  exact Set.Icc_subset_uIcc (abs_le.mp <|
    ((Cart.price_iff.mp hx i).high (sub_lt_self _ one_pos)).abs_lt_mon.le)

theorem thread_disc (b) (q : ℝ) : ∃ w, fee 100000 ≤ w ∧ ∀ x, Price q x →
    Set.MapsTo (p.thread b) (disc w x) (disc 0 (p.thread b x)) := by
  obtain ⟨_, hs, mem⟩ := compact_cell X q
  obtain ⟨w,hw⟩ := hs.uniform ((p.thread_uniform b).lifts.restrict _) 1
  refine ⟨max (fee 100000) (max q w), le_max_left .., fun x hx y hy => ?_⟩
  have d := (mem_disc.mp hy).price.mono (le_max_right ..)
  have gy := (d.mono (le_max_left ..)).add hx
  rw [sub_add_cancel] at gy
  exact (hw y (mem gy) x (mem hx) (d.mono (le_max_right ..))).high one_pos

def cloud : Cloud σ β X where
  q := p.req
  lanes := Set.range lane
  keys I := {k | ∀ i, lane i = I → k ∈ p.Keys i}

theorem key_mem {i k} (h : k ∈ p.Keys i) : k ∈ p.cloud.keys (lane i) :=
  fun _ e => (lane_inj e).symm ▸ h

theorem U_le : p.cloud.q.U ≤ fee 0 :=
  sound.le_band.trans com.entry

theorem cloud_setup : p.cloud.Setup (fee 1000 + 2 * fee 300) where
  toAlg := p.setup.toAlg
  dirs := p.setup.dirs
  u_nonneg := p.setup.u_nonneg
  u_le_w := p.U_le.trans (by penfee [])
  dif := p.setup.dif
  g b := horizontal_easy.snd.lifts.post (p.wing_qual b).warp.g.lifts
  guard := p.setup.guard
  edge ha hf h := p.setup.edge ha hf {
    uniform := h.uniform.mono' sound.le_band
    support := h.support
    separation := h.separation
  }
  pair := p.pair.toWorks
  valid := by rintro _ ⟨i,rfl⟩; exact lane_ok i
  disjoint := by
    rintro _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ hi hj
    exact congrArg lane (lane_disjoint hi hj)
  key_zero _ i _ := ⟨0,0,0,.zero, fun _ => .zero, p.key_zero i⟩
  key_add _ hf hg i e := by
    obtain ⟨k,l,n,hk,hl,rfl⟩ := hf i e
    obtain ⟨k',l',n',hk',hl',rfl⟩ := hg i e
    exact ⟨k+k',l+l',n+n', hk.add hk', fun j => (hl j).add (hl' j), p.key_add ..⟩
  key_steep := by
    rintro _ f ⟨i,rfl⟩ hf hne hlow
    exact (p.keys_price (hf i rfl)).2 hne (hlow.high (by penfee [p.U_le]))
  offset := by
    rintro _ f ⟨i,rfl⟩ hf b
    exact (p.keys_offset (hf i rfl) b).lifts
  common b q := by
    obtain ⟨w, hw, e⟩ := p.thread_disc b q
    refine ⟨w, ?_⟩
    rintro _ f ⟨i,rfl⟩ hf x hx
    have h := hf i rfl
    exact ⟨(p.keys_price h).1.mono (neg_le_neg hw),
      ((p.keys_offset h b).mono' (by penfee [badged.b, hw])).hol _,
      p.keys_hol h b x hw (e _ hx)⟩
  dif_offset := by
    rintro _ f u ⟨i,rfl⟩ hf hu
    obtain ⟨k,l,n,_,_,rfl⟩ := hf i rfl
    exact p.ret_dif_key hu i k l n

theorem works : p.cloud.Works := CloudTheory.cloud p.cloud_setup

end Port

/-! ## Wave in affine coordinates -/

namespace Point

variable (x : Point)

def c : Case := (x.1,x.2.2.1)
def θ : Clk := x.2.1
def sp : Spot := x.2.2.2
def z := x.sp.z
def a := x.sp.a
def l := x.sp.l
def t := x.sp.t
def snap := r.snap x.c

/-- Read a profile at this point. -/
def see (f : Prof) : KC := f x.1 x.2

def of (u : Case) (θ : Clk) (sp : Spot) : Point :=
  (u.1, θ, u.2, sp)

theorem see_mul (f g : Prof) : x.see (f*g) = x.see f * x.see g := rfl

end Point

/-- Form the profile to read these values. -/
def printAt (f : Point → KC) : Prof :=
  fun b z => f (b,z)

theorem via_point {f g : Prof} (e : ∀ x : Point, x.see f = x.see g) : f = g :=
  funext fun b => funext fun z => e (b,z)

/-- Pointwise support condition. -/
def Lives (S : Set Point) (f : Prof) : Prop := ∀ x : Point, x.see f ≠ 0 → x ∈ S

namespace Port
variable (p : Port)

def single (x : Point) : Single :=
  p.locate x.c x.θ x.z x.a

def bend (b : β) (y : Cell) : Double :=
  let x : Point := (b,y)
  (p.single x, x.t)

def unbend (b : β) (y : Double) : Cell :=
  let z := p.openAt b y.1
  (z.2.1, z.2.2.1, z.1, z.2.2.2, y.2)

theorem unbend_bend (b y) : p.unbend b (p.bend b y) = y := by
  let x : Point := (b,y)
  exact congrArg (fun z : Place => (z.2.1, z.2.2.1, z.1, z.2.2.2, x.t))
    (p.open_locate x.c x.θ x.z x.a)

theorem bend_unbend (b y) : p.bend b (p.unbend b y) = y :=
  Prod.ext (p.locate_open b y.1) rfl

theorem unbend_lifts (b) : Lifts (p.unbend b) :=
  have h : Lifts (fun y : Double => p.openAt b y.1) :=
    LiftsOn.id.fst.post (p.open_uniform b).lifts
  h.snd.fst.pair (h.snd.snd.fst.pair (h.fst.pair (h.snd.snd.snd.pair LiftsOn.id.snd)))

def loom (y : Cell) : X :=
  (y.1, y.2.1, y.2.2.z, y.2.2.l)

def coords (y : Cell) : Spec × Coord K :=
  (y.2.1, y.2.2.a)

theorem loom_easy : Easy loom :=
  easyId.fst.pair (easyId.snd.fst.pair
    (easyId.snd.snd.fst.pair easyId.snd.snd.snd.fst.fst))

theorem coords_easy : Easy coords :=
  easyId.snd.fst.pair easyId.snd.snd.snd.fst

theorem bend_uniform (b) : UniformZ o.gear.b (p.bend b) :=
  ((loom_easy.pre UniformZ.id).pair
    (coords_easy.pre (p.wing_qual b).warp.slope)).pair UniformZ.id.snd.snd.snd.snd

theorem bend_maps {d} (hd : 0 ≤ d) (b) {x y} (h : Near (d + o.gear.b) x y) :
    Near d (p.bend b x) (p.bend b y) :=
  have h' := h.mono (le_add_of_nonneg_right sound.fee)
  have hy := near ((p.vision.warp b).maps_bend hd _ (coords_easy.maps h))
  ((loom_easy.maps h').pair hy.snd.snd).pair h'.snd.snd.snd.snd

def toSlope (f : Prof) : Cloud.Profile β X :=
  fun b y => f b (p.unbend b y)

def toAffine (f : Cloud.Profile β X) : Prof :=
  fun b y => f b (p.bend b y)

theorem slope_affine (f) : p.toSlope (p.toAffine f) = f :=
  funext fun b => funext fun y => congrArg (f b) (p.bend_unbend b y)

theorem slope_bend (f b y) : p.toSlope f b (p.bend b y) = f b y :=
  congrArg (f b) (p.unbend_bend b y)

theorem affine_slope (f) : p.toAffine (p.toSlope f) = f :=
  funext fun b => funext (p.slope_bend f b)

/-- Slot waveform class with a debt, before including
representatives and twists. -/
def Wave (d : Deg) (j : ℤ) (f : Prof) : Prop :=
  p.cloud.Wave d j (p.toSlope f)

theorem wave_stable (d j) : Hull.Stable (p.Wave d j) := by
  have ns : Hull.IsNormal p.toSlope := Hull.normal_pull id p.unbend_lifts
  have na : Hull.IsNormal p.toAffine := Hull.normal_pull id fun b => (p.bend_uniform b).lifts
  have st : Hull.Stable (p.cloud.Wave d j) := Hull.stable
  refine (Hull.stable_good.comap st ns).congr fun f =>
    ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact p.affine_slope f ▸ na.good (st.good h)

variable {p} {d d' : Deg} {j j' : ℤ} {f f' : Prof}

theorem wave_affine {g} (h : p.cloud.Wave d j g) : p.Wave d j (p.toAffine g) := by
  rw [Wave, slope_affine]; exact h

theorem Wave.mul (h : p.Wave d j f) (h' : p.Wave d' j' f') (hd : d+d' ∈ B.D) :
    p.Wave (d+d') (j+j') (f*f') :=
  p.works.mul hd h h'

theorem Ret.wave {Y} (hy : p.Ret d Y) (hd : d ∈ B.D) :
    p.Wave d 0 Y.expand :=
  p.works.atW hd hy

theorem Wave.good (h : p.Wave d j f) : Hull.Good f :=
  (p.wave_stable d j).good h

/-! ## Dependence on ticket -/

private theorem mono_ret {e q q' hp hp'} (he : q ≤ q') (hd : d ∈ B.D) {g}
    (h : (Port.mk e q hp).req.Ret d g) :
    (Port.mk e q' hp').req.Ret d g :=
  ⟨h.1,
   fun b z => (h.2 b z).mono fun _ k =>
    ⟨k.1, disc_anti (sub_le_sub (sound.offset_mono he) le_rfl) k.2⟩,
   fun z => (h.3 z).mono (fun _ => post.theory.mono he hd)⟩

theorem Wave.mono {p' : Port} (h : p.Wave d j f) (hd : d ∈ B.D)
    (ee : p.e = p'.e) (he : p.q ≤ p'.q) :
    p'.Wave d j f := by
  rcases p with ⟨e,q,hp⟩
  rcases p' with ⟨e',q',hp'⟩
  change e = e' at ee
  subst e'
  let p' := Port.mk e q' hp'
  exact (Port.mk e q hp).cloud.mono
    (Ret := p'.req.Ret) (Program := p'.req.Program)
    (fun _ _ hx hy => mono_ret he hx hy)
    (fun _ _ hx hy => ⟨mono_ret he hx hy.1, hy.2⟩) hd h

/-! ## Widths on lit spots -/

variable (p)

abbrev Lit (x : Point) : Prop := (p.wing x.c).Lit x.a

variable {x : Point}

theorem slope_abs (h : p.Lit x) : |(p.single x).2| ≤ 1 :=
  abs_le.mpr ((p.wing_rich _).aperture.slope h)

theorem slope_price (h : p.Lit x) : Price 0 (p.single x).2 :=
  Price.one.of_abs_le ((p.slope_abs h).trans (le_abs_self 1))

theorem thread_lit (h : p.Lit x) :
    Set.MapsTo (p.thread x.1) (disc (fee 100010) (loom x.2))
      (disc 0 (p.thread x.1 (loom x.2))) := by
  intro y hy
  have m : Near (fee 100010) (x.c.2, x.a) (y.2.1, y.2.2.2, x.a.2) :=
    (near hy).snd.fst.pair ((near hy).snd.snd.snd.pair here)
  have v := (p.varies x.1).motion h (m.mono (by penfee [badged.b])) (mem_disc.mp m).price
  exact v.knit.high (by penfee [badged.stitch, badged.b])

variable {p}

theorem Wave.hol_lit (h : p.Wave d j f) (hd : d ∈ B.D) (hx : p.Lit x) :
    Hol (f x.1) (disc (fee 100020) x.2) := by
  have hs : Hol (p.toSlope f x.1) (disc (fee 100010) (p.bend x.1 x.2)) := by
    refine p.works.hol x.1 (p.single x) hd h (by penfee [p.U_le]) ?_ ?_ ?_ x.t
    · exact fun g hg => ((p.setup.width hd hg x.1).hol _).mono (disc_anti (by penfee []))
    · exact fun μ g hg v hv =>
        (p.pair.hol hd hg x.1 (p.single x, v) (p.slope_price hx) hv).mono
          (disc_anti (by penfee []))
    · rintro _ ⟨i,rfl⟩ k hk
      exact p.keys_hol (hk i rfl) x.1 (loom x.2) (by penfee []) (p.thread_lit hx)
  have hb := (p.bend_uniform x.1).mono' (show o.gear.b ≤ fee 100020 by penfee [badged.b])
  refine (hs.comp (hb.hol x.2) (fun y hy => ?_)).congr fun _ _ => p.slope_bend f _ _
  exact p.bend_maps (d := fee 100010) (x := x.2) (y := y) (by penfee []) x.1
    ((near hy).mono (by penfee [badged.b]))

theorem Wave.uniform (h : p.Wave d j f) (hd : d ∈ B.D) (hs : Lives {x | p.Lit x} f)
    (b) : UniformZ (fee 100020) (f b) := by
  refine ⟨h.good b, fun y => ?_⟩
  by_cases hy : ∃ z ∈ disc (fee 100020) y, f b z ≠ 0
  · obtain ⟨z,hz,ne⟩ := hy
    rw [← disc_eq hz]
    exact h.hol_lit (x := (b,z)) hd (hs (b,z) ne)
  · exact (Hol.const 0).congr fun z hz => (not_ne_iff.mp fun ne => hy ⟨z,hz,ne⟩).symm

/-! ## Preserving agreements

Without veil or payments the paired profile *at each dummy value*
comes from an ordinary retarded profile; this gives preservation
of certain agreements between scenarios even without doing an
average. Cf. `Snap.Echo`.
-/

variable (p)

def Face (x : Point) : Prop := x.snap.face p.e x.sp

variable {p}

theorem Face.info (h : p.Face x) : x.snap.SpotFace o.gear p.e x.sp :=
  (spot x.c).face h

theorem Face.lit (h : p.Face x) : p.Lit x :=
  h.info.lit

theorem Face.flare (h : p.Face x) (n) :
    flare n ((p.wing x.c).chart.light x.a) = 1 := by
  rw [show (p.wing x.c).chart.light x.a = 1 from h.info.light]
  apply ChartTheory.flare_one
  rw [mul_one]
  exact one_le_pow₀ (by norm_num)

theorem Face.open_hit (h : p.Face x) (hd : d ∈ B.D) {g}
    (hg : p.G d g) (θ) :
    Hol (fun y => g x.1 (θ,x.c.2,y)) (disc (fee 0) (x.snap.hit p.e x.sp)) := by
  have ho := input.opened hd hg x.1 θ x.c.2 (x.snap.hit p.e x.sp)
    (.inr ⟨p.e, (p.wing_rich x.c).bright_pad h.lit x.z⟩)
  exact ho.comp ((Hol.const θ).pair ((Hol.const x.c.2).pair .id))
    fun _ hy => here.pair (here.pair (near hy))

structure Match (p : Port) (d : Deg) (x y : Point) : Prop where
  dry : o.noPay
  veil : r.veil = 0
  face : p.Face x
  face' : p.Face y
  clocks : y.θ = x.θ
  z : y.z = x.z
  t : y.t = x.t
  hit : y.snap.hit p.e y.sp = x.snap.hit p.e x.sp
  center : y.snap.center p.e y.sp = x.snap.center p.e x.sp
  knit (j : Fin 3) : IntK ((p.wing y.c).knit y.l j - (p.wing x.c).knit x.l j)
  agree : Agree (p.G d) x.c y.c (x.snap.hit p.e x.sp)

variable {y : Point}

theorem Match.spread (m : p.Match d x y) (hd : d ∈ B.D) :
    Agree (p.G d) x.c y.c (x.snap.center p.e x.sp) := by
  refine ChartTheory.spread (r := fee 0) m.agree
    (fun _ hg => p.good.dx hd hg) ?_ ?_
  · intro g hg θ
    exact ⟨m.face.open_hit hd hg θ, m.hit ▸ m.face'.open_hit hd hg θ⟩
  · exact (m.face.info.posed.hit_small.high (show fee 0 < _ by
      penfee [badged.pitch, badged.b])).sub_symm

theorem Match.ret (m : p.Match d x y) (hd : d ∈ B.D) {g} (hg : p.req.Ret d g) :
    g x.1 (p.single x) = g y.1 (p.single y) := by
  obtain ⟨f,hf,e⟩ := hg.3 x.z 0
  have read (u : Point) (hu : p.Face u) (hz : u.z = x.z) :
      g u.1 (p.single u) = f u.1 (u.θ,u.c.2,u.snap.center p.e u.sp) := by
    have h := e u.1 u.θ u.c.2 u.a ((hu.flare 0).trans_ne one_ne_zero)
    rw [← hz] at h
    exact h
  rw [read x m.face rfl, read y m.face' m.z, m.center, m.clocks]
  exact m.spread hd hf _

theorem Match.key (m : p.Match d x y) {i k} (hk : k ∈ p.Keys i) (v) :
    k.wave x.1 ((p.single x).1,v) = k.wave y.1 ((p.single y).1,v) := by
  obtain ⟨a,l,n,_,hl,rfl⟩ := hk
  symm
  apply KC.wave_eq_wave_iff.mpr
  rw [add_sub_add_right_eq_sub]
  have r0 : rotation i y.1 = rotation i x.1 := by unfold rotation; rw [m.veil]; rfl
  simp only [Port.key, r0, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_induction _ _ (fun _ _ => IntK.add) .zero (fun j _ => (hl j).1.mul (m.knit j))

theorem Match.atom (m : p.Match d x y) (hd : d ∈ B.D) {g} (hg : p.cloud.Atom d j g) :
    g x.1 (p.single x, x.t) = g y.1 (p.single y, y.t) := by
  rw [m.t]
  cases hg with
  | low _ _ h => exact congrArg (_ * ·) (m.ret hd h)
  | @slot I k μ Y hi hk h _ =>
    obtain ⟨i,rfl⟩ := hi
    let v := (lane i).read x.t
    have he := p.pair.frozen (fun hp => hp m.dry) hd h v
    exact congrArg₂ (· * ·) (m.key (hk i rfl) v) (m.ret hd he)

theorem Match.wave (m : p.Match d x y) (hd : d ∈ B.D) (h : p.Wave d j f) :
    x.see f = y.see f := by
  unfold Point.see
  rw [← p.slope_bend f, ← p.slope_bend f y.1]
  exact (Hull.elim h (Hull.stable_eqAt x.1 (p.single x, x.t) y.1 (p.single y, y.t))
    (fun _ hg good => ⟨good, m.atom hd hg⟩)).2

end Port

theorem Lives.mul {S f} (h : Lives S f) (g) : Lives S (f*g) :=
  fun x hx => h x (left_ne_zero_of_mul hx)

theorem Lives.mono {S T f} (h : Lives S f) (s : S ⊆ T) : Lives T f :=
  fun x hx => s (h x hx)

theorem Lives.mul_congr {S f g g'} (h : Lives S f) (e : ∀ x ∈ S, x.see g = x.see g') :
    f*g = f*g' := by
  refine via_point fun x => ?_
  rw [x.see_mul, x.see_mul]
  by_cases hx : x.see f = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [e x (h x hx)]

namespace Port

/-! ## Multipliers

Often we need closure under multiplying by something on a given
aperture or slot. There's no need to make the multiplier itself
the restriction of a wave.
-/

structure Fires (p : Port) (d : Deg) (j : ℤ) (S : Set Point) (F : Point → KC) : Prop where
  apply {a n f} : p.Wave a n f → Lives S f → a+d ∈ B.D →
    p.Wave (a+d) (n+j) (f * printAt F)

/-- A real multiplier of grade and debt zero. -/
def Glows (p : Port) (S : Set Point) (F : Point → K) : Prop :=
  p.Fires 0 0 S (fun x => F x)

variable {p : Port} {d d' : Deg} {j j' : ℤ} {S T : Set Point} {F G : Point → KC}

theorem Wave.fires {f} (h : p.Wave d j f) :
    p.Fires d j S (fun x => x.see f) :=
  ⟨fun k _ hd => k.mul h hd⟩

/-- It suffices to produce a multiplier if the degree is available. -/
theorem fires_of_degree (h : d ∈ B.D → p.Fires d j S F) :
    p.Fires d j S F :=
  ⟨fun k s hd => (h (down.mem hd le_add_self)).apply k s hd⟩

theorem Ret.fires {Y} (h : p.Ret d Y) :
    p.Fires d 0 S (fun x => Y x.c x.θ x.z x.a) :=
  fires_of_degree fun hd => (h.wave hd).fires

theorem ret_glows {Y : Case → Clk → K → Coord K → K}
    (h : p.Ret 0 (fun c θ z a => Y c θ z a)) :
    p.Glows S (fun x => Y x.c x.θ x.z x.a) :=
  h.fires

namespace Fires

theorem mono (h : p.Fires d j T F) (s : S ⊆ T) : p.Fires d j S F :=
  ⟨fun k l => h.apply k (l.mono s)⟩

theorem congr (h : p.Fires d j S F) (e : ∀ x ∈ S, F x = G x) : p.Fires d j S G := by
  refine ⟨fun k l hd => ?_⟩
  rw [← l.mul_congr (g := printAt F) (g' := printAt G) e]
  exact h.apply k l hd

theorem zero : p.Fires d j S (fun _ => 0) :=
  Wave.fires (p.wave_stable d j).zero

theorem add (h : p.Fires d j S F) (g : p.Fires d j S G) :
    p.Fires d j S (fun x => F x + G x) := by
  refine ⟨fun k l hd => ?_⟩
  have w := (p.wave_stable _ _).add (h.apply k l hd) (g.apply k l hd)
  rw [← mul_add] at w
  exact w

theorem sum {ι : Type} {s : Finset ι} {f : Point → ι → KC}
    (h : ∀ i ∈ s, p.Fires d j S (fun x => f x i)) :
    p.Fires d j S (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul (h : p.Fires d j S F) (g : p.Fires d' j' S G) :
    p.Fires (d+d') (j+j') S (fun x => F x * G x) := by
  refine ⟨fun k l hd => ?_⟩
  rw [← add_assoc] at hd
  have w := g.apply (h.apply k l (down.mem hd le_self_add)) (l.mul _) hd
  rw [mul_assoc, add_assoc, add_assoc] at w
  exact w

theorem const (c : KC) : p.Fires 0 0 S (fun _ => c) :=
  have h : p.Ret 0 (fun _ _ _ _ => c) := p.setup.coeffs.const c
  h.fires

theorem pre (h : p.Fires 0 0 S F) (g : p.Fires d j S G) :
    p.Fires d j S (fun x => F x * G x) := by
  simpa only [zero_add] using h.mul g

theorem post (h : p.Fires d j S F) (g : p.Fires 0 0 S G) :
    p.Fires d j S (fun x => F x * G x) := by
  simpa only [add_zero] using h.mul g

theorem neg (h : p.Fires d j S F) : p.Fires d j S (fun x => - F x) :=
  ((const (-1)).pre h).congr fun _ _ => neg_one_mul _

theorem sub (h : p.Fires d j S F) (g : p.Fires d j S G) :
    p.Fires d j S (fun x => F x - G x) :=
  (h.add g.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

theorem pow (h : p.Fires d j S F) (n : ℕ) : p.Fires (n • d) (n • j) S (fun x => F x ^ n) := by
  induction n with
  | zero => simp only [zero_smul, pow_zero]; exact const 1
  | succ n ih => simp only [succ_nsmul, pow_succ]; exact ih.mul h

theorem pow' (h : p.Fires 0 0 S F) (n : ℕ) : p.Fires 0 0 S (fun x => F x ^ n) := by
  simpa only [smul_zero] using h.pow n

theorem prod {ι : Type} {s : Finset ι} {f : Point → ι → KC}
    (h : ∀ i ∈ s, p.Fires 0 0 S (fun x => f x i)) :
    p.Fires 0 0 S (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).pre
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem run (h : p.Fires 0 0 S F) {f} (k : p.Wave d j f) (l : Lives S f) (hd : d ∈ B.D) :
    p.Wave d j (f * printAt F) := by
  simpa only [add_zero] using h.apply k l (by rwa [add_zero])

end Fires

namespace Glows

variable {f g : Point → K}

theorem fires (h : p.Glows S f) : p.Fires 0 0 S (fun x => f x) := h

theorem mono (h : p.Glows T f) (s : S ⊆ T) : p.Glows S f :=
  h.fires.mono s

theorem congr (h : p.Glows S f) (e : ∀ x ∈ S, f x = g x) : p.Glows S g :=
  h.fires.congr fun x hx => congrArg _ (e x hx)

theorem const (c : K) : p.Glows S (fun _ => c) := Fires.const _

theorem add (h : p.Glows S f) (k : p.Glows S g) : p.Glows S (fun x => f x + g x) := by
  simp only [Glows, KC.ofK_add]
  exact h.fires.add k.fires

theorem sub (h : p.Glows S f) (k : p.Glows S g) : p.Glows S (fun x => f x - g x) := by
  simp only [Glows, KC.ofK_sub]
  exact h.fires.sub k.fires

theorem mul (h : p.Glows S f) (k : p.Glows S g) : p.Glows S (fun x => f x * g x) := by
  simp only [Glows, KC.ofK_mul]
  exact h.fires.pre k.fires

theorem neg (h : p.Glows S f) : p.Glows S (fun x => - f x) := by
  simp only [Glows, KC.ofK_neg]
  exact h.fires.neg

theorem sum {ι : Type} {s : Finset ι} {g : Point → ι → K}
    (h : ∀ i ∈ s, p.Glows S (fun x => g x i)) :
    p.Glows S (fun x => ∑ i ∈ s, g x i) := by
  simp only [Glows, KC.ofK_sum]
  exact Fires.sum h

end Glows

/-! ## Limits of multipliers -/

theorem fires_of_rate {a : ℝ} (ha : 0 < a) (g : ℕ → Point → KC)
    (h : ∀ n, p.Fires d j S (g n)) (e : ∀ (n : ℕ) x, x ∈ S → Price (n*a) (F x - g n x)) :
    p.Fires d j S F := by
  constructor
  intro _ _ f k l hd
  refine (p.wave_stable _ _).limNet (l := Filter.atTop) ?_ (fun n => (h n).apply k l hd)
  intro b v q
  obtain ⟨_, hs, mem⟩ := compact_cell Cell q
  obtain ⟨r, hr⟩ := hs.exists_price_image ((k.good b).restrict _)
  obtain ⟨N,hN⟩ := exists_nat_gt ((v-r)/a)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy => ?_⟩
  change Price v (f b y * g n (b,y) - f b y * F (b,y))
  rw [← mul_sub]
  by_cases hz : f b y = 0
  · rw [hz, zero_mul]; exact .zero
  · exact ((hr y (mem hy)).mul (e n _ (l (b,y) hz)).sub_symm).mono <|
      sub_le_iff_le_add'.mp <| (div_le_iff₀ ha).mp (hN.le.trans (Nat.cast_le.mpr hn))

theorem Fires.neumann (h : p.Fires 0 0 S F) {a} (ha : 0 < a)
    (e : ∀ x ∈ S, Price a (1 - F x)) :
    p.Fires 0 0 S (fun x => (F x)⁻¹) := by
  let g (x) (m : ℕ) := (1 - F x) ^ m
  refine fires_of_rate ha (fun n x => ∑ m ∈ Finset.range n, g x m) ?_ ?_
  · exact fun n => Fires.sum (f := g) fun m _ => ((Fires.const 1).sub h).pow' m
  intro n x hx
  have hp : ExactPrice 0 (F x) := by
    simpa only [sub_sub_cancel] using ExactPrice.one.sub ((e x hx).high ha)
  have eq : (F x)⁻¹ - ∑ m ∈ Finset.range n, g x m = g x n * (F x)⁻¹ := by
    have id : (∑ m ∈ Finset.range n, g x m) * F x = 1 - g x n := by
      simpa only [sub_sub_cancel] using geom_sum_mul_neg (1 - F x) n
    apply mul_right_cancel₀ hp.ne_zero
    rw [sub_mul, id, mul_assoc, inv_mul_cancel₀ hp.ne_zero, mul_one, sub_sub_cancel]
  rw [eq]
  exact (((e x hx).pow n).mul hp.low.inv).mono (by rw [neg_zero, add_zero])

theorem Glows.arc {f : Point → K} (h : p.Glows S f) {a} (ha : 0 < a)
    (e : ∀ x ∈ S, Price a (f x)) {χ : K → KC} (hc : Arc χ)
    (hp : ∀ t ∈ delta, Price 0 (χ t)) : p.Fires 0 0 S (fun x => χ (f x)) := by
  let g (x) (m : ℕ) := f x ^ m • coeffZ χ m
  refine fires_of_rate ha (fun n x => ∑ m ∈ Finset.range n, g x m) ?_ ?_
  · refine fun n => Fires.sum (f := g) fun m _ => ?_
    refine ((h.fires.pow' m).pre (Fires.const (coeffZ χ m))).congr fun x _ => ?_
    rw [← KC.ofK_pow]
    exact (Algebra.smul_def _ _).symm
  · intro n x hx
    simpa only [zero_add] using hc.price_sub_sum_range hp ha (e x hx) n

theorem Glows.phase {f : Point → K} (h : p.Glows S f) {a} (ha : 0 < a)
    (e : ∀ x ∈ S, Price a (f x)) : p.Fires 0 0 S (fun x => KC.phase (f x)) :=
  h.arc ha e (UniformZ.phase.hol 0 Arc.id fun _ hx => delta_eq_disc ▸ hx) (fun _ _ => .phase _)

theorem Glows.wave {f : Point → K} (h : p.Glows S f) {a} (ha : 0 < a)
    (e : ∀ x ∈ S, Price a (f x)) : p.Fires 0 0 S (fun x => KC.wave (f x)) :=
  h.arc ha e (UniformZ.wave.hol 0 Arc.id fun _ hx => delta_eq_disc ▸ hx) (fun _ _ => .wave _)

/-- Fourier synthesis of a multiplier. -/
theorem periodic_glows {f : Point → K} {χ : K → K}
    (hl : ∀ b, Lifts (fun y => f (b,y))) (hu : UniformZ 0 χ) (hp : PeriodicZ χ)
    (h : ∀ k, Modest k → p.Fires 0 0 S (fun x => KC.wave (k * f x))) :
    p.Glows S (fun x => χ (f x)) := by
  constructor
  intro _ _ g k l hd
  refine (p.wave_stable _ _).separate_periodic (f := g) (u := fun b y => f (b,y))
    hl hu.ofK (fun x y hy => congrArg _ (hp x y hy)) ?_
  intro a ai ap
  simp only [waveZ, pairZ_k]
  exact (h a ⟨cartInt_k.mp ai, ap.mono (neg_zero).ge⟩).apply k l hd

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend
