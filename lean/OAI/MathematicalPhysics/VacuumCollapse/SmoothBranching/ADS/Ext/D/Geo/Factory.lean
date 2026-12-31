module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Weft
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Chord packet factories in the annum and in the G sector

Use single-chord and sparse-ribbon machinery along with
the lattice geometry, to issue `Camera` (for G packets) and `Widget`
(for ordinary year packets). This includes the real recipes.
Cf. ADS dann.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith
open Ultra ZoomCalc T.Glide DSL Weft

open OfScientific in
lemma sci [Zoom] (m : ℕ) (s : Bool) (e : ℕ) :
    Reads (ofScientific m s e : K) (fun [UIdx] => (ofScientific m s e : ℝ)) := by
  have h : K.real (ofScientific m s e) = ofScientific m s e := by
    rw [← Rat.cast_ofScientific,map_ratCast,Rat.cast_ofScientific]
  exact h ▸ Reads.real _

def renderer [Stubs] : CoilRenderer := Stubs.renderer.choose

theorem renderer_ok [Stubs] : renderer.Valid := Stubs.renderer.choose_spec

/-! ## Camera -/

namespace Lens

abbrev Seat := Fin 65536
abbrev M := 16384
def β : ℝ := 0.125

theorem target : Loom.Target M β := by
  constructor <;> norm_num [M,β]

def key : Seat ≃ Fin 4 × Fin M := (@finProdFinEquiv 4 M).symm

def thread {R : Type} [Field R] (r : Ribbon R) (k : R) : Thread R :=
  ⟨r,k,true,1,1,0,1⟩

def raw (b : Ann ℝ) (d : Dial ℝ) (ℓ : ℝ) :=
  Loom.Target.raw M β b d ℓ 827

def threadR (b : Ann ℝ) (d : Dial ℝ) (ℓ : ℝ) (i : Seat) (k : ℝ) :=
  thread ((raw b d ℓ).ribbonR b false (key i).1 (key i).2) k

def taper (ℓ : ℝ) : Taper ℝ := ⟨-0.2 * ℓ^2, -0.1 * ℓ^2⟩

end Lens

public section

/-- Data provider. -/
def cameraData [Stubs] (b : Ann ℝ) (d : Dial ℝ) (ℓ : ℝ) (i : Fin 65536) (k : ℝ) :
    Spindle ℝ :=
  renderer.wind b d ℓ (Lens.threadR b d ℓ i k) (Lens.taper ℓ) false

@[instance_reducible, expose] def makeCamera [Stubs] : Camera := ⟨cameraData⟩

end

namespace Lens
open scoped ZoomCalc.ZRead
variable [Zoom] {p : Picture} {l : Loom K}

def ribbon (p : Picture) (l : Loom K) (i : Seat) :=
  l.ribbon p.b false (key i).1 (key i).2

def spoolThread (p : Picture) (l : Loom K) (i : Seat) :=
  thread (ribbon p l i) (p.k i)

structure Scene (p : Picture) (l : Loom K) : Prop where
  ready : p.Ready
  good : l.Good p.toPattern 827 M
  inRange : Loom.Target.inRange β p.toPattern l.v
  link : l.Link (raw p.bRaw p.dRaw p.ℓRaw)

theorem exists_scene (hp : p.Ready) : ∃ l, Scene p l := by
  obtain ⟨l,g,r,e⟩ := Loom.Target.loom hp.toValid target (Price.ofNat 827)
    hp.link hp.dial hp.read_length (Reads.ofNat _)
  exact ⟨l,hp,g,r,e⟩

theorem displays (h : Scene p l) :
    (l.comb p.b).Displays p.toPattern (fun _ => True) (fun _ => false) (ribbon p l) where
  ribbon _ := h.good.ribbon_good ..
  tooth _ := h.good.tooth_of_show
  full := by
    intro y hy
    obtain ⟨i,j,g⟩ := h.good.full false hy
    obtain ⟨k,e⟩ := key.surjective (i,j)
    exact ⟨k,trivial,by rw [ribbon,e]; exact g⟩
  unique := by
    intro i j y _ _ hi hj
    have e := h.good.unique hi hj
    exact key.injective (Prod.ext e.1 e.2)

theorem spacing (h : Scene p l) : l.v ∈ Set.Icc (0.125*p.ℓ) (0.15625*p.ℓ) := by
  have e : K.real β = 0.125 := by
    rw [β,← Rat.cast_ofScientific,map_ratCast,Rat.cast_ofScientific]
  have g := h.inRange
  rw [Loom.Target.inRange,e] at g
  exact ⟨g.1,by karith [g]⟩

theorem taper_good (hp : p.Ready) : p.taper.Good p.toPattern :=
  ⟨le_rfl, mul_lt_mul_of_pos_right (by norm_num) hp.diam_pos,
    mul_le_mul_of_nonneg_right (by norm_num) hp.diam_pos.le⟩

theorem taper_render (hp : p.Ready) : p.taper.Renders (taper p.ℓRaw) := by
  constructor
  · change Reads (-0.2 * p.ℓ ^ 2) (-0.2 * p.ℓRaw ^ 2)
    zread [hp.read_length]
    exact sci ..
  · change Reads (-0.1 * p.ℓ ^ 2) (-0.1 * p.ℓRaw ^ 2)
    zread [hp.read_length]
    exact sci ..

theorem thread_good (h : Scene p l) (i) : (spoolThread p l i).Good p.toPattern where
  ribbon := (displays h).ribbon (i := i) trivial
  k := ⟨le_trans (by norm_num) (h.ready.angles i).1,(h.ready.angles i).2⟩
  scale := by
    have g : Price (-(10*p.cost)) (1:K) := Price.one.mono (by karith [h.ready.cost_pos])
    exact ⟨one_pos,g,show Price _ (1:K)⁻¹ by rwa [inv_one]⟩
  mz_ge := le_rfl
  mz := Price.one.mono (by karith [h.ready.fee_pos])
  int_mz := .one
  mesh := le_rfl

theorem thread_render (h : Scene p l) (i) :
    (spoolThread p l i).Renders (threadR p.bRaw p.dRaw p.ℓRaw i (p.kRaw i)) :=
  ⟨Loom.stripe_reads h.ready.link h.link .., h.ready.read_angles i,
    .bool _, .one, .one, .zero, .one⟩

theorem fits [Camera] (hp : p.Ready) (a : p.Album) (i) :
    (a.coil i).Fits p.gear where
  tiled := rfl
  ratio := rfl
  stitch := show ExactPrice (-0) (1:K) by rw [neg_zero]; exact .one
  fee := by
    have t : 2 * p.fee ≤ 2.01 * p.fee - 1e8 * p.buffer := by
      karith [hp.fee_ge,hp.pitch_ge,hp.room_ge,hp.buffer_pos]
    refine ⟨t, Low.mono ?_ t⟩
    change Low _ (-0.1*p.diam - -0.2*p.diam)
    have g : Low 0 (0.1:K) := by
      have e : K.real 0.1 = 0.1 := by
        rw [← Rat.cast_ofScientific,map_ratCast,Rat.cast_ofScientific]
      rw [← e]
      exact (ExactPrice.real (by norm_num)).low
    rw [← sub_mul, show (-0.1:K) - -0.2 = 0.1 by norm_num]
    exact zero_add (2 * p.fee) ▸ g.mul hp.diam.low
  η := le_rfl
  warp := le_rfl
  offset := le_rfl
  port := show (0.01:K) ≤ _ by norm_num

variable [Stubs]
attribute [local instance] makeCamera

theorem shoot (hp : p.Ready) : ∃ a : p.Album, a.Geometry := by
  obtain ⟨l,h⟩ := exists_scene hp
  have single (i) : ∃ c : JointCoil p.toPattern (spoolThread p l i),
      c.Tuned ∧ (c.spindle p.taper false).Renders (p.spool i) := by
    obtain ⟨c,t,u⟩ := renderer_ok hp.toValid (thread_good h i)
      hp.link hp.dial hp.read_length (thread_render h i)
    exact ⟨c,t,u (taper_good hp) (taper_render hp) false⟩
  choose c hc hr using single
  let a : p.Album :=
    ⟨ribbon p l,fun i => (c i).chord,l.comb p.b,⟨0,0,0⟩⟩
  exact ⟨a,{
    comb := h.good.comb
    spacing := spacing h
    layout := displays h
    tuned := by
      intro i
      rw [Picture.Album.coil,p.spindle_eq (hr i)]
      exact (hc i).tune (taper_good hp) false
    fits := fits hp a
    renders := by intro i; rw [p.spindle_eq (hr i)]; exact hr i
    west := fun _ => rfl
    east := fun _ => rfl }⟩

end Lens

public section

theorem makeCameraLaw [Stubs] [CanopyTheory] : @CameraLaw makeCamera := by
  let := makeCamera
  constructor
  intro _ p hp
  obtain ⟨a,ha⟩ := Lens.shoot hp
  exact CanopyTheory.album a hp ha

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Geo.makeCamera
  SmoothBranching.ADS.Ext.D.Geo.makeCameraLaw

end

/-! ## Year widgets -/

namespace Reel
variable [Request] [Design]

abbrev M := c 48
def β := fineness

theorem target : Loom.Target M β := by
  refine ⟨c_pos (by decide),inv_pos.mpr (pow_pos zero_lt_two _),?_,?_⟩
  · rw [β,fineness, inv_eq_one_div]
    exact one_div_le_one_div_of_le zero_lt_two
      (le_self_pow₀ (by norm_num) (by decide))
  · unfold M β fineness
    eprice []

/-! ### Allocation

The color of a wing determines the hue pair (front aperture 0 or 1,
stripe number). In a pocket we use this for both wings, and the reversed
wing then actually serves a back aperture. On a ring the first aperture
covers everything; we leave the opposite wings unused by selecting a
vacant block there.
-/

abbrev Key := Fin 2 × Fin M

def front (m : Fin 2) : Fin 4 := ⟨m.val, lt_trans m.isLt (by decide)⟩

def block (lane : Stage.Lane) (m : Fin 2) (e : Bool) : Fin 4 :=
  if lane ≠ .main ∧ e then 2 else front m

def index (a : Year.Cell) : Fin swatch :=
  if h : hue a < swatch then ⟨hue a,h⟩ else ⟨0,swatch_pos⟩

def key (a : Year.Cell) : Key :=
  (@finProdFinEquiv 2 M).symm (index a)

variable {lane : Stage.Lane} {a b : Year.Cell}

theorem index_eq (ha : a ∈ cells lane) : (index a).val = hue a := by
  rw [index,dite_eq_left (mem_cells.mp ha).2.1]

theorem row_lip : row a = .lip ↔ isLip a := by
  simp [row,isLip_iff]
  split_ifs <;> simp_all

theorem cell (ha : a ∈ cells lane) (hb : b ∈ cells lane)
    (hr : row a = row b) (hk : key a = key b) : a = b := by
  apply cell_eq
  · have h := congrArg Row.tier hr
    rw [tier_row a (Nat.le_of_lt_succ (cells_rank ha)),
        tier_row b (Nat.le_of_lt_succ (cells_rank hb))] at h
    exact Fin.ext (Int.ofNat_inj.mp h)
  · exact Bool.eq_iff_iff.mpr (by rw [← row_lip,← row_lip,hr])
  · rw [← index_eq ha,← index_eq hb]
    exact congrArg Fin.val ((@finProdFinEquiv 2 M).symm.injective hk)

private theorem slot (r : Row) (g : r = .lip → lane = .main) (i : Fin swatch) :
    ∃ a ∈ cells lane, row a = r ∧ hue a = i.val := by
  cases r
  · obtain rfl := g rfl
    obtain ⟨a,ha,l,h⟩ := lip_slot i i.isLt
    exact ⟨a,ha,row_lip.mpr l,h⟩
  · obtain ⟨a,ha,e,l,h⟩ := regular_slot lane 0 (by decide) i i.isLt
    have d : ¬ c 49 ≤ a.color.val := fun t => l (isLip_iff.mpr ⟨e,t⟩)
    exact ⟨a,ha,by simp [row,e,d],h⟩
  · obtain ⟨a,ha,e,_,h⟩ := regular_slot lane 1 (by decide) i i.isLt
    exact ⟨a,ha,by rw [row,e]; rfl,h⟩
  · obtain ⟨a,ha,e,_,h⟩ := regular_slot lane 2 (by decide) i i.isLt
    exact ⟨a,ha,by rw [row,e]; rfl,h⟩

theorem alloc (r : Row) (g : r = .lip → lane = .main) (k : Key) :
    ∃ a ∈ cells lane, row a = r ∧ key a = k := by
  obtain ⟨a,ha,rfl,e⟩ := slot r g (finProdFinEquiv k)
  exact ⟨a,ha,rfl,(@finProdFinEquiv 2 M).symm_apply_eq.mpr
    (Fin.ext ((index_eq ha).trans e))⟩

section Display
variable [Zoom] {p : Pattern} {k : K} {l : Loom K}

def swatches (p : Pattern) (l : Loom K) (lane : Stage.Lane) (f : Bool) (j : Key) (e : Bool) :=
  l.ribbon p.b f (block lane j.1 e) j.2

def shows (p : Pattern) (l : Loom K) (lane : Stage.Lane) (f : Bool) (j : Key) (e : Bool) :=
  (swatches p l lane f j e).Shows p.b e

variable {j j' : Key} {f : Bool} {x y : K}

variable (cl : lane ≠ .main ↔ l.closed = true)
include cl

theorem single (n : lane ≠ .main) (gx : (swatches p l lane f j true).Center x) : False := by
  rw [swatches,block,ite_eq_left ⟨n,rfl⟩] at gx
  exact Loom.live gx ⟨cl.mp n,by decide⟩

theorem as_main (g : shows p l lane f j true x) : lane = .main := by
  obtain ⟨_,_,gx,_⟩ := g
  exact not_ne_iff.mp (fun n => single cl n gx)

omit cl in
theorem show_front : shows p l lane f j false x ↔
    (l.ribbon p.b f (front j.1) j.2).Shows p.b false x := by
  rw [shows,swatches,block,ite_eq_right (fun t => by cases t.2)]

omit cl [Request] [Design] in
private theorem neg_turn {t : K} (ht : Turn t) : Turn (-t) := by
  rw [Turn,neg_div]
  exact IntK.neg ht

omit cl in
theorem show_back : shows p l .main f j true x ↔ shows p l .main f j false (-x) := by
  rw [show_front,shows,swatches,block,ite_eq_right (fun t => t.1 rfl)]
  constructor
  · rintro ⟨z,t,g,ht,rfl⟩
    exact ⟨z,-t,g,neg_turn ht,by simp [mirror]; ring⟩
  · rintro ⟨z,t,g,ht,(e : -x = z + _)⟩
    exact ⟨z,-t,g,neg_turn ht,by change x = -z + _; karith [e]⟩

variable (h : l.Good p k M)
include h

theorem tooth {e} (g : shows p l lane f j e x) : (l.comb p.b).Tooth x := by
  cases e
  · exact h.tooth_of_show g
  · obtain rfl := as_main cl g
    have t := h.tooth_of_show (show_back.mp g)
    rwa [Comb.Tooth,h.comb.rev] at t

theorem apart (gx : shows p l lane f j false x) (gy : shows p l lane f j' true y) :
    1000*p.ℓ ≤ |x-y| := by
  by_contra! d
  obtain rfl := as_main cl gy
  have b : l.closed = false := by simpa using cl.symm
  have zy := (h.zone (show_front.mp (show_back.mp gy))).neg b
  rw [neg_neg] at zy
  have ne : ∀ i k, front i ≠ (front k).rev := by decide
  exact ne _ _ (h.zone_sep (h.zone (show_front.mp gx)) zy d.le)

theorem unique {e e'} (g : shows p l lane f j e x) (g' : shows p l lane f j' e' x) :
    j = j' ∧ e = e' := by
  have H (x) (a : shows p l lane f j false x) (b : shows p l lane f j' false x) : j = j' :=
    have c := h.unique (show_front.mp a) (show_front.mp b)
    Prod.ext (Fin.ext (congrArg (fun i : Fin 4 => i.val) c.1)) c.2
  have n : ¬ 1000*p.ℓ ≤ |x-x| := by rw [sub_self,abs_zero]; karith [h.valid.ℓ_pos]
  cases e <;> cases e'
  · exact ⟨H _ g g',rfl⟩
  · exact (n (apart cl h g g')).elim
  · exact (n (apart cl h g' g)).elim
  · obtain rfl := as_main cl g
    exact ⟨H _ (show_back.mp g) (show_back.mp g'),rfl⟩

theorem full (f : Bool) (gx : (l.comb p.b).Tooth x) :
    ∃ j e, shows p l lane f j e x := by
  obtain ⟨i,s,g⟩ := h.full f gx
  by_cases a : i.val < 2
  · exact ⟨(⟨_,a⟩,s),false,show_front.mpr g⟩
  have z := h.zone g
  have b : l.closed = false := by
    cases t : l.closed
    · rfl
    · rw [Loom.Zone,ite_eq_left t] at z
      rw [z] at a
      exact (a (by decide)).elim
  have e : lane = .main := by simpa [b] using cl
  obtain ⟨i',s',g'⟩ := h.full f (x := -x) (by rwa [Comb.Tooth,h.comb.rev])
  have a' : i'.val < 2 := by rw [h.zone_same (h.zone g') (z.neg b)]; simp [Fin.val_rev]; omega
  exact ⟨(⟨_,a'⟩,s'),true,e.symm ▸ show_back.mpr (show_front.mpr g')⟩

end Display

/-! ### Recipes -/

def raw (b : Ann ℝ) (d : Dial ℝ) (r : Row) :=
  Loom.Target.raw M β b d (r.ℓ d) r.rung

def flag (r : Row) := decide (r = .lip)

def slotOf (lane : Stage.Lane) (a : Year.Cell) (e : Bool) :=
  block lane (key a).1 e

variable [Forecast]

def threadR (s : Hall ℝ) (y : Almanac ℝ) (a : Year.Cell) (i : Fin 4) : Thread ℝ :=
  let r := row a
  { ribbon := (raw s.ann y.dial r).ribbonR s.ann (flag r) i (key a).2
    k := r.k
    roof := false
    scale := s.ann.pocketUnit
    mz := s.mz
    ratio := y.leaflet.ratio a
    mesh := (y.leaflet.mesh a)⁻¹ }

def spindleR [Stubs] (s : Hall ℝ) (y : Almanac ℝ)
    (crop : Bool) (a : Year.Cell) (i : Fin 4) (e : Bool) : Spindle ℝ :=
  let r := row a
  renderer.wind s.ann y.dial (r.ℓ y.dial) (threadR s y a i) (r.taper y.dial crop) e

end Reel

variable [Request] [Design] [Forecast]

public section

open Reel

def ordinaryStave [Stubs] (s : Hall ℝ) (y : Almanac ℝ)
    (crop : Bool) (a : Year.Cell) : Stave ℝ :=
  couple (fun e => (spindleR s y crop a (slotOf s.lane a e) e).wing)

def ordinaryFlags [Locate] (s : Hall ℝ) (y : Almanac ℝ) : Flags ℝ :=
  let b := s.ann
  let d := y.dial
  Scallop.print b d (Locate.porch.choose.curvature b d.χ) (apertureR b)
    (fun r => (raw b d r).gapR b)

@[instance_reducible, expose] def makeWidget [Stubs] [Locate] : Widget :=
  ⟨ordinaryStave,ordinaryFlags⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeWidget

end

namespace Reel
variable [Zoom]

/-! ### Reading row settings -/

omit [Request] [Design] [Forecast] in
theorem rung_price (r : Row) : Price 0 (r.rung : K) := by
  cases r <;> exact .ofNat _

omit [Request] [Design] [Forecast] in
theorem rung_reads (r : Row) : Reads (r.rung : K) (fun [UIdx] => (r.rung : ℝ)) := by
  cases r <;> exact .ofNat _

section
omit [Forecast]
variable {d : Dial K} {u : Hy (Dial ℝ)}

theorem diam_reads (h : d.Renders u) (r : Row) :
    Reads (r.diam d) (r.diam u) := by
  cases r
  · exact (Reads.ofNat _).mul h.a
  · exact (sci ..).mul (h.δ.pow _)
  · exact h.δ.pow _
  · exact ((Reads.natCast _).div (.ofNat _) zero_lt_two.ne').mul h.W

theorem length_reads (h : d.Renders u) (r : Row) : Reads (r.ℓ d) (r.ℓ u) :=
  (diam_reads h r).sqrt

theorem taper_render (h : d.Renders u) (r : Row) (c) :
    (r.taper d c).Renders (r.taper u c) := by
  have f : Reads d.Ldiam u.Ldiam := diam_reads h .low
  by_cases e : r.tier = 0
  · simp only [Row.taper, ite_eq_left e]
    exact ⟨(sci ..).neg.mul (diam_reads h r), (sci ..).neg.mul (diam_reads h r)⟩
  by_cases t : r = .high ∧ c = true
  · simp only [Row.taper,ite_eq_right e,ite_eq_left t]
    exact ⟨(sci ..).mul h.W,(sci ..).mul h.W⟩
  · simp only [Row.taper,ite_eq_right e,ite_eq_right t]
    exact ⟨(sci ..).mul f,(sci ..).mul f⟩

theorem taper_same (r : Row) (h : r ≠ .high) (c c') :
    r.taper d c = r.taper d c' := by simp [Row.taper,h]

end

/-! ### Year grids -/

def ribbon (v : Vintage) (l : Row → Loom K) (a : Year.Cell) (e : Bool) :=
  swatches (v.pattern (row a)) (l (row a)) v.lane (flag (row a)) (key a) e

structure Stores (v : Vintage) (l : Row → Loom K) : Prop where
  fresh : v.Fresh
  good (r) : (l r).Good (v.pattern r) r.rung M
  range (r) : Loom.Target.inRange β (v.pattern r) (l r).v
  link (r) : (l r).Link (raw v.hallRaw.ann v.yearRaw.dial r)

variable {v : Vintage} {l : Row → Loom K}

theorem stores (g : v.Fresh) : ∃ l, Stores v l := by
  have h (r) := Loom.Target.loom (g.seq.valid g.regular r) target
    (rung_price r) g.ann g.dial (length_reads g.dial r) (rung_reads r)
  choose l b c d using h
  exact ⟨l,g,b,c,d⟩

namespace Stores
variable (h : Stores v l)
include h

theorem ring (r) : v.lane ≠ .main ↔ (l r).closed = true := by
  rw [(h.good r).closed]
  change _ ↔ v.ann.orient = _
  rw [h.fresh.orient]
  split <;> simp [*, show (-1:K) ≠ 1 by norm_num]

theorem covers (r : Row) (g : r.Present v.ann) :
    ((l r).comb v.ann).Displays (v.pattern r) (v.Has r) Prod.snd
      (fun i => ribbon v l i.1 i.2) where
  ribbon := by
    rintro ⟨a,e⟩ ⟨_,rfl⟩
    exact (h.good _).ribbon_good ..
  tooth := by
    rintro ⟨a,e⟩ x ⟨_,rfl⟩ gx
    exact tooth (h.ring _) (h.good _) (j := key a) gx
  full := by
    intro x gx
    obtain ⟨j,e,s⟩ := full (h.ring _) (h.good r) (flag r) gx
    have k : r = .lip → v.lane = .main := by
      intro t
      by_contra n
      have m := g t
      rw [h.fresh.orient,ite_eq_right n] at m
      exact (by norm_num : (1:K) ≠ -1) m
    obtain ⟨a,ha,rfl,rfl⟩ := alloc r k j
    exact ⟨(a,e),⟨ha,rfl⟩,s⟩
  unique := by
    rintro ⟨a,e⟩ ⟨b,f⟩ x ⟨ha,rfl⟩ ⟨hb,(hr : row b = row a)⟩ gx gy
    dsimp only [ribbon] at gy
    rw [hr] at gy
    obtain ⟨t,u⟩ := unique (h.ring _) (h.good _) (j := key a) gx gy
    exact Prod.ext (cell ha hb hr.symm t) u

theorem grid (r) : v.Grid r ((l r).comb v.ann) (ribbon v l) where
  toGood := (h.good r).comb
  v_bounds := by
    have ⟨b,c⟩ := h.range r
    exact ⟨b, show (l r).v ≤ 2*(K.real β*(v.pattern r).ℓ) by
      karith [b,c,(h.good r).pos]⟩
  display := h.covers r
  mirror _ _ n := by simp [ribbon,swatches,block,n]
  single _ _ n _ gx := single (h.ring _) n gx
  apart := by
    rintro a b _ rfl _ hr x y gx gy
    rw [ribbon,hr] at gy
    exact apart (h.ring _) (h.good _) gx gy
  side := by
    rintro a _ rfl e y gy
    have t := (h.good _).side gy
    simp only [flag,decide_eq_true_eq] at t
    exact t

end Stores

/-! ### Threads -/

def thread (v : Vintage) (l : Row → Loom K) (a : Year.Cell) (i : Fin 4) : Thread K :=
  let r := row a
  { ribbon := (l r).ribbon v.ann (flag r) i (key a).2
    k := r.k
    roof := false
    scale := v.ann.pocketUnit
    mz := v.hall.mz
    ratio := v.slip.leaflet.ratio a
    mesh := (v.slip.leaflet.mesh a)⁻¹ }

namespace Stores
variable (h : Stores v l)
include h

omit h [Request] [Design] [Forecast] in
theorem scale {p : Pattern} (hp : p.Valid) :
    Pos (10*p.cost) p.b.pocketUnit where
  pos := hp.regular.pocketUnit_pos
  val := by
    rw [Spine.pocketUnit,div_eq_mul_inv]
    exact (hp.regular.len.val.mul hp.regular.a.inv).mono (by karith [hp.cost_pos])
  inv := by
    rw [Spine.pocketUnit,inv_div,div_eq_mul_inv]
    exact (hp.regular.a.val.mul hp.regular.len.inv).mono (by karith [hp.cost_pos])

theorem mz (r : Row) : Price (-(v.pattern r).fee) v.hall.mz := by
  have hp := (h.good r).valid
  have g : (v.pattern r).cost ≤ (v.pattern r).fee := by
    karith [hp.cost_pos,hp.buffer_ge,hp.room_ge,hp.pitch_ge,hp.fee_ge]
  exact h.fresh.mz.mono (neg_le_neg g)

theorem mesh (a) : 1 ≤ (v.slip.leaflet.mesh a)⁻¹ := by
  have f := h.fresh.leaflet
  have g := (f.knob a 45000).price.high (Year.width_pos ..)
  have b := g.abs_lt ExactPrice.one.low
  rw [abs_one] at b
  exact (one_le_inv₀ (f.knob_pos ..)).mpr ((le_abs_self _).trans b.le)

theorem thread_good (a i) :
    (thread v l a i).Good (v.pattern (row a)) where
  ribbon := (h.good _).ribbon_good ..
  k := by
    change (row a).k ∈ Set.Icc (0:K) 5
    cases row a <;> constructor <;> norm_num [Row.k]
  scale := scale (h.good _).valid
  mz_ge := by
    change 1 ≤ v.hall.mz
    simpa only [zero_add] using IntK.zero.add_one_le h.fresh.mz_int h.fresh.mz_pos
  mz := h.mz _
  int_mz := h.fresh.mz_int
  mesh := h.mesh _

theorem thread_render (a i) :
    (thread v l a i).Renders (threadR v.hallRaw v.yearRaw a i) where
  ribbon := Loom.stripe_reads h.fresh.ann (h.link _) ..
  k := by
    change Reads ((row a).k : K) (fun [UIdx] => ((row a).k : ℝ))
    cases row a
    · exact .zero
    · exact .zero
    · exact .ofNat _
    · exact .one
  roof := .bool _
  scale := h.fresh.ann.len.div h.fresh.ann.a h.fresh.regular.a.pos.ne'
  mz := h.fresh.mz_reads
  ratio := h.fresh.raw.ratio h.fresh.leaflet a
  mesh := (h.fresh.raw.knob h.fresh.leaflet ..).inv (h.fresh.leaflet.knob_pos ..).ne'

end Stores

abbrev Dress (v : Vintage) (l : Row → Loom K) :=
  ∀ a i, JointCoil (v.pattern (row a)) (thread v l a i)

variable [Stubs]

structure Dressed (c : Dress v l) : Prop where
  tuned (a i) : (c a i).Tuned
  render (crop a i e) : ((c a i).spindle ((row a).taper v.dial crop) e).Renders
    (spindleR v.hallRaw v.yearRaw crop a i e)

theorem Stores.dressed (h : Stores v l) : ∃ c : Dress v l, Dressed c := by
  have step (a i) := renderer_ok (h.good _).valid (h.thread_good a i)
    h.fresh.ann h.fresh.dial (length_reads h.fresh.dial _) (h.thread_render a i)
  choose c t r using step
  exact ⟨c,t,fun crop a i e => r a i (h.fresh.seq.taper_good ..)
    (taper_render h.fresh.dial ..) e⟩

section
omit [Request] [Design] [Forecast] [Stubs]

omit [Zoom] in
private theorem feed {d d' : Hy (Wing ℝ)} (e : Ev (d = d'))
    {A B R S : Type} [Reps A R] [Reps B S] {f : A → B}
    (k : Wing ℝ → R → S) (h : Models f (k d)) : Models f (k d') :=
  fun _ hx _ g => (h hx g).congr (e.mono (by intro i t; dsimp only; rw [t]))

open Function (uncurry)

private theorem reroute {w : Wing K} {d d' : Hy (Wing ℝ)} (h : w.Renders d)
    (e : Ev (d = d')) : w.Renders d' where
  chart := {
    pos := feed e (·.chart.pos) h.chart.pos
    back i := feed e (·.chart.back i) (h.chart.back i)
    share i := feed e (·.chart.share i) (h.chart.share i)
    light := feed e (·.chart.light) h.chart.light
    pad := feed e (·.chart.pad) h.chart.pad }
  warp := {
    slope := feed e (·.warp.slope) h.warp.slope
    aff := feed e (·.warp.aff) h.warp.aff
    g := feed e (·.warp.g) h.warp.g
    plus := feed e (·.warp.plus) h.warp.plus
    minus := feed e (·.warp.minus) h.warp.minus }
  leg := feed e (·.leg) h.leg
  theta := feed e (·.theta) h.theta
  shine := feed e (·.shine) h.shine
  canvas := feed e (·.canvas) h.canvas
  hinge := feed e (·.hinge) h.hinge
  knit := feed e (·.knit) h.knit
  fine := feed e (·.fine) h.fine
  q := feed e (·.q) h.q
  p := feed e (·.p) h.p
  skew := feed e (uncurry ·.skew) h.skew
  unskew := feed e (uncurry ·.unskew) h.unskew
  drift := feed e (uncurry ·.drift) h.drift
  undrift := feed e (uncurry ·.undrift) h.undrift
  u := feed e (uncurry ·.u) h.u
  w := feed e (uncurry ·.w) h.w
  pol := feed e (uncurry ·.pol) h.pol

end

/-! ### Wiring -/

def layout (c : Dress v l) : Layout v where
  comb r := (l r).comb v.ann
  ribbon := ribbon v l
  spindle crop a e :=
    (c a (slotOf v.lane a e)).spindle ((row a).taper v.dial crop) e
  chord a e := (c a (slotOf v.lane a e)).chord

variable [Locate]
attribute [local instance] makeWidget

def backed (c : Dress v l) (crop : Bool) (a : Year.Cell) : Stave K :=
  couple (fun e => ((layout c).coil crop a e).wing)

namespace Stores
variable (h : Stores v l) {c : Dress v l} (hc : Dressed c)
include h

include hc in
theorem renders (crop) (a) :
    (backed c crop a).Renders (Widget.stave v.hallRaw v.yearRaw crop a) where
  tiled := .bool _
  port := Reads.one.div (.ofNat _) (by norm_num)
  sail := ⟨fun _ _ _ _ => .zero, fun _ _ _ _ => .zero⟩
  wing e := by
    refine reroute (hc.render crop a (slotOf v.lane a e) e).wing ?_
    filter_upwards [h.fresh.lane] with i g
    rw [← g]
    rfl

include hc in
theorem stave (crop) (a) : v.stave crop a = backed c crop a :=
  Widget.staveK_eq (h.renders hc crop a)

theorem wire : ∃ w : Wiring v, w.comb = fun r => (l r).comb v.ann := by
  obtain ⟨c,hc⟩ := h.dressed
  have tt crop a := h.fresh.seq.taper_good v.ann (row a) crop
  have coil (crop a e) :
      (layout c).coil crop a e =
        (c a (slotOf v.lane a e)).coil ((row a).taper v.dial crop) e := rfl
  refine ⟨{
    toLayout := layout c
    fresh := h.fresh
    grid := h.grid
    tuned := ?_
    flip := ?_
    switch := ?_
    same := ?_
    stave := fun crop a _ => h.stave hc crop a
    renders := ?_ }, rfl⟩
  · intro crop a _ e
    exact (hc.tuned a (slotOf v.lane a e)).tune (tt _ _) e
  · intro crop a _ n e
    have i : slotOf v.lane a (!e) = slotOf v.lane a e := by simp [slotOf,block,n]
    rw [coil,coil,i]
    exact (hc.tuned _ _).partners (tt _ _) (tt _ _) ..
  · intro crop crop' a _ e
    rw [coil,coil]
    exact (hc.tuned _ _).partners (tt _ _) (tt _ _) ..
  · intro crop crop' a _ ne
    funext e
    dsimp only [layout]
    rw [taper_same _ ne crop crop']
  · intro crop a _
    rw [h.stave hc]
    exact h.renders hc crop a

theorem printed :
    Scallop.Printed v.ann v.dial (apGap v.ann) (fun r => (l r).gap v.ann)
      (Widget.flags v.hallRaw v.yearRaw) := by
  have hp := (h.good .lip).valid
  have t : 1e6*(v.pattern .lip).cost ≤ (v.pattern .lip).buffer := by
    karith [hp.cost_pos,hp.buffer_ge]
  have g := Locate.porch.choose_spec.renders h.fresh.regular h.fresh.ann
    (Dial.Renders.χ h.fresh.dial) hp.χ hp.buffer_pos t
  exact ⟨_,_,_,apertureR v.hallRaw.ann,
    (fun r => (raw v.hallRaw.ann v.yearRaw.dial r).gapR v.hallRaw.ann),
    .of_forall rfl,h.fresh.ann,h.fresh.dial,g.curvature,
    fun _ => aperture_models h.fresh.regular h.fresh.ann,
    fun r _ => (h.good r).gaps h.fresh.ann (h.link r)⟩

end Stores
end Reel

public section

theorem makeWard [Stubs] [Locate] : @Ward _ _ _ makeWidget := by
  let := makeWidget
  constructor
  intro _ v hv
  obtain ⟨l,h⟩ := Reel.stores hv
  obtain ⟨w,e⟩ := h.wire
  refine ⟨⟨w,?_⟩⟩
  rw [e]
  exact h.printed

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeWard

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
