module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch.Yarn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal

/-!
# On a wax ticket

We take an active label at charges from `Range.Seal`.
Have ordinary sharp pose bounds from the kit, and can run
in the pace regime. But which nearby labels can we use, and
at what depth cost to a facet? This is where we close
the loop. *Same cut* for the reply-depth cost on positions as for
preserving relative aperture widths on labels. The point is not
just that any hit can be assigned a depth; we need that single
depth law to go on working throughout the movements, and to
have a label-side description independent of progress along the
geodesic. This lets analytic tests pass through the guards
of ruling transport without progressive loss of width.

* Price and lens arc estimates needed through the cut (calibrated
  screen, ink toward launch, det of the shot mesh, etc).
* Drizzle ticket criterion: reduce to the cut compatibility.
* The cut for our three charges. In the exposed cases this
  just requires the facet depth law (to be supplied by Iris).
* Wage estimates for targeting those charges. Paid-license
  adapter for sharp use of the wardrobe.

ADS relay geometry, rates and exposure costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped ZoomCalc.Brace KArith

open Ultra ZoomCalc DSL Silo Stave Room
open Geod Drizzle Heel Set

variable [Zoom]

/-! ## Price and mesh tests -/

theorem budget (r : Gear) (g : r.Valid) : fee (bid r) ≤ r.pitch / 3 := by
  unfold fee bid
  linarith only [g.lt_pitch,g.η_nonneg,g.η_le]

theorem fine_dif (m : Weft.Pattern K) (l d) : difZ m.fine l d = m.fine d := by
  unfold Weft.Pattern.fine
  have h : HasDifZ (fun x => x) l d d := .id
  rw [((HasDifZ.const m.tweak).dotZ ((HasDifZ.const m.frame).mulVecZ h)).difZ,
    Matrix.zero_mulVec, zero_add, zero_dotProduct, zero_add]

theorem bright_move {x y : K} (p : Bright x) (d : High 0 (y-x)) : Bright y := by
  obtain ⟨u,h,g⟩ := p
  obtain ⟨t,a,b⟩ := exists_between h
  have e := d.abs_lt (ExactPrice.real (sub_pos.mpr b).ne').low
  rw [map_sub, abs_of_pos (sub_pos.mpr (K.real_strictMono b))] at e
  exact ⟨t, a, by karith [g, (abs_lt.mp e).1]⟩

variable [Request] [Design] [Forecast]
variable {B : Bay K} {A : Almanac K} {m : Weft.Pattern K}
variable {β w : ℝ} {r : Gear}

section
variable {k : Kit K} {f : Half K} {a : Coord K}

namespace Drawn
variable (s : Drawn B A k m f)
include s

theorem mesh (l) : f.shot.mesh l = m.matrix := by
  have eq : f.shot.knit = m.knit := s.knit
  rw [Lens.Shot.mesh, eq]
  exact m.mesh l

theorem fineD (l d) : difZ f.shot.fine l d = m.fine d := by
  have eq : f.shot.fine = m.fine := s.fine
  rw [eq, fine_dif]

theorem overlay : Overlay f.shot k.fan.guide k.fan.fringe := by
  rw [← s.guide, ← s.fringe]
  exact ⟨rfl,rfl,rfl,s.hit⟩

end Drawn

namespace Mug
variable (s : Mug β w B A k m f)
include s

theorem calibrate (h : 0 < f.ink a) : Calibrated B.p f.shot a :=
  s.calibrated (s.protect h)

theorem prefix_calibrate (h : 0 < f.ink a) {u} (hu : u ∈ uIcc 0 a.2) :
    Calibrated B.p f.shot (a.1, u) :=
  s.calibrate (h.trans_le (s.stretch a hu))

theorem fast (h : Bright (f.light a)) :
    Price 0 (f.shot.rate a) ∧ K.real 1 ≤ f.shot.rate a :=
  let c := s.calibrate (lit_one (s.ink_light (lit h)))
  ⟨c.rate.price, (map_one K.real).le.trans c.rate_range.1⟩

theorem ratio (h : 0 < f.ink a) : ExactPrice 0 (f.shot.ratio a) :=
  let e := (s.calibrate h).ratio
  ⟨price_of_small (by brace [e]),
    (show Low 0 (0.1 : K) by zprice []).of_abs_le (by brace [e])⟩

variable [Geod.LensTheory]

theorem core (h : 0 < f.ink a) :
    ExactPrice 0 (f.shot.core a).det := by
  rw [(s.token (s.protect h)).facts.core]
  exact (s.firesAt (cushion_cabin (s.protect h))).jac

theorem opt (h : 0 < f.ink a) : ExactPrice 0 (f.shot.opt 0 a 0) := by
  rw [(s.token (s.protect h)).facts.opt]
  exact ExactPrice.one

end Mug
end

/-! ## The skid -/

variable {p : Profile} {n : Ruler} {k : K → Kit K} {f : K → Half K}
variable {e b : Step} {short : Bool}

/-- Internally we only ever apply this with a pace profile,
ruler matching the bay. -/
def runners (p : Profile) (n : Ruler) (B : Bay K) (A : Almanac K) : Skid :=
  fun l l' =>
    p.skid n l l' ∧
    Preserve B A (B.normLabel l.2 1) (B.normLabel l'.2 1)

def region (p : Profile) (n : Ruler) (B : Bay K) (A : Almanac K) (e) :=
  cloud p.grid (runners p n B A) e

theorem mem_region :
    b ∈ region p n B A e ↔
    p.run n e b ∧
    Preserve B A (B.normCoord gloss e.2 1) (B.normCoord gloss b.2 1) :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem region_sub :
    region p n B A e ⊆ p.box n e :=
  fun _ hb => (mem_region.mp hb).1

theorem region_self : e ∈ region p n B A e :=
  mem_region.mpr ⟨.refl .., .refl _⟩

theorem region_pair {c} (h : b ∈ region p n B A e) (g : c ∈ region p n B A e) :
    c ∈ region p n B A b := by
  rw [mem_region] at *
  exact ⟨h.1.symm.trans g.1, h.2.symm.trans g.2⟩

/-! ## The arc test -/

def pilot (k : K → Kit K) := fun v => (k v).fan.guide
def finery (k : K → Kit K) := fun v => (k v).fan.fringe

structure Runway (β w : ℝ) (p : Profile) (n : Ruler)
    (B : Bay K) (A : Almanac K) (k : K → Kit K)
    (m : Weft.Pattern K) (f : K → Half K)
    (r : Gear) (e : Step) (short : Bool) : Prop where
  bright : Bright ((f e.1).haze short e.2)
  mug (v) : Mug β w B A (k v) m (f v)
  till : Till β w A m r
  cap : r.cap = 0
  close {b : Step} : p.run n e b →
    High p.T (B.normCoord gloss b.2 - B.normCoord gloss e.2)
  flies : p.Flies n (pilot k) e
  trust : p.Trust n (pose (pilot k)) e
  enough : p.Enough n (bid r)
  silk : Drizzle.Silk (finery k) (p.box n e)
  stamp : Hol (fun b => stamp B (k b.1) b.2) (p.box n e)
  solo : ∃ h, ∀ v, Lens.Shot.Solo h r (f v).shot

namespace Runway
variable (s : Runway β w p n B A k m f r e short)
include s

theorem nonneg : 0 ≤ p.T := s.trust.valid.t

theorem ink : (f e.1).ink e.2 = 1 := (s.mug _).ink_haze (lit s.bright)

theorem chart (h : p.run n e b) :
    B.normCoord gloss b.2 ∈ bunk :=
  disc_to_bunk ((s.mug _).protect (lit_one s.ink)) ((s.close h).mono s.nonneg)

theorem stroke :
    Stroke (X := Step) ⟨e, region p n B A e⟩ B A (k ∘ Prod.fst) m (f ∘ Prod.fst) Prod.snd where
  draw b := (s.mug b.1).toDrawn
  glide := {
    swirl := {
      hol := fun _ hb _ => B.hol_normCoord univ hb.snd (mapsTo_univ _ _)
      moves := fun hb => (s.close (region_sub hb)).mono s.nonneg }
    guards := fun _ hb => (mem_region.mp hb).2 }
  pulse := s.stamp.mono region_sub

theorem tile :
    rides p.grid (runners p n B A) e
      (fun c => Arc (fun t => (f (c t).1).fringe.tile (c t).2.1)) := by
  intro c a h
  simp only [fun v => (s.mug v).fringe]
  exact s.silk.tile a (fun t ht => region_sub (h ht))

theorem silk_apron :
    Drizzle.Silk (finery k) (apron (bid r) (region p n B A e)) := by
  apply s.silk.mono
  rintro x ⟨b,hb,l,hl,h⟩
  exact s.enough.apron s.trust.valid ⟨b, region_sub hb, l, hl, h⟩

section
variable [ArcTheory] [ElemTheory]

theorem bright_on (hb : b ∈ region p n B A e) :
    Bright ((f b.1).haze short b.2) :=
  bright_move s.bright ((s.stroke.haze short).moves hb)

theorem ink_on (hb : b ∈ region p n B A e) :
    0 < (f b.1).ink b.2 :=
  lit_one ((s.mug _).ink_haze (lit (s.bright_on hb)))

variable [Geod.LensTheory]

theorem spry : Spry (fun v => (f v).shot) (region p n B A e) where
  screen _ hb _ hu := ((s.mug _).prefix_calibrate (s.ink_on hb) hu).screen
  inv _ hb _ hu := ((s.mug _).prefix_calibrate (s.ink_on hb) hu).inv
  ds _ hb _ hu := ((s.mug _).prefix_calibrate (s.ink_on hb) hu).derivative
  q := by
    change Hol (fun x : Step => (f x.1).q x.2.1) _
    simp only [fun v => (s.mug v).q]
    exact .const _
  p := by
    change Hol (fun x : Step => (f x.1).p x.2.1) _
    simp only [fun v => (s.mug v).p]
    exact .const _
  opt := ⟨0, fun _ hb => (s.mug _).opt (s.ink_on hb)⟩
  core := ⟨0, fun _ hb => (s.mug _).core (s.ink_on hb)⟩
  charge := ⟨0, fun _ hb => ((s.mug _).calibrate (s.ink_on hb)).charge⟩
  rate := ⟨0, fun _ hb => ((s.mug _).calibrate (s.ink_on hb)).rate⟩
  ratio _ hb := (s.mug _).ratio (s.ink_on hb)

theorem trim :
    Trim (bid r) (pilot k) (finery k) r (fun v => (f v).shot) (region p n B A e) where
  pay := budget r s.till.valid
  cap := s.cap
  guide b hb := ⟨_, s.till.bid, _,
    ((s.mug b.1).firesAt (cushion_cabin ((s.mug _).protect (s.ink_on hb)))).guide⟩
  fringe b hb := ⟨_, s.till.bid,
    ((s.mug b.1).firesAt (cushion_cabin ((s.mug _).protect (s.ink_on hb)))).fringe⟩
  silk := s.silk_apron
  spry := s.spry
  overlay v := (s.mug v).overlay
  tau v v' := (s.mug v).tau.trans (s.mug v').tau.symm
  port v v' := (s.mug v).port.trans (s.mug v').port.symm

variable [Drizzle.Theory]

theorem along {c : Heel.Path} (a : Arc c) (h : MapsTo c delta (region p n B A e)) :
    Lens.Shot.Along r (fun t => (f (c t).1).shot) (fun t => (c t).2) := by
  obtain ⟨_,w⟩ := s.solo
  apply s.flies.along s.enough s.trim a (h.mono_right region_sub) h _ w
  intro t ht
  exact le_trans (by brace : (9 : K)/10 ≤ 1)
    ((s.mug _).ink_haze (lit (s.bright_on (h ht)))).ge

theorem arc :
    rides p.grid (runners p n B A) e
      (fun c => Hazy r (fun t => f (c t).1) short (fun t => (c t).2)) :=
  fun _ a h => {
    toAlong := s.along a h
    plus := s.stroke.plus a h
    minus := s.stroke.minus a h
    shine := s.stroke.shine.hol a h
    canvas := s.stroke.canvas.hol a h
    hinge := s.stroke.hinge a h
    mesh _ := by
      simp only [fun v => (s.mug v).mesh]
      exact .const _
    meshDet _ _ _ := by
      dsimp only
      rw [(s.mug _).mesh, (s.mug _).mesh, div_self s.till.paid.det.ne_zero, sub_self]
      exact .zero
    fine _ d := by
      simp only [fun v => (s.mug v).fineD]
      exact .const (m.fine d)
    fires _ ht := s.bright_on (h ht)
    haze := (s.stroke.haze short).hol a h
    light := s.stroke.light.hol a h
    mark := (s.stroke.mark short).hol a h }

end

/-! ## The ticket test -/

theorem pos (h : p.run n e b) :
    (Wax.charts f b.1).pos b.2 = pose (pilot k) b :=
  (s.mug b.1).pos_bunk (s.chart h)

theorem position : pin (Wax.charts f) e = post (pose (pilot k)) e :=
  Prod.ext rfl (s.pos (.refl ..))

theorem ticket_test [Drizzle.Theory] {q : Set Pin}
    (near : ∀ x ∈ q, p.grid.near (post (pose (pilot k)) e) x)
    (cut : ∀ b, p.run n e b →
      (post (pose (pilot k)) b ∈ q ↔
        Preserve B A (B.normCoord gloss e.2 1) (B.normCoord gloss b.2 1))) :
    Heel.Ticket p.grid (runners p n B A) (Wax.charts f) e q :=
  s.trust.ticket {
    near := near
    iff_mem h := (cut _ h).trans ((and_iff_right h).symm.trans mem_region.symm)
    sub := region_sub
    self := region_self
    pair := fun _ hb _ hd => region_pair hb hd
    pos := fun _ hb => s.pos (region_sub hb) }

end Runway

/-! ## Cost of a reply

When well inside one side of the layer, the two-sided
depth-change criterion reduces to the change on that side.
-/

omit [Request] [Design] [Forecast] in
private theorem similar_free {a b h E : K} (v : 0 < E)
    (t : ExactPrice 0 h) (d : High 0 (b - a)) (m : 0.5 ≤ a) :
    Similar (h * a / E) (h * b / E) := by
  have e : Low 0 a :=
    (show Low 0 (0.5 : K) by zprice []).of_abs_le (by brace [m])
  have f : Low 0 (h * a) := by zprice [t,e]
  have g : Low 0 (|h*a|+E) := f.of_abs_le
    ((le_add_of_nonneg_right v.le).trans (le_abs_self _))
  rw [Similar.units v, ← mul_sub]
  zprice [t,d,g]

namespace Preserve

variable {x y : K}

theorem upper (h : High 0 (y-x)) (t : ExactPrice 0 B.h)
    (u : 0 < A.width.narrow) (l : 0 < A.width.pole) (m : 0 ≤ x) :
    Preserve B A x y ↔
      High 0 ((B.h * (0.5 - y) - B.h * (0.5 - x)) /
        (|B.h * (0.5 - x)| + A.width.narrow)) := by
  rw [← Similar.units u]
  refine ⟨fun g => g true, ?_⟩
  intro g
  rintro (_ | _)
  · exact similar_free l t (by rw [add_sub_add_left_eq_sub]; exact h)
      (le_add_of_nonneg_right m)
  · exact g

theorem lower (h : High 0 (y-x)) (t : ExactPrice 0 B.h)
    (u : 0 < A.width.narrow) (l : 0 < A.width.pole) (m : x ≤ 0) :
    Preserve B A x y ↔
      High 0 ((B.h * (0.5 + y) - B.h * (0.5 + x)) /
        (|B.h * (0.5 + x)| + A.width.pole)) := by
  rw [← Similar.units l]
  refine ⟨fun g => g false, ?_⟩
  intro g
  rintro (_ | _)
  · exact g
  · exact similar_free u t (by rw [sub_sub_sub_cancel_left]; exact h.sub_symm)
      (by karith [m])

end Preserve

/-! ## The three charges -/

def vector (B : Bay K) (e : Step) := B.normCoord gloss e.2
def landed (k : K → Kit K) := post (pose (pilot k))

open Wax Zinc

variable [Block] [Grain] [Peaks] [PiecerAll] [Iron]

/-- At an exposed charge, reply information. -/
def survey (i : Seal) (c : Coupon) (μ : K) (X : Zinc.Token) (d : Bool) (k : K → Kit K)
    (x : Pin) (z : K) : Prop :=
  let r := reply c X (i.query x)
  let sign : K := if i = .upper then 1 else -1
  0.41 ≤ sign * z ∧
    ∀ y, (i.grid c μ).near x y →
      let g := k y.1
      let l := g.fan.decode (g.fan.bay.cap gloss y.2) 1
      sign * l ∈ Icc 0.41 0.59 ∧
        r.D d y = g.fan.bay.h * (0.5 - sign * l) ∧
        r.E d y = if i = .upper then g.year.width.narrow else g.year.width.pole

/-- A charge at which we need sharp movement information. -/
structure Target (B : Bay K) (k : K → Kit K)
    (i : Seal) (c : Coupon) (e : Step) : Prop where
  charge : i.charge c (landed k e)
  safe : vector B e ∈ berth

/-- Coast itinerary, to allow the pen on a given wax test. -/
structure Coast (β w : ℝ) (p : Profile) (n : Ruler)
    (B : Bay K) (A : Almanac K) (k : K → Kit K)
    (m : Weft.Pattern K) (f : K → Half K)
    (i : Seal) (c : Coupon) (μ : K) (X : Zinc.Token) (d : Bool) (r : Gear) (short : Bool) :
    Prop where
  mug (v) : Mug β w B A (k v) m (f v)
  choice : i = .porch ∨ i = .upper ∨ i = .lower
  grid : i.grid c μ = p.grid
  width : i = .porch → Low p.T A.width.narrow ∧ Low p.T A.width.pole
  formula : i = .upper ∨ i = .lower → ∀ v u,
    let x : Pin := (v, (k v).fan.guide.Z ((k v).coord u))
    (k v).deep 42 u → |u 2| ≤ 0.422 → Kit.reach u ≤ 0.665^2 → i.charge c x →
      survey i c μ X d k x (u 1)
  launch (a : Step) : Target B k i c a → Bright ((f a.1).haze short a.2) →
    Runway β w p n B A k m f r a short

variable {i : Seal} {c : Coupon} {μ : K} {X : Zinc.Token} {d : Bool}

namespace Coast
variable (s : Coast β w p n B A k m f i c μ X d r short)
    (h : Bright ((f e.1).haze short e.2))
    (g : i.charge c (pin (charts f) e))
include s h

theorem ink : 0 < (f e.1).ink e.2 :=
  lit_one ((s.mug _).ink_haze (lit h))

theorem pin_eq : pin (charts f) e = landed k e :=
  Prod.ext rfl ((s.mug _).pos_ink (s.ink h))

include g

theorem charge : i.charge c (landed k e) := by rw [← s.pin_eq h]; exact g

theorem info (hi : i = .upper ∨ i = .lower) :
    survey i c μ X d k (landed k e) (vector B e 1) := by
  obtain ⟨a,v,u⟩ := ((s.mug _).paintAt _).edge (.inr (.inr (.inl ⟨_, lit h⟩)))
  have H := s.formula hi e.1 _ a v u
  rw [(s.mug _).coord,(s.mug e.1).positive.param_normCoord] at H
  exact H (s.charge h g)

theorem target : Target B k i c e where
  charge := s.charge h g
  safe := (s.mug _).berth_ink (s.ink h)

theorem runway : Runway β w p n B A k m f r e short :=
  s.launch _ (s.target h g) h

variable [Drizzle.Theory]

theorem near (hb : p.run n e b) :
    (i.grid c μ).near (landed k e) (landed k b) := by
  rw [s.grid]
  exact (s.runway h g).trust.toDrift.near hb

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem depth (hb : p.run n e b) (hi : i = .upper ∨ i = .lower) :
    let dials := reply c X (i.query (landed k e))
    dials.D d (landed k b) = B.h * (0.5 - (if i = .upper then 1 else -1) * vector B b 1) ∧
    dials.E d (landed k b) = if i = .upper then A.width.narrow else A.width.pole := by
  have t := s.mug (landed k b).1
  have a : B.cap gloss (landed k b).2 =
      (k (landed k b).1).fan.Z (vector B b) := (t.vector b.2).symm
  have u : vector B b ∈ cabin :=
    berth_cabin (bunk_subset ((s.runway h g).chart hb))
  have d := ((s.info h g hi).2 _ (s.near h g hb)).2
  rwa [t.bay,t.year,a,t.chamber.left u] at d

theorem cut (hb : p.run n e b) :
    landed k b ∈ i.goal c μ X d (landed k e) ↔
      Preserve B A (vector B e 1) (vector B b 1) := by
  simp only [Seal.goal, mem_ofPred_eq, s.near h g hb, true_and]
  have a : High p.T (vector B b 1 - vector B e 1) := ((s.runway h g).close hb).apply 1
  have v := s.mug e.1
  have t := v.temper.coin_h
  rcases s.choice with rfl | hi
  · exact ⟨fun _ => Preserve.of_high t.price (s.width rfl).1 (s.width rfl).2 a,
      fun _ j => by cases j⟩
  have low := a.mono (s.runway h g).nonneg
  have here := s.depth h g (.refl ..) hi
  have sign := (s.info h g hi).1
  rw [(s.depth h g hb hi).1,here.1,here.2,
    imp_iff_right (by rcases hi with rfl | rfl <;> rfl)]
  rcases hi with rfl | rfl
  · simp only [↓reduceIte,one_mul] at sign ⊢
    exact (Preserve.upper low t v.narrow v.pole (by brace [sign])).symm
  · simp only [reduceCtorEq,↓reduceIte,neg_one_mul,sub_neg_eq_add] at sign ⊢
    exact (Preserve.lower low t v.narrow v.pole (by brace [sign])).symm

theorem ticket :
    Heel.Ticket (i.grid c μ) (runners p n B A) (charts f) e
      (i.goal c μ X d (pin (charts f) e)) := by
  rw [s.grid,s.pin_eq h]
  apply (s.runway h g).ticket_test
  · rw [← s.grid]
    exact fun _ hx => hx.1
  · exact fun _ hb => s.cut h g hb

omit h g

theorem ride [Geod.LensTheory] : Ride i c μ X d r short f (runners p n B A) where
  ticket h g := s.ticket h g
  arc h g := by rw [s.grid]; exact (s.runway h g).arc
  tile h g := by rw [s.grid]; exact (s.runway h g).tile
  fast := ⟨1, zero_lt_one, fun _ h _ => (s.mug _).fast h⟩

end Coast

end

open scoped RealArith

open ZoomCalc Room Room.Zones Silo Stage Wax

variable [Request] [Design] [Forecast] [Block]
variable [AlmanacTables] [Zoom] [Desk] [Calendar] [Bell]

/-! ## Sharp wages

Here we measure the cost of the three charges for each of
the two years tested. They are payable. In fact in either
year the charge is at most the kitchen bill (`bill`);
at the same time it's at least twice even the sharper `wide`
fee, as needed for probe holomorphy across the pulse.
-/

/-- Kitchen accounting on both days. -/
structure Reservation (g : Ensemble) : Prop where
  fund (d) : Fund (g.day d)
  solo : g.pair = false → g.y = g.z
  interlace : g.y = g.z ∨ g.y.b.slip.Interlace g.z.b.slip

variable {a : Stagebill} {g : Ensemble}

namespace Fund
variable (f : Fund a)
include f

theorem bulk : Calendar.dw * s 650 ≤ bill a :=
  (le_add_of_nonneg_right f.nonneg).trans (le_add_of_nonneg_right f.tailored.pole_pos.le)

theorem initial (h : a.b.slip.age = 0) : Calendar.dw = 1 := by
  rcases f.patterns.d_cases with ⟨-,g⟩ | ⟨e,-⟩
  · rw [h] at g
    exact False.elim (by cases g)
  · exact e

theorem narrow_old : a.b.slip.fee.narrow ≤ a.b.slip.old := by
  have t := f.tailored
  eprice [t.narrow_pos,t.narrow_deep,t.deep_finer,t.finer_old]

theorem pole_old (h : a.b.slip.age ≠ 0) :
    a.b.slip.old * c 81 ≤ a.b.slip.fee.pole := by
  rw [f.tailored.pole_after h]
  eprice [f.tailored.old_pos]

end Fund

namespace Reservation

variable (sponsor : Reservation g)
include sponsor

theorem yesterday : Fund g.y := sponsor.fund false

theorem today : Fund g.z := sponsor.fund true

theorem wide_margin (d) :
    4 * g.z.b.slip.fee.wide ≤ (g.day d).b.slip.fee.narrow := by
  have e : g.z.b.slip.fee.wide * Calendar.margin < (g.day d).b.slip.fee.narrow := by
    cases d
    · change _ < g.y.b.slip.fee.narrow
      rcases sponsor.interlace with h|h
      · rw [h]
        exact sponsor.today.tailored.wide_narrow
      · exact h.wide_narrow
    · exact sponsor.today.tailored.wide_narrow
  eprice [sponsor.today.tailored.wide_pos,e]

theorem wide_last (d) :
    (g.day d).b.slip.fee.wide ≤ g.z.b.slip.fee.wide := by
  cases d
  · change g.y.b.slip.fee.wide ≤ _
    rcases sponsor.interlace with h|h
    · rw [h]
    · rw [← h.past_fee]
      linarith only [sponsor.today.tailored.past_pos,sponsor.today.tailored.past_wide]
  · exact le_rfl

theorem upper_cost (d) :
    Wage.upper Calendar.dw g.z.b.slip ≤ bill (g.day d) :=
  let f := sponsor.fund d
  max_le ((mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg).trans f.bulk)
    ((sponsor.wide_margin d).trans (f.narrow_pole.le.trans f.pole))

theorem upper_thin (d) :
    2 * (g.day d).b.slip.fee.wide ≤ Wage.upper Calendar.dw g.z.b.slip :=
  (mul_le_mul (by norm_num) (sponsor.wide_last d)
    (sponsor.fund d).tailored.wide_pos.le (by norm_num)).trans (le_max_right ..)

theorem aged (h : g.y.b.slip.age ≠ 0) (d) :
    (g.day d).b.slip.age ≠ 0 := by
  cases d
  · exact h
  rcases sponsor.interlace with e|e
  · rw [e] at h; exact h
  · exact e.toSendsTo.age_ne_zero

theorem old (d) :
    g.y.b.slip.old ≤ (g.day d).b.slip.old := by
  cases d
  · exact le_rfl
  change _ ≤ g.z.b.slip.old
  rcases sponsor.interlace with h|h
  · rw [h]
  · rw [h.old]
    eprice [sponsor.yesterday.tailored.old_pos,sponsor.yesterday.tailored.old_mul]

theorem lower_cost (d) :
    Wage.lower Calendar.dw g.y.b.slip ≤ bill (g.day d) := by
  have f := sponsor.fund d
  have t : Wage.floorT Calendar.dw ≤ bill (g.day d) :=
    (mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg).trans f.bulk
  rw [Wage.lower]
  split
  · exact t
  · rename_i h
    exact max_le t (((mul_le_mul_of_nonneg_right (sponsor.old d) (by eprice [])).trans
      (f.pole_old (sponsor.aged h d))).trans f.pole)

theorem lower_thin (d) :
    2 * (g.day d).b.slip.fee.wide ≤ Wage.lower Calendar.dw g.y.b.slip := by
  have m : 4 * g.z.b.slip.fee.wide ≤ g.y.b.slip.fee.narrow :=
    sponsor.wide_margin false
  have h : 2 * (g.day d).b.slip.fee.wide ≤ g.y.b.slip.fee.narrow := by
    rarith [m,sponsor.wide_last d,sponsor.today.tailored.wide_pos]
  apply h.trans
  rw [Wage.lower]
  have f := sponsor.yesterday
  split
  · rename_i age
    rw [f.initial age]
    exact (f.patterns.narrow_mild (by rw [age]; decide)).trans (by eprice [])
  · exact (f.narrow_old.trans
      (le_mul_of_one_le_right f.tailored.old_pos.le (by eprice []))).trans (le_max_right ..)

end Reservation

def Visits (i : Seal) : Prop := i = .porch ∨ i = .upper ∨ i = .lower

omit [Request] [Design] [Forecast] [Block] [AlmanacTables] [Zoom] [Desk] [Calendar] [Bell] in
theorem visits {i : Seal} (h : i.chooses .pole) : Visits i := by
  cases i <;> simp_all [Seal.chooses, Visits]

structure Slot (g : Ensemble) (d : Bool) (i : Seal) : Prop where
  visits : Visits i
  nonneg : 0 ≤ i.T g.coupon
  thin : 2 * (g.day d).b.slip.fee.wide ≤ i.T g.coupon
  cost : i.T g.coupon ≤ bill (g.day d)
  lower : i = .porch →
    Low (i.T g.coupon) (g.day d).b.slip.width.narrow ∧
    Low (i.T g.coupon) (g.day d).b.slip.width.pole

variable [Grain]

namespace Reservation
variable (sponsor : Reservation g)
include sponsor

theorem slot (d : Bool) {i : Seal} {μ : K} (v : Visits i)
    (h : i.earned g.coupon μ) :
    Slot g d i := by
  have f := sponsor.fund d
  have p : 0 ≤ 2 * (g.day d).b.slip.fee.wide :=
    mul_nonneg (by norm_num) f.tailored.wide_pos.le
  rcases v with rfl | rfl | rfl
  · change g.coupon.Fresh at h
    have age : (g.day d).b.slip.age = 0 := by
      cases d
      · exact h.age
      · change g.z.b.slip.age = _
        rw [← sponsor.solo h.solo]; exact h.age
    have bound : (g.day d).b.slip.fee.pole ≤ s 302 := by
      rw [f.patterns.pole_first age]
      eprice []

    refine ⟨.inl rfl, ?_, ?_, ?_, fun _ =>
      ⟨f.tailored.stamps.narrow.low.mono (f.narrow_pole.le.trans bound),
        f.tailored.stamps.pole.low.mono bound⟩⟩
    · change 0 ≤ (s 302 : ℝ)
      eprice []
    · change _ ≤ (s 302 : ℝ)
      eprice [f.patterns.wide_mild (by rw [age]; decide)]
    · change (s 302 : ℝ) ≤ _
      apply le_trans _ f.bulk
      rw [f.initial age]
      eprice []
  · have b := sponsor.upper_thin d
    exact ⟨.inr (.inl rfl),p.trans b,b,sponsor.upper_cost d,nofun⟩
  · have b := sponsor.lower_thin d
    exact ⟨.inr (.inr rfl),p.trans b,b,sponsor.lower_cost d,nofun⟩

end Reservation

/-! ## Paid wardrobe -/

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Geod.RoundTheory] [Yard]

variable {p : Province}

namespace Lot

variable (s : Lot p a)
include s

theorem far (v x) (h : 6 ≤ Hall.radius x) : a.b.nom v x = keta 4 :=
  let ⟨_,t⟩ := s.depot.view
  (s.event.taut.fake v x h).trans (t.firm.mink x ((by norm_num : (4:K) ≤ 6).trans h))

variable [ElemTheory]

theorem sky : UniformZ a.w (Function.uncurry (Passport.base a.b.nom)) :=
  let h := Breeze.base_width s.event.taut.width s.far s.nonneg
  h

variable [PiecerAll] [Dressed] {r : Take} {t : Toll}
variable (b : Booked a r t)
include b

theorem paid : (r.costume t).Paid := by
  have eq : (r.costume t).nom = a.b.nom := congrArg Brochure.nom b.year
  have e : a.w ≤ bid (r.gear t) := by
    rarith [s.w_bill,b.bulk,s.nonneg]
  exact {
    valid := (b.afford s.silk).valid
    healthy := by rw [eq]; exact s.healthy
    width := by
      rw [eq]
      exact ⟨s.event.taut.width.lifts, fun x =>
        (s.event.taut.width.hol x).mono (fun _ h => High.mono h e)⟩
    sky := by
      rw [eq]
      exact ⟨s.sky.lifts, fun x => (s.sky.hol x).mono (fun _ h => High.mono h e)⟩ }

variable [ArcTheory] [Geod.Theory] [GenericTheory] [IntegrationTheory] [Wardrobe]

theorem solo (sec : Secure spin (base a) (bill a) a.b) (cap) :
    ∃ h, ∀ v, Lens.Shot.Solo h (r.gear t) (r.half cap v).shot :=
  let fit := sec.fit b.toOurs (b.afford s.silk)
  ⟨_, fun v => ((fit.dressed (s.paid b)).calm v).shot cap⟩

end Lot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Epoch
