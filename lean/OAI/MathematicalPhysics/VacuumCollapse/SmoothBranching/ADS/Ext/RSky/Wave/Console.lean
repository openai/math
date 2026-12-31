module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.K
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.ConsoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.EngineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRSiloIncidenceFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan

/-!
# Joint normalization and release

Proof of `ConsoleTheory`. In two parts:

* preparing a stitched normalization (`prepare`)
* final normalization on the full core (`Stitched.release` and the patch).

See ADS `roptic`.

# I. Preparing a stitched normalization

Reduction at the start of a wave campaign. Our startup alternatives:

* the graph has been edited on the entry accuracy scale and
  we have a book for the old graph,
* initial conditions without a previous book, including stationarity
  up to entry accuracy.

Here we produce a working book (so the mixed jet is good to entry
accuracy, among other things; see `Wave.Book`). In the latter case,
we can first do the stationary calculation.

Then also fresh normalization and splicing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Console

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the common calendar and calculus context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow ZoomCalc.ZMove

section
open scoped KSolve
open ZoomCalc Set Engine Filter

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] [Zoom]
variable [ArcTheory] [GenericTheory] [EngineTheory]
variable {a : Wave} (va : a.Valid)

open ZoomCalc.Cart

section

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem pair_bound {r : K} {x : A × B} (h : size x ≤ r) :
    size x.1 ≤ r ∧ size x.2 ≤ r :=
  let ⟨hr, hh⟩ := size_le_iff.mp h
  ⟨size_le_iff.mpr ⟨hr, fun _ => hh (.inl _)⟩, size_le_iff.mpr ⟨hr, fun _ => hh (.inr _)⟩⟩

theorem unit_price {x : A} (h : size x ≤ 1) : Price 0 x :=
  price_size.mp (Price.one.of_le (size_nonneg _) h)

theorem small_size {x : A} {p : ℝ} (hp : a.y.x < p) (hx : Price p x) (va : a.Valid) :
    size x ≤ 0.1 * a.y.X⁻¹ := by
  kgrow [price_size.mpr hx, hp, va.X.low, va.X.pos]

theorem add_error {x y : A} {r s ε : K}
    (hy : size y ≤ r) (hx : size (x-y) ≤ ε) (h : ε+r ≤ s) :
    size x ≤ s := by
  simpa only [sub_add_cancel] using
    (size_add_le (x-y) y).trans ((add_le_add hx hy).trans h)

end

variable {D : Set K} {x : Label K} {w p : ℝ} {s s' : K} {g g' : Graph}
  {A C : Gauge} {r r' : Note}

theorem bench0 (hx : x ∈ slab D) : (x, (0:NK)) ∈ bench D :=
  ⟨hx, 0, by rw [size_zero]; exact zero_le_two, mem_disc_self⟩

include va

theorem center (hx : x ∈ slab a.core) : (x,(0:NK)) ∈ a.tube :=
  va.mem_tube hx (by rw [size_zero]; wsolve va)

theorem core_one (hx : x ∈ slab a.core) : |x.c| ≤ 1 := by
  wsolve _ [va.core_mem hx]

theorem core_small (hx : x ∈ slab a.core) : Price 0 x.c :=
  Price.one.of_abs_le (by simpa only [abs_one] using core_one va hx)

theorem gearsOn (hD : D ⊆ a.core) (hw : a.mist ≤ w)
    (hb : Buffered w (slab D)) (hs : 0 ≤ s)
    (hp : Paid w (slab D) A) (hl : ∀ x ∈ slab D, a.low A r s x) :
    Gear w (a.d 640) D A :=
  EngineTheory.gear {
    fee := by eprice [hw, a.y.pos]
    pos := by wsolve va
    cap := by wsolve va
    small := fun _ hx => core_one va (hD hx)
    width := hb
    paid := hp
    low := fun x hx j hj v hv =>
      (pair_bound (hl x hx j hj v hv)).1.trans (sub_le_self _ hs)
  }

theorem gears (hw : a.mist ≤ w) (hs : 0 ≤ s) (ha : a.Clear A r w s) :
    Gear w (a.d 640) a.core A :=
  gearsOn va (fun _ hx => hx) hw (a.buffer_core.slab.weaken hw) hs ha.paid ha.low

theorem source_slack {z : Cylinder K} (hx : x ∈ slab a.core)
    (h : size (z - (x,(0:NK))) ≤ a.d 630) : z ∈ a.tube := by
  refine ⟨z,?_,?_,mem_disc_self⟩
  · have h' := (pair_bound (pair_bound h).1).1
    rw [size_k] at h'
    wsolve va [va.core_mem hx,h']
  · have h' : size (z.2-0) ≤ _ := (pair_bound h).2
    rw [sub_zero] at h'
    exact h'.trans (by wsolve va)

theorem source_axes {z : Cylinder K} (hx : x ∈ slab a.axis)
    (h : size (z - (x,(0:NK))) ≤ a.d 630) : z.1.c ≤ 0.106 := by
  have h' := (pair_bound (pair_bound h).1).1
  rw [size_k] at h'
  wsolve va [va.axis_mem hx,h']

theorem source_tube (ha : Gear w (a.d 640) D A) (hx : x ∈ slab D)
    (hc : x ∈ slab a.core) : A.source (x,0) ∈ a.tube :=
  source_slack va hc ((ha.source_near _ (bench0 hx)).trans (by wsolve va))

theorem scale_price (ha : Gear w (a.d 640) D A) (hx : x ∈ slab D) :
    ExactPrice 0 (A.scale (x,0)) := by
  have h : 0.5 ≤ A.scale (x,0) ∧ A.scale (x,0) ≤ 2 := by
    wsolve va [ha.scale_near _ (bench0 hx)]
  kgrow [h]

theorem gauge_price (ha : a.Clear A r w s) (hx : x ∈ slab a.core) (hs : 0 ≤ s) :
    Price 0 (A x) := by
  have h := ha.low x hx 0 (by decide) 0 (by rw [size_zero]; exact zero_le_one)
  simp only [iterZ_zero] at h
  exact unit_price ((pair_bound h).1.trans (by wsolve va [hs]))

omit va

/-! ## Comparing pushes -/

/-- Width used here to charge low tests and jet stability. -/
abbrev fee (a : Wave) := a.w 220

theorem coreHol {Y R : Type} [Arcs Y] [Reps Y R] {F : Label K → Y}
    (h : Paid w (slab a.core) F) (hx : x ∈ slab a.core) (hw : w ≤ fee a) :
    Hol F (disc (fee a) x) :=
  (Paid.weaken h hw).hol (a.buffer_core.slab.weaken (by eprice [a.y.pos])) hx

abbrev bill (a : Wave) (g : Graph) (A : Gauge) (r : Note) (x : Label K) :=
  (A.push g).jet x - (a.tune x + r x,0)

/-- Local comparison. Low slacks and billed jet precision are preserved
when both graph and gauge-frequency data are changing on a high scale. -/
structure Leap (a : Wave) (g g' : Graph) (A C : Gauge) (r r' : Note) (x : Label K)
    (s' : K) (p : ℝ) : Prop where
  low : a.low C r' s' x
  tame : tame (C.push g') s' x
  charge : Price (p - 1e6 * fee a) (bill a g' C r' x - bill a g A r x)

private theorem charge_iter {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y]
    [Arcs Y] [Cart Y] {f f' : Label K → Y}
    (hf : Hol f (disc (fee a) x)) (hf' : Hol f' (disc (fee a) x))
    (hh : ∀ y ∈ disc (fee a) x, Price p (f' y - f y))
    (j : ℕ) {v : Fin j → Label K} (hv : size v ≤ 1) :
    Price (p + j * (0 - fee a)) (iterZ j f' x v - iterZ j f x v) := by
  rw [← HolAt.iterZ_sub ⟨_,hf'⟩ ⟨_,hf⟩]
  exact (hf'.sub hf).price_iterZ_disc' hh mem_disc_self j (unit_price hv)

include va

theorem compare (hp : a.N ≤ p) (ha : a.Clear A r w s)
    (hw : a.mist ≤ w ∧ w ≤ fee a) (hs : 0 ≤ s ∧ 0.1*a.y.X⁻¹ + s' ≤ s)
    (hg : a.Offered g) (hg' : a.Offered g')
    (hgg : ∀ z ∈ a.tube, Price p (g' z - g z))
    (hx : x ∈ slab a.core) (ht : tame (A.push g) s x)
    (hc : Hol C (disc (fee a) x))
    (hr : Hol r' (disc (fee a) x))
    (hcc : ∀ y ∈ disc (fee a) x, Price p (C y - A y, r' y - r y)) :
    Leap a g g' A C r r' x s' p := by
  have hol := coreHol ha.paid hx hw.2
  have hd y hy := (hcc y hy).fst
  have hd' y hy := (hcc y hy).snd
  have b := gears va hw.1 hs.1 ha
  have al : Alike (fee a) p x A C := {
    fee := by eprice [a.y.pos]
    bound := by eprice [a.y.pos,hp]
    small := core_small va hx
    hol := hol
    hol' := hc
    price := fun _ hy => gauge_price va ha
      (a.buffer_core.slab hx (disc_anti (hw.1.trans hw.2) hy)) hs.1
    scale := scale_price va b hx
    diff := hd }
  have hz := source_tube va b hx hx
  have step : a.w 10 ≤ fee a := by eprice [a.y.pos]
  have buffer := a.buffer_tube.weaken (hw.1.trans hw.2)
  have sub := buffer hz
  have stability := EngineTheory.stability al
    ((hg.paid.weaken step).hol buffer hz)
    ((hg'.paid.weaken step).hol buffer hz)
    (fun z h => (hg.price z (sub h)).mono (neg_le_neg step))
    (fun z h => hgg z (sub h))
  constructor
  · intro j hj v hv
    have e := (charge_iter hol hc hd j hv).pair
      (charge_iter (coreHol ha.rent hx hw.2) hr hd' j hv)
    exact add_error (ha.low x hx j hj v hv)
      (small_size (by eprice [a.y.pos,hp,hj]) e va)
      (by ksolve [hs.2])
  · refine add_error ht ?_ (show 0.1 * a.y.X⁻¹ + _ ≤ _ by ksolve [hs.2])
    rw [sub_sub_sub_cancel_right]
    exact small_size (by eprice [a.y.pos,hp]) stability.snd va
  · unfold bill
    rw [sub_sub_sub_comm]
    refine stability.fst.sub ?_
    rw [Prod.mk_sub_mk, add_sub_add_left_eq_sub, sub_self]
    exact ((hd' _ mem_disc_self).mono (by eprice [a.y.pos])).pair .zero

theorem zeroReady : a.Clear 0 0 (fee a) (2 * a.y.X⁻¹) where
  paid := Wage.const _
  rent := Wage.const _
  low := by
    intro x _ j _ v _
    rw [show (0:Gauge) = fun _ => 0 from rfl, show (0:Note) = fun _ => 0 from rfl,
      iterZ_const_zero, iterZ_const_zero, Prod.mk_zero_zero, size_zero]
    wsolve va
  toric := fun _ _ _ _ => rfl
  loop := fun _ _ _ _ => ⟨rfl,rfl⟩
  axis := fun _ _ _ _ => rfl

/-- Special case: tiny changes from zero, same graph. -/
theorem starter
    (hg : a.Offered g)
    (hx : x ∈ slab a.core) (ht : size (g.hess x - NM.diag) ≤ 1e-13)
    (hc : Hol C (disc (fee a) x))
    (hr : Hol r (disc (fee a) x))
    (hcc : ∀ y ∈ disc (fee a) x, Price a.N (C y, r y)) :
    a.low C r a.y.X⁻¹ x ∧ tame (C.push g) a.y.X⁻¹ x := by
  have h := compare va (s' := a.y.X⁻¹) le_rfl (zeroReady va)
    (by eprice [a.y.pos]) (by wsolve va) hg hg
    (fun _ _ => by rw [sub_self]; exact .zero)
    hx (by rw [Gauge.zero_push]; exact ht.trans (by wsolve va)) hc hr
    (fun y hy => by simpa only [Pi.zero_apply, sub_zero] using hcc y hy)
  exact ⟨h.low,h.tame⟩

/-! ## Working book

Through an edit we retain the gauge and save reset work, paying
just the decrease of entry accuracy. (`ahead` will also allow us
to start up with a synthetic book of very small nonzero gauge.)
-/

abbrev working (a : Wave) (g : Graph) (C : Gauge) (r : Note) :=
  a.Book g C r (a.w 60) (a.E/8) (0.9*a.y.X⁻¹)

theorem edited (hg : a.Offered g) (hg' : a.Offered g') (hr : a.Related g' g)
    (hb : a.Book g A r w a.E a.y.X⁻¹)
    (hw : a.mist ≤ w ∧ w ≤ a.w 60) :
    working a g' A r := by
  have wle : w ≤ fee a := by eprice [a.y.pos,hw]
  have j (x) (hx : x ∈ slab a.core) :=
    compare va (s' := 0.9*a.y.X⁻¹) (p := 0.25*a.E)
      (by eprice [a.y.pos]) hb.toClear ⟨hw.1,wle⟩ (by wsolve va) hg hg' hr
      hx (hb.tame x hx) (coreHol hb.paid hx wle) (coreHol hb.rent hx wle)
      (fun _ _ => by rw [sub_self, sub_self]; exact Price.zero.pair .zero)
  refine { hb with
    paid := hb.paid.weaken hw.2
    rent := hb.rent.weaken hw.2
    low := fun x hx => (j x hx).low
    jet := ?_
    tame := fun x hx => (j x hx).tame
    anchor := fun x hx => (hb.anchor x hx).mono (by eprice [a.y.pos])
  }
  intro x hx
  change Price _ (bill a g' A r x)
  ezprice [hb.jet x hx,(j x hx).charge,a.y.pos]

/-! ## Requesting first gauges

Both the stationary and fresh steps use schedules of isotropic
cost at most `w 50`. Here is their common pattern.
-/

omit va

abbrev gold (a : Wave) := a.y.x * c 134
abbrev silver (a : Wave) := a.y.x * c 133

structure Overture (a : Wave) (P : ScheduleZ (Label K)) (g : Graph) (f : Note)
    (C : Gauge) (l : Note) : Prop where
  paid : Paid (a.w 50) P.dom C
  rent : Paid (a.w 50) P.dom l
  eq {x y} : P.Pair x y → C x = C y ∧ l x = l y
  toric : ∀ x ∈ P.dom, l.toric x
  jet : ∀ x ∈ P.dom, (C.push g).jet x = (f x + l x,0)
  anchor : ∀ x ∈ P.dom, C.anchored x
  small : ∀ x ∈ P.dom, Price (silver a) (C x,l x)
  slice {p c} : Slice P p (fun x => g.jet x - (f x,0)) c →
    Slice P (p-1e9*a.w 50) (fun x => (C x,l x)) c

private theorem zeroFoot (P : ScheduleZ (Label K)) : Foot P 0 := by
  have he : (0:Gauge).face = id := funext Gauge.zero_face
  have hm : P.Map P id := ⟨.id,fun _ h => h,fun h => h,fun h => h⟩
  exact ⟨he.symm ▸ hm, id, hm, by rw [he]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

include va

theorem overture (hg : a.Offered g)
    (P : ScheduleZ (Label K)) (f : Note)
    (hd : P.dom ⊆ slab a.core)
    (hopen : P.Open (a.w 50))
    (hfiber : ∀ {x y : Label K}, x ∈ P.dom → x.c = y.c → y ∈ P.dom)
    (hp : ∀ {x y}, P.Pair x y → x.c = y.c)
    (hf : Wage P f)
    (ht : ∀ x ∈ P.dom, f.toric x)
    (hs : Strings P (a.w 50) f none)
    (probe : ∀ x, P.Trial x → ∀ z : K → Cylinder K,
      Arc z → (∀ t ∈ delta, z t ∈ disc (a.w 50) (x t,0)) →
      Arc (fun t => g (z t)))
    (shift : ∀ {x y}, P.Pair x y →
      ∀ z ∈ disc (a.w 50) (x,(0:NK)), g (z.1+(y-x),z.2) = g z)
    (hess : ∀ x ∈ P.dom, size (g.hess x - NM.diag) ≤ 1e-13)
    (jet : ∀ x ∈ P.dom, Price (gold a) (g.jet x - (f x,0))) :
    ∃ C l, Overture a P g f C l := by
  have sub : Engine.tube (a.w 50) 0 P.dom ⊆ a.tube := by
    rintro z ⟨x,hx,hz⟩
    rw [Gauge.zero_source] at hz
    exact a.buffer_tube (center va (hd hx)) (disc_anti (by eprice [a.y.pos]) hz)
  have setup : Setup P (a.w 50) 0 f none g := {
    fee := by eprice [a.y.pos]
    width := hopen
    fiber := hfiber
    small := fun _ hx => core_small va (hd hx)
    pair := hp
    strings := ⟨_,le_rfl,hs⟩
    gauge := .const 0
    price := fun _ _ => .zero
    scale := fun _ _ => by rw [Gauge.zero_scale]; exact .one
    foot := zeroFoot P
    fresh := fun _ => rfl
    note := hf
    toric := ht
    graph := hg.paid.lifts.mono sub
    onTube := fun _ hz => (hg.price _ (sub hz)).mono (by eprice [a.y.pos])
    probe := fun hx hz h => probe _ hx _ hz (by simpa only [Gauge.zero_source] using h)
    shift := fun h => by rw [Gauge.zero_source]; exact shift h
    hess := fun x hx => by rw [Gauge.zero_push]; exact (hess x hx).trans (by wsolve _)
    jet := fun x hx => by rw [Gauge.zero_push]; exact (jet x hx).mono (by eprice [a.y.pos]) }
  obtain ⟨C,l,hc,hl,hjet,hsl⟩ := EngineTheory.solve setup
  simp only [Gauge.zero_face] at hjet
  simp only [Gauge.zero_push, Pi.zero_apply, sub_zero] at hsl
  exact ⟨C,l,{
    paid := hc.paid hopen
    rent := hl.paid hopen
    eq := fun h => ⟨hc.eq h,hl.eq h⟩
    toric := fun x hx => (hjet x hx).2.1
    jet := fun x hx => (hjet x hx).1
    anchor := fun x hx => (hjet x hx).2.2 trivial
    small := fun x hx =>
      (hsl (gold a) x.c (fun y hy _ => jet y hy) x hx rfl).mono (by eprice [a.y.pos])
    slice := hsl _ _
  }⟩

/-! ## Label arithmetic -/

omit va

theorem slab_shift (hx : x ∈ slab D) {k : Label K} (hk : k.c = 0) :
    x+k ∈ slab D := by
  change x.c + k.c ∈ D
  rwa [hk,add_zero]

theorem slab_move (hx : x ∈ slab D) {y : Label K} (h : x.c = y.c) :
    y ∈ slab D := by change y.c ∈ D; rwa [← h]

theorem loopDeck {θ ψ : K} (ht : IntK (θ/(2*K.pi))) (hp : IntK (ψ/(2*K.pi))) :
    a.Loop (0,0,(θ,ψ),0) :=
  ⟨rfl,ht,hp,.zero⟩

theorem turnDeck {θ ψ : K} (ht : IntK (θ/(2*K.pi))) (hp : IntK (ψ/(2*K.pi))) :
    a.Turn (0,0,(θ,ψ),0) :=
  ⟨rfl,ht,hp,rfl,show IntK (0/a.τ) by simp⟩

theorem deck_shift (x : Label K) (θ ψ : K) :
    x.atAng (x.θ+θ) (x.ψ+ψ) = x + (0,0,(θ,ψ),0) := by
  simp [Label.atAng,Label.c,Label.v,Label.t,Label.θ,Label.ψ,Label.ang,Prod.ext_iff]

/-! ## Stationary reduction -/

def still (x : Label K) : Label K := (x.c,0,(x.θ,0),0)
def reset (z : Cylinder K) : Cylinder K := (still z.1,z.2)
def frozen (g : Graph) : Graph := fun z => g (reset z)

theorem reset_step (z d : Cylinder K) (hd : d.1 = 0) (t : K) :
    reset (z+t • d) = reset z + t • d := by
  simp [reset, Prod.ext_iff, hd]

theorem frozen_slope (z : Cylinder K) :
    (frozen g).slope z = g.slope (reset z) :=
  Prod.ext (difZ_congr_line (.of_forall fun t => congrArg g (reset_step _ _ rfl t)))
    (difZ_congr_line (.of_forall fun t => congrArg g (reset_step _ _ rfl t)))

theorem frozen_jet (x : Label K) : (frozen g).jet x = g.jet (still x) :=
  Prod.ext rfl (frozen_slope _)

theorem frozen_hess (x : Label K) : (frozen g).hess x = g.hess (still x) := by
  have h (d : Cylinder K) (hd : d.1 = 0) :
      difZ (frozen g).slope (x,0) d = difZ g.slope (still x,0) d := by
    apply difZ_congr_line
    filter_upwards with t
    rw [frozen_slope,reset_step _ _ hd]
    rfl
  simp only [Graph.hess,h Cylinder.du rfl,h Cylinder.dp rfl]

theorem reset_disc {y z : Cylinder K} (hz : z ∈ disc w y) :
    reset z ∈ disc w (reset y) := by
  have h := mem_disc.mp hz
  have h₀ : High w ((0:K)-0) := by rw [sub_self]; exact .zero
  have ht := h.fst.snd.snd.fst.fst
  exact mem_disc.mpr ((h.fst.fst.pair (h₀.pair ((ht.pair h₀).pair h₀))).pair h.snd)

theorem reset_tube {z : Cylinder K} (hz : z ∈ a.tube) : reset z ∈ a.tube := by
  obtain ⟨y,h₁,h₂,h₃⟩ := hz
  exact ⟨reset y,h₁,h₂,reset_disc h₃⟩

theorem frozen_shift (hg : a.Offered g) {z : Cylinder K}
    (hz : z ∈ a.tube) (k : Label K) (hc : k.c = 0) (ht : IntK (k.θ/(2*K.pi))) :
    frozen g (z.1+k,z.2) = frozen g z := by
  have e : reset (z.1+k,z.2) = ((reset z).1+(0,0,(k.θ,0),0),(reset z).2) := by
    simp [reset,still,Label.c,Label.θ,Label.ang,show k.1=0 from hc]
  unfold frozen
  rw [e,hg.loop _ (reset_tube hz) _ (loopDeck ht (by simp))]

theorem frozen_offer (hg : a.Offered g) : a.Offered (frozen g) where
  paid := hg.paid.pull {
    lifts := by unfold reset still; zmove
    maps := fun _ hz => reset_tube hz
    trial := fun h => ⟨by unfold reset still; zmove [h.arc],
      fun _ ht => reset_tube (h.maps ht), fun _ ht => reset_disc (h.probe ht)⟩
    pair := fun h => h.rel.elim }
  price := fun _ hz => hg.price _ (reset_tube hz)
  loop := fun _ hz _ hk => frozen_shift hg hz _ hk.c hk.θ

theorem tube10 (a : Wave) : Buffered (a.w 10) a.tube :=
  a.buffer_tube.weaken (by eprice [a.y.pos])

include va

theorem chord_motion {x : K → Label K} (hx : a.chord.Trial x) {t} (ht : t ∈ delta) :
    High (a.w 10) (x t - x 0) := by
  have h := hx.probe _ ht
  have he : a.w 10 ≤ a.w 40 := by eprice [a.y.pos]
  have he' : a.w 10 ≤ a.w 38 := by eprice [a.y.pos]
  exact (h.c.mono he).pair ((h.v.mono he).pair
    (((h.θ.mono he').pair (h.ψ.mono he')).pair (h.t.mono he')))

theorem chord_probe (hg : a.Offered g) (x) (hx : a.chord.Trial x)
    (z : K → Cylinder K) (hz : Arc z)
    (h : ∀ t ∈ delta, z t ∈ disc (a.w 50) (x t,0)) :
    Arc (fun t => g (z t)) := by
  refine hg.paid.hol (tube10 a) (center va (hx.maps zero_mem_delta)) hz ?_
  intro t ht
  have hm : (x t,(0:NK)) ∈ disc (a.w 10) (x 0,0) :=
    mem_disc.mpr ((chord_motion va hx ht).pair (by rw [sub_self]; exact .zero))
  rw [← disc_eq hm]
  exact disc_anti (by eprice [a.y.pos]) (h t ht)

theorem broad {x : Label K} (hx : x ∈ slab a.core) :
    x ∈ slab (Icc 0.092 0.25) := by wsolve _ [va.core_mem hx]

variable [MusicTheory]

theorem music : a.Music := MusicTheory.music a va

theorem tunePaid : Paid a.mist (slab a.core) a.tune :=
  (music va).paid.mono (fun _ => broad va)

/-- Chord calculation for stationary data. -/
theorem station [CrystalTheory] (hg : a.Offered g)
    (hfree : ∀ x ∈ slab a.core, a.Free g x) :
    ∃ C l, Overture a a.chord (frozen g) a.mute C l := by
  let s := music va
  refine overture va (frozen_offer hg) _ _ (fun _ hx => hx)
    (s.chordOpen.weaken (by eprice [a.y.pos])) (fun hx h => slab_move hx h)
    (fun h => h.rel.1) s.chordWage s.muteBand.toric (CrystalTheory.plays a va).chord
    (chord_probe va (frozen_offer hg)) ?_ ?_ ?_
  · intro x y h z hz
    exact frozen_shift hg
      (a.buffer_tube (center va h.left) (disc_anti (by eprice [a.y.pos]) hz))
      (y-x) (sub_eq_zero.mpr h.rel.1.symm) h.rel.2
  · intro x hx
    rw [frozen_hess]
    exact (hfree (still x) hx).2
  · intro x hx
    rw [frozen_jet]
    exact (hfree (still x) hx).1

/-- Stationary and original toric values agree to the required freshness. -/
theorem mute_price (hr : a.Related g (frozen g)) (hfree : ∀ x ∈ slab a.core, a.Free g x)
    (x) (hx : x ∈ slab a.core) : Price (gold a) (a.mute x - a.tune x) := by
  have d₁ : Price (gold a) (g (x,0) - a.tune x) := (hfree x hx).1.fst
  have d₂ : Price (gold a) (frozen g (x,0) - a.mute x) := (hfree (still x) hx).1.fst
  have d₃ : Price (gold a) (g (x,0) - frozen g (x,0)) :=
    (hr _ (center va hx)).mono (by eprice [a.y.pos])
  have := (d₁.sub d₃).sub d₂
  rwa [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left] at this

/-- Lit axis also works with small nonzero gauges. -/
theorem onAxis (hl : a.LitAxis g) (hb : a.Clear C r (a.w 50) a.y.X⁻¹) :
    a.OnAxis g C := by
  intro x hx he z hz
  have h : size (z - C.source (x,0)) ≤ 0.1*a.y.X⁻¹ :=
    small_size (by eprice [a.y.pos]) (mem_disc.mp hz).price va
  have b := gears va (by eprice [a.y.pos]) va.X.pos.le hb
  have h' : size (z - (x,(0:NK))) ≤ a.d 630 := by
    refine add_error (b.source_near _ (bench0 hx)) ?_
      (show 0.1*a.y.X⁻¹ + _ ≤ _ by wsolve va)
    rwa [sub_sub_sub_cancel_right]
  exact hl _ (source_slack va hx h') (source_axes va he h')

/-- Obtain a book, with weaker entry accuracy. -/
theorem recover [CrystalTheory] (hg : a.Offered g) (hi : a.Startup g A) :
    ∃ C r, working a g C r ∧ a.ahead A C ∧ a.OnAxis g C := by
  cases hi with
  | edit hg₀ hb hr hl =>
    exact ⟨_, _, edited va hg₀ hg hr hb (by eprice [a.y.pos]),
      fun _ _ _ => by rw [sub_self]; exact .zero, hl⟩
  | initial hf hl hfix =>
    have hr : a.Related g (frozen g) := by
      intro z hz
      have d := hfix z hz (still z.1 - z.1) (sub_self _) (sub_self _)
      rw [add_sub_cancel] at d
      simpa only [neg_sub] using! d.neg
    let s := music va
    obtain ⟨C,l,h⟩ := station va hg hf
    let r : Note := fun x => a.mute x - a.tune x + l x
    have step : a.mist ≤ a.w 50 := by eprice [a.y.pos]
    have paid : Paid (a.w 50) (slab a.core) C := h.paid
    have rent : Paid (a.w 50) (slab a.core) r :=
      (Paid.weaken (s.mutePaid.sub (tunePaid va)) step).add h.rent
    have small (x) (hx : x ∈ slab a.core) : Price a.N (C x,r x) := by
      have v : Price a.N (C x,l x) := (h.small x hx).mono (by eprice [a.y.pos])
      exact v.fst.pair (((mute_price va hr hf x hx).mono (by eprice [a.y.pos])).add v.snd)
    have bw : a.w 50 ≤ fee a := by eprice [a.y.pos]
    have ok x hx := starter va (frozen_offer hg) (x := x) hx
      (by rw [frozen_hess]; exact (hf (still x) hx).2)
      (coreHol paid hx bw) (coreHol rent hx bw)
      (fun y hy => small y (a.buffer_core.slab hx (disc_anti (step.trans bw) hy)))
    have hb : a.Book (frozen g) C r (a.w 50) a.E a.y.X⁻¹ := {
      paid := paid
      rent := rent
      low := fun x hx => (ok x hx).1
      toric := fun x hx θ ψ => by unfold r; rw [h.toric x hx θ ψ]; rfl
      loop := by
        intro x hx k hk
        have hc : x.c = (x+k).c := by wsolve _ [hk.c]
        have hp : a.chord.Pair x (x+k) := by
          refine ⟨hx,slab_shift hx hk.c,hc,?_⟩
          rw [show (x+k).θ - x.θ = k.θ by wsolve _]
          exact hk.θ
        refine ⟨(h.eq hp).1.symm,?_⟩
        have hm := s.chordWage.eq hp
        unfold r
        rw [← (h.eq hp).2, ← hm, s.loop x (broad va hx) k hk]
      axis := fun x hx _ ψ =>
        (h.eq (show a.chord.Pair (x.atAng x.θ ψ) x from
          ⟨hx,hx,rfl,show IntK ((x.θ-x.θ)/(2*K.pi)) by simp⟩)).1
      jet := by
        intro x hx; rw [h.jet x hx]; unfold r
        rw [← add_assoc (a.tune x), add_sub_cancel, sub_self]; exact .zero
      tame := fun x hx => (ok x hx).2
      fresh := fun x hx => small x (va.ridge_core hx)
      anchor := by
        intro x hx
        have d := h.anchor x (va.ridge_core hx)
        unfold Gauge.anchored at d
        rw [d]; exact .zero }
    refine ⟨C,r,edited va (frozen_offer hg) hg hr hb (by eprice [a.y.pos]),?_,
      onAxis va hl hb.toClear⟩
    intro x hx _
    rw [Pi.zero_apply,sub_zero]
    exact (small x hx).fst.mono (by eprice [a.y.pos])

/-! ## Fresh normalization -/

theorem freshCore (hx : x ∈ slab a.ridge) : x ∈ slab a.core :=
  va.ridge_core hx

theorem freshFree (hf : a.Fresh g) (hx : x ∈ slab a.ridge) : a.Free g x :=
  hf.jet _ (freshCore va hx) (by wsolve va [va.ridge_D hx])

variable {m : a.Move}

abbrev melody (g : Graph) (m : a.Move) (C : Gauge) (r : Note) :=
  Overture a m.schedule g a.tune C r

theorem fresh [CrystalTheory] (hg : a.Offered g) (hp : Crystal.Choir a.p a.peak)
    (hm : m.Correct) (hs : a.Scan g m) :
    ∃ C r, melody g m C r :=
  overture va hg m.schedule a.tune (fun _ hx => freshCore va hx)
    (hm.openFee.weaken (by eprice [a.y.pos]))
    (fun hx h => slab_move hx h)
    (fun h => (sub_eq_zero.mp h.rel.c).symm)
    ((music va).moveWage m hm)
    (fun _ _ _ _ => rfl)
    ((CrystalTheory.plays a va).chime hp m hm)
    (fun _ hx => hs.arc hx)
    (fun h z hz => hs.turn _ h.left z hz _ h.rel)
    (fun _ hx => (freshFree va hs.toFresh hx).2)
    (fun _ hx => (freshFree va hs.toFresh hx).1)

/-- The slice estimate gives exact vanishing across the high-inclination tail,
and extra accuracy near tangency. -/
theorem freshStrength (hf : a.Fresh g) (h : melody g m C r)
    (hx : x ∈ slab a.ridge) :
    (a.D x.c ≤ -(0.001 * a.δ) → C x = 0 ∧ r x = 0) ∧
    (|a.D x.c| ≤ 0.001 * a.δ → Price (a.y.f * c 132) (C x,r x)) := by
  constructor
  · intro hd
    suffices (C x,r x) = 0 from ⟨congrArg Prod.fst this,congrArg Prod.snd this⟩
    refine zero_of_price fun p => (h.slice (p := p + 1e9 * a.w 50) ?_ x hx rfl).mono
      (by rw [add_sub_cancel_right])
    intro y hy e
    have d := hf.pure y (freshCore va hy) (by rwa [e])
    unfold Graph.toric at d
    dsimp; rw [d,sub_self]; exact .zero
  · intro hd
    exact (h.slice (fun y hy e => hf.tiny y (freshCore va hy) (by rwa [e])) x hx rfl).mono
      (by eprice [a.y.pos])

/-! ### Shear rigidity in the fresh band -/

theorem freshBuffer : Buffered (fee a) (slab a.ridge) :=
  a.buffer_ridge.slab.weaken (by eprice [a.y.pos])

theorem freshTwist (hx : x ∈ slab a.ridge) :
    Price 0 (a.tune.ω x,a.tune.Ω x) ∧ Low (fee a) (difZ a.tune.Ω x Label.dc) := by
  have twist := (music va).twist x (by wsolve _ [va.ridge_mem hx])
  have tempo := (music va).band.tempo x (broad va (freshCore va hx))
  refine ⟨(Price.one.of_abs_le (by wsolve _ [tempo])).pair
    (Price.one.of_abs_le (by wsolve va [twist.1])),?_⟩
  exact ((va.dp 520).low.mono (by eprice [va.ladder])).of_abs_le
    (by wsolve va [twist.2])

theorem freshRig (hg : a.Offered g) (hf : a.Fresh g) :
    Rig (fee a) a.ridge a.tune g := by
  have sub : {z | ∃ x ∈ slab a.ridge, z ∈ disc (fee a) (x,(0:NK))} ⊆ a.tube :=
    fun _ ⟨_,hx,hz⟩ => a.buffer_tube (center va (freshCore va hx))
      (disc_anti (by eprice [a.y.pos]) hz)
  exact {
    fee := by eprice [a.y.pos]
    width := freshBuffer va
    small := fun _ hx => core_small va (freshCore va hx)
    note := Paid.weaken ((tunePaid va).mono (fun _ hx => freshCore va hx))
      (by eprice [a.y.pos])
    toric := fun _ _ _ _ => rfl
    speed := fun _ hx => (freshTwist va hx).1
    twist := fun _ hx => (freshTwist va hx).2
    graph := (hg.paid.mono sub).weaken (by eprice [a.y.pos])
    price := fun x hx _ hz => (hg.price _ (sub ⟨x,hx,hz⟩)).mono (by eprice [a.y.pos])
    hess := fun _ hx => (freshFree va hf hx).2.trans (by wsolve _)
    jet := fun _ hx => (freshFree va hf hx).1.mono (by eprice [a.y.pos]) }

theorem freshPaid (h : melody g m C r) :
    Paid (fee a) (slab a.ridge) C :=
  h.paid.weaken (by eprice [a.y.pos])

theorem freshPlays (h : melody g m C r) :
    Engine.Plays (fee a) p a.ridge a.tune g C r where
  paid := freshPaid va h
  small := fun _ hx => (h.small _ hx).fst.mono (by eprice [a.y.pos])
  anchor := fun _ hx => by
    have e := h.anchor _ hx
    unfold Gauge.anchored at e
    rw [e]; exact .zero
  deck := by
    intro x hx θ ψ ht hp
    rw [deck_shift]
    have pair : m.schedule.Pair x (x+(0,0,(θ,ψ),0)) := by
      refine ⟨hx,slab_shift hx rfl,?_⟩
      change a.Turn _
      rw [add_sub_cancel_left]
      exact turnDeck ht hp
    exact (h.eq pair).1.symm
  toric := h.toric
  jet := fun _ hx => by rw [h.jet _ hx,sub_self]; exact .zero

theorem workingPlays (h : working a g C r) :
    Engine.Plays (fee a) (a.E/8) a.ridge a.tune g C r where
  paid := (h.paid.mono (fun _ hx => freshCore va hx)).weaken (by eprice [a.y.pos])
  small := fun _ hx => (h.fresh _ hx).fst.mono (by eprice [a.y.pos])
  anchor := h.anchor
  deck := by
    intro x hx _ _ ht hp
    rw [deck_shift]
    exact (h.loop x (freshCore va hx) _ (loopDeck ht hp)).1
  toric := fun _ hx => h.toric _ (freshCore va hx)
  jet := fun _ hx => h.jet _ (freshCore va hx)

/-- The working and fresh books agree well enough to splice on the ridge. -/
theorem matchPrice (hg : a.Offered g) (hf : a.Fresh g)
    (hb : working a g A r) (h : melody g m C r') (hx : x ∈ slab a.ridge) :
    Price (a.E/10) ((C x,r' x) - (A x,r x)) := by
  have d (y) (hy : y ∈ slab a.ridge) : Price (a.E/9) (C y - A y) :=
    (EngineTheory.rigidity (freshRig va hg hf) (workingPlays va hb)
      (freshPlays va h) y hy).mono (by eprice [a.y.pos])
  have hx' := freshCore va hx
  have c := (compare va (s' := 0) (p := a.E/9)
    (by eprice [a.y.pos]) hb.toClear (by eprice [a.y.pos]) (by wsolve va) hg hg
    (fun _ _ => by rw [sub_self]; exact .zero)
    hx' (hb.tame _ hx') ((freshPaid va h).hol (freshBuffer va) hx)
    (coreHol hb.rent hx' (by eprice [a.y.pos]))
    (fun y hy => (d y (freshBuffer va hx hy)).pair (by rw [sub_self]; exact .zero))).charge
  have c' : Price (a.E/10) (bill a g C r x) := by ezprice [hb.jet x hx', c, a.y.pos]
  rw [bill,h.jet _ hx,Prod.mk_sub_mk,add_sub_add_left_eq_sub] at c'
  exact ((d x hx).mono (by eprice [a.y.pos])).pair c'.fst

/-! ### Symmetry enhancement

Fresh solve comes with legacy-turn symmetry; the full loop
symmetry is automatic by rigidity.
-/

omit va

variable {k : Label K}

theorem jetShift (hk : k.c = 0) (he : ∀ y ∈ disc w x, C (y+k) = A y)
    (hg : ∀ z ∈ disc w (x,(0:NK)),
      g ((A.source z).1+k,(A.source z).2) = g (A.source z)) :
    (C.push g).jet (x+k) = (A.push g).jet x := by
  have e (z) (hz : z ∈ disc w (x,(0:NK))) :
      C.push g (z.1+k,z.2) = A.push g z := by
    have hz' : z.1 ∈ disc w x := mem_disc.mpr (mem_disc.mp hz).fst
    obtain ⟨sc,src,_,dif⟩ := Gauge.shift' (b := w) A C z k hk (by rwa [disc_eq hz'])
    simp only [Gauge.push,sc,src,dif,hg z hz]
  have d (v) : difZ (C.push g) (x+k,0) v = difZ (A.push g) (x,0) v := by
    apply difZ_congr_line
    filter_upwards [(limZ_line (x,(0:NK)) v).tendsto.eventually_mem (disc_mem_nhdsZ w)] with t ht
    rw [← e _ ht]
    exact congrArg (C.push g) (Prod.ext (add_right_comm x k _) rfl)
  exact Prod.ext (e (x,0) mem_disc_self) (Prod.ext (d _) (d _))

theorem jetGerm (he : EqOn C A (disc w x)) :
    (C.push g).jet x = (A.push g).jet x := by
  simpa only [add_zero] using
    jetShift (g := g) (k := 0) rfl (fun y hy => by rw [add_zero]; exact he hy) (by simp)

theorem slab_sub (hx : x ∈ slab D) (hk : k.c = 0) : x-k ∈ slab D :=
  slab_move hx (by wsolve _ [hk])

theorem paidShift (hh : Paid w (slab D) C) (hk : k.c = 0) :
    Paid w (slab D) (fun x => C (x-k)) :=
  hh.pull {
    lifts := .sub .id (.const _)
    maps := fun _ hx => slab_sub hx hk
    trial := fun hx => ⟨hx.arc.sub (.const _),fun _ ht => slab_sub (hx.maps ht) hk,
      fun _ ht => mem_disc.mpr (by rw [sub_sub_sub_cancel_right]; exact mem_disc.mp (hx.probe ht))⟩
    pair := fun h => h.rel.elim }

theorem toricShift (h : r.toric (x-k)) :
    Note.toric (fun y => r (y-k)) x :=
  fun θ ψ => h (θ-k.θ) (ψ-k.ψ)

include va

theorem freshGear (hg : a.Offered g) (hf : a.Fresh g) (h : melody g m C r) :
    Gear (fee a) (a.d 640) a.ridge C := by
  have hr : Paid (fee a) (slab a.ridge) r := h.rent.weaken (by eprice [a.y.pos])
  exact gearsOn va va.ridge_core (by eprice [a.y.pos]) (freshBuffer va) va.X.pos.le
    (freshPaid va h) (fun _ hx => (starter va hg (freshCore va hx) (freshFree va hf hx).2
      ((freshPaid va h).hol (freshBuffer va) hx) (hr.hol (freshBuffer va) hx)
      (fun _ hy => (h.small _ (freshBuffer va hx hy)).mono (by eprice [a.y.pos]))).1)

theorem freshSource (hg : a.Offered g) (hf : a.Fresh g) (h : melody g m C r)
    (hx : x ∈ slab a.ridge) (z) (hz : z ∈ disc (fee a) (x,(0:NK))) :
    C.source z ∈ a.tube := by
  have h' := freshGear va hg hf h
  have a₀ := h'.source_near z (h'.width (bench0 hx) hz)
  have a₁ := small_size (by eprice [a.y.pos]) (mem_disc.mp hz).price va
  refine source_slack va (freshCore va hx) (add_error a₁ ?_
    (show 1e4*a.d 640 + _ ≤ _ by wsolve va))
  rwa [sub_sub_sub_cancel_right]

theorem freshJetShift (hg : a.Offered g) (hf : a.Fresh g) (h : melody g m C r)
    (hx : x ∈ slab a.ridge) (hk : a.Loop k)
    (he : ∀ y ∈ disc (fee a) x, A (y+k) = C y) :
    (A.push g).jet (x+k) = (a.tune (x+k)+r x,0) := by
  rw [jetShift hk.c he, h.jet x hx, (music va).loop x (broad va (freshCore va hx)) k hk]
  exact fun z hz => hg.loop _ (freshSource va hg hf h hx z hz) k hk

theorem shiftedPlays (hg : a.Offered g) (hf : a.Fresh g) (h : melody g m C r)
    (hk : a.Loop k) :
    Engine.Plays (fee a) p a.ridge a.tune g (fun x => C (x-k)) (fun x => r (x-k)) := by
  have h₀ := freshPlays (p := p) va h
  refine {
    paid := paidShift h₀.paid hk.c
    small := fun _ hx => h₀.small _ (slab_sub hx hk.c)
    anchor := ?_
    deck := ?_
    toric := fun _ hx => toricShift (h₀.toric _ (slab_sub hx hk.c))
    jet := ?_ }
  · intro x hx
    change Price _ (C (x.anchor-k)).1
    have e := h₀.deck (x.anchor-k) (slab_sub hx hk.c) _ _ hk.θ hk.ψ
    change C ((x-k).atAng (K.pi/2-k.θ+k.θ) (0-k.ψ+k.ψ)) = _ at e
    rw [sub_add_cancel,sub_add_cancel] at e
    rw [← e]
    exact h₀.anchor _ (slab_sub hx hk.c)
  · intro x hx θ ψ ht hp
    rw [deck_shift, add_sub_right_comm, ← deck_shift]
    exact h₀.deck _ (slab_sub hx hk.c) θ ψ ht hp
  · intro x hx
    have e := freshJetShift (A := fun y => C (y-k)) va hg hf h (slab_sub hx hk.c) hk (by simp)
    rw [sub_add_cancel] at e
    rw [e,sub_self]
    exact .zero

theorem freshLoop (hg : a.Offered g) (hf : a.Fresh g) (h : melody g m C r)
    (hx : x ∈ slab a.ridge) (hk : a.Loop k) :
    C (x+k) = C x ∧ r (x+k) = r x := by
  have e (y) (hy : y ∈ slab a.ridge) : C (y+k) = C y := by
    refine eq_of_price fun p => ?_
    have := EngineTheory.rigidity (freshRig va hg hf)
      (shiftedPlays (p := p+1e9*fee a) va hg hf h hk) (freshPlays va h)
      (y+k) (slab_shift hy hk.c)
    simpa only [add_sub_cancel_right] using this
  have d := freshJetShift va hg hf h hx hk (fun _ hy => e _ (freshBuffer va hx hy))
  rw [h.jet _ (slab_shift hx hk.c)] at d
  exact ⟨e _ hx, add_left_cancel (congrArg Prod.fst d)⟩

/-! ## Splice

Constructing a gauge that has both the fresh behavior and the
jet accuracy of the working book. In detail, it has:

* exact jet from top end of core through most of ridge
* very strong freshness at and near tangency
* accurate jet on whole core
* full loop symmetry, axial gauge in axis region,
  and compatible with axis markers.
-/

omit va

structure Stitched (a : Wave) (g : Graph) (C : Gauge) (r : Note) : Prop
    extends a.Clear C r (a.w 100) (0.8 * a.y.X⁻¹) where
  jet : ∀ x ∈ slab a.core, Price (a.E/16) (bill a g C r x)
  tame : ∀ x ∈ slab a.core, tame (C.push g) (0.8 * a.y.X⁻¹) x
  clean : ∀ x ∈ slab a.core, a.D x.c ≤ 52.3*a.δ → bill a g C r x = 0
  top : ∀ x ∈ slab a.core, a.D x.c ≤ -(0.001 * a.δ) → C x = 0 ∧ r x = 0
  near : ∀ x ∈ slab a.core, |a.D x.c| ≤ 0.001 * a.δ →
    Price (a.y.f * c 132) (C x,r x) ∧ C.anchored x
  mark : a.OnAxis g C

namespace Splice

def fade (a : Wave) (c : K) : K :=
  K.smoothTransition ((52.7*a.δ - a.D c) * ((0.2*a.δ)⁻¹))

/-- Clip inclination. Only used at the ends, where we have
vanishing; need not be smooth. -/
def clip (a : Wave) (x : Label K) : Label K :=
  x.atC (max (a.peak-53*a.δ) (min x.c (a.peak+53*a.δ)))

include va

theorem clip_mem (x : Label K) : clip a x ∈ slab a.ridge := by
  apply a.subset_pad
  wsolve va unfolding clip

theorem clip_id (hx : |a.D x.c| ≤ 53*a.δ) : clip a x = x :=
  Prod.ext (by wsolve _ [hx] unfolding clip) rfl

theorem clip_top (hx : a.D x.c ≤ -(0.001*a.δ)) :
    a.D (clip a x).c ≤ -(0.001*a.δ) := by wsolve va [hx] unfolding clip

theorem fade₀ {c : K} (hc : 52.7*a.δ ≤ a.D c) : fade a c = 0 :=
  K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (by wsolve va))

theorem fade₁ {c : K} (hc : a.D c ≤ 52.5*a.δ) : fade a c = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [← div_eq_mul_inv,le_div_iff₀ (by wsolve va)]
  wsolve _ [hc]

theorem fadePaid [ElemTheory] :
    Paid (a.w 100) (slab a.core) (fun x => fade a x.c) where
  lifts := by unfold fade; zmove
  arc := by
    intro x hx
    unfold fade
    apply Arc.smoothTransition
    · zmove [hx.arc]
    · intro t ht
      rw [← sub_mul, sub_sub_sub_cancel_left, D, D, sub_sub_sub_cancel_left]
      have h : Price (a.w 100) ((x t).c - (x 0).c) := (mem_disc.mp (hx.probe ht)).fst.price
      ezprice [h, va.δ.exactPrice, va.ladder ]
  eq := fun h => h.rel.elim

omit va

/-- Bundle a splice calculation. -/
structure Pair (a : Wave) (g : Graph) (m : a.Move) where
  A : Gauge
  r : Note
  C : Gauge
  l : Note
  hg : a.Offered g
  hf : a.Fresh g
  hb : working a g A r
  hm : melody g m C l

namespace Pair

variable (b : Pair a g m)

abbrev old (x : Label K) := (b.A x,b.r x)
abbrev new (x : Label K) := (b.C x,b.l x)

def mix (x : Label K) :=
  b.old x + fade a x.c • (b.new (clip a x) - b.old x)

abbrev F : Gauge := fun x => (b.mix x).1
abbrev q : Note := fun x => (b.mix x).2

include va

theorem mix_old (hx : 52.7*a.δ ≤ a.D x.c) : b.mix x = b.old x := by
  rw [mix, fade₀ va hx, zero_smul, add_zero]

theorem mix_clip (hx : a.D x.c ≤ 52.5*a.δ) : b.mix x = b.new (clip a x) := by
  rw [mix, fade₁ va hx, one_smul, add_sub_cancel]

theorem mix_zero (hx : a.D x.c ≤ -(0.001*a.δ)) : b.mix x = 0 := by
  rw [mix_clip va _ (by wsolve va [hx])]
  have p := (freshStrength va b.hf b.hm (clip_mem va x)).1 (clip_top va hx)
  exact Prod.ext p.1 p.2

/-- In and a bit past the central part of the ridge. -/
theorem mix_new (hx : |a.D x.c| ≤ 52.4*a.δ) : b.mix x = b.new x := by
  rw [mix_clip va _ (by wsolve va [hx]), clip_id va (by wsolve va [hx])]

theorem ridge (hx : |a.D x.c| ≤ 53*a.δ) : x ∈ slab a.ridge := a.subset_pad _ hx

theorem motion {y} (hy : y ∈ disc (a.w 100) x) :
    |y.c - x.c| ≤ 1e-8*a.δ :=
  va.mist_small (mem_disc.mpr (((mem_disc.mp hy).fst).mono (by eprice [a.y.pos])))

theorem zero_disc (hx : a.D x.c ≤ -(0.1*a.δ)) {y} (hy : y ∈ disc (a.w 100) x) :
    b.mix y = 0 :=
  mix_zero va b (by wsolve va [hx,motion va hy])

theorem oldPaid : Paid (a.w 100) (slab a.core) b.old :=
  Paid.weaken (b.hb.paid.pair b.hb.rent) (by eprice [a.y.pos])

theorem newPaid : Paid (a.w 100) (slab a.ridge) b.new :=
  Paid.weaken (b.hm.paid.pair b.hm.rent) (by eprice [a.y.pos])

theorem step : a.w 100 ≤ fee a := by eprice [a.y.pos]

variable [ElemTheory]

theorem paid : Paid (a.w 100) (slab a.core) b.mix := by
  have old := oldPaid va b
  have new := newPaid va b
  have fade := fadePaid va
  refine Paid.mk (old.lifts.add (fade.lifts.smul
    ((new.lifts.comp (f := clip a) (by unfold clip; zmove) (fun _ _ => clip_mem va _)).sub
      old.lifts))) ?_
  intro x hx
  have w : a.mist ≤ a.w 100 := by eprice [a.y.pos]
  have hbuf := a.buffer_core.slab.weaken w
  have ho := old.hol hbuf hx
  rcases le_or_gt (a.D x.c) (-(0.1*a.δ)) with h₁|h₁
  · exact (Hol.const 0).congr fun _ hy => (zero_disc va b h₁ hy).symm
  rcases le_or_gt (52.8*a.δ) (a.D x.c) with h₂|h₂
  · exact ho.congr fun _ hy => (mix_old va b (by wsolve va [h₂,motion va hy])).symm
  have hn := new.hol (a.buffer_ridge.slab.weaken w)
    (ridge va (x := x) (by wsolve va [h₁,h₂]))
  apply (ho.add ((fade.hol hbuf hx).smul (hn.sub ho))).congr
  intro y hy
  rw [mix,clip_id va (by wsolve va [h₁,h₂,motion va hy])]

theorem zero_bill (hx : x ∈ slab a.core) (hd : a.D x.c ≤ -(0.1*a.δ)) :
    bill a g b.F b.q x = 0 := by
  have he : EqOn b.F 0 (disc (a.w 100) x) :=
    fun _ hy => congrArg Prod.fst (zero_disc va b hd hy)
  have e : b.q x = 0 := congrArg Prod.snd (zero_disc va b hd mem_disc_self)
  have d := b.hf.pure x hx (by wsolve va [hd])
  unfold Graph.toric at d
  rw [bill, jetGerm he, Gauge.zero_push, e, add_zero, d, sub_self]

theorem clean (hx : x ∈ slab a.core) (hd : a.D x.c ≤ 52.3*a.δ) :
    bill a g b.F b.q x = 0 := by
  rcases le_or_gt (a.D x.c) (-(0.1*a.δ)) with ht|ht
  · exact zero_bill va b hx ht
  have he : EqOn b.mix b.new (disc (a.w 100) x) :=
    fun _ hy => mix_new va b (by wsolve va [hd,ht,motion va hy])
  have hf : EqOn b.F b.C (disc (a.w 100) x) := fun _ hy => congrArg Prod.fst (he hy)
  have e : b.q x = b.l x := congrArg Prod.snd (he mem_disc_self)
  rw [bill, jetGerm hf, b.hm.jet _ (ridge va (by wsolve va [hd,ht])), e, sub_self]

theorem cost (hx : -(0.2*a.δ) ≤ a.D x.c) : Price (a.E/10) (b.mix x - b.old x) := by
  rcases le_or_gt (52.7*a.δ) (a.D x.c) with hd|hd
  · rw [mix_old va b hd,sub_self]; exact .zero
  have hs : |a.D x.c| ≤ 53*a.δ := by wsolve va [hx,hd]
  rw [mix,clip_id va hs, add_sub_cancel_left]
  exact ((Price.smoothTransition _).smul
    (matchPrice va b.hg b.hf b.hb b.hm (ridge va hs))).mono (by rw [zero_add])

theorem accuracy (hx : x ∈ slab a.core) :
    a.low b.F b.q (0.8*a.y.X⁻¹) x ∧
    tame (b.F.push g) (0.8*a.y.X⁻¹) x ∧ Price (a.E/16) (bill a g b.F b.q x) := by
  have hF := coreHol (F := b.F) (paid va b).fst hx (step va)
  have hq := coreHol (F := b.q) (paid va b).snd hx (step va)
  have hd₀ : ∀ z ∈ a.tube, Price (a.E/10) (g z - g z) :=
    fun _ _ => by rw [sub_self]; exact .zero
  have p : a.N ≤ a.E/10 := by eprice [a.y.pos]
  rcases le_or_gt (a.D x.c) (-(0.1*a.δ)) with ht|ht
  · have hf := b.hf.jet x hx (by wsolve va [ht])
    have d := compare va (s' := 0.8*a.y.X⁻¹) p (zeroReady va) (by eprice [a.y.pos])
      (by wsolve va) b.hg b.hg hd₀ hx
      (by rw [Gauge.zero_push]; exact hf.2.trans (by wsolve va))
      hF hq (fun _ hy => by
        simp only [Pi.zero_apply,sub_zero,F,q,zero_disc va b ht (disc_anti (step va) hy)]
        exact .zero)
    exact ⟨d.low,d.tame,by rw [zero_bill va b hx ht]; exact .zero⟩
  · have d := compare va (s' := 0.8*a.y.X⁻¹) p b.hb.toClear (by eprice [a.y.pos])
      (by wsolve va) b.hg b.hg hd₀ hx (b.hb.tame _ hx) hF hq
      (fun _ hy => cost va b (by wsolve va [ht,motion va (disc_anti (step va) hy)]))
    exact ⟨d.low,d.tame,by ezprice [d.charge,b.hb.jet x hx,a.y.pos]⟩

theorem loop (hx : x ∈ slab a.core) (hk : a.Loop k) : b.mix (x+k) = b.mix x := by
  have c₀ : (x+k).c = x.c := by wsolve _ [hk.c]
  have e : clip a (x+k) = clip a x + k := by
    unfold clip
    rw [c₀]
    exact Prod.ext (by wsolve _ [hk.c]) rfl
  obtain ⟨hA,hr⟩ := b.hb.loop x hx k hk
  obtain ⟨hC,hl⟩ := freshLoop va b.hg b.hf b.hm (clip_mem va x) hk
  simp only [mix,c₀,e,old,new,hA,hr,hC,hl]

theorem toric (hx : x ∈ slab a.core) : b.q.toric x := by
  intro θ ψ
  have hq (y) :
      b.q y = b.r y + fade a y.c * (b.l (clip a y) - b.r y) := rfl
  have e : clip a (x.atAng θ ψ) = (clip a x).atAng θ ψ := rfl
  rw [hq,hq,e,b.hb.toric x hx θ ψ,b.hm.toric _ (clip_mem va x) θ ψ]

theorem axis (he : x.c ∈ a.axis) : b.F x = b.A x :=
  congrArg Prod.fst (mix_old va b (by wsolve va [va.axis_mem he]))

theorem stitched (ha : a.OnAxis g b.A) : Stitched a g b.F b.q where
  paid := (paid va b).fst
  rent := (paid va b).snd
  low := fun _ hx => (accuracy va b hx).1
  toric := fun _ hx => toric va b hx
  loop := fun _ hx _ hk => Prod.ext_iff.mp (loop va b hx hk)
  axis := by
    intro x hx he ψ
    rw [axis (x := x.atAng x.θ ψ) va b he,axis va b he,b.hb.axis x hx he ψ]
  jet := fun _ hx => (accuracy va b hx).2.2
  tame := fun _ hx => (accuracy va b hx).2.1
  clean := fun _ => clean va b
  top := fun _ _ hd => Prod.ext_iff.mp (mix_zero va b hd)
  near := by
    intro x _ hd
    have d : |a.D x.c| ≤ 52.4*a.δ := by wsolve va [hd]
    have h : x ∈ slab a.ridge := ridge va (by wsolve va [hd])
    constructor
    · change Price _ (b.mix x)
      rw [mix_new va b d]
      exact (freshStrength va b.hf b.hm h).2 hd
    · change (b.mix x.anchor).1.1 = 0
      rw [mix_new (x := x.anchor) va b d]
      exact b.hm.anchor x h
  mark := by
    intro x hx he
    have d := (Gauge.shift' (b := a.mist) b.A b.F (x,0) 0 rfl
      (fun _ hy => by rw [add_zero]; exact axis va b (a.buffer_axis.slab he hy))).2.1
    simp only [add_zero, Prod.mk.eta] at d
    rw [d]; exact ha x hx he

end Pair
end Splice

include va

/-- First half of release: a global stitched gauge with accurate jet,
already exact in the fresh region through most of the ridge. -/
theorem prepare [ElemTheory] [CrystalTheory] (hp : Crystal.Choir a.p a.peak)
    (hg : a.Offered g) (hi : a.Startup g A)
    (hm : m.Correct) (hs : a.Scan g m) :
    ∃ C r, Stitched a g C r ∧ a.ahead A C := by
  obtain ⟨_,_,hb,ht,ha⟩ := recover va hg hi
  obtain ⟨_,_,hf⟩ := fresh va hg hp hm hs
  let b : Splice.Pair a g m := ⟨_,_,_,_,hg,hs.toFresh,hb,hf⟩
  refine ⟨_,_,b.stitched va ha,?_⟩
  intro x hx he
  rw [b.axis va he]
  exact ht x hx he

end

/-!
# II. Final normalization on the full core

Apply the solver in forcing mode, with an aperture patch of our
choosing. This keeps the exact fresh normalization already computed
through most of the ridge, while also giving exact jets elsewhere,
up to allowed forcing.
-/

section
open ZoomCalc Set Engine
open ZoomCalc.Cart

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] [Zoom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [EngineTheory] [MusicTheory]
variable {a : Wave} (va : a.Valid)
variable {x y k : Label K} {g : Graph} {A C : Gauge} {r f : Note}

/-! ## Beat schedule

Symmetries are translations. Probes use the tighter fee in
inclination and passive phase, so an angular reparametrization
need only respect the common fee.
-/

/-- Longitude translation label. -/
def longitude (v : K) : Label K := (0,0,(0,v),0)

theorem longitude_add (x : Label K) (v : K) :
    x+longitude v = x.atAng x.θ (x.ψ+v) := by
  simpa only [add_zero, longitude] using (deck_shift x 0 v).symm

def Sym (a : Wave) (c : K) (k : Label K) : Prop :=
  a.Loop k ∨ (c ∈ a.axis ∧ ∃ v, k = longitude v)

theorem Sym.zero {c : K} (h : Sym a c k) : k.c = 0 := by
  rcases h with h|⟨_,_,rfl⟩
  exacts [h.c,rfl]

theorem step (hx : x ∈ slab a.core) (hk : Sym a x.c k) : a.beat.Pair x (x+k) := by
  refine ⟨hx,slab_shift hx hk.zero,?_⟩
  rcases hk with h|⟨hc,_,rfl⟩
  · exact .inl (by rw [add_sub_cancel_left]; exact h)
  · exact .inr ⟨hc,_,longitude_add ..⟩

theorem symmetry (h : a.beat.Pair x y) : Sym a x.c (y-x) := by
  rcases h.rel with h|⟨hc,v,rfl⟩
  · exact .inl h
  · exact .inr ⟨hc,v-x.ψ, sub_eq_iff_eq_add'.mpr (by rw [longitude_add,add_sub_cancel])⟩

theorem inclination (h : a.beat.Pair x y) : x.c = y.c :=
  (sub_eq_zero.mp (symmetry h).zero).symm

theorem motion {x : K → Label K} (hx : a.beat.Trial x) {t} (ht : t ∈ delta) :
    High (a.w 180) (x t - x 0) := by
  have h := hx.probe _ ht
  have d : a.w 180 ≤ a.w 181 := by eprice [a.y.pos]
  exact (h.c.mono d).pair ((h.v.mono d).pair ((h.θ.pair h.ψ).pair h.t))

theorem beatWage {Y R : Type} [Arcs Y] [Reps Y R] {F : Label K → Y}
    (hf : Paid (a.w 160) (slab a.core) F)
    (h : ∀ {x y}, a.beat.Pair x y → F x = F y) :
    Wage a.beat F where
  lifts := hf.lifts
  arc hx := hf.arc ⟨hx.arc,hx.maps,fun _ ht => mem_disc.mpr
    ((motion hx ht).mono (by eprice [a.y.pos]))⟩
  eq := h

theorem step_axis (hx : x ∈ slab a.core) (he : x.c ∈ a.axis) (ψ : K) :
    a.beat.Pair x (x.atAng x.θ ψ) :=
  ⟨hx,hx,.inr ⟨he,_,rfl⟩⟩

/-- Small movement of cylinder. -/
structure Glide (a : Wave) (f : Cylinder K → Cylinder K) : Prop where
  width : Buffered (a.w 100) (bench a.core)
  paid : Paid (a.w 100) (bench a.core) f
  jac : ∀ z ∈ bench a.core, ∀ v, size (difZ f z v - v) ≤ 1e6*a.d 640*size v

namespace Glide
variable {F : Cylinder K → Cylinder K}

include va

theorem tug (h : Glide a F) {u v : Cylinder K}
    (hs : ∀ t ∈ Icc (0:K) 1, v+t • (u-v) ∈ bench a.core) :
    size ((F u-u)-(F v-v)) ≤ 1e6*a.d 640*size (u-v) :=
  size_sub_le_of_hasDifZ (f := fun z => F z-z) (x := u) (y := v) (by wsolve va) (h.paid.lifts.sub .id)
    (fun z hz w hw => ⟨_, ((h.paid.holAt h.width hz).hasDifZ w).sub .id,
      (h.jac z hz w).trans (by wsolve va [hw])⟩) hs

theorem disc_response (h : Glide a F) {u v : Cylinder K} (hv : v ∈ bench a.core)
    (hd : High (a.w 180) (u-v)) : High (a.w 180) (F u-F v) := by
  have e : size ((F u-u)-(F v-v)) ≤ size (u-v) := by
    refine (tug va h ?_).trans (by wsolve va [size_nonneg (u-v)])
    intro t ht
    apply h.width hv
    rw [mem_disc,add_sub_cancel_left]
    exact ((Price.one.of_le ht.1 ht.2).smul_high hd).mono (by eprice [a.y.pos])
  rw [sub_sub_sub_comm] at e
  rw [← sub_add_cancel (F u-F v) (u-v)]
  exact (high_size.mp ((high_size.mpr hd).of_abs_le (by
    simpa only [abs_of_nonneg (size_nonneg _)]))).add hd

theorem response (h : Glide a F) {x} (hx : a.beat.Trial x) :
    Arc (fun t => F (x t,0)) ∧ ∀ t ∈ delta, High (a.w 180) (F (x t,0)-F (x 0,0)) := by
  have hd (t) (ht : t ∈ delta) : High (a.w 180) ((x t,(0:NK)) - (x 0,0)) :=
    (motion hx ht).pair (by rw [sub_self]; exact .zero)
  have hv := bench0 (hx.maps zero_mem_delta)
  exact ⟨h.paid.hol h.width hv (hx.arc.pair (.const _))
    (fun t ht => mem_disc.mpr ((hd t ht).mono (by eprice [a.y.pos]))),
    fun t ht => disc_response va h hv (hd t ht)⟩

theorem map (h : Glide a F)
    (hc : ∀ x, (F (x,0)).1.c = x.c) (hv : ∀ x, (F (x,0)).1.v = x.v)
    (hs : ∀ x ∈ slab a.core, ∀ k, Sym a x.c k → (F (x+k,0)).1 = (F (x,0)).1+k) :
    a.beat.Map a.beat (fun x => (F (x,0)).1) := by
  have m (x) (hx : x ∈ slab a.core) := slab_move hx (hc x).symm
  refine ⟨(h.paid.lifts.comp (.pair .id (.const _)) (fun _ => bench0)).fst,m,?_,?_⟩
  · intro x hx
    obtain ⟨ha,hd⟩ := response va h hx
    refine ⟨ha.fst,fun _ ht => m _ (hx.maps ht),fun t ht => ?_⟩
    have hm := hx.probe t ht

    have hr := (hd t ht).fst.snd.snd
    refine ⟨?_,?_,hr.fst.fst,hr.fst.snd,hr.snd⟩
    · change High _ ((F (x t,0)).1.c-(F (x 0,0)).1.c)
      rw [hc,hc]; exact hm.c
    · change High _ ((F (x t,0)).1.v-(F (x 0,0)).1.v)
      rw [hv,hv]; exact hm.v
  · intro x y hp
    have hk := symmetry hp
    rw [← add_sub_cancel x y, hs x hp.left _ hk]
    exact step (m x hp.left) (by rwa [hc])

end Glide

/-! ## Applying the solver to a stitched gauge -/

namespace Stitched
variable (b : Stitched a g A r)
include va b

theorem gear : Gear (a.w 100) (a.d 640) a.core A :=
  gears va (by eprice [a.y.pos]) (by wsolve va) b.toClear

theorem out : Glide a A.out :=
  let h := gear va b
  ⟨h.width,h.out,h.dout⟩

theorem back : Glide a A.back :=
  let h := gear va b
  ⟨h.width,h.back,h.dback⟩

theorem source : Glide a A.source :=
  let h := gear va b
  ⟨h.width,h.source,h.dsource⟩

theorem wage : Wage a.beat A :=
  beatWage (b.paid.weaken (by eprice [a.y.pos])) (by
    intro x y h
    rcases h.rel with k|⟨he,_,rfl⟩
    · rw [← add_sub_cancel x y,(b.loop x h.left _ k).1]
    · exact (b.axis x h.left he _).symm)

theorem face_shift (hx : x ∈ slab a.core) (hk : Sym a x.c k) :
    A.face (x+k) = A.face x+k := by
  have hc (y) (hy : y ∈ disc a.mist x) : A (y+k) = A y := by
    refine ((wage va b).eq (step (a.buffer_core.slab hx hy) ?_)).symm
    exact hk.imp_right fun he => ⟨a.buffer_axis.slab he.1 hy,he.2⟩
  exact (Gauge.shift A (x,0) k hk.zero hc).2.2.1

omit va b in
abbrev unface (A : Gauge) (x : Label K) : Label K := (A.back (x,0)).1

theorem foot : Foot a.beat A := by
  have i : InvOn (unface A) A.face a.beat.dom a.beat.dom :=
    ⟨fun _ hx => congrArg Prod.fst ((gear va b).back_out _ (bench0 hx)),
     fun _ hx => congrArg Prod.fst ((gear va b).out_back _ (bench0 hx))⟩
  refine ⟨(out va b).map va (fun _ => rfl) (fun _ => rfl) (fun _ hx _ => face_shift va b hx),
    unface A,(back va b).map va (fun _ => rfl) (fun _ => rfl) ?_,i⟩
  intro x hx k hk
  have hu : unface A x ∈ slab a.core := hx
  have e := i.1 (slab_shift hu hk.zero)
  rw [face_shift va b hu hk,i.2 hx] at e
  exact e

theorem driveBand : a.Band a.core (a.tune+r) :=
  (music va).mix b.toClear (by eprice [a.y.pos]) (by wsolve va)

theorem drivePaid : Paid (a.w 160) (slab a.core) (a.tune+r) :=
  ((tunePaid va).weaken (by eprice [a.y.pos])).add (b.rent.weaken (by eprice [a.y.pos]))

theorem driveEq (h : a.beat.Pair x y) : (a.tune+r) x = (a.tune+r) y := by
  rcases h.rel with k|⟨_,_,rfl⟩
  · rw [← add_sub_cancel x y, Pi.add_apply, Pi.add_apply,
      (b.loop x h.left _ k).2, (music va).loop x (broad va h.left) _ k]
  · exact ((driveBand va b).toric x h.left _ _).symm

theorem over (hx : x ∈ slab a.core) : A.source (x,0) ∈ a.tube :=
  source_tube va (gear va b) hx hx

theorem probe (hg : a.Offered g) {x} {z : K → Cylinder K} (hx : a.beat.Trial x)
    (hz : Arc z) (hd : ∀ t ∈ delta, z t ∈ disc (a.w 190) (A.source (x t,0))) :
    Arc (fun t => g (z t)) := by
  refine hg.paid.hol (tube10 a) (over va b (hx.maps zero_mem_delta)) hz ?_
  intro t ht
  have h : A.source (x t,0) ∈ disc (a.w 10) (A.source (x 0,0)) :=
    mem_disc.mpr ((((source va b).response va hx).2 t ht).mono (by eprice [a.y.pos]))
  rw [← disc_eq h]
  exact disc_anti (by eprice [a.y.pos]) (hd t ht)

theorem setup [CrystalTheory] (hg : a.Offered g) {patch} (hd : a.Drive (a.tune+r) patch) :
    Setup a.beat (a.w 190) A (a.tune+r) (some {x | patch x ≠ 0}) g := by
  have sub : Engine.tube (a.w 190) A a.beat.dom ⊆ a.tube :=
    fun _ ⟨_,hx,hz⟩ => a.buffer_tube (over va b hx) (disc_anti (by eprice [a.y.pos]) hz)
  refine {
    fee := by eprice [a.y.pos]
    width := (music va).beatOpen.weaken (by eprice [a.y.pos])
    fiber := fun hx h => slab_move hx h
    small := fun _ hx => core_small va hx
    pair := inclination
    strings := ⟨_,by eprice [a.y.pos],(CrystalTheory.plays a va).beat hd⟩
    gauge := wage va b

    price := fun _ hx => gauge_price va b.toClear hx (by wsolve va)
    scale := fun _ hx => scale_price va (gear va b) hx
    foot := foot va b
    fresh := by simp
    note := beatWage hd.paid hd.eq
    toric := hd.band.toric
    graph := hg.paid.lifts.mono sub
    onTube := fun _ hz => (hg.price _ (sub hz)).mono (by eprice [a.y.pos])
    probe := probe va b hg
    shift := ?_
    hess := fun _ hx => le_trans (b.tame _ hx) (by wsolve va)
    jet := fun _ hx => (b.jet _ hx).mono (by eprice [a.y.pos]) }
  intro x y h z hz
  rcases symmetry h with hk|⟨he,v,e⟩
  · exact hg.loop z (sub ⟨x,h.left,hz⟩) _ hk
  · rw [e, longitude_add]
    exact b.mark x h.left he z (disc_anti (by eprice [a.y.pos]) hz) _

/-! Relative displacement in the force regime. For labels very close
to the peak, measure from the point with D = -δ. -/

theorem face_zero (hy : y ∈ slab a.core) (hd : a.D y.c = -a.δ) :
    A.face y = y := by
  have he (z) (hz : z ∈ disc a.mist y) : (0:Gauge) (z+0) = A z :=
    (b.top z (a.buffer_core.slab hy hz) (by
      wsolve va [hd,va.mist_small (mem_disc.mpr (mem_disc.mp hz).fst)])).1.symm
  have d := (Gauge.shift' A 0 (y,0) 0 rfl he).2.2.1
  simpa only [Gauge.face,Gauge.zero_dest,add_zero] using d.symm

omit va b in
theorem pair_le {B C : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {z : B × C} {d : K} (hl : size z.1 ≤ d) (hr : size z.2 ≤ d) : size z ≤ d :=
  size_le_iff.mpr ⟨(size_nonneg _).trans hl,fun i => match i with
    | .inl _ => (size_le_iff.mp hl).2 _
    | .inr _ => (size_le_iff.mp hr).2 _⟩

theorem displacement (hx : x ∈ slab a.core) (hd : 52*a.δ ≤ a.D x.c) :
    size ((A.face x).ang - x.ang) ≤ a.D x.c * a.d 639 := by
  let u : Cylinder K := (x,0)
  suffices h : size (A.out u - u) ≤ a.D x.c * a.d 639 from
    (pair_bound (pair_bound (pair_bound (pair_bound h).1).2).2).1
  rcases le_or_gt (0.001:K) (a.D x.c) with h|h
  · exact ((gear va b).out_near u (bench0 hx)).trans (by wsolve va [h])
  let y := x.atC (a.peak+a.δ)
  let v : Cylinder K := (y,0)
  have hy : y ∈ slab a.core := va.mem_core (by wsolve va)
  have ev : A.out v = v := Prod.ext (face_zero va b hy (by wsolve _)) rfl
  have hs (t) (ht : t ∈ Icc (0:K) 1) : v+t • (u-v) ∈ bench a.core := by
    have hc : y+t • (x-y) ∈ slab a.core := va.mem_core (by wsolve va [ht,h,hd])
    have e : v+t • (u-v) = (y+t • (x-y),0) := by simp [u,v]
    exact e.symm ▸ bench0 hc
  have p : size (u-v) ≤ 2*a.D x.c := by
    have h₀ : 0 ≤ 2*a.D x.c := by wsolve va [hd]
    refine pair_le (pair_le (by rw [size_k]; wsolve va [hd]) ?_) ?_
    · change size (x.2-x.2) ≤ _
      rwa [sub_self,size_zero]
    · change size ((0:NK)-0) ≤ _
      rwa [sub_self,size_zero]
  have d := (out va b).tug va hs
  rw [ev,sub_self,sub_zero] at d
  exact d.trans (by wsolve va [p,size_nonneg (u-v)])

theorem release [CrystalTheory] (hg : a.Offered g) {patch} (hd : a.Drive (a.tune+r) patch)
    {A₀} (ha : a.ahead A₀ A) :
    ∃ C h, a.Release patch g C r h ∧ a.ahead A₀ C := by
  obtain ⟨C,l,hC,hl,hj,hs⟩ := EngineTheory.solve (setup va b hg hd)
  let h : Note := fun x => l (A.face x)
  have hh : Wage a.beat h := hl.pull (foot va b).forward
  have hopen := (music va).beatOpen
  have step₁ : a.w 181 ≤ fee a := by eprice [a.y.pos]
  have step₂ : a.w 181 ≤ a.w 240 := by eprice [a.y.pos]
  have step₃ : a.w 100 ≤ a.w 181 := by eprice [a.y.pos]
  have paid := hC.paid hopen
  have cost (x) (hx : x ∈ slab a.core) : Price (a.E/20) (C x-A x,l x) :=
    (hs (a.E/16) x.c (fun _ hy _ => b.jet _ hy) x hx rfl).mono (by eprice [a.y.pos])
  have exact_match (x) (hx : x ∈ slab a.core) (he : a.D x.c ≤ 52.3*a.δ) :
      C x = A x ∧ l x = 0 := by
    suffices e : (C x-A x,l x) = 0 from
      ⟨sub_eq_zero.mp (congrArg Prod.fst e),congrArg Prod.snd e⟩
    refine zero_of_price fun p => (hs (p+1e9*a.w 190) x.c ?_ x hx rfl).mono
      (by rw [add_sub_cancel_right])
    intro y hy hxy
    change Price _ (bill a g A r y)
    rw [b.clean y hy (by rwa [hxy])]
    exact .zero
  have d x hx := compare va (p := a.E/20) (s' := 0.5*a.y.X⁻¹)
    (by eprice [a.y.pos]) b.toClear (by eprice [a.y.pos]) (by wsolve va)
    hg hg (fun _ _ => by rw [sub_self]; exact .zero)
    hx (b.tame x hx) (coreHol paid hx step₁)
    (coreHol b.rent hx (step₃.trans step₁)) (fun _ hy =>
      (cost _ (a.buffer_core.slab hx (disc_anti (by eprice [a.y.pos]) hy))).fst.pair
        (by rw [sub_self]; exact .zero))
  refine ⟨C,h,{
    paid := paid.weaken step₂
    rent := b.rent.weaken (step₃.trans step₂)
    low := fun x hx => (d x hx).low
    toric := b.toric
    loop := fun x hx k hk => ⟨(hC.eq (step hx (.inl hk))).symm,(b.loop x hx k hk).2⟩
    axis := fun _ hx he ψ => (hC.eq (step_axis hx he ψ)).symm
    jet := fun x hx => (hj x hx).1
    tame := fun x hx => (d x hx).tame
    top := ?_
    freshness := ?_
    fee := (hh.paid hopen).weaken step₂
    h_loop := fun _ hx _ hk => (hh.eq (step hx (.inl hk))).symm
    h_axis := fun _ hx he ψ => (hh.eq (step_axis hx he ψ)).symm
    cost := fun x hx => (cost (A.face x) hx).snd.mono (by
      rw [show (1e5:ℝ) = 100000 by norm_num]; eprice [a.y.pos])
    eligible := ?_ },?_⟩
  · intro x hx ht
    rw [(exact_match x hx (by wsolve va [ht])).1]
    exact b.top x hx ht
  · intro x hx ht
    have e : a.D x.c ≤ 52.3*a.δ := by wsolve va [ht]
    rw [Gauge.anchored,Gauge.a,(exact_match x hx e).1,(exact_match x.anchor hx e).1]
    exact b.near x hx ht
  · intro x hx hn
    have he : 52.3*a.δ < a.D x.c :=
      lt_of_not_ge (fun he => hn (exact_match (A.face x) hx he).2)
    have hm := (hj (A.face x) hx).2.1
    have hm' : patch (A.face x) ≠ 0 :=
      fun h₀ => hn (hm (fun hne => hne h₀))
    exact ⟨⟨hx,a.subset_pad _ (show 52.1*a.δ ≤ a.D x.c by wsolve va [he])⟩,
      (A.face x).θ,(A.face x).ψ,hm',displacement va b hx (by wsolve va [he])⟩
  · intro x hx he
    rw [← sub_add_sub_cancel (C x) (A x) (A₀ x)]
    exact ((cost x hx).fst.mono (by eprice [a.y.pos])).add (ha x hx he)

end Stitched

/-! ## Finding a patch

Near an older reducing aperture we need simultaneous timing at
three speeds. We choose a patch near:

* the desired slow phase
* the desired longitude angle
* the equator (positive crossing).

We'll verify Glowspot; in particular, this longitude angle does
the job for actual legacy longitude here.
-/

variable [WindowTheory] [ElemTheory]
namespace Lamp

section
variable (a : Wave)

abbrev lat (x : Label K) : K := a.p.lens.x (a.base x) 2

def phase (x : Label K) : K :=
  2 - K.cos (a.p.slow*x.t - a.p.patch.1) - K.cos (x.ψ - a.p.patch.2)

def gate (c : K) : K :=
  if 20 ≤ a.y.age.val then K.smoothTransition (2 - 1e8*(c-0.24)^2) else 0

abbrev scale : K := (a.y.X⁻¹ ^ 2)⁻¹

def bill (x : Label K) : K :=
  (lat a x * scale a)^2 + 2*(1-K.cos x.θ) + gate a x.c * phase a x * (a.d 354)⁻¹

def patch : Note := fun x => K.smoothTransition (2-2*bill a x)
end

theorem gate_range (a : Wave) (c : K) : gate a c ∈ Icc 0 1 := by
  unfold gate
  split
  · exact ⟨K.smoothTransition.nonneg _,K.smoothTransition.le_one _⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem gated {c : K} (h : gate a c ≠ 0) : 20 ≤ a.y.age.val ∧ c ∈ Icc 0.239 0.241 := by
  unfold gate at h
  split at h
  · refine ⟨‹_›,?_⟩
    by_contra hn
    exact h (K.smoothTransition.zero_of_nonpos (by wsolve _ [hn]))
  · contradiction

include va

theorem window : a.Window := WindowTheory.glass a va

theorem lat_bound (hx : x ∈ slab a.core) : |lat a x| ≤ 1.51 :=
  ((window va).scene (x,0) (center va hx)).lat

theorem gate_one {c : K} (ha : 20 ≤ a.y.age.val) (h : |a.D c| ≤ 3*a.d 273) :
    gate a c = 1 := by
  rw [gate, ite_eq_left ha]
  exact K.smoothTransition.one_of_one_le (by wsolve va [h])

theorem on (h : patch a x ≠ 0) :
    |lat a x| ≤ a.y.X⁻¹ ^ 2 ∧ 0.5 ≤ K.cos x.θ ∧
    gate a x.c * phase a x ≤ a.d 354 := by
  have hb : 0 < 2-2*bill a x :=
    lt_of_not_ge fun h' => h (K.smoothTransition.zero_of_nonpos h')
  have hp : 0 ≤ phase a x := by wsolve _ unfolding phase
  have d : |lat a x * scale a| ≤ 1 ∧ 0.5 ≤ K.cos x.θ ∧
      gate a x.c * phase a x ≤ a.d 354 := by
    unfold bill at hb
    generalize lat a x * scale a = u at hb ⊢
    wsolve va [hp,hb,gate_range a x.c] unfolding bill
  exact ⟨by wsolve va [d.1],d.2⟩

theorem hit_one (hl : lat a x = 0) (hc : 0.9 ≤ K.cos x.θ)
    (h : gate a x.c ≠ 0 → phase a x ≤ 0.1*a.d 354) :
    patch a x = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [bill, hl, zero_mul]
  by_cases e : gate a x.c = 0
  · rw [e, zero_mul, zero_mul]; wsolve _ [hc]
  wsolve va [h e,hc,gate_range a x.c]

/-! ### Width and symmetries -/

theorem latPaid : Paid a.mist (slab a.core) (lat a) := by
  have p := (window va).polar
  refine Paid.mk ((p.lifts.comp (.pair .id (.const _)) (fun _ hx =>
    center va hx)).snd.fst.apply 2) ?_
  intro x hx y hy hm
  exact (p.hol a.buffer_tube (center va hx) (hy.pair (.const _))
    (fun _ ht => mem_disc.mpr ((mem_disc.mp (hm ht)).pair
      (by rw [sub_self]; exact .zero)))).snd.fst.apply 2

theorem patchLift : LiftsOn (patch a) (slab a.core) := by
  have l : LiftsOn (lat a) (slab a.core) := (latPaid va).lifts
  have g : LiftsOn (fun x => gate a x.c) (slab a.core) := by
    unfold gate
    split <;> zmove
  unfold patch bill phase
  zmove [l,g]

theorem billHol (hx : x ∈ slab a.core) :
    Hol (fun y => 2-2*bill a y) (disc a.mist x) := by
  intro y hy hm
  have h0 (t) (ht : t ∈ delta) : Price 0 (y t-y 0) := by
    have d : y t ∈ disc a.mist (y 0) := by rw [disc_eq (hm zero_mem_delta)]; exact hm ht
    exact (mem_disc.mp d).price.mono (by eprice [a.y.pos])
  have c (t) (ht : t ∈ delta) : Price 0 (y t).c :=
    core_small va (a.buffer_core.slab hx (hm ht))
  have g : Arc (fun t => gate a (y t).c) := by
    unfold gate
    split
    · apply Arc.smoothTransition (by zmove [hy])
      intro t ht
      ezprice [c t ht,c 0 zero_mem_delta]
    · exact .const _

  have l := (latPaid va).hol a.buffer_core.slab hx hy hm
  unfold bill phase
  zmove [hy,l,g]
  · exact fun _ ht => (h0 _ ht).snd.snd.fst.fst
  · intro t ht
    rw [sub_sub_sub_cancel_right,← mul_sub]
    exact (va.slow.price.mul (h0 t ht).snd.snd.snd).mono (by eprice [va.dw])
  · intro t ht
    rw [sub_sub_sub_cancel_right]
    exact (h0 t ht).snd.snd.fst.snd

theorem billPrice (hx : x ∈ slab a.core) :
    Price (-5*a.y.x) (2-2*bill a x) := by
  have g := gate_range a x.c
  have gp : Price 0 (gate a x.c) := Price.one.of_le g.1 g.2
  have lp : Price 0 (lat a x) := by kgrow [lat_bound va hx]
  unfold bill phase
  ezprice [gp,lp,va.X.exactPrice,(va.dp 354).exactPrice,va.ladder]

theorem patchPaid : Paid (a.w 160) (slab a.core) (patch a) where
  lifts := patchLift va
  arc {x} hx := by
    have h := hx.maps zero_mem_delta
    have f := billHol va h
    have d : MapsTo x delta (disc a.mist (x 0)) :=
      fun _ ht => disc_anti (by eprice [a.y.pos]) (hx.probe ht)
    exact (f hx.arc d).smoothTransition (fun _ ht =>
      (f.price_sub_disc (fun _ hy => billPrice va (a.buffer_core.slab h hy))
        (d ht) mem_disc_self (mem_disc.mp (hx.probe ht)).price).mono
        (by eprice [a.y.pos]))
  eq h := h.rel.elim

theorem clock_eq (ha : 20 ≤ a.y.age.val) (x : Label K) : a.clock x = x.t := by
  rw [clock, shift, ite_eq_right (by omega), add_zero]

open G Harbor

omit va

theorem cos_add {v : K} (h : IntK (v/(2*K.pi))) (u : K) :
    K.cos (u+v) = K.cos u := by
  simpa only [div_mul_cancel₀ v (show 2*K.pi ≠ 0 by wsolve _)] using
    K.cos_add_int_mul_two_pi u h

theorem latShift {t φ : K}
    (h : Sends (a.polar (x,0)) (a.polar (y,0)) t φ) :
    lat a y = lat a x := by
  change (a.polar (y,0)).2.1 2 = (a.polar (x,0)).2.1 2
  rw [h.polar]
  exact add_zero _

include va

theorem patchLoop (hx : x ∈ slab a.core) (hk : a.Loop k) :
    patch a (x+k) = patch a x := by
  have l := latShift ((window va).loop _ (center va hx) _ hk).1
  have c : (x+k).c = x.c := by wsolve _ [hk.c]
  unfold patch bill
  rw [l, show (x+k).θ = x.θ+k.θ from rfl, cos_add hk.θ, c]
  by_cases g : gate a x.c = 0
  · simp only [g,zero_mul]
  have ht := va.slow_int (va.loop_time hk)
  rw [clock_eq va (gated g).1] at ht
  unfold phase
  rw [show (x+k).t = x.t+k.t from rfl,show (x+k).ψ = x.ψ+k.ψ from rfl,
    mul_add a.p.slow,add_sub_right_comm,cos_add ht,add_sub_right_comm x.ψ,cos_add hk.ψ]

theorem patchEq (h : a.beat.Pair x y) : patch a x = patch a y := by
  rw [← add_sub_cancel x y]
  rcases symmetry h with k|⟨he,v,k⟩
  · rw [patchLoop va h.left k]
  rw [k]
  have hn := va.axis_mem he
  have g : gate a x.c = 0 := by
    by_contra hg
    wsolve _ [(gated hg).2,hn]
  have l := latShift ((window va).axis _ (center va h.left) (by wsolve _ [hn])
    (longitude v) rfl rfl).1
  unfold patch bill
  rw [l,longitude_add]
  simp only [Label.atAng,Label.c,g,zero_mul]

/-! ### Eligibility -/

/-- Legacy spatial shifts in polar coordinates. -/
theorem shift (hx : x ∈ slab a.core) (i : Fin 3) :
    |a.p.lens.x (a.base x) i - (a.base x).2.1 i| ≤ a.d 370 := by
  have h := va.optic.worthy.close (a.base x) ((window va).lies _ (center va hx))
  exact (abs_coord_le_size (a.p.lens.shift (a.base x)) (Sum.inr (Sum.inl ⟨i,()⟩))).trans h

theorem span_size (hx : x ∈ slab a.core) : span x.c ∈ Icc 0.9 1 := by
  wsolve _ [va.core_mem hx] unfolding span

theorem lat_sin (hx : x ∈ slab a.core) :
    |span x.c * K.sin x.θ - K.sin (lat a x)| ≤ a.d 370 := by
  have e : K.sin ((a.base x).2.1 2) = _ := (window va).sin _ (center va hx)
  rw [← e,abs_sub_comm]
  exact (K.abs_sin_sub_sin_le ..).trans (shift va hx 2)

theorem crossing (hx : x ∈ slab a.core) (hp : patch a x ≠ 0) :
    |K.sin x.θ| ≤ a.d 369 ∧ 0.5 ≤ K.cos x.θ := by
  obtain ⟨hl,hc,_⟩ := on va hp
  refine ⟨?_,hc⟩
  wsolve va [hl, K.abs_sin_le_abs (lat a x), lat_sin va hx, span_size va hx]

theorem upward (hx : x ∈ slab a.core) (hp : patch a x ≠ 0) :
    0 < (a.base x).2.2 2 := by
  have h : |(a.base x).2.1 2| ≤ 0.1 := by wsolve va [(on va hp).1,shift va hx 2]
  have hc : 0 < K.cos ((a.base x).2.1 2) := by
    wsolve _ [h,K.abs_one_sub_cos_le ((a.base x).2.1 2)]
  have e : (a.base x).2.2 2 = _ := (window va).py _ (center va hx)
  rw [e]
  exact div_pos (mul_pos (by wsolve _ [span_size va hx])
    (by wsolve _ [(crossing va hx hp).2])) hc

theorem twist_bound {u v : K} (hu : |u| ≤ a.d 369) (hv : |v| ≤ 1) {c : K} (hc : 0 ≤ c) :
    |TS.twist c u v| ≤ a.d 368 :=
  (K.abs_arctan_le_abs _).trans (by
    have d : 0.5 ≤ 1+c-u^2 := by wsolve va [hu,hc]
    wsolve va [hu,hv,d])

theorem longitude_error (hx : x ∈ slab a.core) (hp : patch a x ≠ 0) :
    |a.p.lens.x (a.base x) 0 - (x.ψ-x.θ)| ≤ a.d 367 := by
  have h : |(a.base x).2.1 0 - (x.ψ-x.θ)| ≤ a.d 368 := by
    change |x.ψ-x.θ + TS.twist _ _ _ - _| ≤ _
    rw [add_sub_cancel_left]
    apply twist_bound va
    · wsolve va [(crossing va hx hp).1,span_size va hx]
    · wsolve _ [span_size va hx]
    · wsolve _
  wsolve va [shift va hx 0,h]

theorem longitude_good (hx : x ∈ slab a.core) (hp : patch a x ≠ 0) (p : K) :
    K.cos (x.ψ-p) - a.d 365 ≤ K.cos (a.p.lens.x (a.base x) 0 - p) := by
  obtain ⟨hs,hc⟩ := crossing va hx hp
  have hc' : 1 - a.d 369 ≤ K.cos x.θ := by
    wsolve va [hs,hc,K.sin_sq_add_cos_sq x.θ]
  have h : K.cos (x.ψ-p) - a.d 368 ≤ K.cos (x.ψ-p-x.θ) := by
    rw [K.cos_sub _ x.θ]
    wsolve va [hs,hc']
  wsolve va [h,longitude_error va hx hp,K.abs_cos_sub_cos_le
    (a.p.lens.x (a.base x) 0 - p) (x.ψ-p-x.θ)]

theorem used : a.Used (patch a) := by
  intro x hx hp
  have hm : x ∈ slab a.core := hx.1
  dsimp only [Glowspot]
  obtain ⟨hl,_,hq⟩ := on va hp
  refine ⟨hl, upward va hm hp, fun ha hd => ?_⟩
  rw [gate_one va ha hd, one_mul] at hq
  rw [show (a.base x).1 = x.t from clock_eq va ha x]
  wsolve va [hq,longitude_good va hm hp a.p.patch.2] unfolding phase

/-! ### Finding the hit

We use a final time window of length 100 on which the two slower
phases are good where needed. The fast angle turns with good speed;
even though we're testing latitude after the legacy lens, it's
close enough to the elementary latitude for an IVT crossing.
-/

omit va

abbrev τ : K := 2*K.pi

structure Cruise (f : K → K) (l h : K) : Prop where
  lift : Lifts f
  diff (s t : K) : s ≤ t →
    f t - f s ∈ Icc (l*(t-s)) (h*(t-s))

namespace Cruise
variable {F F' : K → K} {l h : K}

theorem deriv (hf : Lifts F) (hd : ∀ x, HasDifZ F x 1 (F' x))
    (hb : ∀ x, F' x ∈ Icc l h) : Cruise F l h := by
  refine ⟨hf,fun s t he => ?_⟩
  rcases he.eq_or_lt with rfl|he
  · simp
  obtain ⟨x,_,e⟩ := mean_valueZ he (hf.mono (subset_univ _)) (fun x _ => hd x)
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (hb x).1 (sub_nonneg.mpr he.le),
    mul_le_mul_of_nonneg_right (hb x).2 (sub_nonneg.mpr he.le)⟩

theorem turn (b : Cruise F l h) (p : K) {s t : K}
    (he : s ≤ t) (hw : 8 ≤ l*(t-s)) :
    ∃ u ∈ Icc s t, ∃ n, IntK n ∧ F u-p = n*τ := by
  obtain ⟨n,hn,d⟩ := K.exists_reduce_two_pi (F s - p + 4)

  have w := hw.trans (b.diff s t he).1
  have m : n*τ+p ∈ Icc (F s) (F t) := by wsolve _ [w,d]
  obtain ⟨u,hu,e⟩ := intermediate_valueZ (b.lift.mono (subset_univ _)) (Icc_subset_uIcc m)
  rw [uIcc_of_le he] at hu
  exact ⟨u,hu,n,hn,sub_eq_iff_eq_add.mpr e⟩

theorem lock (b : Cruise F l h) (p : K) {s t r : K}
    (he : s ≤ t) (hw : 8 ≤ l*(t-s)) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    ∃ u ∈ Icc s t, ∀ v ∈ Icc u (u+r), 1-K.cos (F v-p) ≤ h*r := by
  obtain ⟨u,hu,n,hn,e⟩ := b.turn p he hw
  refine ⟨u,hu,fun v hv => ?_⟩
  have hd := b.diff u v hv.1
  have lo := (mul_nonneg hl (sub_nonneg.mpr hv.1)).trans hd.1
  have hi := hd.2.trans (mul_le_mul_of_nonneg_left
    (show v-u ≤ r by wsolve _ [hv.2]) hh)
  have w := K.abs_cos_sub_cos_le (F u-p) (F v-p)
  rw [sub_sub_sub_cancel_right,e,K.cos_int_mul_two_pi hn] at w
  wsolve _ [w,lo,hi]

theorem crossing (b : Cruise F 0.18 0.2) {L : K → K} {m : K} (hl : Lifts L)
    (hm : 0.9 ≤ m) (h : ∀ t, |m*K.sin (F t) - L t| ≤ 0.01)
    (s : K) : ∃ u ∈ Icc s (s+100), L u = 0 ∧ 0.9 ≤ K.cos (F u) := by
  obtain ⟨t,ht,n,hn,e⟩ := b.turn 0 (s := s+1) (t := s+99) (by wsolve _) (by wsolve _)
  rw [sub_zero] at e
  have sn (u) : |F u-F t-K.sin (F u)| ≤ |F u-F t|^3/6 := by
    have hs : K.sin (F u) = K.sin (F u-F t) :=
      (by rw [e,sub_add_cancel] : K.sin (F u) = K.sin (F u-F t+n*τ)).trans
        (K.sin_add_int_mul_two_pi _ hn)
    rw [hs]
    exact K.abs_sub_sin_le _
  have lo : L (t-1) ≤ 0 := by
    wsolve _ [b.diff (t-1) t (by wsolve _),sn (t-1),hm,h (t-1)]
  have hi : 0 ≤ L (t+1) := by
    wsolve _ [b.diff t (t+1) (by wsolve _),sn (t+1),hm,h (t+1)]

  obtain ⟨u,hu,eu⟩ := intermediate_valueZ (hl.mono (subset_univ _)) (Icc_subset_uIcc ⟨lo,hi⟩)
  rw [uIcc_of_le (by wsolve _)] at hu
  refine ⟨u, by wsolve _ [ht,hu], eu, ?_⟩
  have cs : K.cos (F u) = K.cos (F u-F t) :=
    (by rw [e,sub_add_cancel] : K.cos (F u) = K.cos (F u-F t+n*τ)).trans
      (K.cos_add_int_mul_two_pi _ hn)
  have d : |F u-F t| ≤ 0.2 := by
    rcases le_total u t with h'|h' <;> wsolve _ [b.diff _ _ h',hu]
  rw [cs]; wsolve _ [d,K.abs_one_sub_cos_le (F u-F t)]

end Cruise

include va

theorem travel : 100 ≤ a.travel := by unfold Wave.travel; split <;> wsolve va

omit va in
theorem line (a : Wave) (x : Label K) :
    Cruise (fun t => a.p.slow*(x.t+t)) a.p.slow a.p.slow where
  lift := show LiftsOn _ _ by zmove
  diff _ _ _ := by wsolve _

/-- Lock both slow phases, using winding at very separated rates. -/
theorem slow_window {ψ : K → K} (x : Label K) (ha : 20 ≤ a.y.age.val)
    (h : Cruise ψ (a.p.s/2000) (2*a.p.s)) :
    ∃ s ∈ Icc 0 (a.travel-100), ∀ t ∈ Icc s (s+100),
      2 - K.cos (a.p.slow*(x.t+t)-a.p.patch.1) - K.cos (ψ t-a.p.patch.2) ≤ 0.1*a.d 354 := by
  let w := 1e5/a.p.s
  obtain ⟨u,hu,q⟩ := (line a x).lock a.p.patch.1
    (s := 0) (t := 20/a.p.slow) (r := w+100)
    (by wsolve va) (by wsolve va) (by wsolve va) (by wsolve va)
  obtain ⟨s,hs,p⟩ := h.lock a.p.patch.2
    (s := u) (t := u+w) (r := 100)
    (by wsolve va) (by wsolve va) (by wsolve va) (by wsolve va)
  rw [Wave.travel,ite_eq_right (by omega)]
  refine ⟨s,by wsolve va [hu,hs],fun t ht => ?_⟩
  wsolve va [q t (by wsolve _ [ht,hs]),p t ht]

theorem hit (hb : a.Band a.core f) (hs : f.Sails a.core)
    (hx : x ∈ slab a.core) : ∃ t ∈ Icc 0 a.travel, 0.5 ≤ patch a (f.orbit t x) := by
  let y := fun t => f.orbit t x
  have hy (t) : y t ∈ slab a.core := hx
  have hl : Lifts y := hs.lifts .id (.const _) (fun _ _ => hx)
  have θ : Cruise (fun t => (y t).θ) 0.18 0.2 :=
    Cruise.deriv hl.snd.snd.fst.fst (fun t => (hs.dif hx t).snd.snd.fst.fst)
      (fun t => hb.tempo _ (hy t))
  obtain ⟨s,s₀,d⟩ : ∃ s ∈ Icc 0 (a.travel-100), ∀ t ∈ Icc s (s+100),
      gate a x.c ≠ 0 → phase a (y t) ≤ 0.1*a.d 354 := by
    by_cases g : gate a x.c = 0
    · exact ⟨0, ⟨le_rfl,sub_nonneg.mpr (travel va)⟩, fun _ _ h => (h g).elim⟩
    obtain ⟨ha,hc⟩ := gated g
    have ψ : Cruise (fun t => (y t).ψ) (a.p.s/2000) (2*a.p.s) :=
      Cruise.deriv hl.snd.snd.fst.snd (fun t => (hs.dif hx t).snd.snd.fst.snd)
        (fun t => (hb.twist _ (hy t) hc).1)
    obtain ⟨s,s₀,d⟩ := slow_window va x ha ψ
    exact ⟨s,s₀,fun t ht _ => d t ht⟩
  have hL : Lifts (fun t => K.sin (lat a (y t))) :=
    ((latPaid va).lifts.comp hl (fun t _ => hy t)).sin
  obtain ⟨t,ht,he,hc⟩ := θ.crossing hL (span_size va hx).1
    (fun t => (lat_sin va (hy t)).trans (by wsolve va)) s
  have he' : lat a (y t) = 0 := by
    have hl' : |lat a (y t)| ≤ K.pi/2 := by wsolve _ [lat_bound va (hy t)]
    wsolve _ [he,K.abs_le_two_abs_sin hl']
  have hp := hit_one va he' hc (d t ht)
  exact ⟨t,by wsolve _ [ht,s₀],le_trans (show (0.5:K) ≤ 1 by wsolve _) hp.ge⟩

end Lamp

/-! ## Conclusion -/

variable [TransferTheory] [FilterTheory]

include va

theorem drive (b : Stitched a g A r) : a.Drive (a.tune+r) (Lamp.patch a) := by
  have band := b.driveBand va
  have paid := b.drivePaid va
  have sails := Note.sails (a.buffer_core.slab.weaken (by eprice [a.y.pos]))
    paid band.toric
  exact {
    band := band
    paid := paid
    eq := b.driveEq va
    patch_paid := Lamp.patchPaid va
    patch_eq := Lamp.patchEq va
    range := fun _ _ => ⟨K.smoothTransition.nonneg _,K.smoothTransition.le_one _⟩
    hit := fun _ => Lamp.hit va band sails }

omit va [Zoom]

theorem makeConsoleTheory [CrystalTheory] : ConsoleTheory where
  release a va hp _ _ hg hi _ hm hs := by
    obtain ⟨_,_,b,ha⟩ := prepare va hp hg hi hm hs
    obtain ⟨_,_,hr,ha'⟩ := b.release va hg (drive va b) ha
    exact ⟨_,_,_,_,Lamp.used va,hr,ha'⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Wave.Console.makeConsoleTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Console
