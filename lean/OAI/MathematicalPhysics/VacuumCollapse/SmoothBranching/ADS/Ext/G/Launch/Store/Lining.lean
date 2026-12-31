module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store.Keyboard

/-!
# Replaying the wall patch and fitting a lining

Reflecting proof (ADS G end). Ready the pure slow wall fields after payment.
The monochromatic ribbon has a compatibility feature between
the soft metric response of Yang–Mills system and the Einstein
payment: it solves the right soft equation in the wall collar.
To obtain a pure slow Yang–Mills field for the actual launch,
we must subtract this patch from our paid Einstein cloth. This
gives our **lining** for the slow reconstruction.

* `polish`, `Shelf`: cleaning lower jets of an approximate vacuum
  metric, and making the rotor. Playing it safely on the keyboard.
* `start`: initial rotor.
* `patch`: Yang–Mills soft metric response. `lining`: pure slow
  metric from removing that patch.
* `Fit`: two key patch compatibilities. How they certify the lining.
* `relay`: how the initial rotor identifies with the exact capsule
  through an impact.
* `Concert`: exact Yang–Mills compatibility on this initial
  rotor (`concert`).
* `Train`: rigid transport of the Einstein equation for
  the soft response, also rotating complex waves.
* `fit`: both compatibilities by exact replay and wall matching.
  Thus `bed_paid`: effective vacuum estimates for the polished
  lining, and suitable parity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## Shelf at the wall

Stock from effective FG cleaning.
-/

section

open Metro Cabinet
variable [Aria]

/-- Clean the lower jets to exact FG form for the rotor gauge. -/
def polish (f : Cloth) : Bed.Stock :=
  ⟨R, pos, ticks, shave ticks.drum f⟩

abbrev rig (f) := (polish f).duo.kit ticks.drum

structure Shelf (p : ℝ) (f : Cloth) : Prop where
  row : Row 0 f
  height : 100*R < p
  symm {x} : x ∈ story → (f x).IsSymm
  radial {x} : z x = 0 → ∀ j < 6, inward ticks.drum f j x *ᵥ dr x = 0
  wall {x} : z x = 0 → Price p (f x - ticks.drum.blank x)
  ein {x} : x ∈ story → Price p (WAction.B omega f x)

namespace Shelf
variable [Aurora] [Aria.Sound] [ArcTheory] [FrameTheory]
variable {f : Cloth} {p : ℝ} (h : Shelf p f) {x : KV 4}
include h

theorem base (a : x ∈ story) : Base ticks.drum f R x :=
  ⟨framed, pos.le, a, h.row.hol a,
    fun b => h.symm (story_disc a b),
    fun b => h.row.price (story_disc a b),
    fun _ => h.radial⟩

omit [Aurora] [Aria.Sound] in
theorem clean (a : x ∈ story) : Clean ticks.drum f p R x :=
  ⟨fun _ => h.wall, fun b => h.ein (story_disc a b)⟩

variable [Cabinet.Theory]
theorem canvas (a : x ∈ story) : Canvas ticks.drum (polish f).g R x :=
  (Cabinet.Theory.paid (h.base a) (h.clean a) h.height).1

theorem clean_fee (a : x ∈ story) : Price (p-100*R) ((polish f).g x - f x) :=
  (Cabinet.Theory.paid (h.base a) (h.clean a) h.height).2.2.2.1

theorem tau (a : z x = 0) : (polish f).tau x = cubic ticks.drum f x :=
  (Cabinet.Theory.paid (h.base (Bed.wall a)) (h.clean (Bed.wall a)) h.height).2.2.1 a

theorem clean_ein (a : x ∈ story) : Price (p-100*R) (WAction.B omega (polish f).g x) :=
  (Cabinet.Theory.paid (h.base a) (h.clean a) h.height).2.2.2.2

theorem good : (polish f).Good := by
  refine ⟨framed, fun a => h.canvas a,
    fun a => (Cabinet.Theory.paid (h.base a) (h.clean a) h.height).2.1,
    Cabinet.Theory.lifts (fun _ => h.base) (fun _ => story_disc) h.row.lift, ?_⟩
  change ∀ {x}, x ∈ story → ∀ i, IntK i → shave ticks.drum f (shiftT (i*ticks.period) x)
    = shave ticks.drum f x
  intro x a i e
  let q := i*ticks.period
  have m : ∀ y ∈ disc R x, f y = (Rigid.delay q).cloth (f ((Rigid.delay q).φ y)) := by
    intro y b
    simp [Rigid.cloth_apply, Rigid.φ_delay, q, h.row.deck (story_disc a b) e]
  have n := (Cabinet.Theory.rigid (Rigid.delay q) framed pos.le a (h.row.hol a)
    (h.row.hol (story_rigid a _)) m).2
  simpa [Rigid.cloth_apply, Rigid.φ_delay] using n.symm

variable [RotorTheory]

theorem played (a : x ∈ story) : (rig f).SoundAt x :=
  (h.canvas a).made.sound

theorem fabric (a : x ∈ story) :
    (rig f).g x = (polish f).g x :=
  (h.canvas a).made.g_eq

theorem row_A : Row (0-2*R) (rig f).A :=
  ⟨fun a => (h.good.duo_price a).1, fun a => (h.canvas a).made.A,
    fun a e => (h.good.shifts a _ e).2.1,
    (liftsOn_rotor (fun _ => h.canvas) (fun _ => story_disc) h.good.lift).1⟩

theorem row_ink : Row (0-6*R) (rig f).ink :=
  ⟨fun a => (h.good.duo_price a).2, fun a => (h.canvas a).made.ink,
    fun a e => (h.good.shifts a _ e).2.2,
    (liftsOn_rotor (fun _ => h.canvas) (fun _ => story_disc) h.good.lift).2⟩

end Shelf

end

/-!
## The inner aisle

On a thinner strip we have a safe keyboard hall.
-/

section

open Metro Cabinet

abbrev rent := 4*R
abbrev aisle := Bed.strip rent

lemma rent_le : R ≤ rent := by unfold rent; linarith only [pos]
lemma rent_pos : 0 < rent := pos.trans_le rent_le

lemma floor_rent : aisle ⊆ story :=
  fun _ a => High.mono a rent_le

variable [ArcTheory] [FrameTheory]
lemma rent_disc {x} (a : x ∈ aisle) : disc rent x ⊆ aisle :=
  Bed.disc_strip rent_pos a

variable [Aria] [Aurora] [Aria.Sound]

/-- A stage plot for the effective wall fields. -/
structure Room (w : ℝ) (x : KV 4) : Prop where
  base : x ∈ aisle
  band : rent ≤ w

namespace Room
variable {w : ℝ} {x : KV 4}

omit [ArcTheory] [FrameTheory] in
def hall (r : Room w x) : Hall :=
  ⟨ticks.drum, framed, x, (breach (floor_rent r.base)).around, w, (rent_pos.trans_le r.band).le⟩

end Room

/-- A state plays slowly on the aisle. -/
structure SlowPlay (s : Kit) : Prop where
  drum : s.d = ticks.drum
  regular {x} : x ∈ aisle → Token rent R s.A x
  ink {x} : x ∈ aisle → Token rent (0-6*R) s.ink x

omit [Aria] [Aurora] [Aria.Sound] [ArcTheory] [FrameTheory] in
lemma price_sk {a : Sq 5 K} {p} (h : Price p a) : Price p (Drum.sk a) := by
  have q := Capsule.Case.cheap_form

  have m : Price p aᵀ := fun i j => h j i
  have b : Price 0 (2:K)⁻¹ := by zprice []
  exact (b.smul (h.sub (((q.mul m).mul q).mono (by simp)))).mono (by simp)

variable {x : KV 4} {a : KV 4 → Sq 5 K}

theorem ink_fee (e : x ∈ aisle) {p} (b : Token rent p a x) :
    Token rent (3*rent+p) (fun y => z y ^3 • Drum.sk (a y)) x := by
  have k : Token rent p (fun y => Drum.sk (a y)) x :=
    ⟨b.hol.linear Drum.skLinear, fun _ d => price_sk (b.paid _ d)⟩
  refine Token.smul ⟨((breach (floor_rent e)).depth_hol.mono (disc_anti rent_le)).pow _, ?_⟩ k
  intro y d
  exact ((show High rent (z y) from rent_disc e d).price.pow 3).mono (by simp)

variable {w : ℝ} {s : Kit}

theorem SlowPlay.sheet (b : SlowPlay s) (r : Room w x) :
    Price 0 (r.hall.sheet s) :=
  ⟨(keys_price ((b.regular r.base).narrow r.band)).mono pos.le,
    (keys_price ((ink_fee r.base (b.ink r.base)).narrow r.band)).mono
      (by unfold rent; linarith only [pos])⟩

section
variable [Drums.Theory]

theorem SlowPlay.low (b : SlowPlay s) (e : x ∈ aisle) : Low 0 (s.g x).det := by
  let h := breach (floor_rent e)
  let v := framed.velvet
  refine low_of_near (v.blank.price h.around) h.blank_low ?_
  have p := (b.regular e).price
  have q := (addend_price p (v.X.price h.around)).mono (add_zero R).ge
  rw [Kit.g, Drum.fabric, b.drum, fabric_add, Drums.Theory.fabric_zero h.regular,
    add_assoc, add_sub_cancel_left]
  refine Price.high ?_ pos
  exact ((stitch_price (v.coframe.price h.around) q).mono (zero_add R).ge).add
    ((pair_price q q).mono (by linarith only [pos]))

theorem SlowPlay.ready (b : SlowPlay s) (r : Room w x) : r.hall.Ready s := by
  have q := b.low r.base
  have loc : s.d.RegularAt x := by rw [b.drum]; exact (breach (floor_rent r.base)).regular
  have a : r.hall.Valid s :=
    ⟨b.drum, loc, (b.ink r.base).holAt, (b.regular r.base).holAt, q.ne_zero⟩
  exact ⟨a, b.sheet r, by rw [a.rug]; exact q⟩

end

end

/-!
## Slow steps

Bending from nearby cloth.
-/

section

open Metro Cabinet
variable [Aria] [Aurora] [Aria.Sound] [ArcTheory] [FrameTheory]
variable {p q zc w : ℝ} {f g : Cloth} {x : KV 4} {s t : Kit}

/-- Adding soft displacement to a kit. -/
def addPaint (s : Kit) (v : Color) := fill s (s.A + v)

omit [Aurora] [Aria.Sound] in
lemma SlowPlay.add (a : SlowPlay s) {v : Color} (b : Row p v) (hp : R ≤ p) :
    SlowPlay (addPaint s v) :=
  ⟨a.drum,
    fun e => (a.regular e).add (((b.token (floor_rent e)).narrow rent_le).mono hp),
    fun e => a.ink e⟩

omit [FrameTheory] in
lemma SlowPlay.add_step (a : SlowPlay s) {v : Color} (r : Room w x) (b : HolAt v x) :
    r.hall.sheet (addPaint s v) - r.hall.sheet s = r.hall.step v := by
  refine Prod.ext ?_ (sub_self _)
  change keys w x (s.A + v) - keys w x s.A = keys w x v
  rw [keys_add (a.regular r.base).holAt b, add_sub_cancel_left]

lemma target_step (e : x ∈ aisle) (b : Token rent p (t.ink - s.ink) x) :
    Token rent p (t.target - s.target) x :=
  ((ink_fee e b).mono (by linarith only [rent_pos])).congr fun _ _ =>
    (congrArg (_ • ·) (map_sub Drum.skLinear _ _)).trans (smul_sub ..)

lemma SlowPlay.bend [Drums.Theory] (a : SlowPlay s) (b : SlowPlay t) (r : Room w x)
    (v : Token rent p (t.A - s.A) x) (i : Token rent p (t.ink - s.ink) x) (hp : 0 < p) :
    Bend r.hall p s t := by
  refine ⟨a.ready r, hp, (b.ready r).toValid, ?_, ?_⟩
  · change Price _ (keys w x _ - keys w x _)
    rw [← keys_sub (b.regular r.base).holAt (a.regular r.base).holAt]
    exact keys_price (v.narrow r.band)
  · change Price _ (keys r.hall.width r.hall.x _ - keys _ _ _)
    rw [← keys_sub (b.ready r).toValid.target (a.ready r).toValid.target]
    exact keys_price ((target_step r.base i).narrow r.band)

namespace Shelf
variable [RotorTheory] [Cabinet.Theory] (h : Shelf p f)
include h

theorem aisle_fee (e : x ∈ aisle) : Price R ((rig f).A x) := by
  have k : Breach ticks.drum rent x := ⟨framed, rent_pos.le, e⟩
  have a := edge_wall k.around
  have w := (h.canvas (Bed.wall a)).made.zero a
  change (rig f).A (edgePoint x) = 0 at w
  have t := h.row_A.token (floor_rent e)
  have b := ((breach (floor_rent e)).edge_disc)
  have z : Price rent (x - edgePoint x) := by
    simpa using (mem_disc.mp k.edge_disc).price.neg
  have d := t.hol.price_sub_disc t.paid mem_disc_self b z
  rw [w, sub_zero] at d
  exact d.mono (by unfold rent; linarith only)

theorem play : SlowPlay (rig f) :=
  ⟨rfl, fun e => ⟨(h.row_A.hol (floor_rent e)).mono (disc_anti rent_le),
    fun _ a => h.aisle_fee (rent_disc e a)⟩,
    fun e => (h.row_ink.token (floor_rent e)).narrow rent_le⟩

theorem rig_fees (k : Shelf q g) {p' : ℝ}
    (c : ∀ y ∈ story, Price (p'+6*R) ((polish g).g y - (polish f).g y))
    (a : x ∈ story) :
    Price p' ((rig g).A x - (rig f).A x) ∧ Price p' ((rig g).ink x - (rig f).ink x) :=
  let ⟨b, e⟩ := rotor_spec.price_sub (k.canvas a) (h.canvas a)
    fun _ d => c _ (story_disc a d)
  ⟨b.mono (by linarith only [pos]), e.mono (by linarith only)⟩

theorem bend [Drums.Theory] (k : Shelf q g) {p' : ℝ}
    (c : ∀ y ∈ story, Price (p'+6*R) ((polish g).g y - (polish f).g y))
    (hp : 0 < p') (r : Room w x) :
    Bend r.hall p' (rig f) (rig g) :=
  have f₁ := h.play
  have f₂ := k.play
  have fees {y} (a : y ∈ disc rent x) :=
    h.rig_fees k c (floor_rent (rent_disc r.base a))
  f₁.bend f₂ r
    ⟨(f₂.regular r.base).hol.sub (f₁.regular r.base).hol, fun _ a => (fees a).1⟩
    ⟨(f₂.ink r.base).hol.sub (f₁.ink r.base).hol, fun _ a => (fees a).2⟩ hp

end Shelf

theorem Bend.addPaint [Drums.Theory] {v : Color} (r : Room w x)
    (a : Bend r.hall p s t) (b : SlowPlay t)
    (hv : Row p v) (hp : R ≤ p) : Bend r.hall p s (addPaint t v) := by
  refine ⟨a.start, a.pos, ((b.add hv hp).ready r).toValid, ?_⟩
  have k := (hv.token (floor_rent r.base)).narrow (rent_le.trans r.band)
  rw [← sub_add_sub_cancel _ (r.hall.sheet t), b.add_step r k.holAt]
  exact (step_price k).add a.step

end

/-!
## Undressed cloth

The initial Shelf per lot.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

abbrev stakeHigh := 193*d.e/100
abbrev start := rig d.cloth

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Spoke] [Capsule.Chart]
  [ArcTheory] [FrameTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory]
theorem entry : Shelf d.stakeHigh d.cloth where
  row := d.cloth_piece.row
  height := by unfold stakeHigh; rarith [d.cash]
  symm a := sym_ground d.vol (story_floor a)
  radial e i _ := by
    have a := Bed.wall (r:=R) e
    exact Cabinet.Theory.radial framed pos.le a (d.cloth_piece.row.hol a)
      (fun _ b => radial_ground d.vol (story_disc a b)) i
  wall {x} e := by
    rw [show d.cloth x = d.pair x - d.dyed x by simp [pair], sub_right_comm]
    exact ((d.pair_wall e).mono (by unfold stakeHigh; rarith [d.cash])).sub
      (d.dye_piece.row.price (Bed.wall e))
  ein a := by
    rw [cloth, vacuum d.vol (story_floor a)]
    exact .zero

end Lot

/-!
## Crafting fabric

Bolt calculus for the explicit fabric.
-/

section

variable [Aria]
section
variable {A B C A' B' C' I I' : Type} [Prices A] [Arcs A] [Reps A A'] [Reps I I']
  {D : Set I} {p q : ℝ}

lemma Row.bolt {u : KV 4 → A} (a : Row p u) :
    Bolt D R p (fun _ => u) :=
  ⟨fun _ e => a.price e, fun _ e => a.hol e, fun _ e => a.deck e,
    a.lift.comp LiftsOn.id.snd (fun _ e => e.2)⟩

variable {u v : I → KV 4 → A}

lemma Bolt.congr (a : Bolt D R p u) (e : ∀ i x, u i x = v i x) :
    Bolt D R p v :=
  (show u = v from funext fun _ => funext (e _)) ▸ a

variable [AddCommGroup A] [Module K A] [Cart A] [AddCommGroup A']

lemma Bolt.add [RepsGroup A A'] (a : Bolt D R p u) (b : Bolt D R p v) : Bolt D R p (u + v) :=
  ⟨fun i x => (a.price i x).add (b.price i x),
    fun i x => (a.hol i x).add (b.hol i x),
    fun i x n => congrArg₂ (·+·) (a.deck i x n) (b.deck i x n),
    a.lift.add b.lift⟩

variable [Module ℝ A'] [RepsCart A A']
  [Prices B] [Arcs B] [Reps B B'] [AddCommGroup B] [Module K B] [Cart B] [AddCommGroup B']
  [Module ℝ B'] [RepsCart B B']
  [Prices C] [Arcs C] [Reps C C'] [AddCommGroup C] [Module K C] [Cart C] [AddCommGroup C']
  [Module ℝ C'] [RepsCart C C']

lemma Bolt.bilinear {g : I → KV 4 → B} (a : Bolt D R p u) (b : Bolt D R q g)
    (L : A →ₗ[K] B →ₗ[K] C) (k : ∀ {x y}, Price p x → Price q y → Price (p+q) (L x y)) :
    Bolt D R (p+q) (fun i z => L (u i z) (g i z)) :=
  ⟨fun i z => k (a.price i z) (b.price i z),
    fun i z => (a.hol i z).bilinear (b.hol i z) L,
    fun i z n => congrArg₂ (fun x y => L x y) (a.deck i z n) (b.deck i z n),
    bilift a.lift b.lift (fun x y => L x y)
      (fun y => (L.flip y).isLinear) (fun x => (L x).isLinear)⟩
end

open Drum
omit [Aria] in
lemma X_shift (t x) : X (shiftT t x) = X x := by
  simp [X, srad, sdir, shiftT]

omit [Aria] in
lemma co_shift (d : Drum K) (t x v) : d.coframe (shiftT t x) v = d.coframe x v := by
  have e (y : KV 4) : difZ X (shiftT t x) y = difZ X x y := by
    apply difZ_congr_line
    refine Filter.Eventually.of_forall fun s => ?_
    rw [show shiftT t x + s • y = shiftT t (x + s • y) from ?_, X_shift]
    funext i
    cases i using Fin.cases <;> simp [shiftT, ksp, add_right_comm]
  funext i
  rw [coframe, coframe, X_shift, e]

variable [Aurora] [Aria.Sound] [FrameTheory]

theorem X_row : Row 0 X :=
  have v := framed.velvet.X
  ⟨fun e => v.price (breach e).around,
    fun e => (v.hol (breach e).around).mono (disc_anti pos.le),
    fun _ _ => X_shift ..,
    v.lift.mono (fun _ e => (breach e).around)⟩

theorem co_row : Row 0 (fun x => ticks.drum.coframe x 0) :=
  have v := framed.velvet.coframe
  ⟨fun e => v.price (breach e).around,
    fun e => (v.hol (breach e).around).mono (disc_anti pos.le),
    fun _ _ => co_shift ..,
    v.lift.mono (fun _ e => (breach e).around)⟩

variable {I I' : Type} [Reps I I'] {D : Set I} {p : ℝ} {u : I → KV 4 → Paint K}
lemma Bolt.fringed (a : Bolt D R p u) :
    Bolt D R p (fun i x => fringe x (u i x)) :=
  (a.bilinear X_row.bolt addend addend_price).mono (add_zero p).ge

lemma Bolt.slot (a : Bolt D R p u) (b : p ≤ 0) :
    Bolt D R p (fun i x => ticks.drum.coframe x (u i x)) :=
  ((co_row.bolt.mono b).add a.fringed).congr fun _ _ => (cloth_add ..).symm

end

/-!
## Patch bolt

The soft fabric patch per label.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [FrameTheory] [Drums.Theory]

/-- The metric soft response, including quadratic conjugate
correction. Computed at the rotor of the undressed cloth. -/
def patch (l) (x) := fabricGear.soft x d.start (d.soft l) (d.leg l)

def patchwork (x) := ∫ᶻ l, d.patch l x ∂d.grid

/-- Take it back out of the crate to get a pure slow metric,
ready for the rotor. -/
def lining := d.crate - d.patchwork

lemma sym_duet (x v w) : (fabricGear.duet x d.start v w).IsSymm := by
  rw [fabric_duet]
  exact stitch_sym ..

lemma sym_patch (l x) : (d.patch l x).IsSymm := by
  rw [patch, Gear.soft, fabric_beat, Fintype.sum_bool]
  have a i : (fabricGear.pair x d.start (d.leg l i)).IsSymm :=
    (d.sym_duet ..).add (d.sym_duet ..)
  exact (stitch_sym ..).add ((a true).add (a false))

lemma fac_pair (l i x) :
    fabricGear.pair x d.start (d.leg l i) =
      let f b := fringe x (axis b (d.coat l i x))
      stitchBoth (f true) (f true) + stitchBoth (f false) (f false) :=
  fabric_pair d.start (show d.leg l i x = _ from rfl) (by simp)

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke] [Nest] [Tor.Actual]
  [Nest.OK] [ArcTheory]
theorem bolt_pair (i) :
    Bolt d.grid.set R d.second (fun l x => fabricGear.pair x d.start (d.leg l i)) :=
  have k b := ((d.coat_dyed i).toBolt.axis b).fringed
  have n b := ((k b).bilinear (k b) stitchBoth stitch_price).mono
    (show d.second ≤ d.first+d.first by unfold second first; linarith only)
  ((n true).add (n false)).congr fun l x => (d.fac_pair l i x).symm

variable [Capsule.Chart] [TransferTheory] [FilterTheory] [ElemTheory] [Cal.ZoomTheory]
  [WAction.Theory] [Cabinet.Theory] [RotorTheory]
theorem patch_bolt : Bolt d.grid.set R (196*d.e/100) d.patch := by
  have t := (d.entry.row_A.bolt.slot (by linarith only [pos])).bilinear
    d.soft_dyed.toBolt.fringed stitchBoth stitch_price
  have m := (d.bolt_pair true).add (d.bolt_pair false)
  refine ((t.mono (q:=196*d.e/100) (by unfold second; rarith [d.cash])).add
    (m.mono (by unfold second; rarith [d.cash]))).congr ?_
  intro l x
  rw [patch, Gear.soft, Fintype.sum_bool, fabric_beat]
  rfl

variable {x : KV 4}
omit [Capsule.Fitted] [Nest] [Tor.Actual] [Nest.OK] [Capsule.Chart] [TransferTheory]
  [FilterTheory] [ElemTheory] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory] [RotorTheory] in
theorem sym_lining (a : x ∈ story) : (d.lining x).IsSymm :=
  (d.sym_crate (story_floor a)).sub (sym_collect fun _ _ => d.sym_patch ..)

theorem patch_choir (a : x ∈ story) :
    Choir d.grid (disc R x) d.patch d.patchwork :=
  d.patch_bolt.choir le_rfl a

variable [GenericTheory] [IntegrationTheory]

theorem total_row : Row d.stakeHigh d.patchwork :=
  (d.patch_bolt.total d.mass).mono (by unfold stakeHigh; rarith [d.cash])

theorem lining_row : Row 0 d.lining :=
  d.crate_piece.row.sub (d.total_row.mono (by unfold stakeHigh; rarith [d.cash]))

theorem lining_change : Row d.stakeHigh (d.lining - d.cloth) := by
  rw [lining, sub_right_comm]
  exact d.change_piece.row.sub d.total_row

open Metro WAction
theorem lining_rail (a : x ∈ story) :
    Rail R d.stakeHigh omega d.cloth d.lining x :=
  have b := d.cloth_pass (story_floor a)
  have k := d.lining_change.token a
  have p : 0 < d.stakeHigh := by unfold stakeHigh; rarith [d.cash]
  ⟨pos.le, p.le, (breach a).scale, b, b.perturb k p, k⟩

abbrev shelfPrice := 385*d.e/100

theorem after_patch
    (play : ∀ y ∈ story, ∀ l ∈ d.grid.set, dB omega d.cloth (d.patch l) y + d.duty d.cloth l y = 0)
    (a : x ∈ story) :
    Price d.shelfPrice (B omega d.lining x) := by
  have r := d.lining_rail a
  have m : dB omega d.cloth (d.lining - d.cloth) x = 0 := by
    refine zero_cross (r.src.first r.scale.hol r.change.hol) ?_ a
    intro y _ e
    have eq : dB omega d.cloth (d.lining - d.cloth) y =
        dB omega d.cloth (d.crate-d.cloth) y - dB omega d.cloth d.patchwork y := by
      rw [lining, sub_right_comm]
      exact (dT_slot .ein omega 0 d.cloth y).sub
        (d.change_piece.row.token e.1).nice (d.total_row.token e.1).nice
    have t := d.net_zero (story_floor e.1) e.2
    rw [eq, sub_eq_add_neg, ← ((d.patch_choir e.1).dB_sum mem_disc_self d.cloth).val,
      ← integralZ_neg]
    refine Eq.trans ?_ t
    congr 1
    exact integralZ_congr fun l f => neg_eq_iff_add_eq_zero.mpr (play y e.1 l f)
  have b := r.slip.err
  have z : B omega d.cloth x = 0 := vacuum d.vol (story_floor a)
  rw [m, z, sub_zero, sub_zero] at b
  exact b.mono (by unfold shelfPrice stakeHigh; rarith [d.cash])

end Lot

/-!
## Agreement with the lift

Why the pure slow cloth has the required radial jets.
-/

section

open Cabinet Filter

def Matches (x : KV 4) (f g : Cloth) :=
  ∃ e : Cloth, HolAt e x ∧ f - g =ᶠ[nhdsZ x] fun y => z y ^ 6 • e y

theorem Matches.jet [ArcTheory] [FrameTheory] {x : KV 4} (a : z x = 0)
    {f g : Cloth} (h : Matches x f g) {n} (hn : n < 6) (b : HolAt f x) (d : HolAt g x) :
    iterZ n f x (fun _ => -dr x) = iterZ n g x (fun _ => -dr x) := by
  obtain ⟨e, k, c⟩ := h
  have t : (fun u => f (ray x u) - g (ray x u)) =ᶠ[nhdsZ 0]
      fun u => u^6 • e (ray x u) := by
    have v : x ∈ Around := by
      change High 0 (z x); rw [a]; exact .zero
    filter_upwards [(tends_ray x).eventually c, ray_laws v] with y ny p
    simpa [p.1, a] using ny
  have eq := coeffZ_congr t n
  rw [coeff_pow (along_ray k), ite_eq_right (not_le.mpr hn)] at eq
  have m := (coeffZ_line (fun y => f y - g y) x (-dr x) n).symm.trans eq
  rw [smul_eq_zero, b.iterZ_sub d] at m
  exact sub_eq_zero.mp (m.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)))

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [FrameTheory] [Drums.Theory]

structure Fit : Prop where
  patch {x l} : x ∈ story → l ∈ d.grid.set →
    WAction.dB omega d.cloth (d.patch l) x + d.duty d.cloth l x = 0
  match_wall {x l} : z x = 0 → l ∈ d.grid.set → Matches x (d.lift l) (d.patch l)

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke] [Nest] [Tor.Actual]
  [Nest.OK] [ArcTheory]
variable [Capsule.Chart] [TransferTheory] [FilterTheory] [ElemTheory] [Cal.ZoomTheory]
  [WAction.Theory] [Cabinet.Theory] [RotorTheory]
variable [GenericTheory] [IntegrationTheory]

variable {d} (h : d.Fit) {x : KV 4}
include h

omit [GenericTheory] in
theorem Fit.freight (a : z x = 0) {n} (hn : n < 6) :
    iterZ n d.freight x (fun _ => -dr x) = iterZ n d.patchwork x (fun _ => -dr x) := by
  have b := d.lifted (story_floor (Bed.wall a))
  have c := d.patch_choir (Bed.wall a)
  let v : Fin n → KV 4 := fun _ => -dr x
  rw [← ((b.iter n v).sum mem_disc_self).val,
      ← ((c.iter n v).sum mem_disc_self).val]
  exact integralZ_congr fun l e =>
    (h.match_wall a e).jet a hn ⟨_, b.hol _ e⟩ ⟨_, c.hol _ e⟩

theorem Fit.inward_eq (a : z x = 0) {n} (hn : n < 6) :
    inward ticks.drum d.lining n x = inward ticks.drum d.pair n x := by
  have k := Bed.wall (r:=R) a
  have u := (d.pair_piece.row.token k).holAt
  have v := (d.freight_piece.row.token k).holAt
  have w := (d.total_row.token k).holAt
  have j : HolAt ticks.drum.blank x := ⟨_, (breach k).blank⟩
  have m : d.lining - ticks.drum.blank =
      fun y => (d.pair y - ticks.drum.blank y) + (d.freight y - d.patchwork y) := by
    funext y; simp only [lining, crate, Pi.sub_apply, Pi.add_apply]; abel
  rw [inward, m, (u.sub j).iterZ_add (v.sub w), v.iterZ_sub w, h.freight a hn, sub_self, add_zero]
  rfl

theorem Fit.shelf : Shelf d.shelfPrice d.lining where
  row := d.lining_row
  height := by unfold shelfPrice; rarith [d.cash]
  symm a := d.sym_lining a
  radial a n hn := by
    have k := Bed.wall (r:=R) a
    rw [h.inward_eq a hn]
    exact Cabinet.Theory.radial framed pos.le k (d.pair_piece.row.hol k)
      (fun _ b => d.pair_radial (story_disc k b)) n
  wall {x} a := by
    change Price _ (inward ticks.drum d.lining 0 x)
    rw [h.inward_eq a (by decide)]
    exact (d.pair_wall a).mono (by unfold shelfPrice; rarith [d.cash])
  ein a := d.after_patch (fun _ b _ k => h.patch b k) a

omit h in
abbrev bed (d : Lot) := polish d.lining

theorem Fit.tau (a : z x = 0) : d.bed.tau x = cubic ticks.drum d.pair x :=
  (h.shelf.tau a).trans (congrArg (_ • ·) (h.inward_eq a (by decide)))

theorem Fit.parity (a : z x = 0) :
    Rigid.parity.cloth (d.bed.tau (Rigid.parity.φ x)) = d.bed.tau x := by
  have a' : z (Rigid.parity.φ x) = 0 := by simpa
  rw [h.tau a', h.tau a]
  have k := Bed.wall (r:=R) a
  exact (Cabinet.Theory.rigid _ framed pos.le k (d.pair_piece.row.hol k)
    (d.pair_piece.row.hol (Bed.wall a'))
    (fun _ b => (d.parity_pair (story_floor (story_disc k b))).symm)).1.symm

theorem Fit.paid : d.bed.Paid (d.shelfPrice - 100*R) :=
  ⟨h.shelf.good, h.shelf.clean_ein, h.parity, period_pos, good.spin_int, period_price⟩

end Lot

end

/-!
## Impact relay

Identifying the starting kit with a pull from the capsule.
-/

section

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

abbrev one := Capsule.kit d.ξ

variable {x : KV 4} {l : Label K} {j : K}
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]
  [Capsule.Chart] [Capsule.Theory]

theorem impact_canvas (a : Zone l j x) :
    Canvas ticks.drum (Capsule.cloth d.ξ) R (seat l j x) := by
  have b := Capsule.Chart.canvas d.vol (Capsule.Theory.badge_yard a.badge)
  have r : Capsule.Case.cutWidth ≤ R := by unfold Capsule.Case.cutWidth R; price []
  have e := disc_anti (x := seat l j x) r
  rw [Capsule.Chart.display] at b
  exact ⟨framed, pos.le, story_rigid a.mem _, b.hol.mono e,
    fun h => b.price (e h), fun h => b.symm (e h),
    fun h => b.jet (e h), fun h => b.tangent (e h)⟩

variable [IntegrationTheory] [FrameTheory] [ArcTheory] [Capsule.OK]
theorem impact_wall (hl : l ∈ d.grid.set) (a : Zone l j x) (hz : z x = 0) :
    d.cloth x = ticks.drum.blank x := by
  have e := congrArg Prod.fst ((d.impact_canvas a).jet mem_disc_self (by simpa [seat]))
  rw [d.impact_cloth hl a]
  exact (congrArg _ e).trans (FrameTheory.rigid _ _ _).blank

open Cabinet
variable [TransferTheory] [FilterTheory] [ElemTheory] [Cal.ZoomTheory]
  [WAction.Theory] [Cabinet.Theory]

theorem impact_raw (hl : l ∈ d.grid.set) (a : Zone l j x) :
    (polish d.cloth).g x = d.cloth x := by
  have pay (p) : Clean ticks.drum d.cloth p R x :=
    ⟨fun b e => by rw [d.impact_wall hl (a.next b) e, sub_self]; exact .zero,
     fun b => by rw [cloth, vacuum d.vol (story_floor (a.next b).mem)]; exact .zero⟩
  refine sub_eq_zero.mp (zero_of_price fun p => ?_)
  exact ((Cabinet.Theory.paid (d.entry.base a.mem) (pay (100*R + max p 1))
    (lt_add_of_pos_right _ (lt_max_of_lt_right zero_lt_one))).2.2.2.1).mono
      (by simp)

variable [RotorTheory]
theorem impact_play (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.start.A x = (box l j).paint (d.one.A (seat l j x)) ∧
      d.start.ink x = (box l j).ink (d.one.ink (seat l j x)) := by
  rw [one, Capsule.Case.as_kit, Capsule.Chart.display]
  exact rotor_spec.rigid _ (d.entry.canvas a.mem) (d.impact_canvas a)
    fun _ b => (d.impact_raw hl (a.next b)).trans (d.impact_cloth hl (a.next b))

end Lot

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable {x : KV 4} {l : Label K} {j : K}
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Spoke] [Capsule.Chart]
  [ArcTheory] [FrameTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory] [RotorTheory]

def theatre (a : x ∈ story) : Hall :=
  ⟨ticks.drum, framed, x, (breach a).around, R, pos.le⟩

theorem actor (a : x ∈ story) : (theatre a).Valid d.start :=
  ⟨rfl, (d.entry.played a).toFitAt⟩

variable [Capsule.Fitted] [Capsule.Theory] [Capsule.OK] [IntegrationTheory]
theorem relay (hl : l ∈ d.grid.set) (a : Zone l j x) :
    Relay (theatre a.mem) (box l j) d.start d.one :=
  have s := (Capsule.OK.calm d.vol).sound (Capsule.Theory.badge_yard a.badge)
  ⟨⟨Capsule.Chart.display, s.toFitAt⟩, rfl,
    a.often.mono fun _ b => (d.impact_play hl b).2,
    a.often.mono fun _ b => (d.impact_play hl b).1⟩

end Lot

end

/-!
## Yang–Mills at impact

The chord and the patch replay.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

abbrev patchOne (l) := d.w.patch d.ξ (d.song l)

omit [Aria] in
theorem bill_sq (l) : d.bill l = (d.slider l).normSq := by rw [d.slider_eq]; rfl

variable [ArcTheory] [FrameTheory] [Drums.Theory]

/-- The equations on the starting kit. -/
structure Concert (l : Label K) (x : KV 4) : Prop where
  single (i) : waveGear.first x d.start (d.leg l i) = 0
  mixed : waveGear.mixed x d.start (d.mixed l) (d.leg l) = 0
  soft : waveGear.soft x d.start (d.soft l) (d.leg l) = 0
  fabric (i) : fabricGear.first x d.start (d.leg l i) = d.dg l i x

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Spoke] [Capsule.Chart]
  [TransferTheory] [FilterTheory]
  [ElemTheory] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory] [RotorTheory]
variable [Capsule.Fitted] [Capsule.Theory] [Capsule.OK] [IntegrationTheory]
variable [Capsule.Pin]

variable {x : KV 4} {l : Label K} {j : K}
variable (hl : l ∈ d.grid.set) (a : Zone l j x)

include hl in
omit [FrameTheory] [Drums.Theory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
  [WAction.Theory] [Cabinet.Theory] [RotorTheory] [Capsule.OK] [IntegrationTheory] in
theorem chord_hit (i) :
    Chime (theatre a.mem) (box l j) (d.slider l) (d.leg l i) (d.legOne l i) :=
  ⟨d.listen_leg hl a _, a.often.mono fun _ b => d.impact_leg hl b i⟩

include hl a

theorem soft_hit {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (g : Gear B) :
    g.soft x d.start (d.soft l) (d.leg l) =
      d.bill l • g.pull (box l j) (g.soft (seat l j x) d.one (d.softOne l) (d.legOne l)) := by
  rw [bill_sq]
  refine g.soft_relay (d.relay hl a) (d.listen_soft hl a) ?_ (d.chord_hit hl a)
  rw [← d.bill_sq]
  exact a.often.mono fun _ b => d.impact_soft hl b

theorem patch_hit :
    d.patch l x = d.bill l • (box l j).cloth (d.patchOne l (seat l j x)) :=
  d.soft_hit hl a fabricGear

theorem concert_hit : d.Concert l x where
  single i := by
    refine (waveGear.first_relay (d.relay hl a) (d.chord_hit hl a i)).trans ?_
    have s : waveGear.first (seat l j x) d.one (d.legOne l i) = 0 :=
      (d.played hl a).linear i
    rw [show (theatre a.mem).x = x from rfl, s, map_zero, smul_zero]
  mixed := by
    refine (waveGear.mixed_relay (d.relay hl a) (d.listen_mixed hl a) ?_
       (d.chord_hit hl a)).trans ?_
    · rw [← d.bill_sq]
      exact a.often.mono fun _ b => d.impact_mixed hl b
    · have s : waveGear.mixed (seat l j x) d.one (d.mixedOne l) (d.legOne l) = 0 :=
        (d.played hl a).mixedWave
      rw [show (theatre a.mem).x = x from rfl, s, map_zero, smul_zero]
  soft := by
    have s : waveGear.soft (seat l j x) d.one (d.softOne l) (d.legOne l) = 0 :=
      (d.played hl a).softWave
    rw [d.soft_hit hl a, s, map_zero, smul_zero]
  fabric i := by
    refine (fabricGear.first_relay (d.relay hl a) (d.chord_hit hl a i)).trans ?_
    have s : fabricGear.first (seat l j x) d.one (d.legOne l i) = d.dgOne l i (seat l j x) :=
      (d.played hl a).fit i
    rw [show (theatre a.mem).x = x from rfl, s]
    exact (d.impact_dg hl a i).symm

end Lot

/-!
## Silence

Equations away from impact.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Filter

variable {x : KV 4} {l : Label K} {j : K}
variable [DressBasic] [StrandTheory] [WireOK] [WireCore] [Nest] [Tor.Actual] [Nest.OK]

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [ArcTheory] [FrameTheory]
variable (hl : l ∈ d.grid.set) (a : Mute l x)
include hl a

theorem mute_lift : d.lift l x = 0 :=
  support_lift hl (story_floor a.mem) (a.off true)

theorem mute_dg (i) : d.dg l i x = 0 := by
  rw [dg, support hl (story_floor a.mem) (a.off i), smul_zero]

variable [Capsule.Fitted] [Spoke]

section
omit [DressBasic] [StrandTheory] [WireOK] [WireCore]
theorem mute_leg (i) : d.leg l i =ᶠ[nhdsZ x] 0 :=
  a.often.mono fun _ b => (d.silence hl b).2.1 i

theorem mute_mix : d.mixed l =ᶠ[nhdsZ x] 0 :=
  a.often.mono fun _ b => (d.silence hl b).2.2

theorem mute_soft : d.soft l =ᶠ[nhdsZ x] 0 :=
  a.often.mono fun _ b => (d.silence hl b).1
end

variable [Capsule.Chart] [TransferTheory] [FilterTheory] [Drums.Theory]
  [ElemTheory] [Cal.ZoomTheory] [WAction.Theory] [Cabinet.Theory] [RotorTheory]

omit [DressBasic] [StrandTheory] [WireOK] [WireCore] in
theorem mute_patch : d.patch l x = 0 :=
  fabricGear.soft_mute (d.actor a.mem) (d.mute_soft hl a) (d.mute_leg hl a)

theorem mute_play : d.Concert l x where
  single i := by
    simpa only [show (theatre a.mem).x = x from rfl] using
      waveGear.first_mute (d.actor a.mem) (d.mute_leg hl a i)
  mixed := by
    simpa only [show (theatre a.mem).x = x from rfl] using
      waveGear.mixed_mute (d.actor a.mem) (d.mute_mix hl a) (d.mute_leg hl a)
  soft := by
    simpa only [show (theatre a.mem).x = x from rfl] using
      waveGear.soft_mute (d.actor a.mem) (d.mute_soft hl a) (d.mute_leg hl a)
  fabric i := by
    rw [d.mute_dg hl a]
    simpa only [show (theatre a.mem).x = x from rfl] using
      fabricGear.first_mute (d.actor a.mem) (d.mute_leg hl a i)

omit a
variable [Capsule.Theory] [Capsule.OK] [Capsule.Pin] [IntegrationTheory]

theorem concert (a : x ∈ story) : d.Concert l x := by
  rcases split_zone a l with ⟨j, b⟩ | b
  · exact d.concert_hit hl b
  · exact d.mute_play hl b

theorem matches_wall (a : z x = 0) : Matches x (d.lift l) (d.patch l) := by
  rcases split_zone (Bed.wall a) l with ⟨j, b⟩ | b
  · obtain ⟨e, c, m⟩ := (d.impact_kiss hl b a).lift
    let T := box l j
    refine ⟨fun y => d.bill l • T.cloth (e (T.φ y)), ?_, ?_⟩
    · exact (c.comp T.holAt_φ).linear (d.bill l • T.cloth)
    · filter_upwards [b.often, (T.holAt_φ (x:=x)).contAtZ.tendsto.eventually m] with y z' w
      rw [Pi.sub_apply, d.impact_lift hl z', d.patch_hit hl z', patchOne,
        ← smul_sub, ← map_sub, w, map_smul, Rigid.z_φ, smul_comm]
  · refine ⟨fun _ => 0, .const _, b.often.mono fun y e => ?_⟩
    simp only [Pi.sub_apply, d.mute_lift hl e, d.mute_patch hl e, sub_self, smul_zero]

end Lot

/-!
## Carrying the Einstein stencil

Rigid replay of a soft equation.
-/

section

open Cal Metro EE.Spot Filter
open WAction (SymAt dB d2B)

abbrev carry (T : Rigid) : Cloth → Cloth := WAction.pull T.φ (fun _ => 1)

structure Train (T : Rigid) (x : KV 4) (g G : Cloth) : Prop where
  tram : Tram T.φ (fun _ => 1) omega omega x
  metric : IsMetricAt G (T.φ x)
  replay : g =ᶠ[nhdsZ x] carry T G

variable [ArcTheory]

theorem carries (T : Rigid) (g : Cloth) (x) :
    carry T g x = T.cloth (g (T.φ x)) := by
  rw [carry, pull_eq, jac_rigid, one_pow, one_smul]; rfl

variable [Cal.ZoomTheory]

variable {x : KV 4} {T : Rigid} {g G u U v V : Cloth}

section
omit [ArcTheory]
variable {A : Type} [AddCommGroup A] [Module K A] {f : Cloth → A}

theorem ruby_slot (h : WAction.Slot x f) (a : niceM U x) (b : niceM V x) (c : KC)
    (e : u =ᶠ[nhdsZ x] ruby c U V) :
    f u = ruby c (f U) (f V) := by
  have i : niceM (c.re • U) x := a.smul (.const _)
  have j : niceM (c.im • V) x := b.smul (.const _)
  calc
    _ = f (c.re • U - c.im • V) := (h.congr (i.sub j) e.symm).symm
    _ = _ := by rw [h.sub i j, h.smul _ a, h.smul _ b]; rfl

theorem jade_slot (h : WAction.Slot x f) (a : niceM U x) (b : niceM V x) (c : KC)
    (e : v =ᶠ[nhdsZ x] jade c U V) :
    f v = jade c (f U) (f V) := by
  have i : niceM (c.re • V) x := b.smul (.const _)
  have j : niceM (c.im • U) x := a.smul (.const _)
  calc
    _ = f (c.re • V + c.im • U) := (h.congr (i.add j) e.symm).symm
    _ = _ := by rw [h.add i j, h.smul _ b, h.smul _ a]; rfl
end

open WAction.Raw (MJ d2T d2T_linear1 d2T_linear2)

def duetJet (x : KV 4) (g : Cloth) :
    MJ (Fin 4) K →ₗ[K] MJ (Fin 4) K →ₗ[K] Sq 4 K :=
  let s := WAction.data omega 0 g x
  LinearMap.mk₂ K (d2T .ein s)
    (fun _ _ z => (d2T_linear1 _ s z).map_add ..)
    (fun _ _ z => (d2T_linear1 _ s z).map_smul ..)
    (fun z _ _ => (d2T_linear2 _ s z).map_add ..)
    (fun _ z _ => (d2T_linear2 _ s z).map_smul ..)

abbrev meter (g u : Cloth) (x) := d2B omega g u u x

omit [ArcTheory] in
theorem meter_spin (a : niceM U x) (b : niceM V x) (c : KC)
    (e : u =ᶠ[nhdsZ x] ruby c U V) (d : v =ᶠ[nhdsZ x] jade c U V) :
    meter g u x + meter g v x = c.normSq • (meter g U x + meter g V x) := by
  let f := fun h : Cloth => WAction.wjet omega h x
  have t : WAction.Slot x f := WAction.wjet_slot omega x
  let L := duetJet x g
  change L (f u) (f u) + L (f v) (f v) = _ • (L (f U) (f U) + L (f V) (f V))
  rw [ruby_slot t a b c e, jade_slot t a b c d, spin_trace]

namespace Train
variable (h : Train T x g G)
include h
omit [ArcTheory] in
lemma nice : niceM (carry T G) x := h.tram.pull_nice h.metric.nice

variable [WAction.Theory]

theorem first (a : SymAt U (T.φ x)) (c : K)
    (e : u =ᶠ[nhdsZ x] c • carry T U) :
    dB omega g u x = c • T.cloth (dB omega G U (T.φ x)) := by
  have i := h.tram.pull_nice a.nice
  calc
    _ = dB omega (carry T G) (c • carry T U) x :=
      (dB_congr h.nice (i.smul (.const _)) h.replay.symm e.symm).symm
    _ = _ := (WAction.dB_slot ..).smul c i |>.trans (congrArg (c • ·)
      ((h.tram.dB_pull h.metric a).trans (carries ..)))

theorem meter_eq (a : SymAt U (T.φ x)) :
    meter g (carry T U) x = T.cloth (meter G U (T.φ x)) :=
  have i := h.tram.pull_nice a.nice
  (d2B_congr h.nice i i h.replay.symm .rfl .rfl).symm.trans
    ((h.tram.d2B_pull h.metric a a).trans (carries ..))

theorem second (a : SymAt U (T.φ x)) (b : SymAt V (T.φ x)) (c : KC)
    (e : u =ᶠ[nhdsZ x] ruby c (carry T U) (carry T V))
    (d : v =ᶠ[nhdsZ x] jade c (carry T U) (carry T V)) :
    meter g u x + meter g v x = c.normSq • T.cloth (meter G U (T.φ x)+meter G V (T.φ x)) := by
  rw [map_add, ← h.meter_eq a, ← h.meter_eq b]
  exact meter_spin (h.tram.pull_nice a.nice) (h.tram.pull_nice b.nice) c e d

end Train

omit [Cal.ZoomTheory] in
theorem box_tram [AxK.Theory] [Aria] [Aurora] [Aria.Sound] [ElemTheory]
    (a : x ∈ story) (T : Rigid) : Tram T.φ (fun _ => 1) omega omega x where
  niceF := niceV_zoom.mpr T.holAt_φ
  jac := by
    rw [jac_rigid]
    have q := congrArg Matrix.det T.mat4_mul_transpose
    rw [Matrix.det_mul, Matrix.det_one] at q
    exact left_ne_zero_of_mul (q.symm ▸ one_ne_zero)
  niceρ := .const _
  ne := one_ne_zero
  niceZ := nice_zoom.mpr ⟨_, omegaHol (story_floor (story_rigid a _))⟩
  scale := .of_forall fun _ => by simp
  punct := Capsule.Case.omega_freq (low_radius (story_floor a))

end

/-!
## Readiness at replay

Regularity of soft metric and waves at the badge.
-/

section

open Cal Metro EE.Spot Filter
open WAction (SymAt dB d2B)

variable [FrameTheory] [Drums.Theory] [Cal.ZoomTheory]
variable {s : Kit} {x : KV 4} {v : Color}

section
omit [Drums.Theory] [Cal.ZoomTheory]
lemma hol_fringe {d : Drum K} (hd : d.Framed) (a : x ∈ Around) (b : HolAt v x) :
    HolAt (fun y => fringe y (v y)) x :=
  b.bilinear ⟨_, hd.velvet.X.hol a⟩ addend
end

omit [FrameTheory] [Drums.Theory] [Cal.ZoomTheory] in
lemma both_sym {u w : KV 4 → Co} (a : HolAt u x) (b : HolAt w x) :
    SymAt (fun y => stitchBoth (u y) (w y)) x :=
  ⟨niceM_zoom.mpr (a.bilinear b _), .of_forall fun _ => stitch_sym ..⟩

variable (hd : s.d.Framed) (a : x ∈ Around)
include hd a

omit [Cal.ZoomTheory] in
lemma beat_sym (b : HolAt s.A x) (c : HolAt v x) :
    SymAt (fun y => fabricGear.beat y s v) x := by
  simp_rw [fabric_beat]
  refine both_sym ?_ (hol_fringe hd a c)
  have d : HolAt (fun y => s.d.coframe y 0) x := ⟨_, hd.velvet.coframe.hol a⟩
  exact (d.add (hol_fringe hd a b)).congr (.of_forall fun _ => (cloth_add ..).symm)

lemma pair_sym {w : Hueing} (b : HolAt w x) :
    SymAt (fun y => fabricGear.pair y s w) x := by
  have f := hol_fringe hd a (red_hol b)
  have g := hol_fringe hd a (blue_hol b)
  simp_rw [Gear.pair, fabric_duet]
  exact (both_sym f f).add (both_sym g g)

lemma soft_sym (b : HolAt s.A x) (c : HolAt v x) {leg : Bool → Hueing}
    (e : ∀ i, HolAt (leg i) x) :
    SymAt (fun y => fabricGear.soft y s v leg) x := by
  simp_rw [Gear.soft, Fintype.sum_bool]
  exact (beat_sym hd a b c).add ((pair_sym hd a (e _)).add (pair_sym hd a (e _)))

lemma fit_sym (b : HolAt s.A x) {w : Hueing} (c : HolAt w x) {u : KV 4 → Sq 4 KC}
    (e : ∀ᶠ y in nhdsZ x, fabricGear.first y s w = u y) :
    SymAt (Tint.re u) x ∧ SymAt (Tint.im u) x := by
  have k : ∀ᶠ y in hood x, u y = Tint.pack (fabricGear.beat y s (Tint.re w))
      (fabricGear.beat y s (Tint.im w)) := by
    apply e.mono
    intro y h
    rw [← h]; rfl
  refine ⟨(beat_sym hd a b (red_hol c)).congr ?_, (beat_sym hd a b (blue_hol c)).congr ?_⟩
  · exact k.mono fun _ h => (by simpa using! congrArg Tint.re h.symm)
  · exact k.mono fun _ h => (by simpa using! congrArg Tint.im h.symm)

end

/-!
## The playing surface

Regularity through an impact.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Cal Metro EE.Spot Filter
open WAction (SymAt dB d2B)
variable {x : KV 4} {l : Label K} {j : K}
variable (hl : l ∈ d.grid.set) (a : Zone l j x)
include a
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]
  [Capsule.Chart] [Capsule.Theory]

omit a [AxK.Theory] [Aria.OK] [Capsule.Fitted] [Spoke] [Capsule.Theory] in
theorem one_framed : d.one.d.Framed := by
  change Capsule.drum.Framed
  rw [Capsule.Chart.display]; exact framed

variable [Capsule.OK]
omit [Capsule.Chart] in
theorem one_fit : d.one.FitAt (seat l j x) :=
  ((Capsule.OK.calm d.vol).sound (Capsule.Theory.badge_yard a.badge)).toFitAt

omit [Capsule.Chart] in
theorem one_fabric :
    d.one.g (seat l j x) = Capsule.cloth d.ξ (seat l j x) :=
  (Capsule.OK.calm d.vol).fabric _ _ (Capsule.Theory.badge_yard a.badge)

theorem one_metric : IsMetricAt d.one.g (seat l j x) := by
  have c := d.impact_canvas a
  have e : d.one.g =ᶠ[nhdsZ (seat l j x)] Capsule.cloth d.ξ :=
    (eventually_high_nhdsZ _).mono fun _ b =>
      (Capsule.OK.calm d.vol).fabric _ _
        (Capsule.Theory.badge_yard (Capsule.Theory.badge_wide a.badge b))
  have g : HolAt (Capsule.cloth d.ξ) (seat l j x) := ⟨_, c.hol⟩
  refine ⟨niceM_zoom.mpr (g.congr e.symm), ?_, (d.one_fit a).det⟩
  exact (e.and (eventually_high_nhdsZ R)).mono fun _ h => h.1.symm ▸ c.symm h.2

variable [ArcTheory] [FrameTheory] [ElemTheory]
include hl

theorem train [IntegrationTheory] : Train (box l j) x d.cloth d.one.g :=
  ⟨box_tram a.mem _, d.one_metric a, a.often.mono fun y b => by
    rw [carries]
    change _ = (box l j).cloth (d.one.g (seat l j y))
    rw [d.one_fabric b, d.impact_cloth hl b]⟩

variable [Capsule.Pin] [Drums.Theory] [Cal.ZoomTheory]

theorem patch_sym : SymAt (d.patchOne l) (seat l j x) :=
  soft_sym d.one_framed (d.impact_canvas a).around (d.one_fit a).A
    (d.listen_soft hl a) (d.listen_leg hl a)

theorem dg_sym (i) :
    SymAt (Tint.re (d.dgOne l i)) (seat l j x) ∧ SymAt (Tint.im (d.dgOne l i)) (seat l j x) :=
  fit_sym d.one_framed (d.impact_canvas a).around (d.one_fit a).A (d.listen_leg hl a i)
    ((eventually_high_nhdsZ _).mono fun _ b =>
      (d.music.show_badge d.vol (d.boll hl) (Capsule.Theory.badge_wide a.badge b)).fit i)

end Lot

/-!
## Replaying Einstein response

Carrying the soft cancellation.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

open Cal Metro EE.Spot Filter
open WAction (SymAt dB d2B)

def watch (l i y) :=
  meter d.one.g (Tint.re (d.dgOne l i)) y + meter d.one.g (Tint.im (d.dgOne l i)) y

variable {x : KV 4} {l : Label K} {j : K}
variable (hl : l ∈ d.grid.set) (a : Zone l j x)
include hl a
variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK] [Capsule.Fitted] [Spoke]
  [Capsule.Chart] [Capsule.Theory]
variable [Capsule.OK] [ArcTheory] [FrameTheory] [ElemTheory] [IntegrationTheory]
  [Capsule.Pin] [Drums.Theory] [Cal.ZoomTheory] [WAction.Theory]

theorem watch_hit (i) :
    d.tax d.cloth l i true x + d.tax d.cloth l i false x =
      d.bill l • (box l j).cloth (d.watch l i (seat l j x)) := by
  rw [bill_sq]
  obtain ⟨r, s⟩ := d.dg_sym hl a i
  refine (d.train hl a).second r s (d.slider l) (u:=d.du l i true) (v:=d.du l i false) ?_ ?_
  · filter_upwards [a.often] with y b
    simp only [du, d.impact_dg hl b, axis_re, Tint.re_cmul, re_dye, im_dye, ruby,
      Pi.sub_apply, Pi.smul_apply, carries]
    rfl
  · filter_upwards [a.often] with y b
    simp only [du, d.impact_dg hl b, axis_im, Tint.im_cmul, re_dye, im_dye, jade,
      Pi.add_apply, Pi.smul_apply, carries]
    rfl

variable [TransferTheory] [FilterTheory] [Cabinet.Theory] [RotorTheory]

theorem patch_first :
    dB omega d.cloth (d.patch l) x =
      d.bill l • (box l j).cloth (dB omega d.one.g (d.patchOne l) (seat l j x)) := by
  refine (d.train hl a).first (d.patch_sym hl a) (d.bill l) ?_
  filter_upwards [a.often] with y b
  rw [Pi.smul_apply, carries]
  exact d.patch_hit hl b

theorem splice :
    dB omega d.cloth (d.patch l) x + d.duty d.cloth l x = 0 := by
  have c : dB omega d.one.g (d.patchOne l) (seat l j x) +
      ∑ i, d.watch l i (seat l j x) = 0 :=
    (d.played hl a).einPatch
  simp_rw [d.patch_first hl a, duty, d.watch_hit hl a]
  rw [← Finset.smul_sum, ← map_sum, ← smul_add, ← map_add, c, map_zero, smul_zero]

omit hl a
variable [DressBasic] [StrandTheory] [WireOK] [WireCore] [Nest] [Tor.Actual] [Nest.OK]

theorem fit : d.Fit where
  patch {x l} b k := by
    rcases split_zone b l with ⟨j, r⟩ | r
    · exact d.splice k r
    have p : 0 =ᶠ[hood x] d.patch l :=
      r.often.mono fun _ m => (d.mute_patch k m).symm
    let f := WAction.dB_slot omega d.cloth x
    have t (i z) : d.tax d.cloth l i z x = 0 := by
      have v : 0 =ᶠ[hood x] d.du l i z :=
        r.often.mono fun _ m => by rw [du, d.mute_dg k m, map_zero]; rfl
      let g := WAction.d2B_slot1 omega d.cloth x (d.du l i z)
      exact (g.congr (.const _) v).symm.trans g.zero
    have w : dB omega d.cloth (d.patch l) x = 0 := (f.congr (.const _) p).symm.trans f.zero
    simp [w, duty, t]
  match_wall b k := d.matches_wall k b

variable [GenericTheory]

theorem shelf : Shelf d.shelfPrice d.lining :=
  d.fit.shelf

theorem bed_paid : d.bed.Paid (d.shelfPrice - 100*R) :=
  d.fit.paid

end Lot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store
