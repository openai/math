module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows.Recital
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Linear geometry of the stencil

F.D5. The pullbacks we need on compact profiles are all along
linear incidence or readback maps varying with the placement.
Keep track of which of the two widths to use (spot & longitudinal
pulse) as well as the corresponding regularity scales. Package
closure under slopes as the `Reading` calculus, then assemble
into carriers.

The intercept of the leg has the longitudinal drift corrected by
order τ³; this correction will be taken into account separately
in the plane-symbol comparison.

The last sections perform two constructions:

* `hoist`: lift high-jet data for one slit to joint space, zero on
  every other slit;
* `high`: subtract low extensions, to project to the high-jet part
  (first normal jet zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows

set_option autoImplicit false
set_option synthInstance.maxSize 256
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra
open Place Symbol Stencil Minor
open scoped Matrix

variable [Boards] {d : Dim} {k : Kind} {a : Pad d k}

abbrev SolidK (f : ∀ [Zoom] (s : Room d k), s.P → K) : Prop :=
  Solid fun s p => f s p

namespace SolidK
variable {f g : ∀ [Zoom] (s : Room d k), s.P → K}

theorem add (h : SolidK f) (g' : SolidK g) : SolidK fun s p => f s p + g s p :=
  (Solid.add h g').eq fun _ _ => by simp

theorem mul (h : SolidK f) (g' : SolidK g) : SolidK fun s p => f s p * g s p :=
  (Solid.mul h g').eq fun _ _ => by simp

theorem sub (h : SolidK f) (g' : SolidK g) : SolidK fun s p => f s p - g s p :=
  (Solid.sub h g').eq fun _ _ => by simp

theorem eq (h : SolidK f)
    (e : ∀ [Zoom] (s : Room d k) p, f s p = g s p) : SolidK g :=
  Solid.eq h fun _ _ => congrArg _ (e ..)

theorem zero : SolidK (d := d) (k := k) fun _ _ => 0 :=
  Solid.zero.eq fun _ _ => by simp

theorem one : SolidK (d := d) (k := k) fun _ _ => 1 :=
  Solid.one.eq fun _ _ => by simp

theorem pow (h : SolidK f) (n : ℕ) : SolidK fun s p => f s p ^ n := by
  induction n with
  | zero => simpa using one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem real (r : ℝ) : SolidK (d := d) (k := k) fun _ _ => algebraMap ℝ K r :=
  (Solid.const r).eq fun _ _ => by simp; rfl

theorem half : SolidK (d := d) (k := k) fun _ _ => EE.half :=
  (real EE.half).eq fun _ _ => by simp [EE.half, map_ofNat]

theorem lift (h : SolidK f) [Zoom] (s : Room d k) : Lifts (f s) :=
  by simpa using (Solid.lift h s).re

theorem tau : SolidK (d := d) (k := k) fun s p => (s.z p).tau :=
  (Solid.dial (.dial .tau)).eq fun _ _ => by rw [Room.tau]

theorem sample (i) : SolidK (d := d) (k := k) fun s p => (s.z p).s i :=
  (Solid.dial (Knob.slot (some i))).eq fun s p => by rw [s.slot]; rfl

theorem cost (i : d.Leg k) : SolidK fun s p => (s.z p).s.cost i :=
  half.mul (((sample _).pow _).add ((sample _).pow _))

theorem drift (i : d.Leg k) : SolidK fun s p => (s.z p).drift i :=
  (sample _).sub ((tau.pow _).mul (cost i))

open MvPolynomial in
theorem slotEval (r : MvPolynomial (Slot d k) ℝ) :
    SolidK fun s p => aeval ((board d k).values (s.z p).s) r := by
  induction r using MvPolynomial.induction_on with
  | C a => simpa using real a
  | add _ _ h g => simp; exact h.add g
  | mul_X _ i h =>
    simp
    exact h.mul ((Solid.dial (Knob.slot i)).eq fun s p => by rw [s.slot])

theorem action (e : d.Edge k) (o) :
    SolidK fun s p => ((s.z p).s.edge e).action o :=
  (slotEval ((board d k).action e o)).eq fun s p => (s.fuel p).action e o

theorem gap (g : Gap d k) :
    SolidK fun s p => (Symbol.gap (s.z p).s g)⁻¹ :=
  (slotEval ((board d k).inv g)).eq fun s p => (s.fuel p).inv g

theorem fixed (h : SolidK f) [Zoom] (s : Room d k) {p p'} (e : s.z p = s.z p') :
    f s p = f s p' := by simpa using Solid.fixed h s e

end SolidK

/-! ## Two widths -/

inductive Coat
  | x
  | b

namespace Coat

def cx : Fin 3 → Coat := ![b, x, x]
def cy : Fin 2 → Coat := ![x, b]

variable [Zoom]

def width : Coat → Room d k → ℝ
  | x, s => s.l.widths.x
  | b, s => s.l.widths.b

def radius : Coat → Room d k → ℝ
  | x, s => s.l.widths.spot
  | b, s => s.l.widths.pulse

end Coat

/-- An active scalar coordinate at a prescribed scale. -/
structure Reading (a : Pad d k) (c : Coat) (l : ScalarMap a) : Prop where
  linear [Zoom] (s : Room d k) p : IsLinearMap K (l s p)
  solid (v) : SolidWay a v → SolidK fun s p => l s p (v s p)
  lift [Zoom] (s : Room d k) : Lifts (Function.uncurry (l s))
  ice [Zoom] (s : Room d k) z : s.Ice fun p => l s p z
  walk [Zoom] (s : Room d k) {p z} : s.l.tests.walk p → (s.box a).tests.walk z →
    (Tests.discK (c.width s)).walk fun i => l s (p i) (z i)
  fits [Zoom] (s : Room d k) {p z} : (s.box a).fits p z →
    Price (c.radius s) (l s p z - l s p (s.diag a p (s.l.center p)))
  price [Zoom] (s : Room d k) {p z} : (s.box a).fits p z → Price 0 (l s p z)

theorem Room.Ice.map₂ [Zoom] {s : Room d k} {A B C : Type} {f : s.P → A} {g : s.P → B}
    (hf : s.Ice f) (hg : s.Ice g) (k : A → B → C) :
    s.Ice fun p => k (f p) (g p) where
  tie e := congrArg₂ k (hf.tie e) (hg.tie e)
  plot e i j := congrArg₂ k (hf.plot e i j) (hg.plot e i j)

namespace Reading

variable {c c' : Coat} {l r : ScalarMap a}

theorem eq (h : Reading a c l)
    (e : ∀ [Zoom] (s : Room d k) p z, l s p z = r s p z) :
    Reading a c r :=
  (show @l = @r from by funext; apply e) ▸ h

theorem sub (h : Reading a c l) (g : Reading a c r) :
    Reading a c (fun s p z => l s p z - r s p z) where
  linear s p := (((h.linear s p).mk' _) - ((g.linear s p).mk' _)).isLinear
  solid v hv := (h.solid v hv).sub (g.solid v hv)
  lift s := (h.lift s).sub (g.lift s)
  ice s z := (h.ice s z).map₂ (g.ice s z) _
  walk s _ _ p z :=
    let a := h.walk s p z; let b := g.walk s p z
    ⟨a.1.sub b.1, fun _ t => by rw [sub_sub_sub_comm]; exact (a.2 _ t).sub (b.2 _ t)⟩
  fits s _ _ z := by rw [sub_sub_sub_comm]; exact (h.fits s z).sub (g.fits s z)
  price s _ _ z := (h.price s z).sub (g.price s z)

theorem add (h : Reading a c l) (g : Reading a c r) :
    Reading a c (fun s p z => l s p z + r s p z) :=
  (h.sub ((h.sub h).sub g)).eq fun _ _ _ => by simp

theorem stretch (h : Reading a c l) {v} (hv : SolidK (d := d) (k := k) v)
    (plot : ∀ [Zoom] (s : Room d k) {p}, s.l.tests.plot p → ∀ i j, v s (p i) = v s (p j))
    (cheap : ∀ [Zoom] (s : Room d k) p, Price 0 (v s p) ∧
      Price (c'.radius s - c.radius s) (v s p) ∧ Price (c'.width s - c.width s) (v s p)) :
    Reading a c' (fun s p z => v s p * l s p z) where
  linear s p := ((v s p) • (h.linear s p).mk' _).isLinear
  solid w hw := hv.mul (h.solid w hw)
  lift s := ((hv.lift s).comp LiftsOn.id.fst (Set.mapsTo_univ ..)).mul (h.lift s)
  ice s z := Room.Ice.map₂ ⟨fun e => hv.fixed s (s.tie e), fun e => plot s e⟩ (h.ice s z) _
  walk s p z hp hz := by
    have E (i) : v s (p i) = v s (p 0) := hv.fixed s (s.walk hp i 0)
    rw [show (fun i => v s (p i) * l s (p i) (z i)) = fun i => v s (p 0) * l s (p i) (z i)
      from funext fun _ => by rw [E]]
    have t := h.walk s hp hz
    refine ⟨(Arc.const _).mul t.1, fun _ ht => ?_⟩
    rw [← mul_sub, mul_comm]
    simpa using (t.2 _ ht).mul_price (cheap s (p 0)).2.2
  fits s p _ z := by
    rw [← mul_sub]; simpa using (cheap s p).2.1.mul (h.fits s z)
  price s p _ z := by simpa using (cheap s p).1.mul (h.price s z)

theorem scale (h : Reading a c l) {v} (hv : SolidK (d := d) (k := k) v)
    (plot : ∀ [Zoom] (s : Room d k) {p}, s.l.tests.plot p → ∀ i j, v s (p i) = v s (p j))
    (cheap : ∀ [Zoom] (s : Room d k) p, Price 0 (v s p)) :
    Reading a c (fun s p z => v s p * l s p z) :=
  h.stretch hv plot fun _ _ => by simp [cheap]

theorem mul_x (h : Reading a c l) (i : d.Leg k) :
    Reading a c (fun s p z => (s.z p).s.x i * l s p z) :=
  h.scale (SolidK.sample _) (fun s _ hp u v => congrFun (s.plot hp u v).1 i) (fun s p => s.x p i)

end Reading

theorem Room.drift_price [Zoom] (s : Room d k) (p : s.P) (i) : Price 0 ((s.z p).drift i) :=
  (s.drift p i).mono ((sub_nonneg.mpr s.pulse).trans (le_max_left ..))

theorem Reading.mul_drift {l} (h : Reading a .x l) (i : d.Leg k) :
    Reading a .b (fun s p z => (s.z p).drift i * l s p z) :=
  h.stretch (SolidK.drift _) (fun s _ hp u v => congrFun (s.plot hp u v).2 i)
    (fun s p => ⟨s.drift_price p i,
      (s.drift p i).mono (le_max_left ..), (s.drift p i).mono (le_max_right ..)⟩)

theorem Coat.radius_nonneg [Zoom] (c : Coat) (s : Room d k) :
    0 ≤ c.radius s := by cases c; exact s.spot; exact s.spot.trans s.pulse

variable {n : ℕ}

structure Block (d : Dim) (k : Kind) (n : ℕ) where
  coats : Fin n → Coat
  diag : ∀ [Zoom] (s : Room d k), s.P → X3 → KV n
  box : ∀ [Zoom] (s : Room d k), Box s.P (KV n)
  walk [Zoom] (s : Room d k) x :
    (box s).tests.walk x ↔
      ∀ j, (Tests.discK ((coats j).width s)).walk fun i => x i j
  fits [Zoom] (s : Room d k) p x :
    (box s).fits p x ↔
      ∀ j, Price ((coats j).radius s) (x j - diag s p (s.l.center p) j)
  price [Zoom] (s : Room d k) p : Price 0 (diag s p (s.l.center p))

def Block.x : Block d k 3 where
  coats := Coat.cx
  diag _ _ x := x
  box s := s.l.x
  walk _ _ := forall_congr' fun j => by fin_cases j <;> rfl
  fits _ _ _ := forall_congr' fun j => by fin_cases j <;> rfl
  price s := s.center

omit [Boards] in
theorem price_shift {q : ℝ} [Zoom] {x y z : K} (h : Price q (z - y)) :
    Price q (x - y) ↔ Price q (x - z) :=
  ⟨fun t => by simpa using t.sub h, fun t => by simpa using t.add h⟩

def Block.y (i : d.Leg k) : Block d k 2 where
  coats := Coat.cy
  diag s p := (s.z p).intercept i
  box s := s.l.y i
  walk _ _ := forall_congr' fun j => by fin_cases j <;> rfl
  fits s p _ := forall_congr' fun j => by
    fin_cases j
    · exact price_shift (s.hit p i 0)
    · exact price_shift (s.hit p i 1)
  price s p j := by
    fin_cases j
    · exact (s.center p 1).sub (((s.x p i).mul (s.center p 2)).mono (by simp))
    · exact (s.center p 0).sub (((s.drift_price p i).mul (s.center p 2)).mono (by simp))

structure Scans (a : Pad d k) (b : Block d k n)
    (l : ∀ [Zoom] (s : Room d k), s.P → a.Z → KV n) : Prop where
  diag [Zoom] (s : Room d k) p x : l s p (s.diag a p x) = b.diag s p x
  read (j) : Reading a (b.coats j) fun s p z => l s p z j

namespace Scans

variable {b : Block d k n} {l : ∀ [Zoom] (s : Room d k), s.P → a.Z → KV n}

theorem solid (h : Scans a b l) (v) (hv : SolidWay a v) (j) :
    Solid fun s p => l s p (v s p) j :=
  (h.read j).solid v hv

section
variable [Zoom] (s : Room d k)

theorem linear (h : Scans a b l) (p) : IsLinearMap K (l s p) :=
  ⟨fun _ _ => funext fun j => ((h.read j).linear s p).map_add ..,
    fun _ _ => funext fun j => ((h.read j).linear s p).map_smul ..⟩

theorem lift (h : Scans a b l) : Lifts (Function.uncurry (l s)) :=
  LiftsOn.pi fun j => (h.read j).lift s

theorem ice (h : Scans a b l) (z) : s.Ice fun p => l s p z :=
  ⟨fun e => funext fun j => ((h.read j).ice s z).tie e,
    fun t i i' => funext fun j => ((h.read j).ice s z).plot t i i'⟩

theorem walk (h : Scans a b l) {p z} (hp : s.l.tests.walk p)
    (hz : (s.box a).tests.walk z) :
    (b.box s).tests.walk fun i => l s (p i) (z i) :=
  (b.walk ..).mpr fun j => (h.read j).walk s hp hz

theorem fits (h : Scans a b l) {p z} (hz : (s.box a).fits p z) :
    (b.box s).fits p (l s p z) :=
  (b.fits ..).mpr fun j => by rw [← h.diag]; exact (h.read j).fits s hz

end

theorem project
    (m : ∀ [Zoom], a.Z → KV n)
    (diag : ∀ [Zoom] (s : Room d k) p x, m (s.diag a p x) = b.diag s p x)
    (linear : ∀ [Zoom], IsLinearMap K m)
    (solid : ∀ v, SolidWay a v → ∀ j, Solid (fun s p => m (v s p) j))
    (lift : ∀ [Zoom], Lifts m)
    (walk : ∀ [Zoom] (s : Room d k) z, (s.box a).tests.walk z →
      (b.box s).tests.walk fun i => m (z i))
    (fits : ∀ [Zoom] (s : Room d k) p z, (s.box a).fits p z → (b.box s).fits p (m z)) :
    Scans a b (fun _ _ => m) where
  diag := diag
  read j := {
    linear _ _ := ⟨fun _ _ => by rw [linear.map_add]; rfl, fun _ _ =>
      by rw [linear.map_smul]; rfl⟩
    solid v hv := solid v hv j
    lift _ := (lift.apply j).comp LiftsOn.id.snd (Set.mapsTo_univ ..)
    ice _ _ := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
    walk s _ _ _ z := (b.walk ..).mp (walk s _ z) j
    fits s p _ z := by rw [diag]; exact (b.fits ..).mp (fits s _ _ z) j
    price s p _ z := by
      simpa using (((b.fits ..).mp (fits s _ _ z) j).mono (Coat.radius_nonneg _ s)).add
        (b.price s p j)
  }

theorem xx : Scans (d := d) (k := k) .x .x (fun _ _ z => z) :=
  project _ (fun _ _ _ => rfl) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ h => h)
    LiftsOn.id (fun _ _ h => h) (fun _ _ _ h => h)

theorem mx (i : d.Leg k) :
    Scans (.m i) .x (fun _ _ => Prod.fst) :=
  project _ (fun _ _ _ => rfl) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ h => h.1)
    LiftsOn.id.fst (fun _ _ h => h.1) (fun _ _ _ h => h.1)

theorem my (i : d.Leg k) :
    Scans (.m i) (.y i) (fun _ _ => Prod.snd) :=
  project _ (fun _ _ _ => rfl) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ h => h.2)
    LiftsOn.id.snd (fun _ _ h => h.2) (fun _ _ _ h => h.2)

theorem wy (e : d.Edge k) (j : d.Part) :
    Scans (.w e) (.y (d.hit e j)) (fun _ _ (f : d.Part → Y2) => f j) :=
  project _ (fun _ _ _ => rfl) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ h => h j)
    (LiftsOn.id.apply j) (fun _ _ h => h j) (fun _ _ _ h => h j)

theorem toX {l} (h : Scans a .x l) :
    Carrier a .x l :=
  ⟨fun s => h.linear s, fun v hv => h.solid v hv, h.diag, fun s => h.lift s, fun s => h.ice s,
    fun s => h.walk s, fun s => h.fits s⟩

theorem toM {l r} {i : d.Leg k} (h : Scans a .x l) (g : Scans a (.y i) r) :
    Carrier a (.m i) (fun s p z => (l s p z, r s p z)) where
  linear s p := ⟨fun _ _ => Prod.ext ((h.linear s p).map_add ..) ((g.linear s p).map_add ..),
    fun _ _ => Prod.ext ((h.linear s p).map_smul ..) ((g.linear s p).map_smul ..)⟩
  solid v hv := ⟨h.solid v hv, g.solid v hv⟩
  diag _ _ _ := by rw [h.diag, g.diag]; rfl
  lift s := (h.lift s).pair (g.lift s)
  ice s z := (h.ice s z).map₂ (g.ice s z) _
  walk s _ _ p z := ⟨h.walk s p z, g.walk s p z⟩
  fits s _ _ z := ⟨h.fits s z, g.fits s z⟩

theorem toW (e : d.Edge k)
    {l : ∀ [Zoom] (s : Room d k), s.P → a.Z → d.Part → Y2}
    (h : ∀ j, Scans a (.y (d.hit e j)) (fun s p z => l s p z j)) :
    Carrier a (.w e) l where
  linear s p := ⟨fun _ _ => funext fun j => ((h j).linear s p).map_add ..,
    fun _ _ => funext fun j => ((h j).linear s p).map_smul ..⟩
  solid v hv j := (h j).solid v hv
  diag _ _ _ := funext fun j => (h j).diag ..
  lift s := LiftsOn.pi fun j => (h j).lift s
  ice s z := ⟨fun e => funext fun j => ((h j).ice s z).tie e,
    fun t _ _ => funext fun j => ((h j).ice s z).plot t ..⟩
  walk s _ _ p z j := (h j).walk s p z
  fits s _ _ z j := (h j).fits s z

theorem intercept (i : d.Leg k) {l} (h : Scans a .x l) :
    Scans a (.y i) (fun s p z => (s.z p).intercept i (l s p z)) where
  diag _ _ _ := by rw [h.diag]; rfl
  read j := by
    fin_cases j
    · exact (h.read 1).sub ((h.read 2).mul_x i)
    · exact (h.read 0).sub ((h.read 2).mul_drift i)

end Scans

/-! ## Missing-leg restrictions and pair readbacks -/

namespace Room

variable [Zoom] (s : Room d k) (p : s.P) (e : d.Edge k)

/-- Joint point with one free intercept. -/
def slit (j : d.Part) (m : X3 × Y2) : d.Part → Y2 :=
  Function.update ((s.z p).hit e m.1) j m.2

def sepInv (g : Duo d) : K :=
  ((s.z p).s.x (d.hit e g.1.1) - (s.z p).s.x (d.hit e g.1.2))⁻¹

/-- Read back spacetime from a pair on an edge. -/
def readback (g : Duo d) (y : d.Part → Y2) : X3 :=
  let i := d.hit e g.1.1
  Symbol.back ((s.z p).s.x i) ((s.z p).drift i) (s.sepInv p e g) (y g.1.1) (y g.1.2)

/-- Normal coordinate in a missing-leg profile. -/
def stray (i : d.Leg k) (a : Fin 2) (m : X3 × Y2) : K :=
  m.2 a - (s.z p).intercept i m.1 a

theorem sep_low (g : Duo d) :
    Low 0 ((s.z p).s.x (d.hit e g.1.1) - (s.z p).s.x (d.hit e g.1.2)) :=
  s.sep p _ _ ((d.hit_inj e).ne g.2)

@[simp] theorem readback_hit (g : Duo d) (x : X3) :
    s.readback p e g ((s.z p).hit e x) = x := by
  unfold readback back sepInv
  simp [Stamp.hit, Stamp.intercept, intercept]
  rw [← sub_mul, inv_mul_cancel_left₀ (s.sep_low p e g).ne_zero]
  simp
  funext i; fin_cases i <;> rfl

@[simp] theorem slit_self (j) (m) : s.slit p e j m j = m.2 :=
  Function.update_self ..

theorem slit_ne {j h} (hne : h ≠ j) (m) :
    s.slit p e j m h = (s.z p).intercept (d.hit e h) m.1 :=
  Function.update_of_ne hne ..

theorem readback_slit (j) (g : Duo d) (h : g.1.1 ≠ j ∧ g.1.2 ≠ j) (m) :
    s.readback p e g (s.slit p e j m) = m.1 := by
  unfold readback
  rw [s.slit_ne p e h.1, s.slit_ne p e h.2]
  exact s.readback_hit p e g _

end Room

theorem Scans.readback (e : d.Edge k) (g : Duo d) :
    Scans (.w e) .x (fun s p => s.readback p e g) where
  diag s p x := s.readback_hit p e g x
  read j := by
    have step : Reading (.w e) .x (fun s p (y : d.Part → Y2) =>
        s.sepInv p e g * (y g.1.2 0 - y g.1.1 0)) := by
      refine (((wy e g.1.2).read 0).sub ((wy e g.1.1).read 0)).scale
        (v := fun s p => s.sepInv p e g)
        (SolidK.gap (.sep e g)) (fun s _ hp u v => by
          unfold Room.sepInv; rw [(s.plot hp u v).1]) (fun s p => ?_)
      simpa [Room.sepInv] using (s.sep_low p e g).inv
    fin_cases j
    · exact ((wy e g.1.1).read 1).add (step.mul_drift (d.hit e g.1.1))
    · exact ((wy e g.1.1).read 0).add (step.mul_x (d.hit e g.1.1))
    · exact step

theorem Carrier.diagonal : Carrier .x a (fun s => s.diag a) := by
  cases a with
  | x => exact .id
  | m i => exact Scans.xx.toM (Scans.xx.intercept i)
  | w e => exact Scans.toW e (fun j => Scans.xx.intercept (d.hit e j))

theorem Carrier.slit (e : d.Edge k) (j) {i} (hi : d.hit e j = i) :
    Carrier (.m i) (.w e) (fun s p => s.slit p e j) := by
  subst i
  apply Scans.toW e
  intro q
  by_cases h : q = j
  · subst q; simp; exact Scans.my _
  · simp only [Room.slit, Function.update_of_ne h]; exact (Scans.mx _).intercept _

theorem Carrier.slitBack (e : d.Edge k) (j) {i} (hi : d.hit e j = i) (g : Duo d) :
    Carrier (.w e) (.m i) (fun s p (y : d.Part → Y2) => (s.readback p e g y, y j)) := by
  subst i; exact (Scans.readback e g).toM (Scans.wy e j)

/-! ## Normal coordinates -/

namespace Axis

variable [Zoom]

/-- Unit vector in X. -/
def x (j : Fin 3) : X3 := Pi.single j 1
def y (j : Fin 2) : Y2 := Pi.single j 1

def mx (j : Fin 3) : X3 × Y2 := (x j, 0)
def my (j : Fin 2) : X3 × Y2 := (0, y j)
def w (p : d.Part) (j : Fin 2) : d.Part → Y2 := Pi.single p (y j)

end Axis

structure Beat (a : Pad d k) (v : ∀ [Zoom], a.Z) : Prop where
  price [Zoom] : Price 0 v
  solid : SolidWay a fun _ _ => v

namespace Beat

open Axis
omit [Boards] in
private theorem single_price {ι : Type} [DecidableEq ι] {A : Type}
    [Zero A] [Prices A] (i : ι) {x : A} (h : Price 0 x) (hz : Price 0 (0 : A)) :
    Price 0 (Pi.single i x : ι → A) := by
  intro j; rw [Pi.single_apply]; split <;> assumption

private theorem single_solid {ι : Type} [DecidableEq ι] (j i : ι) :
    SolidK (d := d) (k := k) fun _ _ => (Pi.single j 1 : ι → K) i := by
  simp only [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem x (j) : Beat (d := d) (k := k) .x (Axis.x j) :=
  ⟨single_price _ .one .zero, single_solid j⟩

theorem mx (i : d.Leg k) (j) : Beat (.m i) (Axis.mx j) :=
  ⟨⟨single_price _ .one .zero, .zero⟩, single_solid j, fun _ => SolidK.zero⟩

theorem my (i : d.Leg k) (j) : Beat (.m i) (Axis.my j) :=
  ⟨⟨.zero, single_price _ .one .zero⟩, fun _ => SolidK.zero, single_solid j⟩

theorem w (e : d.Edge k) (p j) : Beat (.w e) (Axis.w p j) where
  price := single_price p (single_price j .one .zero) .zero
  solid := by
    intro q i
    change SolidK (fun _ _ => Axis.w p j q i)
    simp only [Axis.w, Pi.single_apply]
    split
    · exact single_solid j i
    · exact SolidK.zero

end Beat

theorem Reading.linear_C {c : Coat} {l : ScalarMap a} (h : Reading a c l)
    [Zoom] (s : Room d k) (p : s.P) :
    IsLinearMap K (fun z => (l s p z : KC)) :=
  ⟨fun _ _ => by rw [(h.linear s p).map_add]; simp,
    fun _ _ => by rw [(h.linear s p).map_smul, KC.smul_def]; simp⟩

namespace Room

theorem reading_stray (i : d.Leg k) (j : Fin 2) :
    Reading (.m i) (Coat.cy j) (fun s p => s.stray p i j) :=
  ((Scans.my i).read j).sub (((Scans.mx i).intercept i).read j)

section
variable [Zoom] (s : Room d k) (p : s.P) (i : d.Leg k)

/-- Flatten one normal. -/
def press (j : Fin 2) (z : X3 × Y2) : X3 × Y2 :=
  (z.1, Function.update z.2 j ((s.z p).intercept i z.1 j))

theorem press_eq (j : Fin 2) (z : X3 × Y2) :
    s.press p i j z = z - s.stray p i j z • Axis.my j := by
  ext b
  · simp [press, Axis.my]
  · by_cases h : b = j <;> simp [press, Axis.my, Axis.y, stray, h]

end

theorem press_carrier (i : d.Leg k) (j : Fin 2) :
    Carrier (.m i) (.m i) (fun s p => s.press p i j) := by
  refine (Scans.mx i).toM ⟨?_, fun b => ?_⟩
  · intro _ _ _ _; exact Function.update_eq_self ..
  · by_cases h : b = j
    · subst b; simp; exact ((Scans.mx i).intercept i).read j
    · simp only [Function.update_of_ne h]; exact (Scans.my i).read b

@[simp] theorem intercept_zero [Zoom] (s : Room d k) (p : s.P) (i : d.Leg k) :
    (s.z p).intercept i 0 = 0 := by
  funext b
  fin_cases b <;> simp [Stamp.intercept, intercept]

theorem normal_stray (i : d.Leg k) (j : Fin 2) :
    Normal (.m i) (fun s p => s.stray p i j) (Axis.my j) where
  linear := (reading_stray i j).linear_C
  solid := (reading_stray i j).solid
  diag _ _ _ := sub_self _
  unit _ _ := by simp [stray, Axis.my, Axis.y]
  ice := (reading_stray i j).ice
  flat := by
    refine (congrArg (Carrier _ _) ?_).mpr (press_carrier i j)
    funext _ s p z; exact (s.press_eq p i j z).symm
  price := (Beat.my i j).price
  tidy := (Beat.my i j).solid

end Room

namespace Sings
variable {u : Bench d k} {f : Booklet u a} [ArcTheory]

theorem reading (hf : Sings u a f) {c : Coat} {l : ScalarMap a}
    (h : Reading a c l)
    (note : ∀ ⦃g⦄, u.note g → u.note fun s i p x => l s p (s.diag a p x) * g s i p x) :
    Sings u a (fun s i p z => l s p z * f s i p z) := by
  refine hf.step (fun s g p z => l s p z * g p z) ?_
    (fun _ _ _ _ _ => by funext; exact mul_add ..) 0 ?_
    (fun t n => (t n).linear (fun s p => (h.linear_C s p).mk' _) h.solid note)
  · intro _ s g hg
    refine hg.toComfy.mul_left ⟨(h.lift s).ofK, fun hp hz => (h.walk s hp hz).1.ofK,
      ?_, fun _ => trivial, ?_⟩
    · intro p p' z z' hp hz
      rw [(s.swell a).tie hz, (h.ice ..).tie hp]
    · intro p z hp
      exact (h.ice s z).slow hp (fun _ y => y) fun y => s.l.tests.code.const _
  · intro _ s g hg r pr p z
    by_cases t : g p z = 0
    · simp only [t, mul_zero]; exact .zero
    · simpa using (h.price s (hg.supp t)).ofK.mul (pr p z)

theorem normal_coord (hf : Sings u a f) {c : Coat} {l : ScalarMap a}
    (h : Reading a c l)
    (diag : ∀ [Zoom] (s : Room d k) p x, l s p (s.diag a p x) = 0) :
    Sings u a (fun s i p z => l s p z * f s i p z) :=
  hf.reading h (fun _ _ => by simpa [diag] using u.nil)

theorem coord (hf : Sings u a f) {x} (h : Scans a .x x) (j : Fin 3) :
    Sings u a (fun s i p z => x s p z j * f s i p z) :=
  hf.reading (h.read j) (fun _ t => by
    refine (congrArg u.note ?_).mpr (u.coord t j)
    funext _ s i p z
    rw [h.diag]; rfl)

theorem beat (hf : Sings u a f) {v : ∀ [Zoom], a.Z} (h : Beat a v) :
    Sings u a (fun s i p z => difZ (f s i p) z v) :=
  hf.dif v h.price h.solid

end Sings

/-! ## Lifting high jets in one component

Given data on one slit with vanishing first normal jet on the full
diagonal, produce a compact joint profile restricting to that data,
zero on every other slit of the edge.

Take two disjoint pairs, avoiding the slit leg. Factor the input
into normal coordinates times profiles still vanishing on the
diagonal; inflate the latter using one pair, and read the normal
using the other pair.

On a different slit, at least one pair doesn't see its free leg
and reads the correct spacetime point. If it's the inflating pair,
these profiles vanish; if it's the other, the normal vanishes.
-/

/-- Two disjoint pairs away from j. -/
structure Cross (d : Dim) (j : d.Part) where
  g : Duo d
  h : Duo d
  awayG : g.1.1 ≠ j ∧ g.1.2 ≠ j
  awayH : h.1.1 ≠ j ∧ h.1.2 ≠ j
  sep (k : d.Part) : (g.1.1 ≠ k ∧ g.1.2 ≠ k) ∨ (h.1.1 ≠ k ∧ h.1.2 ≠ k)

omit [Boards] in
theorem Cross.exists (j : d.Part) : Nonempty (Cross d j) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ {i : d.Part // i ≠ j}) :=
    Function.Embedding.nonempty_of_card_le (by simp; have := d.big; omega)
  have ne {i k} (h : i ≠ k) : (e i).1 ≠ (e k).1 := fun g => h (e.injective (Subtype.ext g))
  refine ⟨⟨⟨((e 0).1, (e 1).1), ne (by decide)⟩, ⟨((e 2).1, (e 3).1), ne (by decide)⟩,
    ⟨(e 0).2, (e 1).2⟩, ⟨(e 2).2, (e 3).2⟩, fun i => ?_⟩⟩
  by_cases a : (e 0).1 = i
  · subst i; exact .inr ⟨ne (by decide), ne (by decide)⟩
  by_cases b : (e 1).1 = i
  · subst i; exact .inr ⟨ne (by decide), ne (by decide)⟩
  exact .inl ⟨a, b⟩

def cross (j : d.Part) : Cross d j := Classical.choice (Cross.exists j)

namespace Room
variable [Zoom] (s : Room d k)

abbrev Base := s.P → X3 → KC
abbrev Leg := s.P → X3 × Y2 → KC
abbrev Weave := s.P → (d.Part → Y2) → KC

def spine (i : d.Leg k) (p : s.P) (x : X3) : X3 × Y2 :=
  s.diag (.m i) p x

section
variable (i : d.Leg k)

def cap (j : Fin 2) (f : s.Leg) : s.Leg :=
  s.pad (a := .m i) (b := .m i) (fun p => s.press p i j) (fun _ z => z) f

def strip (j : Fin 2) (f : s.Leg) : s.Leg :=
  s.divide (a := .m i) (fun p => s.stray p i j) (Axis.my j) (f - s.cap i j f)

def strips (f : s.Leg) : Fin 2 → s.Leg :=
  ![s.strip i 0 f, s.strip i 1 (s.cap i 0 f)]

variable [ElemTheory]

theorem cap_sub (j) (f : s.Leg) (p z) (h : s.stray p i j z = 0) :
    (f - s.cap i j f) p z = 0 := by
  have e : s.press p i j z = z := by rw [s.press_eq, h, zero_smul, sub_zero]
  simp only [Pi.sub_apply, cap]
  rw [s.pad_at _ _ _ e, e, sub_self]

theorem strip_mul (j) (f : s.Leg) (p z) :
    s.stray p i j z * s.strip i j f p z = f p z - s.cap i j f p z :=
  s.divide_mul (a := .m i) (fun p => s.stray p i j) (Axis.my j)
    (f - s.cap i j f) p z (s.cap_sub i j f p z)

theorem strips_mul {f : s.Leg} (p) (h : ∀ x, f p (s.spine i p x) = 0)
    (z : X3 × Y2) :
    s.stray p i 0 z * s.strips i f 0 p z + s.stray p i 1 z * s.strips i f 1 p z = f p z := by
  simp [strips, s.strip_mul]
  have E : s.press p i 0 (s.press p i 1 z) = s.spine i p z.1 := by
    ext j
    · rfl
    · fin_cases j <;> simp [press, spine, diag]
  simp [cap, pad, E, h]

end

/-- A normal jet in slit space. -/
def pick (i : d.Leg k) : Jet → s.Leg → s.Base
  | none, f => fun p x => f p (s.spine i p x)
  | some j, f => fun p x => difZ (f p) (s.spine i p x) (Axis.my j)

/-- First normal jet vanishes. -/
def Blank (i : d.Leg k) (f : s.Leg) : Prop :=
  ∀ j, s.pick i j f = 0

def rise (e : d.Edge k) (j : d.Part) (g : Duo d) (f : s.Leg) : s.Weave :=
  s.pad (a := .w e) (b := .m (d.hit e j))
    (fun p y => (s.readback p e g y, y j)) (fun p => s.slit p e j) f

def offset (p : s.P) (e : d.Edge k) (j : d.Part) (g : Duo d) (b : Fin 2)
    (y : d.Part → Y2) : K :=
  s.stray p (d.hit e j) b (s.readback p e g y, y j)

/-- High lift. -/
def hoist (e : d.Edge k) (j : d.Part) (f : s.Leg) : s.Weave :=
  fun p y => ∑ b, s.offset p e j (cross j).h b y *
    s.rise e j (cross j).g (s.strips (d.hit e j) f b) p y

@[simp] theorem offset_zero (p : s.P) (e : d.Edge k) (j g b x) :
    s.offset p e j g b ((s.z p).hit e x) = 0 := by
  rw [offset, readback_hit]; exact sub_self _

@[simp] theorem stray_zero (p : s.P) (i : d.Leg k) (j x) :
    s.stray p i j (s.spine i p x) = 0 :=
  sub_self _

@[simp] theorem stray_unit (p : s.P) (i : d.Leg k) (j b) :
    s.stray p i j (Axis.my b) = if j = b then 1 else 0 := by
  simp [stray, Axis.my, Axis.y, Pi.single_apply]

end Room

theorem reading_offset (e : d.Edge k) (j : d.Part) (g : Duo d) (b) :
    Reading (.w e) (Coat.cy b) (fun s p => s.offset p e j g b) :=
  ((Scans.wy e j).read b).sub (((Scans.readback e g).intercept _).read b)

section
variable [ElemTheory] [ArcTheory]

namespace Sings
variable {u : Bench d k} {i : d.Leg k} {f : Booklet u (.m i)}

theorem pick (hf : Sings u (.m i) f) (j) :
    Sings u .x (fun s a => s.pick i j (f s a)) := by
  have back := (Scans.mx i).toX
  cases j with
  | none => exact hf.pull .diagonal back (fun _ _ _ => rfl)
  | some j => exact (hf.beat (Beat.my i j)).pull .diagonal back (fun _ _ _ => rfl)

theorem cap (hf : Sings u (.m i) f) (j) :
    Sings u (.m i) (fun s a => s.cap i j (f s a)) :=
  hf.pad (Room.press_carrier i j) .id

variable [GenericTheory] [IntegrationTheory]

theorem strip (hf : Sings u (.m i) f) (j) :
    Sings u (.m i) (fun s a => s.strip i j (f s a)) :=
  (hf.sub (hf.cap j)).divide (Room.normal_stray i j)
    (fun s _ => s.cap_sub _ _ _)

theorem strips (hf : Sings u (.m i) f) (j) :
    Sings u (.m i) (fun s a => s.strips i (f s a) j) := by
  fin_cases j
  · exact hf.strip _
  · exact (hf.cap 0).strip _

theorem hoist (hf : Sings u (.m i) f) (e : d.Edge k) (j : d.Part)
    (hi : d.hit e j = i) :
    Sings u (.w e) (fun s a => s.hoist e j (f s a)) := by
  subst i
  have h (b) := ((hf.strips b).pad (.slitBack e j rfl (cross j).g) (.slit e j rfl)).normal_coord
    (reading_offset e j (cross j).h b) (fun s _ _ => s.offset_zero ..)
  unfold Room.hoist
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

end Sings
omit [ElemTheory] [ArcTheory] in
/-- Single profile trial. -/
def solo (a : Pad d k) : Bench d k :=
  .plain (fun s => {f : s.Sheaf a // s.Good a f})
    (fun _ f g h => h.1 = f.1 + g.1) (fun _ f r => Price r f.1)

omit [ElemTheory] in
theorem singsSolo (a : Pad d k) : Sings (solo a) a (fun _ f => f.1) :=
  Bench.test (fun _ f => f.2) (fun _ _ _ _ h => h) (fun _ _ _ h => h)

variable [Zoom]
namespace Room

omit [ElemTheory] [ArcTheory] in
theorem hol_stray (s : Room d k) (p : s.P) (i j) (z : X3 × Y2) :
    HolAt (fun x => (s.stray p i j x : KC)) z := by
  let L : X3 × Y2 →ₗ[K] KC := ((normal_stray i j).linear s p).mk' _
  exact HolAt.id.linear L

omit [ElemTheory] in
theorem dif_stray (s : Room d k) (p : s.P) (i j) (z v : X3 × Y2) :
    difZ (fun x => (s.stray p i j x : KC)) z v = s.stray p i j v := by
  let L : X3 × Y2 →ₗ[K] KC := ((normal_stray i j).linear s p).mk' _
  show difZ (fun x => L x) z v = L v
  rw [HolAt.id.difZ_linear, difZ_id]

theorem strips_diag [GenericTheory] [IntegrationTheory]
    (s : Room d k) (i) (f : s.Leg)
    (hf : s.Good (.m i) f)
    (h : s.Blank i f)
    (p : s.P) (x : X3) (b : Fin 2) :
    s.strips i f b p (s.spine i p x) = 0 := by
  have van (x) : f p (s.spine i p x) = 0 := congrFun (congrFun (h none) p) x
  have dh : difZ (f p) (s.spine i p x) (Axis.my b) = 0 :=
    congrFun (congrFun (h (some b)) p) x
  have reg (j) : HolAt (s.strips i f j p) (s.spine i p x) :=
    (((singsSolo (.m i)).strips j).good s ⟨f, hf⟩).hol p _
  rw [← funext (s.strips_mul i (f := f) p van)] at dh
  rw [((s.hol_stray ..).mul (reg 0)).difZ_add ((s.hol_stray ..).mul (reg 1)),
    (s.hol_stray ..).difZ_mul (reg 0), (s.hol_stray ..).difZ_mul (reg 1),
    dif_stray, dif_stray] at dh
  fin_cases b <;> simpa using dh

variable (s : Room d k) (e : d.Edge k) (j : d.Part)

omit [ArcTheory] in
theorem rise_slit (g : Duo d) (away : g.1.1 ≠ j ∧ g.1.2 ≠ j)
    (f : s.Leg) (p z) :
    s.rise e j g f p (s.slit p e j z) = f p z := by
  unfold rise
  rw [s.pad_at, s.readback_slit p e j g away, slit_self]
  rw [s.readback_slit p e j g away, slit_self]

omit [ArcTheory] in
theorem hoist_slit (f : s.Leg) (h : s.Blank (d.hit e j) f) (p z) :
    s.hoist e j f p (s.slit p e j z) = f p z := by
  have van x := congrFun (congrFun (h none) p) x
  unfold hoist offset
  simp only [Fin.sum_univ_two, s.readback_slit p e j _ (cross j).awayH, slit_self,
    s.rise_slit e j _ (cross j).awayG]
  exact s.strips_mul _ p van z

theorem hoist_slit_ne [GenericTheory] [IntegrationTheory] (f : s.Leg)
    (hf : s.Good (.m (d.hit e j)) f)
    (h : s.Blank (d.hit e j) f) (p z) {l} (hne : j ≠ l) :
    s.hoist e j f p (s.slit p e l z) = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases (cross j).sep l with t | t
  · apply mul_eq_zero_of_right
    unfold rise pad
    apply mul_eq_zero_of_right
    simp only [s.readback_slit p e l _ t, s.slit_ne p e hne]
    exact s.strips_diag _ _ hf h p z.1 b
  · rw [offset, s.readback_slit p e l _ t, s.slit_ne p e hne, stray]
    simp

end Room

end

/-! ## Low jet extension and projection -/

namespace Room
variable [Zoom] (s : Room d k) (i : d.Leg k)

/-- Compact extension (constant normal factor). -/
def spread (f : s.Base) : s.Leg :=
  s.pad (a := .m i) (b := .x) (fun _ => Prod.fst) (s.spine i) f

/-- Extend into a chosen low coefficient. -/
def fork : Jet → s.Base → s.Leg
  | none, f => s.spread i f
  | some j, f => fun p z => s.stray p i j z * s.spread i f p z

/-- Extend all low data. -/
def low (f : s.Leg) : s.Leg :=
  fun p z => ∑ j, s.fork i j (s.pick i j f) p z

/-- High-jet projection. -/
def high (f : s.Leg) : s.Leg :=
  f - s.low i f

/-- Joint column. -/
def sail (e : d.Edge k) (g : Duo d) (f : s.Base) : s.Weave :=
  s.pad (a := .w e) (b := .x) (fun p => s.readback p e g) (s.diag (.w e)) f

/-- With optional normal factor. -/
def flag (e : d.Edge k) (g : Duo d) : Option (d.Part × Fin 2) → s.Base → s.Weave
  | none, f => s.sail e g f
  | some (j, b), f => fun p y => s.offset p e j g b y * s.sail e g f p y

end Room

section
variable [ArcTheory] [ElemTheory]

namespace Sings
variable {u : Bench d k}

theorem spread {f} (hf : Sings u .x f) (i : d.Leg k) :
    Sings u (.m i) (fun s a => s.spread i (f s a)) :=
  hf.pad (Scans.mx i).toX .diagonal

theorem fork {f} (hf : Sings u .x f) (i : d.Leg k) (j) :
    Sings u (.m i) (fun s a => s.fork i j (f s a)) := by
  cases j with
  | none => exact hf.spread i
  | some j =>
    exact (hf.spread i).normal_coord (Room.reading_stray i j)
      (fun s _ _ => s.stray_zero ..)

theorem low {i f} (hf : Sings u (.m i) f) :
    Sings u (.m i) (fun s a => s.low i (f s a)) :=
  sum (u := u) (a := .m i) Finset.univ (fun j => fun s a => s.fork i j (s.pick i j (f s a)))
    (fun _ _ => (hf.pick _).fork i _)

theorem high {i f} (hf : Sings u (.m i) f) :
    Sings u (.m i) (fun s a => s.high i (f s a)) :=
  hf.sub hf.low

theorem flag {f} (hf : Sings u .x f) (e : d.Edge k) (g t) :
    Sings u (.w e) (fun s a => s.flag e g t (f s a)) := by
  have h := hf.pad (Scans.readback e g).toX .diagonal
  cases t with
  | none => exact h
  | some t =>
    exact h.normal_coord (reading_offset e t.1 g t.2)
      (fun s _ _ => s.offset_zero ..)

end Sings

omit [ArcTheory] [ElemTheory] in
theorem Sings.joint_test {u : Bench d k} {f : Booklet u a} (h : Sings u a f)
    [Zoom] (s : Room d k) (i j m : u.trial s) (t : u.joint s i j m) :
    f s m = f s i + f s j :=
  h.joint s t

namespace Room
open Filter
variable [Zoom] (s : Room d k) (i : d.Leg k)

theorem spread_near (f : s.Base) (p x) :
    s.spread i f p =ᶠ[nhdsZ (s.spine i p x)] fun z => f p z.1 :=
  s.pad_near (a := .m i) (b := .x) _ _ _
    (HolAt.id.linear ((((Carrier.diagonal (a := .m i)).comp (Scans.mx i).toX).linear s p).mk' _))
    rfl

theorem spread_at (f : s.Base) (p x) :
    s.spread i f p (s.spine i p x) = f p x :=
  eq_of_eventuallyEq_nhdsZ (s.spread_near i f p x)

theorem sail_near (e : d.Edge k) (g) (f : s.Base) (p x) :
    s.sail e g f p =ᶠ[nhdsZ ((s.z p).hit e x)] fun y => f p (s.readback p e g y) :=
  let h := Carrier.diagonal (a := .w e) |>.comp (Scans.readback e g).toX
  s.pad_near (a := .w e) (b := .x) _ _ _
    (HolAt.id.linear ((h.linear s p).mk' _)) (h.diag s p x)

variable {s i}

namespace Good

theorem pick {f} (h : s.Good (.m i) f) (j) :
    s.Good .x (s.pick i j f) :=
  ((singsSolo _).pick j).good s ⟨_, h⟩

theorem fork {f} (h : s.Good .x f) (j) :
    s.Good (.m i) (s.fork i j f) :=
  ((singsSolo _).fork i j).good s ⟨_, h⟩

theorem low {f} (h : s.Good (.m i) f) : s.Good (.m i) (s.low i f) :=
  ((singsSolo _).low).good s ⟨_, h⟩

theorem high {f} (h : s.Good (.m i) f) : s.Good (.m i) (s.high i f) :=
  ((singsSolo _).high).good s ⟨_, h⟩

end Good

variable (i)

theorem dif_spread {f : s.Base} (h : s.Good .x f) (p x v) :
    difZ (s.spread i f p) (s.spine i p x) v = difZ (f p) x v.1 := by
  have hx : HolAt (f p) (s.spine i p x).1 := h.hol p _
  rw [difZ_congr (s.spread_near i f p x), hx.difZ_comp HolAt.id.fst,
    HolAt.id.difZ_fst, difZ_id]
  rfl

theorem pick_fork {f : s.Base} (h : s.Good .x f) (j k p x) :
    s.pick i j (s.fork i k f) p x = if j = k then f p x else 0 := by
  have hol : HolAt (s.spread i f p) (s.spine i p x) := (h.fork (i := i) none).hol _ _
  cases j <;> cases k <;> simp only [pick, fork]
  · simp [s.spread_at]
  · simp
  · rw [dif_spread _ h]
    simp [Axis.my]
  · rw [(s.hol_stray ..).difZ_mul hol, dif_stray]
    rename_i j k
    by_cases e : j = k <;> simp [s.spread_at, e, Ne.symm]

variable {i}

omit [ElemTheory] in
theorem pick_sub {f g} (h : s.Good (.m i) f) (k : s.Good (.m i) g) (j) :
    s.pick i j (f - g) = s.pick i j f - s.pick i j g := by
  funext p x
  cases j
  · rfl
  · exact (h.hol ..).difZ_sub (k.hol ..) _

omit [ElemTheory] in
theorem pick_sum {ι : Type} (t : Finset ι) (f : ι → s.Leg)
    (h : ∀ k, s.Good (.m i) (f k)) (j p x) :
    s.pick i j (fun p z => ∑ k ∈ t, f k p z) p x = ∑ k ∈ t, s.pick i j (f k) p x := by
  cases j
  · rfl
  · exact HolAt.difZ_sum (fun k _ => (h k).hol ..) _

theorem pick_low {f} (h : s.Good (.m i) f) (j) : s.pick i j (s.low i f) = s.pick i j f := by
  funext p x
  unfold low
  rw [pick_sum _ (fun k => s.fork i k (s.pick i k f)) (fun _ => (h.pick _).fork _)]
  simp [pick_fork i (h.pick _)]

theorem blank_high {f} (h : s.Good (.m i) f) : s.Blank i (s.high i f) :=
  fun j => by rw [high, pick_sub h h.low, pick_low h, sub_self]

omit [ElemTheory] [ArcTheory] in
theorem fork_zero (s : Room d k) (i j) : s.fork i j 0 = 0 := by
  funext p z
  cases j <;> simp [fork, spread, pad]

omit [ElemTheory] [ArcTheory] in
theorem Blank.high_eq {f} (h : s.Blank i f) : s.high i f = f := by
  funext p z
  unfold Blank at h
  simp [Room.high, low, h, fork_zero]

omit [ElemTheory] in
theorem pick_mul (c : s.P → KC) {f} (h : s.Good (.m i) f) (j p x) :
    s.pick i j (fun p z => c p * f p z) p x = c p * s.pick i j f p x := by
  cases j
  · rfl
  · simp only [pick]
    have hol : HolAt (fun z : X3 × Y2 => f p z) (s.spine i p x) := h.hol ..
    rw [(HolAt.const _).difZ_mul hol]; simp

omit [ElemTheory] [ArcTheory] in
theorem fork_mul (i) (c : s.P → KC) (f : s.Base) (j p z) :
    s.fork i j (fun p x => c p * f p x) p z = c p * s.fork i j f p z := by
  cases j <;> simp only [fork, spread, pad] <;> ring

omit [ElemTheory] in
theorem high_mul (c : s.P → KC) {f} (h : s.Good (.m i) f) (p z) :
    s.high i (fun p z => c p * f p z) p z = c p * s.high i f p z := by
  have eq (j) : s.pick i j (fun p z => c p * f p z) =
      fun p x => c p * s.pick i j f p x :=
    funext fun p => funext fun x => pick_mul c h j p x
  simp only [high, low, eq, Pi.sub_apply, fork_mul, mul_sub, Finset.mul_sum]

theorem pick_add {f g} (h : s.Good (.m i) f) (k : s.Good (.m i) g) (j) :
    s.pick i j (f + g) = s.pick i j f + s.pick i j g :=
  ((singsSolo _).pick j).joint_test s ⟨_, h⟩ ⟨_, k⟩ ⟨_, h.add k⟩ rfl

theorem high_add {f g} (h : s.Good (.m i) f) (k : s.Good (.m i) g) :
    s.high i (f + g) = s.high i f + s.high i g :=
  ((singsSolo _).high).joint_test s ⟨_, h⟩ ⟨_, k⟩ ⟨_, h.add k⟩ rfl

theorem pick_zero (s : Room d k) (i j) : s.pick i j 0 = 0 := by
  simpa using (pick_add (s := s) (i := i) .zero .zero j).symm

theorem high_zero (s : Room d k) (i) : s.high i 0 = 0 := by
  simpa using (high_add (s := s) (i := i) .zero .zero).symm

end Room

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Rows
