module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Ash

/-!
# Dusk, the packet solve problem and its responses

The input is the field after establishment of the outgoing channels (`Ash`),
with admissibility premises (`Dusk`). The low-level solver gives a sweep
for each layout and provisional glider book; one sweep simultaneously
contains the responses from all launches. Its laws are in `License`.

* Algebraic and analytic conditions for a walk (path of launches):
  solve on the series ledger, tape control and spectral bounds;
  and more precise fields on the central region (a clean sheet).
* Tested residue on gliding and outlet slots.
* Estimate for the full residue from *assembled*, not individual,
  tail and knot estimates.
* Rigidity across layout reloads for the determinant probe.

The solution of the resulting steering problem is separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]
/-- Cosmological constant after rescaling to pocket units. -/
abbrev Pict.House.lamP (b : Pict.House) : K := b.h.ann.pocketUnit ^ 2 * b.h.lam

namespace Wave
open Pict Fees
variable (b : House) (u : Fan.Ash b.active) (f : Gateway)

structure Dusk : Prop where
  lawful : b.Lawful
  lamPocket_price : Price 0 b.lamP
  ash : u.Good b.c b.ga
  storm : b.Storm b.goal 0.58 30 .entered u.wind

structure Compatible : Prop where
  chance : f.c = b.c
  outside : f.outside = u.choir

abbrev op := lin f (b.lamP : KC)

abbrev Artist := Token f.c
abbrev RowID := Index f.c b.blank.Stamp

/-- Controller slots are θ and the control parameter, in that order. -/
abbrev Keys := Key (Fin 2)

def pack (ctrl θ : K) (a : Sky) : Keys :=
  key ![θ, ctrl] a

abbrev ctrl (k : Keys) := pass k 1
abbrev headKey (k : Keys) := pass k 0

@[ext]
structure Sweep where
  slate : Slate (b.frame .emit) b.blank (Artist f) (Fin 2)
  run : Rail f → RowID b f → K → Sky → MF
  sheet : Rail f → Sheet f b.blank.Stamp

namespace Sweep

variable {b f} (w : Sweep b f)

def y (a : Rail.Path f) : Panel b.blank (Artist f) (Fin 2) :=
  fun d k => w.run (a (ctrl k)) d (headKey k) (Pict.sky k)

abbrev stack (a : Rail.Path f) : Panel b.blank (Artist f) (Fin 2) :=
  w.slate.base + w.y a

def r (a : Rail.Path f) (t : K) : Cyl → KM := fun z =>
  Pouch.pullDen f.c.b (w.slate.R (w.y a) (pack t z.1 (Spool.sky z))) (mid z.2.2)

abbrev Earn (j : Rail f) (p : ℝ) := (w.sheet j).Earn b.blank.cap p
abbrev Score := Keys × K4 → KC

def slice (F : Score) (t : K) : Road.Song :=
  fun z => F (pack t z.1 z.2.1, z.2.2)

variable (f) in
structure Air (n : ℕ) (F : Score) : Prop where
  sings (t) : f.road.Sings n (slice F t)
  dorm (t) : f.road.Extra (fun ℓ _ x => f.road.Dorm ℓ (x 2)) (slice F t)
  off {x} : x ∈ f.c.window → x ∉ f.c.box → ∀ t a θ θ',
    F (pack t θ a, f.c.b.pocketChart x) = F (pack t θ' a, f.c.b.pocketChart x)
  back (t θ) : f.c.Back fun z => F (pack t θ z.1, z.2)
  ctrl (t θ a X) : Hol (fun r => F (pack r θ a, X)) (disc 0 t)
  theta (t θ a X) : Hol (fun r => F (pack t r a, X)) (disc 0 θ)

abbrev face (a : Rail.Path f) (d : RowID b f) (i j : Fin 4) : Score :=
  fun z => w.stack a d z.1 z.2 i j

variable (q : Glider.Book f) (a : Rail.Path f)

abbrev tails (j : Rail f) := (w.sheet j).tails b.blank.cap
abbrev knots (j : Rail f) := (w.sheet j).knots b.blank.cap

structure Printed (j : Rail f) : Prop where
  ready : (w.sheet j).Ready b.blank.cap (b.lamP : KC) q j
  paid : (w.sheet j).Paid b.blank.cap b.z.year b.blank.txn
  conj (h i n) : w.knots j h i (-n) = star (w.knots j h i n)

structure WalkRow (d : RowID b f) : Prop where
  air (i j) : Air f (payload d) (w.face a d i j)
  rear {x} : x ∈ f.c.window → 1.15 * f.c.emit.width ≤ x 2 → ∀ t θ θ' v,
    w.stack a d (pack t θ v) (f.c.b.pocketChart x) =
      w.stack a d (pack t θ' v) (f.c.b.pocketChart x)
  y {x v} : f.c.place v x ∈ f.bench → ∀ t θ,
    Pouch.pull f.c.b (w.y a d (pack t θ v)) x =
      (w.sheet (a t)).y d (Spool.eval f.c θ v x)
  bg {x v} : f.c.place v x ∈ f.bench → ∀ t θ,
    Pouch.pull f.c.b (w.slate.base d (pack t θ v)) x =
      (w.sheet (a t)).bg d (Spool.eval f.c θ v x)
  knot (t) : Hol (fun s => (w.sheet (a s)).knot d) (disc 0 t)
  tail (t) : Hol (fun s => (w.sheet (a s)).tail d) (disc 0 t)
  lift_knot : Lifts fun z : K × _ × _ × _ × _ =>
    (w.sheet (a z.1)).knot d z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  lift_tail : Lifts fun z : K × _ × _ => (w.sheet (a z.1)).tail d z.2.1 z.2.2

abbrev tax (f : Gateway) := f.c.f * ADS.c 197

structure Walk : Prop where
  inc : w.slate.Increment (w.y a)
  row {d} : d.size ≤ b.blank.cap → w.WalkRow a d
  earn {p} : 0 ≤ p → p ≤ 42 * b.u → (∀ t, w.Earn (a t) p) →
    ∀ k, Raw.PriceOn b.roi (p - tax f) (w.slate.R (w.y a) k)
  test_pin (t j) {p} : p ∈ f.bench →
    let ℓ : f.register.Label := .primary j 1
    Glider.lightTest (f.road.band ℓ (w.r a t) p) =
      Glider.lightTest (q.mark false ℓ (w.tails (a t) j) p)
  test_note (t i n) {p} : p ∈ f.bench →
    n ≠ 0 → let ℓ : f.register.Label := .note i n
    f.road.Tickets ℓ →
    (ED.gauge f.c false p).test
      (f.road.band ℓ (w.r a t) p -
        ∑ h, ED.echo f.road ℓ h (w.knots (a t) h i n) p) = 0

structure Valid : Prop where
  dusk : Dusk b u
  compat : Compatible b u f
  won : f.Won
  prepped : Prepped f (b.lamP : KC) q
  calendar : Fees.Calendar f.c b.z.year
  plan : b.Plan .emit (fun k => u.wind.metric (Pict.sky k)) w.slate
  cost : w.slate.cost = bill b.z.year b.blank.txn
  base (d t t' θ v) : w.slate.base d (pack t θ v) = w.slate.base d (pack t' θ v)
  tape {d F} : d.size ≤ b.blank.cap → w.slate.tape d F → Air f (payload d) (F ())
  walk {a : Rail.Path f} : Rail.Ready a → w.Walk q a
  printed {j} : j.Funded → w.Printed q j

end Sweep

/-- A family of sweep solvers. -/
abbrev Supply := (f : Gateway) → Glider.Book f → Sweep b f

structure License (L : Supply b) : Prop where
  dusk : Dusk b u
  valid {f : Gateway} {q} :
    Compatible b u f → f.Won → q.OK (op b f) → (L f q).Valid u q
  accord {f : Gateway} {g e q q' j j'} :
    (L f q).Valid u q → (L (f.reload g e) q').Valid u q' →
    j.Funded → j'.Funded →
    (∀ l, (f.token l).det → j.shoot l = j'.shoot l) →
    ((L f q).sheet j).AccordDet b.blank.cap ((L (f.reload g e) q').sheet j')

/-! ## Joint regularity of assembled tails and knots -/

namespace Sweep

variable {b f} {w : Sweep b f} {q : Glider.Book f} {a : Rail.Path f}

theorem Walk.tails (h : w.Walk q a) (t) : Hol (fun s => w.tails (a s)) (disc 0 t) := by
  simp only [Sheet.tails, hol_pi_iff, Finset.sum_apply]
  intro i j
  apply Hol.sum
  intro d hd
  have e := (h.row (MI.mem_cap.mp hd)).tail t
  simp only [hol_pi_iff] at e
  exact e i j

theorem Walk.knots (h : w.Walk q a) (t) : Hol (fun s => w.knots (a s)) (disc 0 t) := by
  simp only [Sheet.knots, hol_pi_iff, Finset.sum_apply]
  intro i j k l m
  apply Hol.sum
  intro d hd
  have e := (h.row (MI.mem_cap.mp hd)).knot t
  simp only [hol_pi_iff] at e
  exact e i j k l m

theorem Walk.lift_tails (h : w.Walk q a) :
    Lifts fun z : _ × _ × _ => w.tails (a z.1) z.2.1 z.2.2 := by
  simp only [Sheet.tails, Finset.sum_apply]
  exact LiftsOn.sum fun _ hd => (h.row (MI.mem_cap.mp hd)).lift_tail

theorem Walk.lift_knots (h : w.Walk q a) :
    Lifts fun z : _ × _ × _ × _ × _ =>
      w.knots (a z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  simp only [Sheet.knots, Finset.sum_apply]
  exact LiftsOn.sum fun _ hd => (h.row (MI.mem_cap.mp hd)).lift_knot

end Sweep

omit [Request] [Design] [Forecast] in
theorem unpack (k : Keys) : pack (ctrl k) (headKey k) (Pict.sky k) = k := by
  apply funext; rintro (i | i)
  · rfl
  · fin_cases i <;> rfl

variable {b f} (w : Sweep b f)

theorem Sweep.y_pack (a : Rail.Path f) (d t θ v) :
    w.y a d (pack t θ v) = w.run (a t) d θ v := rfl

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
