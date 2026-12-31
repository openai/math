module
public import OAI.NumberTheory.Langlands.Kiln
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Porch.Fare

/-!
# EP packet certificates

These are the low outputs of matching, still in the EP air.

* `Vitrified` says charges secured on each side independently.
* `Ceramic` is the gear certificate. Only needs term gear matching.
* `Porcelain` adds on the charged window certificate. Needs term price matching.

Wrappers for rim formulas (also D formulas not needing EP matching).
No receipt recipes on the actual side are yet restricted to a *packet*
occurring in matched experiments. This makes the dependencies for
later tests very economical.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac
variable {I D ι : Type} {M : Machine I}

/-- Fees to compare in EP. Covers any lit fees (under heading validity). -/
structure Glint (s : Station I) (h : Heading D ι) (x : Sheet M.N D) : Prop
    extends Valuable s h x where
  op : s.Open x.box.use

namespace Office

open ArithmeticShtukas
open Filter
open scoped _root_.Topology
variable [Serre.Available.{0}]

/-- Absolute width of slip-signed cuts: they contain the foot for
a fixed depth, up to negligible error in marker units. -/
def Roasty (o : Office M D) (s : Station I) :=
  ∀ d, ∃ n : ℕ, ∀ (b : Bool) {x A μ}, Mark s x A μ →
    ∀ {r}, Auth s A r →
    Tendsto (fun i => (o.ink i).crack n
      ((o.duo.cut d b).signed i (A i) (r i)) / s.unit μ i) s.U.f (𝓝 0)

/-- Charges secured. -/
structure Lacquer (o : Office M D) (e : Edict M D ι) : Prop where
  roasty : o.Roasty e.st
  valuable {x : Sheet M.N D} : Lit e.st e.head x → Valuable e.st e.head x
  stout {x} : Valuable e.st e.head x → o.Stout e.st x

lemma Lacquer.glint {o : Office M D} {e : Edict M D ι}
    (w : o.Lacquer e) {x : Sheet M.N D} (h : Lit e.st e.head x) :
    Glint e.st e.head x :=
  ⟨w.valuable h, let ⟨_,q⟩ := h.1; q.regular⟩


/-- A reader giving the credited charge in the unlimited air. -/
structure Retail (o : Office M D) (e : Edict M D ι) (r : Reader M D) where
  cabinet : AF r.heart.C (ridge e.st.U o.ink).plan.cat
  fare : Porch.Fare cabinet
  priceTag (x) (hx : Valuable e.st e.head x) :
    Sq (o.land e.st x) (cabinet (r.obj x))
  rim {x} (hx) (b) :
    (priceTag x hx).rim b = ridge.sub e.st.U o.ink (o.room x b)
  square {x y} (hx hy) (f) : (o.lease e.st).pass false x y f →
    (priceTag x hx).Square (priceTag y hy) (o.ridgeMap e.st x y f)
      (cabinet.map (r.map x y f))

end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

namespace Trail
variable (c : a.Trail)

/-- Annual D glaze at air level. -/
abbrev coatD (d : Option D) (b : Bool) (p : Batch a.engine.N) : Sb (c.kiln p) :=
  c.furnace.shard fun i => c.glazeD d b i (p i)

/-- Annual A glaze at air level. -/
abbrev coatA (d : Option D) (b : Bool) (p : Batch a.engine.N) : Sb (c.kiln p) :=
  c.furnace.shard fun i => c.glazeA d b i (p i)

end Trail

variable (a)

/-- On both the D and actual sides, charges are secured. -/
structure Vitrified : Prop extends a.office.Lacquer a.old where
  right (c : a.Trail) : c.office.Lacquer c.edict

/-- **Gear matching** through gear rims. -/
structure Ceramic : Prop where
  gear (c : a.Trail) {x p} : Swarm a.old.st x p →
    ∀ b, (c.heartwood p).rim b = c.coatA none b p

/-- **Charge matching** through rims for credited charges. -/
structure Porcelain : Prop extends a.Vitrified, a.Ceramic where
  retail (c : a.Trail) : Nonempty (c.office.Retail c.edict c.reader)
  charge (c : a.Trail) {x} : Glint a.old.st a.old.head x →
    ∀ b, (c.mulberry x).rim b = c.coatA (some x.tag.yaw) b x.box

variable {a}

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma paint_extreme {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
    {X Y : C} {X' : D} (w : Wash X X') (q : Sq X Y) (b : Bool) :
    (w.chart q).rim b = w (q.pull (if b then ⊥ else ⊤)) := by
  cases b
  · simpa [Sq.rim] using (w.paints q).hi.symm
  · simpa [Sq.rim] using (w.paints q).lo.symm

lemma Trail.gearD (c : a.Trail) (p : Batch a.engine.N) (b : Bool) :
    (c.heartwood p).rim b = c.coatD none b p := by
  let t := fun i => c.ash i (p i)
  let w := fun i => (c.foam i).wash (a.j.level i) (t i).X
  let q := fun i => (w i).chart (t i).chartD
  refine (c.furnace.iris_rim q b).trans ?_
  exact c.furnace.shard_ae (.of_forall fun i => paint_extreme (w i) (t i).chartD b)

lemma Vitrified.chargeD (v : a.Vitrified) (c : a.Trail) {x}
    (h : Valuable a.old.st a.old.head x) (b : Bool) :
    (c.mulberry x).rim b = c.coatD (some x.tag.yaw) b x.box := by
  have rim := (v.stout h).rim a.kiosk.store c.firing b (v.stout h).auth
  refine rim.trans ?_
  refine congrArg _ (funext fun i => ?_)
  let z := (a.kiosk.sleeve x).base i
  let x' := c.ash i (x.box i)
  let t := (a.office.rate x b).claim (Office.forms _ x.box) i
  change (c.firing.film i).wash z.wire (z.q.pull t) =
    (c.foam i).wash (a.j.level i) x'.X (x'.chartD.pull t)
  exact congrArg₂ (fun (w : Wash _ _) (q : Sq _ _) => w (q.pull t))
    (show (c.firing.film i).wash z.wire = (c.foam i).wash (a.j.level i) x'.X from rfl)
    (show z.q = x'.chartD from rfl)

lemma Trail.fare (c : a.Trail) : Porch.Fare c.displayCase :=
  Porch.Fare.incl

/-- Highs are still below gear-high and lows still above gear-low. -/
lemma Vitrified.between (v : a.Vitrified) (c : a.Trail) {x}
    (h : Valuable a.old.st a.old.head x) (b : Bool) :
    (c.heartwood x.box).lo ≤ (c.mulberry x).rim b ∧
    (c.mulberry x).rim b ≤ (c.heartwood x.box).hi := by
  change (c.heartwood x.box).rim true ≤ _ ∧ _ ≤ (c.heartwood x.box).rim false
  rw [c.gearD, c.gearD, v.chargeD c h]
  constructor
  · apply Bulk.shard_mono
    exact Eventually.of_forall fun i => (c.ash i _).feeD_mono bot_le
  · apply Bulk.shard_mono
    exact Eventually.of_forall fun i => (c.ash i _).feeD_mono le_top

/-- Common clearance modulus in the EP air. -/
abbrev Trail.scraps (c : a.Trail) (p : Batch a.engine.N) : Sb (c.kiln p) :=
  c.furnace.shard fun i => (c.ash i (p i)).ash

/-- On a swarm, the clearance modulus is exactly gear-low. -/
lemma Ceramic.scraps_eq (v : a.Ceramic) (c : a.Trail) {x p}
    (h : Swarm a.old.st x p) :
    c.scraps p = (c.heartwood p).lo := by
  calc
    _ = c.coatD none true p ⊔ c.coatA none true p :=
      c.furnace.shard_sup (fun i => (c.ash i (p i)).lowD) (fun i => (c.ash i (p i)).lowA)
    _ = (c.heartwood p).rim true := by
      rw [← c.gearD, ← v.gear c h, sup_idem]
    _ = _ := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
