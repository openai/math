module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shed.Actual
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Host.Loft
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Generic

/-! Notation for the Era results -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)
open Filter _root_.Topology
open scoped Ac

abbrev singer (d : Place.Actual B p) : Vocalist B.rates p d.R.C :=
  ⟨d.tuner,d.geo,d.choir,d.outpost.rep,d.vocal⟩

abbrev ground (d : Place.Actual B p) (g : Terrain l y) := Shed.actual (singer d) g

abbrev FCut (d : Place.Actual B p) (L : Lab B.K) :=
  Sb (d.outpost.rep.fiber.wire L)

abbrev Plate (d : Place.Actual B p) (L : Lab B.K) (e : ℝ) :=
  Sb (win e (d.outpost.rep.wire L))

section
variable (x : Host l y) {L : Lab B.K}

abbrev YearCut (L : Lab B.K) := t.DCut x.1.a x.2 L
abbrev YearOn (q : t.YearCut x L) := t.OpenCut _ _ q

abbrev YearPlate (L : Lab B.K) (e : ℝ) := t.Act x.1.a x.2 L e

abbrev combine (k : x.Above → FCut d L) : t.YearCut x L :=
  (t.scene _ _).double.genStitch k

abbrev tile {e} (k : x.Above → Plate d L e) : t.YearPlate x L e :=
  (t.scene _ _).double.stitch k

abbrev pave {e} (k : x.2.J → Plate d L e) : t.EndWin x.1.a x.2 L e :=
  (t.scene _ _).single.stitch k

abbrev washYear {t : Timbral d} (h : t.Valid) (z : x.Ends)
    {e : ℝ} (he : 0 < e) (p : t.YearPlate x L e) :=
  rinse _ _ h z he p

def Replays {m : Cabin} (j : m.Reindex x.2) {e}
    (p : t.YearPlate x L e) (q : t.YearPlate (x.1,m) L e) : Prop :=
  ∀ k, p = t.tile _ k → q = t.tile _ (fun i => k (j i.1,i.2))

def ReplaysFG {m : Cabin} (j : m.Reindex x.2)
    (p : t.YearCut x L) (q : t.YearCut (x.1,m) L) : Prop :=
  ∀ e, 1 ≤ e → t.Replays x j (genRed e p) (genRed e q)

end

variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)
variable (z : I → Badge → ℕ) (A : Badges)

abbrev stock := fun i => t.shed (x i)
abbrev cap := Shed.cap B.gears (t.stock x) z A
abbrev Sky (r : ℝ) := Shed.Sky B.gears (t.stock x) z A U r
abbrev Auth (r : ℝ) := Shed.Auth B.gears (t.stock x) z A U r

abbrev FAuth (d : Place.Actual B p) (U : UFrame I) (g : I → Terrain l y)
    (z : I → Badge → ℕ) (A : Badges) (r : ℝ) :=
  Shed.Auth B.gears (fun i => ground d (g i)) z A U r

abbrev loc (B : Backdrop) (S : FieldSetup F) (z : I → Badge → ℕ) (A : Badges) (i : I) :=
  address S B.rates (A.withZoom (z i))
