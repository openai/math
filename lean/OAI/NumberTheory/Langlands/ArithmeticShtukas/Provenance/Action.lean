module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen

/-!
# What it means to move sections, on behalf of coefficient motions

A correspondence (per source component) specifies how coefficients
move. It suffices to know a rule for when a fraction of entries
represents the moved multiplier, with respect to the motion in that
correspondence. Spectators: global wires. Denominator acts on spectator.

This specifies moving sections (arrows on section categories). One
needn't know how lenses, shifts, etc., are constructed or sound.

Repackaging of `Projector.Emits`.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications _root_.CategoryTheory Filter DG PIT Emission

variable {K : Ac.{0}} [Tensor K] {I J : Type}

/-- Rule for when some target entries (denominator, numerator)
represent the image of a source entry. This is at one source year:
target years viewed as an indexed family. -/
abbrev Correspondence (z : Rod K Grade) (w : J → Rod K Grade) :=
  ∀ (c d : Atom K Grade), z.entry c d →
    (∀ j, (w j).peg c) → (∀ j, (w j).entry c d) → Prop

/-- For a move from seed inventory to seed inventory. -/
abbrev Correspondences (x : Lot K I) (y : Lot K J) :=
  ∀ i, Correspondence (x.rod i) y.rod

variable {x : Lot K I} {y : Lot K J}
variable (b : x.U.Branch y.U) (W : Correspondences x y)

/-- Raw arrow fraction representing moved multiplier according to `W`. -/
structure Dispatch {c d} (f : x.Arrow c d) where
  peg : y.Peg (rep b.base c)
  legal : y.hedge.Legal (y.pure peg)
  num : y.Arrow (rep b.base c) (rep b.base d)
  matchesEntry : ∀ᶠ i in x.U.f, W i (c.atom i) (d.atom i) (f.shoot i)
    (b.slice (fun i j => (y.rod j).peg (c.atom i)) peg i)
    (b.slice (fun i j => (y.rod j).entry (c.atom i) (d.atom i)) num.shoot i)

variable {b W} in
abbrev Dispatch.den {c d} {f : x.Arrow c d} (g : Dispatch b W f) :
    y.Arrow (rep b.base c) (rep b.base c) :=
  ⟨_,g.legal⟩

/-- Raw move has all outputs. -/
structure Enables : Prop where
  grown (c : x.core.V) : y.hedge.Grown (y.grain (rep b.base c.val))
  supply (c d : x.core.V) (f : x.Arrow c.val d.val) : Nonempty (Dispatch b W f)

variable {b W}
abbrev Enables.toSeed (e : Enables b W) (c : x.core.V) : y.core.V :=
  ⟨_,e.grown c⟩

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C : Type*} [Category* C]

abbrev horiz (X : (x.core.seeds eff).Rep C)
    (c d : x.core.V) (f : x.Arrow c.val d.val) (a : D) :
    X.obj (c,a) ⟶ X.obj (d,a) :=
  X.map (.horizontal (G := x.core.graph) (H := relief eff) (x := c) (y := d) f a)

abbrev vert (X : (x.core.seeds eff).Rep C)
    (c : x.core.V) {a a' : D} (r : (relief eff).edge a a') :
    X.obj (c,a) ⟶ X.obj (c,a') :=
  X.map (.vertical (G := x.core.graph) (H := relief eff) c r)

/-- Identifying moved seeds. -/
structure Relays (e : Enables b W)
    (X : (x.core.seeds eff).Rep C) (Y : (y.core.seeds eff).Rep C) where
  iso (c : x.core.V) (a : D) : X.obj (c,a) ≅ Y.obj (e.toSeed c,a)
  horizontal (c d : x.core.V) (f : x.Arrow c.val d.val) (g : Dispatch b W f) (a : D) :
    let den := horiz Y (e.toSeed c) (e.toSeed c) g.den a
    IsIso den ∧
      den ≫ (iso c a).inv ≫ horiz X c d f a ≫ (iso d a).hom =
        horiz Y (e.toSeed c) (e.toSeed d) g.num a
  vertical (c : x.core.V) {a a' : D} (r : (relief eff).edge a a') :
    (iso c a).inv ≫ vert X c r ≫ (iso c a').hom = vert Y (e.toSeed c) r

variable (b W)
variable {ι : Type} {L : Lab ι}
variable (m : Seal.Mode) (A : Screen x eff L) (B : Screen y eff L)

/-- Witness an action of the correspondence.
Criterion on the arrow on sections at the given scale:
price-respecting, all raw outputs issued, identifying moved seeds. -/
structure Transmits (r : ℝ) (F : (A.sec m).C ⟶ (B.sec m).C) : Prop where
  shows : A.scene.Runs m (B.sec m).P.price r F
  enables : Enables b W
  matchesSeeds : Nonempty (Relays enables ((A.key m).post F.h) (B.key m))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
