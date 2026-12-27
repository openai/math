module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section
noncomputable section

/-!
# Port: A wide-null diagram and its family windows
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]

variable (hr L M C) in
/-- Data for the widening theorem. -/
structure Seed where
  W : Scalar (WideNullLayout A Seam hr) L M
  rank : Rank R
  F : SensorSystem R C
  B : Bonus P Seam
  pos : 0 < mass r
  sound : F.Sound L M rank
  data : W.NullData F B

/-- A state of the parameters. Also records the error rate we are
going to pass to coefficients with. -/
structure Port (S : Seed L M hr C) (I ι : Type) where
  b : Budget ι
  k : ι → I ↪ A
  ρ : ErrorRate ι
  le : ErrorRate.near b.u ≤ ρ

namespace Port
variable {S : Seed L M hr C}

abbrev basic (S : Seed L M hr C) (b : Budget ι) (k : ι → I ↪ A) : Port S I ι :=
  ⟨b,k,_,le_rfl⟩

abbrev single (S : Seed L M hr C) (k : I ↪ A) : Port S I Unit :=
  basic S (Budget.basic 0) (fun _ => k)

variable (w : Port S I ι) {κ : Type}

abbrev u := w.b.u
abbrev poles := Ctrl w.u P
abbrev seams := Ctrl w.u Seam
abbrev twists := Twist I w.poles w.seams

abbrev supp (x : ι) := M (Set.range (w.k x))
abbrev Cat := VP L w.b w.supp
abbrev Near := S.rank.Near w.ρ L w.b w.supp
abbrev Q : w.Cat ⥤ w.Near := S.rank.Q w.ρ

abbrev green := S.W.vpGreen w.b w.k

lemma binary {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) :
    w.green.Binary := S.data.binary w.b w.k

abbrev sense (x : ι) (j : J) : w.Cat ⥤ C j :=
  VP.eval x ⋙ S.F.eval j

abbrev reindex (f : κ → ι) : Port S I κ :=
  basic S (w.b.comp f) (fun x => w.k (f x))

abbrev bump : Port S I (ι × ℕ) :=
  ⟨w.b.bump, fun x => w.k x.1, _, w.b.near_bump_le_error⟩

abbrev lift (f : κ → ι) : w.Cat ⥤ (w.reindex f).Cat :=
  VP.reindex f

lemma lift_lin {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) {κ : Type}
    (f : κ → ι) : Bound.Lin (w.reindex f).u (w.u ∘ f) :=
  .refl _

abbrev expand : w.Cat ⥤ w.bump.Cat :=
  VP.expand w.b

abbrev echo : w.Cat ⥤ w.bump.Near :=
  S.rank.echo w.b

lemma bump_lin {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι) :
    Bound.Lin w.bump.u (w.u ∘ Prod.fst) := by
  apply (Bound.Lin.refl _).of_le'
  intro x
  change |w.b.u x.1| ≤ w.b.bump.u x
  rw [abs_of_pos (w.b.u_pos _), Budget.bump_u_eq]
  exact le_add_of_nonneg_right (mul_nonneg (Bound.scale_pos _).le (Nat.cast_nonneg _))

lemma sense_zero {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    {X Y : w.Cat} {g : X ⟶ Y}
    (hg : ∀ x j, (w.sense x j).map g = 0) : g = 0 :=
  VP.Hom.ext (fun x => S.sound.measures.detects (hg x))

lemma sense_eq {X Y : w.Cat} {g h : X ⟶ Y}
    (he : ∀ x j, (w.sense x j).map g = (w.sense x j).map h) : g = h :=
  sub_eq_zero.mp (w.sense_zero fun x j => by rw [Functor.map_sub, he, sub_self])

lemma closed {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (x : ι) : S.rank.Closed (w.supp x) :=
  S.sound.closed (Set.finite_range _)

end Port

namespace Seed
variable (S : Seed L M hr C)

abbrev view (k : I ↪ A) (j : J) := S.W.sensedGreen S.F k j

lemma guards {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I : Type} [Finite I] (S : Seed L M hr C)
    (k : I ↪ A) (j : J) : (S.view k j).Guards S.B :=
  S.data.guards ..

end Seed
end Widen
end BSD.P2

/-!
# Prolong: Interface of the coefficient extension
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Bonus

variable {I P S : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Apart S]
variable [Edges S] [GuardSite P S] (B : Bonus P S)

def Compact (p q g : Cut (Twist I P S)) : Prop :=
  CompactRule p q g ∨ B.Extra p q g

end Bonus

namespace Widen
open Log

-- uniform hypotheses on widening fields

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable (w : Port S I ι)

abbrev Port.bonus := S.B.family w.u

abbrev Port.compact : Rules w.twists := w.bonus.Compact

variable {B : Type*} [Category* B] [Abelian B]

/-- Extension to all twists at a given coefficient. -/
structure Prolong (F : w.Cat ⥤ B) where
  X : ChDiagram w.twists B
  frame : IsFrame 0 0 w.compact X
  id : (w.green ⋙ F) ≅ (includePred Twist.Green ⋙ H0 X)

namespace Prolong

variable {w} {F G : w.Cat ⥤ B} (x : Prolong w F)

abbrev sec (D : w.twists) := (H0 x.X).obj D

def green {D : w.twists} (d : D.Green) :
    F.obj (w.green.sec d) ≅ x.sec D :=
  x.id.app _

structure Over (f : F ⟶ G) where
  left : Prolong w F
  right : Prolong w G
  map : H0 left.X ⟶ H0 right.X
  epi {D : w.twists} : D.Wide → Epi (map.app D)
  comm {D : w.twists} (d : D.Green) :
    (left.green d).hom ≫ map.app D = f.app _ ≫ (right.green d).hom

end Prolong

universe u

/-- Epimorphism-lifting property of bar extension, used in Yoneda splitting. -/
def Prolongs {V : Type*} [Category* V] [Preadditive V] (T : w.Cat ⥤ V) : Prop :=
  ∀ {F G : V ⥤ AddCommGrpCat.{u}} [F.Additive] [G.Additive] (f : F ⟶ G),
    (∀ x, Epi (f.app x)) → Nonempty (Prolong.Over (Functor.whiskerLeft T f))

end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
