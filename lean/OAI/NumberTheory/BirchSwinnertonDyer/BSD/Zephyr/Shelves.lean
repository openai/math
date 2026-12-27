module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Glow.Closures
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Word.Cut.Heat
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Making a small category of pointed tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

abbrev FinGlow (Q : QuietSource) := {X : Glow (probe Q) // X.entropy < ∞}

structure Stock (Q : QuietSource) where
  I : Type
  sample : I → FinGlow Q
  K : Type
  twist : K → FinGlow Q → FinGlow Q

namespace Stock
variable {Q : QuietSource} (S : Stock Q)

/-- Shape of closure operation. -/
inductive Shape where
| sample
| rep
| one
| prod (a b : Shape)
| fork (a b : Shape)
| twist (a : Shape)

structure Row (Q : QuietSource) where
  I : Type
  obj : I → FinGlow Q

def product (X Y : FinGlow Q) : FinGlow Q :=
  ⟨X.1.prod Y.1, by rw [Glow.prod_eq]; exact ENNReal.add_lt_top.mpr ⟨X.2, Y.2⟩⟩

def pairRow (A B : Row Q) : Row Q :=
  ⟨A.I × B.I, fun x => product (A.obj x.1) (B.obj x.2)⟩

structure ForkInput (A B : Row Q) where
  x : A.I
  y : B.I
  f : (A.obj x).1.Hom (B.obj y).1
  g : (A.obj x).1.Hom (B.obj y).1

def forkRow (A B : Row Q) : Row Q :=
  ⟨ForkInput A B, fun t => ⟨Glow.eqGlow t.f t.g,
    lt_of_le_of_lt (Glow.eq_le ..) (A.obj t.x).2⟩⟩

def twistRow (A : Row Q) : Row Q :=
  ⟨S.K × A.I, fun x => S.twist x.1 (A.obj x.2)⟩

/-- Each shape addresses a small family of tests. -/
def row : Shape → Row Q :=
  Shape.rec
    ⟨S.I, S.sample⟩
    ⟨(probe Q).C, fun U => ⟨Word.glow U, by
      rw [(Word.cut U).entropy]; exact ENNReal.ofReal_lt_top⟩⟩
    ⟨Unit, fun _ => ⟨Glow.one _, Glow.finite_one _⟩⟩
    (fun _ _ => pairRow)
    (fun _ _ => forkRow)
    (fun _ => twistRow S)

structure Book where
  row : Shape
  i : (S.row row).I

variable {S} {X Y Z : S.Book}

def Book.obj (X : S.Book) : Glow (probe Q) := ((S.row X.row).obj X.i).1

instance : SmallCategory S.Book where
  Hom X Y := X.obj.Hom Y.obj
  id _ := Pre.Hom.id _
  comp f g := g.comp f

def read (S : Stock Q) : S.Book ⥤ BSDSpec.Zephyr.Pre (probe Q).C where
  obj X := X.obj.presheaf
  map f := f.toNat
  map_id _ := rfl
  map_comp _ _ := rfl

def ff (S : Stock Q) : S.read.FullyFaithful where
  preimage f := Pre.ofNat f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : HasZeroMorphisms S.Book where
  zero X Y := ⟨Glow.constant X.obj Y.obj⟩
  comp_zero _ _ := rfl
  zero_comp _ _ _ f := Pre.ext _ _ (fun _ => Glow.map_base f)

instance : HasZeroObject S.Book :=
  ⟨⟨⟨.one, ()⟩, (IsZero.iff_id_eq_zero _).mpr (by rfl)⟩⟩

lemma at_x {f g : X ⟶ Y} (e : f = g) {U} (x : X.obj U) :
    f.app x = g.app x := by rw [e]

def productBook (X Y : S.Book) : S.Book := ⟨.prod X.row Y.row, (X.i, Y.i)⟩

def pairLift (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ productBook X Y :=
  ⟨fun z => (f.app z, g.app z), fun a z => Prod.ext (f.natural a z) (g.natural a z)⟩

lemma binary : HasLimit (pair X Y) := by
  let p : productBook X Y ⟶ X := Pre.fst X.obj.toPre Y.obj.toPre
  let q : productBook X Y ⟶ Y := Pre.snd X.obj.toPre Y.obj.toPre
  exact ⟨⟨BinaryFan.mk p q, BinaryFan.isLimitMk (fun s => pairLift s.fst s.snd)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ a b =>
      Pre.ext _ _ fun z => Prod.ext (at_x a z) (at_x b z))⟩⟩

def forkBook (f g : X ⟶ Y) : S.Book := ⟨.fork X.row Y.row, ⟨X.i, Y.i, f, g⟩⟩

def forkLift (f g : X ⟶ Y) (i : Z ⟶ X) (e : i ≫ f = i ≫ g) :
    Z ⟶ forkBook f g :=
  ⟨fun z => ⟨i.app z, at_x e z⟩, fun a z => Subtype.ext (i.natural a z)⟩

lemma equal {f g : X ⟶ Y} : HasLimit (parallelPair f g) := by
  let i : forkBook f g ⟶ X := Glow.eqMap f g
  exact ⟨⟨Fork.ofι i (Pre.ext _ _ fun z => z.2), Fork.IsLimit.mk _
    (fun s => forkLift f g s.ι s.condition) (fun _ => rfl)
    (fun _ _ h => Pre.ext _ _ fun z => Subtype.ext (at_x h z))⟩⟩

instance : HasFiniteLimits S.Book := by
  have : HasBinaryProducts S.Book := @hasBinaryProducts_of_hasLimit_pair _ _ (@binary _ _)
  have : HasEqualizers S.Book := @hasEqualizers_of_hasLimit_parallelPair _ _ (@equal _ _)
  have : HasFiniteProducts S.Book := hasFiniteProducts_of_has_binary_and_terminal
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

variable (S) {U V : (probe Q).C}

def j (U : (probe Q).C) : S.Book := ⟨.rep, U⟩
def gen (U : (probe Q).C) : (S.j U).obj U := Word.gen U

lemma represents (U) : Word.Corep (S.j U).obj (S.gen U) := Word.corep U

def move (a : U ⟶ V) : S.j U ⟶ S.j V :=
  ((S.represents _ (S.j V).obj).2 ((S.j V).obj.res a (S.gen V))).choose

lemma naturality (a : U ⟶ V) :
    (S.move a).app (S.gen U) = (S.j V).obj.res a (S.gen V) :=
  ((S.represents _ (S.j V).obj).2 _).choose_spec

def functor : (probe Q).C ⥤ S.Book where
  obj := S.j
  map := S.move
  map_id U := (S.represents _ (S.j U).obj).1
    ((S.naturality _).trans ((S.j _).obj.res_id _))
  map_comp {U _ W} a b := by
    apply (S.represents _ (S.j W).obj).1
    change (S.move _).app _ = (S.move b).app ((S.move a).app (S.gen U))
    rw [naturality, naturality, ← (S.move b).natural, naturality, Pre.res_comp]

def reel : Reel Q (probe Q).top where
  D := S.Book
  read := S.read
  faithful := S.ff.faithful
  full := S.ff.full
  finite X := X.obj.finite ((S.row _).obj X.i).2
  j := S.functor
  gen := S.gen
  natural a := (S.naturality a).symm
  represent U := (Word.nat_corep_iff _).mpr (S.represents U)

end Stock

def finGlow {Q : QuietSource} (Y) (h : (atm (probe Q)).Finite (probe Q).top Y) : FinGlow Q :=
  ⟨Glow.ofLight Y h.1, by rw [← Glow.entropy_eq]; exact h.2⟩

theorem reels : Reels := by
  intro Q
  refine ⟨⟨_, topology (probe Q)⟩, ?_⟩
  rintro J h I K sample twist hs ht
  obtain rfl := top_eq _ h
  let S : Stock Q := {
    I := I
    sample i := finGlow _ (hs i)
    K := K
    twist k X := finGlow _ (ht k _ (X.1.finite X.2))
  }
  refine ⟨S.reel, fun i => ⟨⟨.sample, i⟩, rfl⟩, ?_⟩
  intro k X
  change S.Book at X
  exact ⟨⟨.twist X.row, (k, X.i)⟩, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
