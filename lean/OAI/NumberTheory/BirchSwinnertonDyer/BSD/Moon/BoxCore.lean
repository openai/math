module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops

/-!
# Boxes: sheaves via a geometric-point framing

Core definitions. A box is a bounded-below complex of abelian
étale sheaves `A`, presented via its stalks and which families of stalk
elements are global sections. We allow sections even on arbitrary test maps
(sections of the pullback); pullbacks compose strictly. Realization and
separation talk about germs. These axioms will be justified by
a direct construction from presheaves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

variable {X Y Z : Land}

/-- Universally étale locally `P`: on any test, étale locally `P`.
For restriction-stable `P`, simply étale locally `P`. -/
structure Loc (X : Land) (P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop) : Prop where
  ind : ∀ ⦃Y⦄ (f : Y ⟶ X) (R : Y.Pt → Prop),
    (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → P (g ≫ f) → ∀ z, R (g z)) →
      ∀ y, R y

namespace Loc

variable {P Q : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}

theorem here (h : Loc X P) (R : X.Pt → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → P f → ∀ y, R (f y)) : ∀ x, R x :=
  h.ind (𝟙 X) R k

theorem res (h : Loc X P) (f : Y ⟶ X) : Loc Y (fun _ g ↦ P (g ≫ f)) :=
  ⟨fun _ g ↦ h.ind (g ≫ f)⟩

theorem pure (h : ∀ ⦃Y⦄ (f : Y ⟶ X), P f) : Loc X P :=
  ⟨fun _ f _ k ↦ k (𝟙 _) (.id _) (h f)⟩

theorem mono (h : Loc X P) (k : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → Q f) : Loc X Q :=
  ⟨fun _ f _ l ↦ h.ind f _ fun _ g eg p ↦ l g eg (k (g ≫ f) p)⟩

theorem bind (h : Loc X P)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → Loc Y (fun _ g ↦ Q (g ≫ f))) :
    Loc X Q :=
  ⟨fun _ f R l ↦ h.ind f R fun _ g eg p ↦
    (k (g ≫ f) p).here (fun z ↦ R (g z))
      fun _ e he q ↦ l (e ≫ g) (he.comp eg) q⟩

theorem join (h : Loc X (fun _ f ↦ Loc _ (fun _ g ↦ P (g ≫ f)))) : Loc X P :=
  h.bind (fun _ _ p ↦ p)

end Loc

/-- The box axioms except descent. -/
structure Box.Gen (stalk : X.Pt → DG)
    (Gl : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, stalk (f y)) → Prop) : Prop where
  bdd : ∃ i, ∀ x, (stalk x).GE i
  gl_zero : ∀ ⦃Y⦄ (f : Y ⟶ X), Gl f (fun _ ↦ 0)
  gl_add : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s t⦄, Gl f s → Gl f t → Gl f (fun y ↦ s y + t y)
  gl_neg : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s⦄, Gl f s → Gl f (fun y ↦ -s y)
  gl_d : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s⦄, Gl f s → Gl f (fun y ↦ (stalk (f y)).d (s y))
  gl_part : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s⦄, Gl f s →
    ∀ i, Gl f (fun y ↦ (stalk (f y)).part i (s y))
  gl_res : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s⦄, Gl f s →
    ∀ ⦃Z⦄ (g : Z ⟶ Y), Gl (g ≫ f) (fun z ↦ s (g z))
  /-- Every germ is realized by a section on some étale neighborhood,
  formulated as germ induction. -/
  realize : ∀ ⦃Y⦄ (f : Y ⟶ X) (P : ∀ y, stalk (f y) → Prop),
    (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ s, Gl (g ≫ f) s → ∀ z, P (g z) (s z)) →
      ∀ y a, P y a
  /-- Vanishing in the stalk implies étale-local vanishing. -/
  sep : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s⦄, Gl f s → ∀ P : Y.Pt → Prop,
    (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → (∀ z, s (g z) = 0) → ∀ z, P (g z)) →
      ∀ y, s y = 0 → P y

/-- The box axioms. Grouping into one proof improves efficiency of
definitional equality checking, e.g. strict functoriality of pull. -/
structure Box.Law (stalk : X.Pt → DG)
    (Gl : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, stalk (f y)) → Prop) : Prop
    extends Box.Gen stalk Gl where
  /-- Being a section is local. -/
  descent : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s : ∀ y, stalk (f y)⦄,
    Loc Y (fun _ g ↦ Gl (g ≫ f) (fun z ↦ s (g z))) → Gl f s

/-- Sheaf of bounded-below complexes via stalks and the section predicate
on families of germs. -/
structure Box (X : Land) where
  stalk : X.Pt → DG
  /-- The family is a section (over `Y` of the pullback along `f`). -/
  Gl : ∀ ⦃Y⦄ (f : Y ⟶ X), (∀ y, stalk (f y)) → Prop
  law : Box.Law stalk Gl

namespace Box

section
variable (A : Box X)

theorem bdd : type_of% A.law.bdd := A.law.bdd
theorem gl_zero : type_of% A.law.gl_zero := A.law.gl_zero
theorem gl_add : type_of% A.law.gl_add := A.law.gl_add
theorem gl_neg : type_of% A.law.gl_neg := A.law.gl_neg
theorem gl_d : type_of% A.law.gl_d := A.law.gl_d
theorem gl_part : type_of% A.law.gl_part := A.law.gl_part
theorem gl_res : type_of% A.law.gl_res := A.law.gl_res
theorem descent : type_of% A.law.descent := A.law.descent
theorem realize : type_of% A.law.realize := A.law.realize
theorem sep : type_of% A.law.sep := A.law.sep

end

variable {A : Box X} {f : Y ⟶ X}
  {s t : ∀ y, A.stalk (f y)}

/-- Inverse image (strictly functorial). -/
@[instance_reducible]
def pull (f : Y ⟶ X) (A : Box X) : Box Y where
  stalk y := A.stalk (f y)
  Gl _ g := A.Gl (g ≫ f)
  law := {
    bdd := A.bdd.imp (fun _ h y ↦ h (f y))
    gl_zero _ g := A.gl_zero (g ≫ f)
    gl_add _ g := A.gl_add (g ≫ f)
    gl_neg _ g := A.gl_neg (g ≫ f)
    gl_d _ g := A.gl_d (g ≫ f)
    gl_part _ g := A.gl_part (g ≫ f)
    gl_res _ g := A.gl_res (g ≫ f)
    descent _ g := A.descent (g ≫ f)
    realize _ g := A.realize (g ≫ f)
    sep _ g := A.sep (g ≫ f)
  }

theorem pull_id (A : Box X) : pull (𝟙 X) A = A := rfl

theorem pull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (A : Box X) :
    pull (g ≫ f) A = pull g (pull f A) := rfl

namespace Gl

theorem congr (hs : A.Gl f s) (e : ∀ y, s y = t y) : A.Gl f t := by
  cases funext e
  exact hs

theorem add (hs : A.Gl f s) (ht : A.Gl f t) : A.Gl f (fun y ↦ s y + t y) :=
  A.gl_add f hs ht

theorem neg (hs : A.Gl f s) : A.Gl f (fun y ↦ -s y) :=
  A.gl_neg f hs

theorem sub (hs : A.Gl f s) (ht : A.Gl f t) : A.Gl f (fun y ↦ s y - t y) :=
  (hs.add ht.neg).congr fun _ ↦ (sub_eq_add_neg ..).symm

theorem d (hs : A.Gl f s) : A.Gl f (fun y ↦ (A.stalk (f y)).d (s y)) :=
  A.gl_d f hs

theorem part (hs : A.Gl f s) (i : ℤ) : A.Gl f (fun y ↦ (A.stalk (f y)).part i (s y)) :=
  A.gl_part f hs i

theorem res (hs : A.Gl f s) (g : Z ⟶ Y) : A.Gl (g ≫ f) (fun z ↦ s (g z)) :=
  A.gl_res f hs g

theorem sep (hs : A.Gl f s) (P : Y.Pt → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → (∀ z, s (g z) = 0) → ∀ z, P (g z)) :
    ∀ y, s y = 0 → P y :=
  A.sep f hs P k

theorem sep_eq (hs : A.Gl f s) (ht : A.Gl f t) (P : Y.Pt → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → (∀ z, s (g z) = t (g z)) → ∀ z, P (g z))
    (y) (e : s y = t y) : P y :=
  (hs.sub ht).sep P (fun _ g eg ez ↦ k g eg (fun z ↦ sub_eq_zero.mp (ez z))) y
    (sub_eq_zero.mpr e)

end Gl

theorem germ_ind (A : Box X) (P : ∀ x, A.stalk x → Prop)
    (k : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → ∀ s, A.Gl f s → ∀ y, P (f y) (s y)) :
    ∀ x a, P x a :=
  A.realize (𝟙 X) P k

/-- Termwise bounded below by `i`. -/
def RawGE (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).GE i

/-- Termwise bounded above by `i`. -/
def RawLE (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).LE i

/-- Concentrated in a degree. -/
def RawSingle (A : Box X) (i : ℤ) : Prop := ∀ x, (A.stalk x).Single i

/-- Differentials are zero. -/
def RawZeroD (A : Box X) : Prop := ∀ x a, (A.stalk x).d a = 0

variable {i : ℤ}

theorem exists_rawGE (A : Box X) : ∃ i, A.RawGE i := A.bdd

theorem RawSingle.ge (h : A.RawSingle i) : A.RawGE i := fun x ↦ (h x).ge
theorem RawSingle.le (h : A.RawSingle i) : A.RawLE i := fun x ↦ (h x).le
theorem RawSingle.zeroD (h : A.RawSingle i) : A.RawZeroD := fun x ↦ (h x).d

/-- Reset differential. -/
@[instance_reducible]
def asGraded (A : Box X) : Box X where
  stalk x := (A.stalk x).asGraded
  Gl := A.Gl
  law := {
    bdd := A.bdd
    gl_zero := A.gl_zero
    gl_add := A.gl_add
    gl_neg := A.gl_neg
    gl_d _ f _ _ := A.gl_zero f
    gl_part := A.gl_part
    gl_res := A.gl_res
    descent := A.descent
    realize := A.realize
    sep := A.sep
  }

theorem zeroD_asGraded (A : Box X) : A.asGraded.RawZeroD :=
  fun _ _ ↦ rfl

/-- Subcomplex via stalkwise subcomplexes: membership in the stalk implies
membership on an étale neighborhood. -/
structure Sub (A : Box X) where
  fn : ∀ x, (A.stalk x).Sub
  persist' : ∀ ⦃Y⦄ (f : Y ⟶ X) ⦃s⦄, A.Gl f s → ∀ P : Y.Pt → Prop,
    (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → (∀ z, s (g z) ∈ fn (f (g z))) → ∀ z, P (g z)) →
      ∀ y, s y ∈ fn (f y) → P y

namespace Sub

instance : DFunLike A.Sub X.Pt (fun x ↦ (A.stalk x).Sub) where
  coe := fn
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[ext] theorem ext {S T : A.Sub} (e : ∀ x, S x = T x) : S = T :=
  DFunLike.ext _ _ e

theorem persist (S : A.Sub) (hs : A.Gl f s) (P : Y.Pt → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → (∀ z, s (g z) ∈ S (f (g z))) → ∀ z, P (g z)) :
    ∀ y, s y ∈ S (f y) → P y :=
  S.persist' f hs P k

/-- Inverse image. -/
@[instance_reducible]
def pull (f : Y ⟶ X) (S : A.Sub) : (A.pull f).Sub where
  fn y := S (f y)
  persist' _ g := S.persist' (g ≫ f)

theorem pull_apply (f : Y ⟶ X) (S : A.Sub) (y) : S.pull f y = S (f y) := rfl

instance : PartialOrder A.Sub :=
  PartialOrder.lift _ DFunLike.coe_injective

theorem le_iff {S T : A.Sub} : S ≤ T ↔ ∀ x, S x ≤ T x := Iff.rfl

end Sub

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
