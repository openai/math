module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain

/-!
# Real forms for ambient pairs

Their slots are complexifications of real objects; the paired
differential blocks have real Taylor coefficients, as do the
lane actions of integral coefficient arrows.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSDSpec.Ports
open Laurent


namespace Plant

open scoped TensorProduct

variable {P : Plaza} {L : Alphabet P} (C : Chamber L) {D : Dock C.Z}

structure Tint (X : D.Obj) where
  base : D.ι X → C.R.C
  slot_eq (x : D.ι X) : D.slot X x = C.cplx.obj (base x)

def RealArrow {X Y : D.Obj} (a : Tint C X) (b : Tint C Y) (f : X ⟶ Y) : Prop :=
  ∀ y x k, ∃ g : a.base x ⟶ b.base y, D.entry f y x k =
    eqToHom (a.slot_eq x) ≫ C.cplx.map g ≫ eqToHom (b.slot_eq y).symm

def Latticed {X : D.Obj} (Ω : Grain C.R) (t : Tint C X) : Prop :=
  ∃ slot : D.ι X → Grain C.R,
    (∀ x, (slot x).arch = t.base x) ∧
    Grain.Layered slot Ω (D.depth X) ∧
    Grain.Gentle slot (D.depth X)

def Sepia {M : Menu} {S : Finset Nat.Primes} (Ω : Grain C.R) (A : Plant M S D) : Prop :=
  ∃ t : ∀ X n, Tint C ((A.ambient X).R n),
    (∀ X n, Latticed C Ω (t X n)) ∧
    (∀ X n,
      RealArrow C (t X n) (t X (n+1)) ((A.ambient X).a n) ∧
      RealArrow C (t X n) (t X (n+1+1)) ((A.ambient X).b n) ∧
      RealArrow C (t X n) (t X (n+1)) ((A.ambient X).c n) ∧
      RealArrow C (t X n) (t X n) ((A.ambient X).p n)) ∧
    ∀ X Y (f : X.obj.obj ⟶ Y.obj.obj) n,
      RealArrow C (t X n) (t Y n) (A.lane X Y (1 ⊗ₜ f) n)

end Plant
end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
