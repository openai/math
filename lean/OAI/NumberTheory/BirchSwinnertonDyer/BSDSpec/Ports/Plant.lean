module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Faces
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Paired analytic recurrence models over all coefficients

One plant for one puncture set. We have the kinetic systems on short stars,
and the paired complexes, both simultaneously over all coefficient entries
for those punctures. Below is also how they must be related (`Plant.Exact`),
including after projecting by a complex-coefficient idempotent: the masked
paired model.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSDSpec.Ports
open Laurent


open scoped TensorProduct

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

/-- Kinetic systems and paired complexes, functorially in coefficients.
At each idempotent we also have a masked complex (`mask`). -/
structure Plant (M : Menu) (S : Finset Nat.Primes) (D : Dock B) where
  system : M.Entries S ⥤ Test ⥤ D.Obj
  star (X Y : M.Entries S) (f : Tx X.obj.obj Y.obj.obj) :
    system.obj X ⟶ system.obj Y
  ambient (X : M.Entries S) : Pair D
  lane (X Y : M.Entries S) (f : Tx X.obj.obj Y.obj.obj) (n : ℤ) :
    (ambient X).R n ⟶ (ambient Y).R n
  mask (X : M.Entries S) (f : Tx X.obj.obj X.obj.obj) (h : stack f f = f) :
    Pair D

variable {M : Menu} {S : Finset Nat.Primes} {D : Dock B}

/-- Analytic certification: functoriality, estimates, and face comparisons
on ambient and all masked complexes. Certification that these are
indeed the kinetic systems of arithmetic data is separate. -/
structure Plant.Exact (A : Plant M S D) : Prop where
  star_add (X Y f g) : A.star X Y (f + g) = A.star X Y f + A.star X Y g
  star_smul (X Y c f) : A.star X Y ((c : ℂ) • f) = c • A.star X Y f
  star_stack (X Y Z g f) : A.star X Z (stack g f) = A.star X Y f ≫ A.star Y Z g
  star_eye (X) : A.star X X (eye _) = 𝟙 _
  star_arrow (X Y : M.Entries S) (f : X ⟶ Y) :
    A.star X Y (1 ⊗ₜ f.hom.hom) = A.system.map f
  star_constant (X Y f x) : D.Constant ((A.star X Y f).app x)
  lane_add (X Y f g n) : A.lane X Y (f + g) n = A.lane X Y f n + A.lane X Y g n
  lane_smul (X Y c f n) : A.lane X Y ((c : ℂ) • f) n = c • A.lane X Y f n
  lane_stack (X Y Z g f n) : A.lane X Z (stack g f) n = A.lane X Y f n ≫ A.lane Y Z g n
  lane_eye (X n) : A.lane X X (eye _) n = 𝟙 _
  joint : Joint A.system.obj A.ambient (fun X Y => Tx X.obj.obj Y.obj.obj) A.star A.lane
  masks (X f h) : Masks (A.ambient X) (A.lane X X f) (A.mask X f h)
  models (X f h) : Models (A.system.obj X) (A.star X X f) (A.mask X f h)
  mask_eye (X h) : A.mask X (eye _) h = A.ambient X

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
