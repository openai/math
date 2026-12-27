module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-!
# Raw period size

Mild bound, stored for crystalline basis vectors produced at good places.
Even though extracting geometric coordinates from raw periods involves
division by periods, this bound is strong enough to see integrality on
the Lie quotient at these places; see Degree.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
open Common.Hodge

def Stored (V : Primary) {p : Nat.Primes} (x : V.dR p) : Prop :=
  ∀ i : V.obj.ι, ∃ y : BDRPlus p,
    algebraMap _ _ y =
      algebraMap _ _ (AInf.d p 1 ^ V.height) * x.val (LinearMap.proj i) ∧
    ‖BDRPlus.θ y‖ ≤ 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
