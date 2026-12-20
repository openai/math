module

public import OAI.NumberTheory.BSD.C11.D.Random.Row
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi

/-!
# Packing finitely many evaluations

Finite test rank as an intersection rank.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

namespace Row
open ShaFiniteness.Stage.Obj

variable {T : Type} {C : Stage} {V : C.Obj}
variable (A : Row T V) (J : Finset T)

def evalPi : A.W ⟶ₒ C.pi (fun _ : J => V) :=
  Hom.pi fun t => A.eval t

theorem evalPi_apply (z : A.W) (t : J) :
    A.evalPi J z t = A.eval t z := rfl

variable [C.Full]

theorem evalPi_comap (Y : V.Cut) :
    (A.evalPi J).comap (Cut.pi fun _ => Y) = A.test J Y := by
  apply le_antisymm
  · rw [le_test]
    intro t ht
    rw [Hom.map_le]
    intro z hz
    exact Cut.mem_pi.mp (Hom.mem_comap.mp hz) ⟨t,ht⟩
  · intro z hz
    rw [Hom.mem_comap, Cut.mem_pi]
    intro t
    exact Hom.map_le.mp (A.le_test.mp le_rfl t t.property) hz

theorem evalPi_ker :
    (A.evalPi J).ker = A.test J ⊥ := by
  simpa only [Cut.pi_bot, Hom.comap_bot] using A.evalPi_comap J ⊥

theorem evalPi_injective :
    Function.Injective (A.evalPi J) ↔ A.test J ⊥ = ⊥ := by
  rw [← Hom.ker_eq_bot, evalPi_ker]

theorem evalPi_map_test (Y : V.Cut) :
    (A.evalPi J).map (A.test J Y) =
      (A.evalPi J).range ⊓ Cut.pi (fun _ => Y) := by
  rw [← evalPi_comap, Hom.map_comap]

theorem len_test (h : A.test J ⊥ = ⊥) (Y : V.Cut) :
    len (A.test J Y) =
      len ((A.evalPi J).range ⊓ Cut.pi fun _ => Y) := by
  rw [← evalPi_map_test]
  exact (Hom.len_map_of_injective ((A.evalPi_injective J).mpr h) _).symm

end Row
end OAI.NumberTheory.BSD.C11.D
