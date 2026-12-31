module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirValid

/-!
# Clipped row packets
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}
variable [Finite D] [VerticalSystem] {N : Type} [Nontrivial N]
variable (c : LocalScene p N) (a : Apt N) (t : ℝ)

abbrev Note.wire (x : Note p D Z r) (z : Z) :=
  (x.atPoint z).reading

def cutRows (xs : List (Note p D Z r)) (z : Z) :=
  putHeat c a D t r.base ⊔
    ⨆ x ∈ xs, c.test a t (x.wire z) (fun q => x.w.cut q.re)

variable [TestAPI]

lemma air (xs : List (Note p D Z r)) (z : Z) :
    cutRows c a t xs z = c.packet a t (packet xs z) := by
  apply eq_of_forall_ge_iff
  intro u
  rw [cutRows,LocalScene.packet,sup_le_iff,sup_le_iff]
  refine and_congr_right (fun h => ?_)
  simp only [iSup_le_iff]
  constructor
  · intro k y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [depth]
    exact (sup_le_iff.mp ((x.w.cut_test c a (Digit.Row.valid_reading _) t).symm.trans_le
      (sup_le h (k x hx)))).2
  · intro k x hx
    specialize k (x.atPoint z) (List.mem_map_of_mem hx)
    rw [depth] at k
    exact (sup_le_iff.mp ((x.w.cut_test c a (Digit.Row.valid_reading _) t).trans_le
      (sup_le h k))).2

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
