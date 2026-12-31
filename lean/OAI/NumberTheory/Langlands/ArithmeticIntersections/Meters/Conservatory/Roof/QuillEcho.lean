module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Quill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Eaves

/-!
# Old quills among the common raw charts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]

namespace Conservatory.Roof

variable {D : Type} [Finite D]
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A : Row B.R.Bs} [HaveSys] (r : c.Roof p L) [LocalSingAPI B.R]

open Harp

/-- Literal quill port, chart maps to the spread of the indicated lattice. -/
theorem quill {x : (B.prime p).Lat A.asB.bdl} {t} (h : Quill x t) :
    ∃ a : c.Cloud p L (L.inclR.row A),
      (∀ s u, a.patch s u = t.patch _ _) ∧
      ∀ i, r.send a i = r.stage i x.pt := by
  have g (i : c.Sky p) : (c.harp i).Close x (fun _ => t) := by
    refine ⟨chord x, fun _ => 0, tendsto_const_nhds, .of_forall fun _ =>
      ⟨(r.voice i).lens.canonical x, h.resonates, ?_, ?_⟩⟩ <;>
      simp only [neg_zero, shift_zero] <;> exact le_rfl
  choose a eq mp using fun i => (r.voice i).lift (g i)
  refine ⟨⟨a, fun _ _ => t.patch _ _, fun i => .of_forall fun s => ?_⟩, fun _ _ => rfl, mp⟩
  rw [eq]
  rfl

end Conservatory.Roof
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
