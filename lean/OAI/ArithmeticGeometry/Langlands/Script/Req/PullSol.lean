module

public import OAI.ArithmeticGeometry.Langlands.Script.Request

/-!
# Pullback of solution space
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open Generic
open scoped Ac Scalar

variable {C : Ac.{0}} [Abel C] [Scalar C]
variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {J : Type} [Fintype J] {X Y : C}

theorem Req.pull_solution_monic (R : Req ar J) (f : Mor X Y) (hf : f.Monic)
    (g : Pal ar Y) (p : J → Sb Y) :
    (bipro.map fun _ => f).pull (R.sol g p) =
      R.sol (fun l => (bipro.map fun _ => f).pull (g l)) (fun x => f.pull (p x)) := by
  have hz (z) : f z = 0 ↔ z = 0 := ⟨fun h => hf (by simpa), by rintro rfl; simp⟩
  apply Sb.ext
  intro v
  simp only [Mor.mem_pull, R.mem_sol, proj, bipro.proj_map_apply,
    ← Scalar.act_smul, ← Mor.map_sum, hz, bipro.map_tuple]

end OAI.ArithmeticGeometry.Langlands.Script
