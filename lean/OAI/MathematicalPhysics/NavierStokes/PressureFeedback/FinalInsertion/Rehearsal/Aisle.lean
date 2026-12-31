module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.SingleAngleApertures
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Agenda


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol
set_option autoImplicit false

/-- In comparing script rates it is sometimes enough to drop a layer of tax. -/
lemma Rehearsal.untax {a b : ℝ} (h : 0 ≤ a) (le : tax a ≤ b) : a ≤ b :=
  le_trans (le_mul_of_one_le_left h (by norm_num : (1 : ℝ) ≤ 1000000)) le

variable [Scale] [p : Params]

open SymbolAlgebra
open scoped Matrix.Norms.Elementwise

namespace Rehearsal

variable {d : Bool} [Room]

lemma rates [InsertionBounds] (d i j r t) : (pantry d).price i j r t = exp r := by
  simp [Pantry.price, Pantry.weight, Pantry.q, pantry, World.pantry]

section
variable [InsertionBounds] [PantryAPI] [Opened]

theorem gaugeOK (d) : (Stock.OK (stock d)) :=
  (Opened.pantry_ok d).kit.stockOK

theorem test_eqv {i j i' j' g a} (h : ((stock d).test i j).B g a) :
    ((stock d).test i' j').B g a := by
  have k := (Opened.pantry_ok d).kit
  refine k.test.mpr ⟨(k.test.mp h).toReady, fun t ht => ?_⟩
  simpa only [rates] using (k.test.mp h).day t ht

theorem test_norm {i j g a} (h : ((stock d).test i j).B g a) :
    ‖g‖ ≤ exp a := (gaugeOK d).bound (test_eqv h)

end

variable [Stage] [Gates]

/-- Cell operators themselves don't depend on the price mode. -/
theorem dark_cell (d : Bool) : (score d).cell = (score true).cell := rfl

theorem dark_stack_cell (d) : (score d).stack.cell = (score true).cell := dark_cell d

omit p [Room] [Stage] in
theorem gate_sub {i a} : gate d i a ⊆ gate true i a := by
  cases d
  · exact subset_union_left
  · exact subset_rfl

theorem pref_lift {j f} (h : (score true).stack.pref j f) : (score d).stack.pref j f :=
  ⟨h.1, fun p hp i a ha => h.2 p hp i a (gate_sub ha)⟩

theorem loc_lift {j f} (h : (score true).stack.compactAt j f) :
    (score d).stack.compactAt j f := ⟨pref_lift h.1, h.2⟩

variable {i : Slot 16}

theorem active_lift {x} (h : (score true).Active i x) : (score d).Active i x := by
  obtain ⟨a, ha, hg⟩ := h
  exact ⟨a, ha, fun ht => hg (gate_sub ht)⟩

variable [InsertionBounds] [Tuned] {f : Room.world.Sym} {j : Node 16}

theorem dark_pref (h : (score false).stack.pref j f) (hi : A.Indep 18 f) :
    (score true).stack.pref j f := by
  refine ⟨h.1, ?_⟩
  rintro x hx i a (g | ⟨-, z⟩)
  · exact h.2 x hx i a g
  · refine (Tuned.ok true).world.eq_of_indep hx fun k hk => ?_
    have : k = 18 := by
      by_contra ne
      exact hk (by rw [Pi.add_apply, z k ne, add_zero])
    exact this.symm ▸ hi

theorem dark_indep (h : (score true).stack.pref j f) : A.Indep 18 f := by
  rw [(Tuned.ok true).world.indep_iff]
  rintro ⟨t', x, θ⟩ hx t
  simpa [SymbolAlgebra.ea] using h.2 _ hx 16 (t • Pi.single 18 1)
    (Or.inr ⟨rfl, fun k hk => by simp [hk]⟩)

theorem dark_avg (h : (score false).stack.compactAt j f) :
    (score true).stack.compactAt j (A.avg 18 f) :=
  ⟨dark_pref ((Tuned.ok false).pref_avg h.1 (Fin.le_last _)) (A.indep_avg ..),
    Score.Seal.avg (Tuned.ok false) h.2 _⟩

end Rehearsal
end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
