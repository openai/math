module

public import OAI.NumberTheory.Langlands.DG.Tw
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.Quasi
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.Induct
import OAI.NumberTheory.Langlands.DG.BarMono

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Universal property of twisted complexes.
-/

namespace tw

variable {C : DGCat}

theorem stable_of_terms {p : (tw C).Obj → Prop} (h : (tw C).triCat.Stable p)
    (A : (tw C).Obj) (cell : ∀ i, p (single C (A.term i))) : p A := by
  refine induction p (fun _ => h.via_zero) (fun t => h.right ⟨_,_,t⟩) A ?_
  intro i
  exact ((shift _ _).stable_iff h).mpr (cell i)

variable (C)

theorem ι_gen : (tw C).Generates (ι C).obj :=
  fun _ h q A => stable_of_terms h A (fun _ => q _)

theorem ι_qff : (ι C).QFF :=
  fun X Y => Chain.quasiIso_of_bijective _ (ι_bijective X Y)

theorem ι_injective : Function.Injective (ι C).obj := by
  intro X Y e
  have h : ((ι C).obj X).term ≍ ((ι C).obj Y).term := by rw [e]
  exact congrFun (eq_of_heq h) ()

variable (D : DGCat.{0})

theorem ι_mono : (ι D).bar.Mono :=
  (ι D).bar_mono (ι_injective D) (fun X Y => (ι_bijective X Y).injective)

/-- Envelope theorem. -/
theorem pre_ι [MoritaLaw] (T : DGCat) [Stable T] : ((ι D).enh.pre T).TrivFib :=
  ⟨(ι D).bar.pull_fib (ι_mono D) T, (ι_qff D).pre (ι_gen D) T⟩

end tw
end OAI.NumberTheory.Langlands.DG
