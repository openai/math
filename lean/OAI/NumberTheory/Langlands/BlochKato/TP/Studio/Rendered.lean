module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Cast.Order

/-!
# A choice of baseline for the application

Every small rational width is available on infinitely many axes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-- Availability on fresh axes. -/
def Rendered (b : ℕ → ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → q ≤ 1 → {i | b i = q}.Infinite

theorem Rendered.one {b} (h : Rendered b) : {i | b i = 1}.Infinite := by
  simpa using h 1 one_pos le_rfl

private theorem repeat_widths (D : Set ℚ) (d : D.Nonempty) :
    ∃ b : ℕ → D, ∀ q : D, {i | b i = q}.Infinite := by
  classical
  have : Nonempty D := d.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (D × ℕ)
  refine ⟨fun i => (Function.invFun e i).1, fun q => ?_⟩
  have i : Function.Injective (fun n => e (q,n)) :=
    fun _ _ h => congrArg Prod.snd (he h)
  exact (Set.infinite_range_of_injective i).mono (by
    rintro _ ⟨n,rfl⟩; exact congrArg Prod.fst (Function.leftInverse_invFun he (q,n)))

theorem exists_rendered :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ (∀ i, b i ≤ 1) ∧ Rendered b := by
  obtain ⟨b,h⟩ := repeat_widths {q | 0 < q ∧ q ≤ 1} ⟨1,one_pos,le_rfl⟩
  refine ⟨fun i => ((b i).1:ℝ), fun i => ?_, fun i => ?_, fun q hq hq' => ?_⟩
  · dsimp; exact_mod_cast (b i).2.1
  · dsimp; exact_mod_cast (b i).2.2
  · refine (h ⟨q,hq,hq'⟩).mono ?_
    exact fun _ h => congrArg (fun x => ((Subtype.val x:ℚ):ℝ)) h

theorem exists_full_rendered :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ ∀ q : ℚ, 0 < q → {i | b i = q}.Infinite := by
  obtain ⟨b,h⟩ := repeat_widths {q | 0 < q} ⟨1,(one_pos : 0 < (1:ℚ))⟩
  refine ⟨fun i => ((b i).1:ℝ), fun i => Rat.cast_pos.mpr (b i).2,
    fun q hq => (h ⟨q,hq⟩).mono ?_⟩
  exact fun _ h => congrArg (fun x => ((Subtype.val x:ℚ):ℝ)) h

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
