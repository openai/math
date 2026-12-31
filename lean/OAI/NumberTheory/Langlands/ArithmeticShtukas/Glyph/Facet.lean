module

public import OAI.NumberTheory.Langlands.Probe.Model
public import OAI.NumberTheory.Langlands.Price.MapBounded
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.MassBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open Probe CategoryTheory Filter

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {C D A : TriCat.{0}}
  {Γ : (ι → ℚ) → C ⥤ A} {Δ : (κ → ℚ) → D ⥤ A}
  {P : Price A} {V : (ι → ℂ) → Price C} {W : (κ → ℂ) → Price D}
  {d : ι → ℕ} {e : κ → ℕ}

/-- A rearrangement of viewport evaluations has controlled cost.
Used to bound aperture slice functors prior to sharper analysis. -/
lemma facet_bound (v : View d Γ P V) (w : Model e Δ P W)
    {F : C ⥤ D} (ev : ∀ y, ∃ x, F ⋙ Δ y = Γ x)
    {z t} (hz : z ∈ upper) (ht : t ∈ upper) :
    (V z).MapBounded (W t) F := by
  choose f hf using ev
  have eval y X : (Δ y).obj (F.obj X) = (Γ (f y)).obj X := by rw [← hf]; rfl
  refine ⟨⟨dim d + dim e,?_,?_⟩,?_⟩
  · intro p X h
    have one y : P.Ge (p - dim d) ((Δ y).obj (F.obj X)) := by
      rw [eval]
      exact fun _ lt => v.eval_ge hz _ h (by linarith [right_le d hz (real (f y))])
    have j := w.recover_ge ht 0 (.of_forall one)
    exact fun _ lt => j (by linarith [left_le e ht (real 0)])
  · intro p X h
    have one y : P.Low (p + dim d) ((Δ y).obj (F.obj X)) := by
      rw [eval]
      exact P.low_mono (v.eval_low hz _ h) (by linarith [left_le d hz (real (f y))])
    exact (W t).low_mono (w.recover_low ht 0 (.of_forall one))
      (by linarith [right_le e ht (real 0)])
  · obtain ⟨s,K,_,b⟩ := w.recover_mass ht
    choose k pos m using fun y => v.eval_mass hz (f y)
    refine ⟨K * ∑ y ∈ s, k y,fun X => ?_⟩
    rw [mul_assoc]
    have nonneg := (V z).mass_nonneg X
    apply b _ _ (mul_nonneg (Finset.sum_nonneg (fun y _ => (pos y).le)) nonneg)
    intro y hy
    rw [eval]
    exact (m y X).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := k) (fun i _ => (pos i).le) hy) nonneg)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
