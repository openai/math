module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Club
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Twin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Value
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bridge

/-!
Upgrade expressions transfer; grade preserved
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

open Assembly Model
variable [Engine] [Nontrivial N] [Sound A]
variable {U : Model A.data} [Good U] {α : Apt N} {C : Cell Plane}

lemma Twin.polynomial {ι : Type*} (P : MvPolynomial ι (QpBar p))
    {x : ι → U.A w t} {y : ∀ z : A.World, ∀ s : A.View, ι → s.stage.model.A (z.seat s) t}
    (h : ∀ i, Twin (x i) (fun z s => y z s i)) :
    Twin (MvPolynomial.aeval x P) (fun z s => MvPolynomial.aeval (y z s) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact Twin.scalar (algebraMap _ (Cp p) c)
  | add _ _ f g => simp only [map_add]; exact f.add g
  | mul_X _ i f =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact f.mul (h i)

lemma value_twin {f : L → M} (h : ∀ B, w.Holds (0, t) (f ⁻¹' B))
    (P : UpgradeProgram p M) (α r) :
    Twin (w.value U P α t f r) (fun z s => (z.seat s).value P α t f r) := by
  unfold value Vertical.World.value Vertical.World.evalProgram
  apply Twin.polynomial
  intro i
  cases i with
  | inl i => exact (h _).twin.project ..
  | inr i => exact Twin.scalar (algebraMap _ (Cp p) (r i))

lemma Twin.grade_future {x : U.A w t} {y : Screen A t} (h : Twin x y)
    (g : Grade x b) : ∀ᶠ z in w.future, ∀ s, Grade (y z s) b := by
  refine seed fun _ c => ?_
  obtain ⟨v, k, f⟩ := attained (future_word (U.map c.le x))
  obtain ⟨X, f⟩ := f k.le
  rw [Good.map_trans] at f
  refine ⟨v, k, ?_⟩
  filter_upwards [h _ f, Val.future (f.grade.mp (Parapet.grade_map _ g))]
    with _ h g s
  exact (h s).grade.mpr (s.val (g _))

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
