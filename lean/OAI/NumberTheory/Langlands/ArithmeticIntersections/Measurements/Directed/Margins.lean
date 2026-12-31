module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Rect
public import OAI.NumberTheory.Langlands.SingularNumbers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Voyage
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Regular.Expected

/-!
# Misc. side conditions for reading the price theorem
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

namespace Runs

variable {C : Ac.{0}} [Tensor C] {A B U V : Ports C} {t : ℝ} {c d : NNReal}

theorem instantPre (hu : U.At t c) (hv : V.At t d) (g : Mor V.obj U.obj)
    {f} (h : Runs (A ⊗ₚ U) B f) :
    Runs (A ⊗ₚ V) B ((A.obj ◁ₐ g) ≫ₐ f) :=
  ((Runs.id A).tensor (.instant hv hu g)).seq h

theorem instantPost (hu : U.At t c) (hv : V.At t d) (g : Mor U.obj V.obj)
    {f} (h : Runs A (B ⊗ₚ U) f) :
    Runs A (B ⊗ₚ V) (f ≫ₐ (B.obj ◁ₐ g)) :=
  h.seq ((Runs.id B).tensor (.instant hu hv g))

theorem bundleIn (hu : U.At t c) {f} (h : Runs (A ⊗ₚ U) B f) :
    Runs (A ⊗ₚ .leaf U.obj t c) B f := by
  have k := h.instantPre hu (V := .leaf U.obj t c) .leaf (aid _)
  simpa using k

theorem bundleOut (hu : U.At t c) {f} (h : Runs A (B ⊗ₚ U) f) :
    Runs A (B ⊗ₚ .leaf U.obj t c) f := by
  have k := h.instantPost hu (V := .leaf U.obj t c) .leaf (aid _)
  simpa using k

end Runs

namespace Clips

theorem tariff_linear {P : Type} [Finite P] (L : P → Type) :
    ∃ g : ((i : P) → L i → ℝ) →ₗ[ℝ] (((i : P) → L i) → ℝ), ∀ s, g s = tariff s := by
  cases nonempty_fintype P
  let g : ((i : P) → L i → ℝ) →ₗ[ℝ] (((i : P) → L i) → ℝ) := {
    toFun := tariff
    map_add' := fun _ _ => by ext; simp [tariff,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
    map_smul' := fun _ _ => by ext; simp [tariff,finsum_eq_sum_of_fintype,Finset.mul_sum]
  }
  exact ⟨g, fun _ => rfl⟩

end Clips

namespace Folio
open MeasureTheory Set
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] {X Y : C}

theorem genericLaw (F : Score (Sb X)) (G : Score (Sb Y)) (f : Mor X Y) :
    (∀ s t : ℝ, (pairSingLaw F G f).real (Ici s ×ˢ Ici t) =
      rk (f.factor.push (F.ge s) ⊓ f.range.incl.pull (G.ge t))) ∧
    (∀ A : Set ℝ, MeasurableSet A →
      singLaw F G f A = pairSingLaw F G f ((fun p => p.1 - p.2) ⁻¹' A)) :=
  ⟨Score.pairLaw_real_Ici_prod_Ici _ _, fun _ h => Measure.map_apply (by fun_prop) h⟩

namespace Stair

open Analysis.Langlands
open Arith Clips
variable {R : Arith} {W : Set R.Place} {A B : Bank} {N L : Type}
  [SlopeTensor R] [∀ v : W, v.val.Central] [Finite L]

theorem nightIntegral {q : System W N} {r} (hq : q.Law r)
    (X : Stair W A) (Y : Stair W B) (v : W) (d : Ticket A B N L)
    {f : L → Mor X.obj Y.obj} (hs : d.format.LocalSum d.score)
    (hf : ∀ i, Runs ((X.l v).ports d.src) ((Y.l v).ports d.tgt) (atPlace v (f i))) :
    UpperIntegrable (fun w => wExtend (X.night Y q f v w d)) (q.world v).law :=
  (hq.regular v).upperIntegral _ (charge_ok d (X.l v).base (Y.l v).base
    ⟨X.bounded,Y.bounded,hs,hf⟩)

end Stair

end Folio

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
