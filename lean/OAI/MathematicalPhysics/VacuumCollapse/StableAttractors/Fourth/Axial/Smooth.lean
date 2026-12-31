module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialCoef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.ProofFrame

-- internal

/-!
# Basic calculus on optical boxes

This file provides selected results of the axial algebra proof:
coordinate calculus, brackets, and coefficient smoothness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section

public section

variable {B : Box} {x : X 4} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem reg_pull (h : B.Valid) (hx : x ∈ B.dom)
    (i : Fin 4) {f : X 4 → V} (hf : DifferentiableAt ℝ f (B.y x)) :
    B.reg i (f ∘ B.y) x = pd i f (B.y x) := /-impl-/
  ChartCalc.reg_pull h hx i hf

theorem bracket_vec (h : B.Valid) (hx : x ∈ B.dom) (a b i) :
    B.der a (fun y => B.fr b y i) x - B.der b (fun y => B.fr a y i) x =
      ∑ c, CF.br a b c B x * B.fr c x i := /-impl-/
  ChartCalc.bracket_vec h hx a b i

theorem bracket_der (h : B.Valid) (hx : x ∈ B.dom) (a b)
    {f : X 4 → V} (hf : CAt 2 f x) :
    B.der a (B.der b f) x - B.der b (B.der a f) x =
      ∑ c, CF.br a b c B x • B.der c f x := /-impl-/
  ChartCalc.bracket_der h hx a b hf

/-- Brackets of D or screen directions have only screen components. -/
theorem bracket_screen (h : B.Valid) (hx : x ∈ B.dom)
    {a b} (ha : a ≠ 1) (hb : b ≠ 1) :
    CF.br a b 0 B x = 0 ∧ CF.br a b 1 B x = 0 := /-impl-/
  ChartCalc.bracket_screen h hx ha hb

theorem Generated.smooth {f} (hf : Generated f) (h : B.Valid) :
    COn ⊤ (f B) B.dom := /-impl-/
  fun _ hx => ChartCalc.smooth_gen h hx hf

theorem Coef.smooth (c : Coef) (h : B.Valid) :
    COn ⊤ (c.val B) B.dom := c.generated.smooth h

theorem Mark.generated {k f} (h : Mark k f) : Generated f := /-impl-/
  Generated.mark h

theorem Tagged.generated {n k f} (h : Tagged n k f) : Generated f := /-impl-/
  Generated.tagged h

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
