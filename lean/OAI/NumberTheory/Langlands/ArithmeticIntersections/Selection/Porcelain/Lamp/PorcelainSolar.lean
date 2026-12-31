module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Porcelain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.WorldPool

/-!
# Selection with specialization

Specialization on ambient spaces preserves the dye; therefore it
induces specialization on the selected spaces, fiberwise too.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Porcelain

open EN MeasureTheory

variable {K L : LabelKit}
    {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω}
    {G H : Geo L} {F : Ω → Geo L}

/-- A compatible ambient specialization. -/
structure Lamp (E : Porcelain H μ F) (D : Dye G) where
  sun : Solar G H
  fiber (ω) : Solar G (F ω)
  image {A} (x : State G A) (ω) : E.image (sun x) ω = fiber ω x
  clean {A} {x : State G A} (ω) : D.clean x → (E.dye ω).clean (fiber ω x)

namespace Lamp

variable {E : Porcelain H μ F} {D : Dye G}
    (S : Lamp E D) (R : Grid K L) {A : Lab K}

theorem tint_clean {A} {x : State G A} (h : D.clean x) : E.tint.clean (S.sun x) :=
  Filter.Eventually.of_forall fun ω => by rw [S.image]; exact S.clean ω h

theorem reg {A} (x : State G A) : E.Reg (S.sun x) :=
  ⟨dist x 0, Filter.Eventually.of_forall fun ω => by rw [S.image, (S.fiber ω).norm]⟩

theorem stable : (D.pool R).Stable (E.pool R) S.sun :=
  fun _ _ h => ⟨Grid.consistent_solar S.sun h.1, S.tint_clean h.2⟩

abbrev solar := (S.stable R).solar

theorem solar_reg (x : State (D.pool R).geo A) :
    (E.pixels R).Reg (S.solar R x) :=
  S.reg (repeated x.1)

theorem eval_dist (x y : State (D.pool R).geo A) (ω) :
    dist ((E.pixels R).eval ω (S.solar R x)) ((E.pixels R).eval ω (S.solar R y)) =
      dist (S.fiber ω (repeated x.1)) (S.fiber ω (repeated y.1)) := by
  rw [(E.pixels R).dist_eval ω (S.solar_reg R x) (S.solar_reg R y), ← S.image, ← S.image]
  rfl

def fiberSolar (ω) : Solar (D.pool R).geo ((E.pixels R).fiber ω) where
  app x := (E.pixels R).eval ω (S.solar R x)
  norm {A} x := by
    rw [← (E.pixels R).eval_zero ω A,
      (E.pixels R).dist_eval ω (S.solar_reg R x) ((E.pixels R).reg_zero A),
      (E.pixels R).image_zero]
    change dist (E.image (S.sun (repeated x.1)) ω) 0 = _
    rw [S.image, (S.fiber ω).norm]
    rfl
  dist_le x y := by
    rw [S.eval_dist]
    exact (S.fiber ω).dist_le (repeated x.1) (repeated y.1)
  map_push e x := by
    rw [Solar.map_push, (E.pixels R).eval_push ω e (S.solar_reg R x)]
  map_tens x y := by
    rw [Solar.map_tens, (E.pixels R).eval_tens ω (S.solar_reg R x) (S.solar_reg R y)]
  map_warm x t := by
    rw [Solar.map_warm, (E.pixels R).eval_warm ω t (S.solar_reg R x)]

theorem report_fiber (ω) (x : State (D.pool R).geo A) (t) :
    (E.smooth R).report ω (S.fiberSolar R ω x) t = S.fiber ω ((D.pool R).rep x t) := by
  refine ((E.smooth R).report_eval ω (S.solar_reg R x) t).trans ?_
  rw [(S.stable R).rep_solar, S.image]

end Lamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Porcelain
