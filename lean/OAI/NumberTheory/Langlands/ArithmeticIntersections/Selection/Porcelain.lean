module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.DyeAE
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.DyePool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool.Smooth.PoolFiber
import OAI.NumberTheory.Langlands.EN.PixelMap.PixelPatch

/-!
# Continuous fiberwise selection

We assume that fiberwise clean states that are regular are smooth
and everywhere clean. This will come from uniform integrability of
the family of displacement laws when they are Gaussian of bounded
variance.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN MeasureTheory

variable {K L : LabelKit}
    {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]

structure Porcelain (G : Geo L) (μ : Measure Ω) (H : Ω → Geo L)
    extends PixelAmbient G μ H where
  dye (ω) : Dye (H ω)
  polish {A} {x : State G A} :
    (∀ᵐ ω ∂μ, (dye ω).clean (image x ω)) → toPixelMap.Reg x →
      Smooth x ∧ ∀ ω, (dye ω).clean (image x ω)

namespace Porcelain

variable {G : Geo L} {μ : Measure Ω} {H : Ω → Geo L}
    (E : Porcelain G μ H) (R : Grid K L)

def tint : Dye G := Dye.ae E.toPixelMap E.dye

abbrev pool := E.tint.pool R

theorem smooth : (E.pool R).Smooth E.toPixelAmbient := by
  intro A x hx t ht
  exact (E.polish ((E.tint.mem_pool x t).mp hx).2 ht).1

abbrev pixels := (E.smooth R).pixels

variable {A : Lab K}

theorem clean_image {x : State (E.pool R).geo A} (hx : (E.pixels R).Reg x) (ω t) :
    (E.dye ω).clean (E.image ((E.pool R).rep x t) ω) :=
  (E.polish (E.tint.clean_rep x t) (((E.smooth R).reg_iff x t).mp hx)).2 ω

theorem clean_report (ω) (x : State ((E.pixels R).fiber ω) A) (t) :
    (E.dye ω).clean ((E.smooth R).report ω x t) := by
  refine ((E.smooth R).report_consistent ω x).clean (t := 1) ?_ t
  rw [Pool.Smooth.report_one]
  refine closure_minimal (s := {y | ((E.pixels R).core ω).mem y})
    (t := {y | (E.dye ω).clean (repeated y)}) ?_ ((E.dye ω).closed _) x.2
  rintro _ ⟨y,h,rfl⟩
  change (E.dye ω).clean _
  rw [(E.smooth R).image_eq]
  exact E.clean_image R h ω 1

theorem pixels_pasting (hp : E.Pasting) : (E.pixels R).Pasting := by
  intro s hs A x y
  let P := E.pool R
  choose z hz using (fun t => hp hs (P.rep x t) (P.rep y t))
  have k (t) : E.Patch s (P.rep x t) (P.rep y t) (z t) := hz t
  have hc : R.Consistent z := by
    filter_upwards [P.consistent (P.mem_rep x), P.consistent (P.mem_rep y)] with d hx hy
    have h := ((k d.lhs).tens (k d.rhs)).push (R.combine d A)
    rw [hx,hy] at h
    exact h.unique (k _)
  have hm : P.mem z :=
    ⟨hc, (k 1).preserves (p := fun ω => (E.dye ω).clean)
      (E.tint.clean_rep x 1) (E.tint.clean_rep y 1)⟩
  refine ⟨P.ofFamily hm, ?_⟩
  filter_upwards [hz 1] with ω h
  simpa only [← repeated_inj.eq_iff, (E.smooth R).image_eq, P, Pool.rep_ofFamily] using h

end Porcelain
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
