module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Bisque
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft.Spans
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # The selected prints span Gaussian parallel tapes -/

public section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands ArithmeticIntersections
open ProbabilityTheory Selection EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}

private theorem rk_zero_of_gaussian {A} {x : S A} {v}
    (h : displacement 0 x = gaussianReal 0 v) :
    rk x = 0 := by
  have e := integral_displacement 0 x
  rw [h] at e
  simpa using e.symm

private theorem select {K L : LabelKit} {R : Selection.Grid K L} {G : Geo L}
    {F : SGFun L.groupoid (Row.core C)} (d : Dye G) (p : Print G S F 1)
    {A : Lab K} {x : ∀ t, S (F.row (R.part t A))} (hx : R.Coherent F (A := A) x)
    (hex : ∀ t, ∃ z, d.clean z ∧ p z = x t) :
    ∃ y, ∀ t, (d.pool R).stamp p t y = x t := by
  choose z hz he using hex
  have hm : (d.pool R).mem z :=
    ⟨(R.coherent_print p z).mp ((funext he).symm ▸ hx), hz _⟩
  refine ⟨(d.pool R).ofFamily hm, fun t => ?_⟩
  show p ((d.pool R).rep _ t) = _
  rw [Pool.rep_ofFamily, he]

end OAI.NumberTheory.Langlands
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

open ProbabilityTheory

theorem spans : h.draft.Spans where
  line := h.line
  wovenGen := h.wovenGen
  wovenLoc v := h.wovenLoc v
  gen x hw hp hg := by
    refine select h.dye h.rail.stamp hw (fun t => ?_)
    have : B.R.generic.Pure :=
      (Stock.theory Empty.elim (fun i => i.elim)).pure
    specialize hp t
    rw [h.line] at hp
    have e := h.rail.stamp_extract (x t) ((LMS.centered_iff_rk _ _).mpr (rk_zero_of_gaussian (hg t))) hp
    refine ⟨_, ?_, e⟩
    show IsGaussian (displacement 0 (h.rail.stamp _))
    rw [e, hg]
    infer_instance
  loc v _ x hw hp hg := by
    refine select (h.tile v).tint (h.loc v).stamp hw (fun t => ?_)
    have hc := (v.sections.centered_iff (x t)).mpr
      ((hg t).mono (fun _ => rk_zero_of_gaussian))
    specialize hp t
    rw [h.lineLoc] at hp
    have e := (h.loc v).stamp_extract (x t) hc hp
    refine ⟨_, (h.clean_iff _).mpr ?_, e⟩
    rw [e]
    exact hg t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
