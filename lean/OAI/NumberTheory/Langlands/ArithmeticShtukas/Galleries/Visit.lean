module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race

/-!
# Visit portrait

`exposed`: identification of the **actual reduction** of
**every** horizontal cut's visit with the reduction through that
Origin's SkySample on the P1 specialization.
Thus when reading that Origin via Harrier this measures via
that very repetition. All widths, all donors; positive
orientation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

section
variable {R : Arith} [SlopeTensor R] [NeutralTensor R] {v : R.Place} [v.Central]
    [v.canSpec.Good] {S : R.wires.Sub}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
    {F : TFun R.N (FB C)}
    (r : Still S.sys F) (s : SkySample v C)

/-- Identification at every window via the literal change-of-name
induced by equality of projection with F. -/
def Exposed : Prop :=
  ∃ h : s.projection = F, ∀ (w : ℝ) {X} (x : S.sys.pred X),
    genRed w (r x) =
      (h ▸ s.F.sub (v.canSpec.spT (R.ofN X) (S.incl x) w) : Sb (win w (F X)))

theorem expose (h : s.projection = F)
    (a : ∃ t : Still S.sys s.projection, s.Portrays t ∧ HEq t r) :
    Exposed r s := by
  subst F
  obtain ⟨t,p,e⟩ := a
  obtain rfl := eq_of_heq e
  refine ⟨rfl,fun w _ x => ?_⟩
  rw [show t x = _ from p x]
  exact Specialization.genRed_spGen ..
end

section
variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] [HaveStabilizers]
    (W : Olympus g) [W.Remarkable]
    (d : Donor W.T.K) (h : d.p ∉ g.S₀)

/-- Exposure of the whole visit. -/
theorem exposed :
    letI := W.center d.p
    Exposed (S := W.T.D.sub) (F := (W.o d h).cast) (W.visitEmb d h)
      (W.toPalace.root d.p d.eval).s :=
  letI := W.center d.p
  expose _ _ (W.toPalace.root d.p d.eval).landed.cast.symm (W.harmonic d h).1
end

section
open _root_.MeasureTheory

variable {R : Arith} [SlopeTensor R] (v : R.Place) [v.Central] [Full R]
    [Serre.Available.{0}] [LocalLimitsKit.{0,0}]
    {I : Type} (U : UFrame I) (e : v.Eval)

local notation "S" => SpoolData.length R.N
local notation "sp" => U.lowSpool e.asLocal S v.formalN (v.evlen_formalN e.asLocal)

/-- Under Harrier spelling even of the physical wires. Both sides:
cuts on a window of a diagonal spool wire. Thus one can use
`exposed` as-is: the raw cut formula applies in this spelling
without any isomorphism (equality transport to and from such a
spelling does not count as iso). -/
theorem pin (X : R.N) (w : ℝ) (u : Sb (win w (v.formalN X))) :
    ((pointSample R v U e).F.sub u :
      Sb (win w (sp ((U.spoolDiagonal S) X)))) =
      (U.repeating (Measure.dirac e.asLocal)).plan.sub _ (fun _ => u) :=
  U.repeatMap_sub ..

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
