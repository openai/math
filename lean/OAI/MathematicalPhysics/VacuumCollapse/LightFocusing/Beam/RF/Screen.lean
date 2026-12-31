module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.PairModel
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Forecast
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Regularity

/-!
# Statistical evolution and optical screening on the slab

End-user renderer specification. It takes as input:

* a fixed atlas and evolution setup (`Valid`),
* a model spectrum (local covariance and transport hypotheses),
* initial data indexed by tosses in a sampling session; they must
  be prepared for the target covariance (`Seedable` for any matching
  encoding of the initial covariance),
* a minus-first-order observation slot.

Then, for good tosses (session filter), it gives:

* a solution on the slab with those data, extended smoothly
  beyond, and with quantitative jet bounds;
* the solution is exactly packed on the slab;
* for any metric read out of the observation slot locally on a chart,
  a priori bounds and the short-line laws required for optical stability.

Tosses, spectra, solution, estimates, etc. use the same ultrapower
conventions as Rf. Smoothness, the equation and packing are
actual, not internal-finite-order surrogate properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Optic Optic.Law Set Filter
open SmoothBranching.DeckStat.Rh (Session Toss Spect)

section
variable [Freq] {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J] {X : Indices}

structure Screened (p : StageSetup Y I X) (O : Slot I J)
    (w : Hy (FSeq 3 I)) (u : Hy (ℝ → FSeq 3 I)) : Prop
    extends RegularSolution p.sys u where
  smooth : Ev (PathSmooth u)
  initial : Ev (u 0 = w)
  packed : Ev (∀ t ∈ Icc 0 1, p.cell.proj (u t) = u t)
  report (i : Disk Y) {U : Set (V 3)} : IsOpen U → U ⊆ orbit i Rad.buffer →
    ∀ {g : Optic.G} {a : Hy Optic.G}, Regular U g → Ev (Regular U a) →
      Reads U O u g a → Report U g a

end

class Screening : Prop where
  render [Freq] [Later] (S : Session) {Y : Mfd 3} [Pack Y] {I J : Type} [Fintype I] [Fintype J]
    {X : Indices} {p : StageSetup Y I X} {q : Hy (Spectrum I)}
    (hp : Valid p) (hq : PairModel p q) (hl : QuadraticLength p.base)
    (O : Slot I J) (ho : Layer Y (-1) O.op O.top)
    (w : Toss → Hy (FSeq 3 I))
    (hs : ∀ q' : Spect I, Birth.Forecast p.cell (qsum q 0) q' → Birth.Seedable S q' w)
    (hw : ∀ᶠ ω in S.hp, Ev (p.cell.proj (w ω) = w ω)) :
    ∀ᶠ ω in S.hp, ∃ u, Screened p O (w ω) u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
