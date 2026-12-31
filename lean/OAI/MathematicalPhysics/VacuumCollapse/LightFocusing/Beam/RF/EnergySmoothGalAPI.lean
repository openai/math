module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Closure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Paint

/-!
# All orders at a fixed family member

A Galerkin limit inherits classical Sobolev bounds of every order on smooth
data. These estimates don't need any uniformity in the statistical frequency
or family index.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false

@[expose] public section

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open SmoothBranching.Stat.Rf.Energy
open scoped SmoothBranching.FastInstances

class SmoothGalAPI : Prop where
  all [QTAPI] {I : Type} [Fintype I] {X : Indices}
    (P : Paint) [P.Law] {s : Sys I X} (g : Core P s)
    (pert : ∀ t b z, z.2 ≠ 0 → Perturbed s t b z)
    {N : ℝ} (hN : 1 ≤ N) {w : FSeq 3 I} (hw : ∀ m, Fits (vsob m) w)
    {v} (h : InheritsGal s N w v) (m : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 1, Ball (vsob m) (v t) C

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
