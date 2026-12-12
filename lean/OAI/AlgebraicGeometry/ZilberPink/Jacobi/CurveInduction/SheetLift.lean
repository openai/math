module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Frame
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifting a wave on the bed to all sheets

Adapts `FlagGeneration.CurveDetection.Specialization`. `reach` adapted from `FlagGeneration.CurveDetection.CoefficientsNormalParameter` bedCoast.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

abbrev reach : Coast c.B.D c.B.U where
  F := c.B.H
  base := c.B.base
  loc := c.B.loc
  t := c.B.X none
  smooth := c.B.edge.smooth
  zero := c.B.edge.zero
  away := c.B.edge.away

def drop : C(c.U.Mark,c.Z.Pt) := c.gap.loc.pt.comp c.U.loc

variable {n : Type} [DecidableEq n] [Fintype n]
variable {L : Coeff c.U n} {W : Coeff c.B.U (c.Row × n)} {x : c.B.D.Pt}
variable (D : Induced c.down c.bar L W) (a : c.reach.Wave x)

lemma waves_above (j : c.Row) :
    ∀ i, c.pi.pt (c.drop (D.sheetLift j (a.lift i))) = c.reach.wet (a.lift i) := fun _ =>
  (c.down_pt _).symm.trans (congrArg _ (D.sheetLift_over ..))

lemma read_wave :
    ContinuousOn a.ray.z (Set.Ioi 0) ∧
      ∀ i, 0 < i → Puiseux.q (a.ray.z i) = c.reach.wet (a.lift i) c.reach.t := by
  have v i (hi : 0 < i) :
      a.ray.point i c.reach.edge.t = c.reach.wet (a.lift i) c.reach.t := by
    rw [a.loc _ hi]; rfl
  have n i hi := (v i hi).trans_ne (c.reach.wet_ne _)
  exact ⟨a.runs.arg.mono (fun i => n i),
    fun i hi => (a.runs.exp i (n i hi)).trans (v i hi)⟩

lemma lip_q (j) (i) (hi : 0 < i) :
    Puiseux.q (a.ray.z i) = c.drop (D.sheetLift j (a.lift i)) c.q := by
  rw [(c.read_wave a).2 _ hi, ← c.waves_above D a j]; rfl

/-- Lifts along positive-index marks specializing to some array on the closed fiber. -/
lemma waves :
    ∃ z : c.Row → c.Z.Pt,
      (∀ j, c.pi.pt (z j) = c.B.base.pt x) ∧ Function.Injective z ∧
      (∀ y, c.pi.pt y = c.B.base.pt x → y ∈ Set.range z) ∧
      ∀ j, Tendsto (fun i => c.drop (D.sheetLift j (a.lift i))) (𝓝[>] 0) (𝓝 (z j)) := by
  let p : C(I,c.B.H.Pt) := (c.reach.path a).toContinuousMap
  let f j i := c.drop (D.sheetLift j (a.lift i))
  have above j i (hi : 0 < i) : c.pi.pt (f j i) = p i :=
    (c.waves_above D a j i).trans (c.reach.profile_pos _ _ _ hi).symm
  have : ContractibleSpace I :=
    (convex_Icc _ _).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  have : LocallyPathConnectedSpace I := (convex_Icc _ _).locallyPathConnectedSpace
  choose l el zl using fun j =>
    (c.covering.existsUnique_continuousMap_lifts p _ _ (above j _ zero_lt_one)).exists
  refine ⟨fun j => l j 0, fun j => (congrFun (zl j) 0).trans (c.reach.path a).source,
    ?_, ?_, ?_⟩
  · intro j k e
    have r := c.covering.eq_of_comp_eq (l j).continuous (l k).continuous
      ((zl j).trans (zl k).symm) 0 e
    exact D.sheetLift_inj _ (c.gap.inj ((el j).symm.trans ((congrFun r 1).trans (el k))))
  · intro y ey
    obtain ⟨m,ey',pm⟩ := (c.covering.existsUnique_continuousMap_lifts p _ _
      (ey.trans (c.reach.path a).source.symm)).exists
    obtain ⟨w,ew,r⟩ := c.fill _ _ ((congrFun pm 1).trans (c.reach.path a).target)
    obtain ⟨j,rfl⟩ := D.sheetLift_surj (a.lift 1) w r
    have h := c.covering.eq_of_comp_eq (l j).continuous m.continuous
      ((zl j).trans pm.symm) 1 ((el j).trans ew)
    exact ⟨j,(congrFun h 0).trans ey'⟩
  · intro j
    have u : Set.EqOn (l j) (f j) (Set.Ioi 0) :=
      c.covering.eqOn_of_comp_eqOn isPreconnected_Ioi (l j).continuous.continuousOn
        ((c.drop.continuous.comp (D.sheetLift j).continuous).comp_continuousOn a.cont)
        (fun i hi => (congrFun (zl j) i).trans (above j i hi).symm)
        (show (0:I)<1 from zero_lt_one) (el j)
    exact ((l j).continuous.continuousAt (x := 0)).continuousWithinAt.tendsto.congr'
      (eventually_mem_nhdsWithin.mono u)

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
