module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Lift on a slice

Credits as throughout, also like Seat, FlagGeneration.Coefficients.Tail high_lift.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open _root_.Topology Filter Metric
open scoped ContinuousMap

lemma extend_slice (P : Plain E ι) {x : ℝ} {r : ℝ} (rp : 0 < r)
    {s : Set ℝ} (hx : x ∈ s)
    {g : ℝ → P.H.Mark} (gc : ContinuousWithinAt g s x)
    (f : ℂ → ι → ℂ)
    (fa : ∀ z i, AnalyticAt ℂ (fun w => f w i) z)
    (ok : ∀ z ∈ ball (x:ℂ) r, f z ∈ P.good)
    (eq : ∀ y ∈ s, xy P (g y) = f y) :
    ∃ h : ℂ → P.H.Mark, (∀ z ∈ ball (x:ℂ) r, Slice P h z) ∧
      ∀ᶠ (y : ℝ) in 𝓝[s] x, h y = g y := by
  classical
  let U := ball (x:ℂ) r
  have xU : (x:ℂ) ∈ U := mem_ball_self rp
  have op : IsOpen U := isOpen_ball
  have : ContractibleSpace U := (convex_ball ..).contractibleSpace ⟨_,xU⟩
  have := op.locallyPathConnectedSpace
  let q : C(U,P.H.Pt) := ⟨fun z => P.point _ (ok _ z.prop), by
    apply P.continuous_of_coord
    simp_rw [P.coord_point]
    exact continuous_pi fun i => (continuous_iff_continuousAt.mpr
      (fun z => (fa z i).continuousAt)).comp continuous_subtype_val⟩
  obtain ⟨k,⟨e,l⟩,-⟩ := P.H.covering.existsUnique_continuousMap_lifts q ⟨_,xU⟩ (g x) (by
    apply P.injective_coord
    exact (eq _ hx).trans (P.coord_point _ (ok _ xU)).symm)
  let h z := if hz : z ∈ U then k ⟨z,hz⟩ else g x
  have hc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr
    (k.continuous.congr fun z => (show h z = k z from dite_eq_left z.prop).symm)
  have he z (hz : z ∈ U) : xy P (h z) = f z := by
    rw [show h z = _ from dite_eq_left hz]
    exact (congrArg P.coord (congrFun l ⟨z,hz⟩)).trans (P.coord_point _ (ok _ hz))
  refine ⟨h, fun z hz => ⟨hc.continuousAt (op.mem_nhds hz),
    fun i => (fa z i).congr ((op.eventually_mem hz).mono fun w hw => (congrFun (he w hw) i).symm)⟩,
    ?_⟩
  obtain ⟨b,hb',eb⟩ := P.H.covering.isLocalHomeomorph (g x)
  have hb := b.open_source.mem_nhds hb'
  have i : b.source.InjOn P.H.loc := by rw [eb]; exact b.injOn
  have tend : Tendsto Complex.ofReal (𝓝[s] x) (𝓝 (x:ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt
  have m : b.source ∈ 𝓝 (h x) := by rwa [show h x = _ from dite_eq_left xU,e]
  filter_upwards [tend (op.mem_nhds xU), gc hb, tend (hc.continuousAt (op.mem_nhds xU) m),
    self_mem_nhdsWithin] with y hy gy ly ys
  exact i ly gy (P.injective_coord ((he _ hy).trans (eq y ys).symm))

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
