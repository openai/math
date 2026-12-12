module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.HolomorphicPrimitives
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.BettiDerivatives
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PartialDerivatives

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Differentiating a period

For a moving regular representative x, its full primitive
has derivative which after correction is itself the primitive
for wind x. In particular this computes the derivative on periods.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ
variable {y : ℂ → B.U.Mark} {t z : ℂ}

variable {i : Option ι} (g : FourierGates B y t i)

def primitiveDerivative (x) (u : M.Fiber (y t)) := deriv (h.run g.toGlass u x) t

lemma run_der (u) (x) : HasDerivAt (h.run g.toGlass u x) (h.primitiveDerivative g x u) t :=
  (h.hol_run _ _ _).differentiableAt.hasDerivAt

lemma primitiveDerivative_step (u v) (e : G.U.loc (u : M.Fiber (y t)) = G.U.loc (v : M.Fiber (y t))) (x) :
    stepMat L.L e *ᵥ h.primitiveDerivative g x u = h.primitiveDerivative g x v :=
  ((stepMat L.L e).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h.run_der g u x)).unique
      ((h.run_der g v x).congr_of_eventuallyEq (h.run_step g.toGlass u v e x))

lemma LocalSheet.vert_primitiveDerivative {σ} (s : h.LocalSheet σ t z) (x) :
    HasDerivAt (fun w => h.primitiveDerivative g x (σ (t,w)))
      (riseV (h.sea (σ (t,z)) (L.weightedFormDerivative i x))) z := by
  have d := (riseV (m := n) (n := G.Index n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (s.δ_surf g x)
  refine mixed (s.hol_ray x) ?_ ?_ d
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually s.eventually]
      with w q
    refine (h.run_der g _ _).congr_of_eventuallyEq (q.slide_eq.mono fun r e => ?_)
    dsimp only [id] at e
    rw [run,e]
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually s.eventually]
      with _ q
    exact h.der_ray q.vertical x

lemma der_primitiveDerivative {v} (e : Branch (h.lens (y t)).z v z) (x) :
    HasDerivAt (h.primitiveDerivative g x ∘ v) (riseV (h.sea (v z) (L.weightedFormDerivative i x))) z := by
  obtain ⟨σ,s,a⟩ := h.sheet g.toGlass (v z)
  have k : ∀ᶠ w in 𝓝 z, (h.lens (y t)).z (v w) = w := e.2
  rw [k.self_of_nhds] at s a
  rw [← a]
  refine (s.vert_primitiveDerivative h g x).congr_of_eventuallyEq ?_
  have n := s.near; rw [a] at n
  filter_upwards [e.1.eventually n,k] with w m b
  rw [b] at m
  rw [Function.comp_apply,m]

lemma wind_ray (u) (x) :
    h.primitiveDerivative g x u + riseV (h.surf u (puff G i • x)) =
      h.ray u (L.wind i x) := by
  refine congrFun (h.hot_unique (f := fun v => h.primitiveDerivative g x v + riseV (h.surf v (puff G i • x)))
    ?_ (h.hot (y t) (specializeColumn (y t) (L.wind i x)))) u
  refine ⟨?_, fun v w e => ?_⟩
  · intro v z e
    change HasDerivAt _ (riseV (h.surf (v z) _)) _
    rw [surf_wind,map_add]
    exact (h.der_primitiveDerivative g e x).add
      ((riseV (m := n) (n := G.Index n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
        (h.vert_surf e (puff G i • x)))
  · rw [mulVec_add,h.primitiveDerivative_step]
    congr 1; exact h.step_note e _

include g in
lemma fiberPeriod_wind (x) :
    HasDerivAt (fun r => h.fiberPeriod (y r) (specializeColumn (y r) x))
      (h.fiberPeriod (y t) (specializeColumn (y t) (L.wind i x))) t := by
  let u := (h.lens (y t)).ne.some
  have e := congrArg baseV (h.wind_ray g u x)
  rw [map_add,rise_base,add_zero,ray,h.spark_base] at e
  rw [← e]
  exact ((baseV (m := n) (n := G.Index n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h.run_der g u x)).congr_of_eventuallyEq
      (.of_forall fun r => (h.spark_base (h.slide _ u r) _).symm)
