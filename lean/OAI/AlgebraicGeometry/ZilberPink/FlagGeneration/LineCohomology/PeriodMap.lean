module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LoopGenerators

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The hot primitive, periods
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

def normalizedPrimitive (b : B.U.Mark) (u : M.Fiber b) : Col n ℂ →ₗ[ℂ] (Sp) where
  toFun a := (h.existsEquivariantPrimitive b a).choose u
  map_add' x y := by
    have p := (h.existsEquivariantPrimitive b x).choose_spec
    have q := (h.existsEquivariantPrimitive b y).choose_spec
    refine congrFun (h.hot_unique (h.existsEquivariantPrimitive b (x+y)).choose_spec
      (g := fun u => (h.existsEquivariantPrimitive b x).choose u + (h.existsEquivariantPrimitive b y).choose u) ?_) u
    refine ⟨fun e => ?_, fun s t e => ?_⟩
    · rw [map_add,map_add]
      exact (p.warm e).add (q.warm e)
    · rw [mulVec_add,p.law s t e,q.law s t e]
  map_smul' r x := by
    have p := (h.existsEquivariantPrimitive b x).choose_spec
    refine congrFun (h.hot_unique (h.existsEquivariantPrimitive b (r • x)).choose_spec
      (g := fun u => r • (h.existsEquivariantPrimitive b x).choose u) ?_) u
    refine ⟨fun e => ?_, fun s t e => ?_⟩
    · rw [map_smul,map_smul]
      exact (p.warm e).const_smul r
    · rw [mulVec_smul,p.law s t e]

lemma hot (b) (a) : h.Hot a (fun u => h.normalizedPrimitive b u a) :=
  (h.existsEquivariantPrimitive b a).choose_spec

/-- Period coordinates. -/
def fiberPeriod (b : B.U.Mark) : Col n ℂ →ₗ[ℂ] (G.Index n → ℂ) :=
  baseV.comp (h.normalizedPrimitive b (h.lens b).ne.some)

lemma spark_base (u : M.Fiber b) (a) : baseV (h.normalizedPrimitive b u a) = h.fiberPeriod b a :=
  h.warm_base (h.hot b a).warm u (h.lens b).ne.some

lemma spark_step (u : M.Fiber b) (v : M.Fiber c) (e : G.U.loc u = G.U.loc v) (a) :
    stepMat L.L e *ᵥ h.normalizedPrimitive b u a = h.normalizedPrimitive c v a :=
  h.hot_cross (h.hot _ _) (h.hot _ _) u v e

lemma fiberPeriod_step (e : B.U.loc b = B.U.loc c) (a) :
    stepMat L.X e *ᵥ h.fiberPeriod b a = h.fiberPeriod c a := by
  let u := (h.lens b).ne.some
  have m := (h.lens b).mem u
  rw [show plane G (place B b) = plane G (place B c) by unfold place; rw [e],
    ← (h.lens c).range_z] at m
  obtain ⟨v,z⟩ := m
  have t := congrArg baseV (h.spark_step u v (h.same e z.symm) a)
  rwa [h.step_base,h.spark_base,h.spark_base] at t

lemma spark_D (u : M.Fiber b) (x) :
    h.normalizedPrimitive b u ((L.page (place B b)).D x) = riseV (L.bell (h.lens b) u x) := by
  refine congrFun (h.hot_unique (h.hot b _)
    (g := fun y => riseV (L.bell (h.lens b) y x)) ?_) u
  refine ⟨?_,fun _ _ e => h.step_bell e _⟩
  intro y t e
  have d := (riseV (n := G.Index n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h.der_bell (h.lens b) e x)
  exact d

lemma fiberPeriod_D (b) (x) : h.fiberPeriod b ((L.page (place B b)).D x) = 0 := by
  rw [← h.spark_base (h.lens b).ne.some, h.spark_D]; exact rise_base _

lemma fiberPeriod_cl (b) {a} (p : Plus a) :
    h.fiberPeriod b (pack 0 ((L.page (place B b)).cl a)) = h.fiberPeriod b a := by
  rw [(h.reg _).pack_cl p,map_sub,h.fiberPeriod_D,sub_zero]
