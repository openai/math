module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic

/-!
# Exponential map and lattices – definitions

The exponential homomorphism is characterized on lines: `t ↦ exp (t • v)` must have
velocity `v` at `0`. We express velocity at a point through the ring of real curves
differentiable at zero, or equivalently (locally at zero) through any affine chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Common.Arch

variable (K : Type) [RCLike K]

/-- Real curves differentiable at zero. -/
def curves : Subring (ℝ → K) where
  carrier := {f | DifferentiableAt ℝ f 0}
  zero_mem' := differentiableAt_const _
  one_mem' := differentiableAt_const _
  add_mem' := DifferentiableAt.add
  mul_mem' := DifferentiableAt.mul
  neg_mem' := DifferentiableAt.neg

def curvesConst : K →+* curves K where
  toFun c := ⟨fun _ => c, differentiableAt_const _⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def curvesEval (t : ℝ) : curves K →+* K :=
  (Pi.evalRingHom _ t).comp (curves K).subtype

/-- Velocity together with value, i.e. first jet. -/
def curvesJet : curves K →+* DualNumber K where
  toFun x := ⟨x.val 0, deriv x.val 0⟩
  map_zero' := TrivSqZeroExt.ext rfl (deriv_const _ (0 : K))
  map_one' := TrivSqZeroExt.ext rfl (deriv_const _ (1 : K))
  map_add' x y := TrivSqZeroExt.ext rfl (deriv_add x.prop y.prop)
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    change deriv (x.val * y.val) 0 =
      x.val 0 * deriv y.val 0 + deriv x.val 0 * y.val 0
    rw [deriv_mul x.prop y.prop, add_comm]

lemma curvesJet_const :
    (curvesJet K).comp (curvesConst K) = algebraMap K (DualNumber K) := by
  refine RingHom.ext (fun c => ?_)
  exact TrivSqZeroExt.ext rfl (deriv_const _ c)

end BSD.Common.Arch

namespace BSD.Common.GS

open Arch

variable {K : Type} [RCLike K] (G : GS K)

/-- A real curve on the group, through zero with velocity v at zero.
Uses only its germ. -/
def HasVelocity (c : ℝ → G.pt (.id _)) (v : G.Lie) : Prop :=
  ∃ x : G.pt (curvesConst K),
    (∀ᶠ t in 𝓝 (0 : ℝ), G.map (g := RingHom.id K) (curvesEval K t) rfl x = c t) ∧
    G.map _ (curvesJet_const K) x = v.val

def IsExp (f : G.Lie →+ G.pt (.id _)) : Prop :=
  ∀ v : G.Lie, G.HasVelocity (fun (t : ℝ) => f (t • v)) v

/-- The exponential map, for algebraic groups. We use a default homomorphism
outside the intended setting. -/
def exp : G.Lie →+ G.pt (.id _) :=
  Classical.epsilon G.IsExp

/-- The exponential lattice. -/
def lattice : Submodule ℤ G.Lie := LinearMap.ker G.exp.toIntLinearMap

lemma mem_lattice (x : G.Lie) : x ∈ G.lattice ↔ G.exp x = 0 := Iff.rfl

variable {R : Type} [CommRing R]

/-- Exponential map after base change. -/
abbrev expOver (X : GS R) (K : Type) [RCLike K] [Algebra R K] :
    X.LieOver K →+ X.pts K :=
  (X.bc (algebraMap R K)).exp

/-- Integral Betti lattice, identified with the lattice of complex periods. -/
abbrev betti [Algebra R ℂ] (X : GS R) : Submodule ℤ (X.LieOver ℂ) :=
  (X.bc (algebraMap R ℂ)).lattice

/-- Real periods. -/
abbrev realLattice [Algebra R ℝ] (X : GS R) : Submodule ℤ (X.LieOver ℝ) :=
  (X.bc (algebraMap R ℝ)).lattice

lemma mem_betti [Algebra R ℂ] (X : GS R) (v : X.LieOver ℂ) :
    v ∈ X.betti ↔ X.expOver ℂ v = 0 := Iff.rfl

lemma mem_realLattice [Algebra R ℝ] (X : GS R) (v : X.LieOver ℝ) :
    v ∈ X.realLattice ↔ X.expOver ℝ v = 0 := Iff.rfl

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
