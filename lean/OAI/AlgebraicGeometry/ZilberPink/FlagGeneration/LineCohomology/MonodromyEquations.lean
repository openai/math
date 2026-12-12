module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.AdmissiblePrimitives

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The test matrix

Using one starting point and d+1 ends. Over the same location.
Tests are on n coordinates; assemble rows conveniently to get a
square matrix. Used also for price by rationality.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

abbrev Geometry.Tag (G : Geometry B) := Option (Fin G.d)

namespace LoopEquations

variable (G)

def ix : (G.Tag × n) ≃ (n ⊕ G.Index n) where
  toFun
    | (none,i) => .inl i
    | (some a,i) => .inr (a,i)
  invFun
    | .inl i => (none,i)
    | .inr (a,i) => (some a,i)
  left_inv := by rintro ⟨_|_, _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def matrix (q : G.Tag → Matrix (n ⊕ G.Index n) (n ⊕ G.Index n) ℚ) :
    Matrix (n ⊕ G.Index n) (n ⊕ G.Index n) ℚ :=
  Matrix.of fun i => (q ((ix G).symm i).1 - 1) (.inl ((ix G).symm i).2)

end LoopEquations

namespace Line
variable (L : Line G n)

/-- Matrix in test equations for the vector of primitive values at u. -/
def test {u : G.U.Mark} {v : G.Tag → G.U.Mark} (e : ∀ i, G.U.loc u = G.U.loc (v i)) :=
  (LoopEquations.matrix G (fun i => (L.L.shift _ _ (e i)).val)).map (algebraMap ℚ ℂ)

section
variable {u : G.U.Mark} {v : G.Tag → G.U.Mark} (e : ∀ i, G.U.loc u = G.U.loc (v i))

lemma test_row (i j) : L.test e (LoopEquations.ix G (i,j)) = (stepMat L.L (e i) - 1) (.inl j) := by
  funext k
  simp [test, LoopEquations.matrix, stepMat, one_apply]
  split <;> simp

lemma test_apply (x i j) :
    (L.test e *ᵥ x) (LoopEquations.ix G (i,j)) =
      topV (stepMat L.L (e i) *ᵥ x - x) j := by
  rw [show stepMat L.L (e i) *ᵥ x - x = (stepMat L.L (e i) - 1) *ᵥ x by
    rw [sub_mulVec,one_mulVec]]
  exact congrArg (· ⬝ᵥ x) (test_row L e i j)

end

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b : B.U.Mark}

section
variable {u : M.Fiber b} {v : G.Tag → M.Fiber b}
  (e : ∀ i, G.U.loc u = G.U.loc (v i))

lemma hot_test {a} {f} (p : h.Hot a f) (i j) :
    (L.test e *ᵥ f u) (LoopEquations.ix G (i,j)) = topV (f (v i) - f u) j := by
  rw [test_apply,p.law]

lemma tested {a} {f} (p : h.FiberPrimitive a f)
    (t : ∀ i j, (L.test e *ᵥ f u) (LoopEquations.ix G (i,j)) = topV (f (v i) - f u) j) (i) :
    stepMat L.L (e i) *ᵥ f u = f (v i) := by
  refine extV (sub_left_inj (a := topV (f u)) |>.mp ?_) ?_
  · rw [← map_sub, ← map_sub]
    ext j; rw [← test_apply,t]
  · rw [h.step_base, step_rfl, one_mulVec]
    exact h.warm_base p _ _

end

/-- The end-points from generating loops yield a unit test and existence. -/
lemma existsLoopCorrection {x} {g : G.Tag → FundamentalGroup (plane G (place B b)) x}
    (gen : Subgroup.closure (Set.range g) = ⊤)
    (s : Curves.Pfiber (h.lens b).proj x)
    (v : G.Tag → M.Fiber b)
    (m : ∀ i, ((h.lens b).covering.monodromy (g i) s).val = v i)
    (e : ∀ i, G.U.loc s.val = G.U.loc (v i)) :
    IsUnit (L.test e) ∧ ∀ a, ∃ f : M.Fiber b → _, h.Hot a f := by
  have heat {a f} (p : h.FiberPrimitive a f)
      (t : ∀ i j, (L.test e *ᵥ f s) (LoopEquations.ix G (i,j)) = topV (f (v i)-f s) j) :
      h.Hot a f := by
    apply h.heat p gen s
    intro i
    rw [m]
    exact fun _ => h.tested e p t i
  have const (z : n ⊕ G.Index n → ℂ) (k : L.test e *ᵥ z = 0) :
      h.Hot 0 (fun _ : M.Fiber b => z) := by
    apply heat
    · intro _ _ _; rw [map_zero,map_zero]; exact hasDerivAt_const ..
    · intro i j; rw [k,sub_self,map_zero]; rfl
  have q : IsUnit (L.test e) := by
    rw [← mulVec_injective_iff_isUnit]
    intro y z eq
    have t := h.hot_unique (const (y-z) (by rw [mulVec_sub,eq,sub_self]))
      (const 0 (by rw [mulVec_zero]))
    exact sub_eq_zero.mp (congrFun t s)
  refine ⟨q,fun a => ?_⟩
  obtain ⟨f,p,-⟩ := h.make_warm a s.val 0
  let r k := topV (f (v ((LoopEquations.ix G).symm k).1)-f s) ((LoopEquations.ix G).symm k).2
  obtain ⟨f',p',z⟩ := h.make_warm a s.val ((L.test e)⁻¹ *ᵥ r)
  refine ⟨f', heat p' (fun i j => ?_)⟩
  have d : f (v i) - f s = f' (v i) - f' s := by
    rw [← sub_eq_zero, sub_sub_sub_comm, h.warm_diff p p' (v i) s, sub_self]
  rw [← d,z,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp q),one_mulVec]
  simp [r]
