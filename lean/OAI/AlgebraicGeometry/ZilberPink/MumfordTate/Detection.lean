module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.LineTest
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.HodgeRange
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ShortInvariant
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DirectSums
import all OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.VectorTest

/-!
# A tensor detector of bounded syntax

`tester` adapted closely from GeometricPeriods Tow.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open GeometricPeriods OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

lemma tester {n : Type} [DecidableEq n] [Fintype n]
    {M : MHS n} {k} (peg : TateCoordinate M k)
    {e} {b} (h : LineTest M.mt e) (r : Reach (M.eval e) b) :
    TensorTest M.mt (e.tens (tateExpression b)) := by
  obtain ⟨v₀,n₀,c,-⟩ := h
  let v := algebraMap ℚ ℂ ∘ v₀
  have rv : IsRationalPoint ℚ v := isRationalPoint_vecMap _
  have nv : v ≠ 0 := fun z => n₀ (funext fun i => (algebraMap ℚ ℂ).injective
    ((congrFun z i).trans (map_zero _).symm))
  have real : star v = v := rv Complex.conjAe.toRingEquiv (.rat _)
  have stable z : ((M.eval e).action z).val *ᵥ v ∈ ℂ ∙ v := by
    rw [MHS.eval_action]
    exact (c _).mp (subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self z))
  obtain ⟨a,ha⟩ := MHS.line_real real stable
  let w : (tateExpression b).idx n → ℂ := Pi.single (tip k b a) (1 : ℂ)
  have le : a.natAbs ≤ b := r (a,a) (by intro hz; rw [hz, Submodule.mem_bot] at ha; contradiction)
  have nw : w ≠ 0 := fun h => one_ne_zero (α:=ℂ) (by simpa [w] using congrFun h (tip k b a))
  have rw : IsRationalPoint ℚ w := by
    intro σ _
    funext i
    change σ (w i) = w i
    simp only [w, Pi.single_apply]
    split <;> simp
  have q := rv.vecTensor rw
  refine Tow.vector (Test.vector_iff.mpr ⟨_, q, vecTensor_ne_zero nv nw, fun g => ⟨?_, ?_⟩⟩)
  · apply fixes_tensor_zSubgroupClosureOver _ q
    rintro _ ⟨z,rfl⟩
    exact twist peg le ha z
  · intro hg
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor] at hg
    exact (c g).mpr (mem_span_of_vecTensor_eq hg (gl_mulVec_ne_zero _ nw))

@[expose] public def sweepLimit (r b : ℕ) : ℕ :=
  let w := yardstick r b
  let s := w + (7*(w*b) + 1) + 1
  2*(r+2)^s + 1 + s + 1

/-- The syntax bound is an explicit arithmetic expression in rank and width. -/
public theorem sweep {i : FI} {X : AffineSystem i}
    (h : X.Good) (tate : X.HasTate) :
    ∃ e, HasDetector X e ∧ stock e ≤ sweepLimit (Fintype.card X.n) X.bud := by
  obtain ⟨_,g,-⟩ := tate
  obtain ⟨f,b,t⟩ := line X.n X.bud
  let y := f.tens (tateExpression (cost f * X.bud))
  have a s : TensorTest (X.V.fiber s).mt y :=
    tester (g s) (t _ (reach h s)) (tensor_reach h s f)
  refine ⟨_, sweep_layers a, ?_⟩
  let w := yardstick (Fintype.card X.n) X.bud
  have j : stock y ≤ w + (7*(w*X.bud)+1)+1 := by
    unfold y
    rw [stock, stock_coil]
    have l : cost f ≤ w := (cost_le_stock _).trans b
    gcongr
  unfold layers
  rw [stock, stock_unitsExpr]
  exact Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ (Nat.mul_le_mul_left _
      ((dimensionBound _ _).trans (Nat.pow_le_pow_right (by omega) j)))) j)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
