module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.CoefficientDerivationMatrix
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatibleLinear

/-!
# DerivationCompatible matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG

variable {X I m n k : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
variable [Fintype m] [Fintype n] [Fintype k] {δ : CDer}
    {a : X → Matrix m m ℂ} {b : X → Matrix n n ℂ} {c : X → Matrix k k ℂ}
    {e : X → Matrix m n ℂ} {f : X → Matrix n k ℂ}

lemma δ_one (δ : CDer) (n : Type) [DecidableEq n] :
    (1 : Matrix n n ℂ).map δ = 0 := by
  ext i j; by_cases h : i = j <;> simp [one_apply,h]

lemma ms_one [DecidableEq n] (δ : CDer) (A B : Matrix n n ℂ) :
    (ms δ A B).act 1 = A - B := by simp [ms_act,δ_one]

variable [Plots X] [DecidableEq I]

local instance : RegAdd .hol (Matrix m k ℂ) :=
  (inferInstance : RegAdd .hol (m → k → ℂ))

lemma DerivationCompatible.matmul (h : MatrixCompatible z δ a b e x) (k : MatrixCompatible z δ b c f x) (hz : HolIsoAt z x) :
    MatrixCompatible z δ a c (fun y => e y * f y) x := by
  refine .mk' (h.hol.lit_matmul k.hol)
    (((h.good.lit_matmul k.hol).add (h.hol.lit_matmul k.good)).congr
      (matrixDeriv_mul_ev hz h.hol k.hol δ a b c).symm) fun i => ?_
  rw [clash_mul hz h.hol k.hol h.good k.good,h.no_clash,k.no_clash,
      Matrix.zero_mul,Matrix.mul_zero,add_zero]

lemma DerivationCompatible.transpose (h : MatrixCompatible z δ a b e x) (hz : HolIsoAt z x) :
    MatrixCompatible z δ (fun y => -(b y)ᵀ) (fun y => -(a y)ᵀ) (fun y => (e y)ᵀ) x := by
  let L : Matrix m n ℂ →L[ℂ] Matrix n m ℂ :=
    LinearMap.toContinuousLinearMap { toFun := (·ᵀ), map_add' := by simp, map_smul' := by simp }
  refine h.linear hz L _ fun y M => ?_
  change (Mᵀ.map δ + -(b y)ᵀ * Mᵀ - Mᵀ * -(a y)ᵀ) =
    (M.map δ + a y * M - M * b y)ᵀ
  rw [Matrix.neg_mul,Matrix.mul_neg,transpose_sub,transpose_add,
      transpose_mul,transpose_mul,show (M.map δ)ᵀ = Mᵀ.map δ from rfl]
  abel

lemma DerivationCompatible.of_entry (hz : HolIsoAt z x) (h : ∀ i j, ScalarCompatible z δ (fun y => e y i j) x) :
    MatrixCompatible z δ 0 0 e x := by
  classical
  have sp := DerivationCompatible.sum hz (fun i => DerivationCompatible.sum hz (fun j =>
    DerivationCompatible.smul (h i j) (calm_const z (ms δ 0 0) (single i j 1) x) hz)
      Finset.univ) Finset.univ
  refine sp.congr hz (Eventually.of_forall fun y => ?_)
  ext i j
  simp [Matrix.sum_apply,single,ite_and]

variable [DecidableEq n] {d : X → Matrix n n ℂ}

lemma calm_one (hz : HolIsoAt z x) (δ : CDer) (b : X → Matrix n n ℂ) :
    MatrixCompatible z δ b b (fun _ => 1) x :=
  calm_fixed hz _ _ 0 (Eventually.of_forall fun y => by rw [matS,ms_one,sub_self])

omit [Fintype I] [DecidableEq I] in
lemma unit_near (h : HolAt d x) (u : IsUnit (d x)) : ∀ᶠ y in 𝓝 x, IsUnit (d y) := by
  simp only [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at u ⊢
  exact h.lit_det.continuousAt.eventually_ne u

variable {e p : X → Matrix n n ℂ}

lemma DerivationCompatible.cancel_right {q : X → Matrix n n ℂ} (h : MatrixCompatible z δ b p d x)
    (hz : HolIsoAt z x) (u : IsUnit (d x)) (he : HolAt e x)
    (k : MatrixCompatible z δ q p (fun y => e y * d y) x) :
    MatrixCompatible z δ q b e x := by
  have g : HolAt (matrixDeriv z δ q b e) x := by
    refine ((k.good.sub (he.lit_matmul h.good)).lit_matmul (h.hol.lit_matInv u)).congr ?_
    filter_upwards [matrixDeriv_mul_ev hz he h.hol δ q b p,unit_near h.hol u] with y t v
    change (matrixDeriv z δ q p (fun y => e y * d y) y - e y * matrixDeriv z δ b p d y) * _ = _
    rw [t,add_sub_cancel_right,Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp v),Matrix.mul_one]
  refine .mk' he g fun i => u.mul_left_inj.mp ?_
  have n := k.no_clash i
  rw [clash_mul hz he h.hol g h.good,h.no_clash,mul_zero,add_zero] at n
  exact n.trans (zero_mul _).symm

lemma DerivationCompatible.minv (h : MatrixCompatible z δ b p d x) (hz : HolIsoAt z x) (u : IsUnit (d x)) :
    MatrixCompatible z δ p b (fun y => (d y)⁻¹) x :=
  h.cancel_right hz u (h.hol.lit_matInv u) ((calm_one hz δ p).congr hz
    ((unit_near h.hol u).mono fun _ v =>
      (Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp v)).symm))

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
