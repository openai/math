module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.CuspArc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Twist
import Mathlib.RingTheory.Nilpotent.Basic

/-!
Tensor and limiting filtrations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
open BSD.Common.TruncPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {M : Matrix ι ι ℂ} {M' : Matrix κ κ ℂ}

lemma UnipTurn.tensor {e : ℕ} (he : UnipTurn M e) (he' : UnipTurn M' e) :
    UnipTurn (M ⊗ₖ M') e := by
  refine ⟨he.pos, ?_⟩
  rw [pow_kronecker]
  have aux (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
      A ⊗ₖ B - 1 = (A-1) ⊗ₖ B + (1 : Matrix ι ι ℂ) ⊗ₖ (B-1) := by
    rw [← one_kronecker_one]
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp only [kronecker_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [aux]
  apply Commute.isNilpotent_add
  · unfold Commute SemiconjBy
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_sub, sub_mul,
      one_mul,mul_one]
  · obtain ⟨n,hn⟩ := he.2
    exact ⟨n,by rw [pow_kronecker, hn, zero_kronecker]⟩
  · obtain ⟨n,hn⟩ := he'.2
    exact ⟨n,by rw [pow_kronecker, hn, kronecker_zero]⟩

lemma Quasi.tensor (h : Quasi M) (h' : Quasi M') : Quasi (M ⊗ₖ M') := by
  obtain ⟨e,he,he'⟩ := h.common_turn h'
  exact (he.tensor he').quasi

lemma Quasi.twist_tensor (h : Quasi M) (h' : Quasi M') (z : ℂ) :
    twist (M ⊗ₖ M') z = twist M z ⊗ₖ twist M' z := by
  obtain ⟨e,he,he'⟩ := h.common_turn h'
  have hp : IsPoly (fun t => twist M t ⊗ₖ twist M' t) :=
    h.poly.bilinear kroneckerBilinear h'.poly
  refine (h.tensor h').poly.unique_steps hp he.pos (fun n => ?_) z
  rw [(he.tensor he').step,he.step,he'.step,pow_kronecker]

variable {w : ι → ℤ} {w' : κ → ℤ} {B : Matrix ι ι ℂ} {B' : Matrix κ κ ℂ}
  {F : ℂ → Fil ι} {F' : ℂ → Fil κ}

lemma Cusp.tensor (h : Cusp w B M F) (h' : Cusp w' B' M' F') :
    Cusp (tensorWeight w w') (B ⊗ₖ B') (M ⊗ₖ M')
      (fun z => tensorFil (F z) (F' z)) where
  integral := by
    obtain ⟨m,rfl⟩ := h.integral
    obtain ⟨m',rfl⟩ := h'.integral
    exact ⟨_, extendMat_kronecker ..⟩
  invariant := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
        h.invariant, h'.invariant]
  equivariant := by
    filter_upwards [h.equivariant,h'.equivariant] with z hz hz'
    rw [hz,hz',tensor_pushFil]
  regular := by
    filter_upwards [h.regular,h'.regular] with z hz hz'
    exact hz.tensor hz'

lemma Cusp.tensor_limit (h : Cusp w B M F) (h' : Cusp w' B' M' F') :
    limitFil (tensorWeight w w') (M ⊗ₖ M') (fun z => tensorFil (F z) (F' z)) =
      tensorFil (limitFil w M F) (limitFil w' M' F') := by
  obtain ⟨e,he,he'⟩ := h.quasi.common_turn h'.quasi
  obtain ⟨g,hg⟩ := h.arcFrames he
  obtain ⟨g',hg'⟩ := h'.arcFrames he'
  have hc := (analytic_kronecker hg.analytic hg'.analytic).continuousAt
  apply IsLimitFil.eq
  refine ⟨_, _, hg.limit.tensor hg'.limit, hc.tendsto.comp (high_qParam he.pos), ?_⟩
  filter_upwards [hg.event,hg'.event] with z hz hz'
  simp only [Function.comp_apply, h.quasi.twist_tensor h'.quasi, ← mul_kronecker_mul]
  exact hz.tensor hz'

lemma System.tensor_limit {U : Set ℂ} {a : U}
    (V : System ι a) (W : System κ a) {γ : Loop a} {f : ℂ → Univ a}
    (hV : Cusp V.w V.BC (V.MC γ) (V.F ∘ f)) (hW : Cusp W.w W.BC (W.MC γ) (W.F ∘ f)) :
    limitFil (V.tensor W).w ((V.tensor W).MC γ) ((V.tensor W).F ∘ f) =
      tensorFil (limitFil V.w (V.MC γ) (V.F ∘ f)) (limitFil W.w (W.MC γ) (W.F ∘ f)) := by
  rw [System.tensor_MC]
  exact hV.tensor_limit hW

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
