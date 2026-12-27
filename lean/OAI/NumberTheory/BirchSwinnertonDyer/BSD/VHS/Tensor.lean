module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.TensorFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol

/-!
Tensor product of variations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
open BSD.Common.TruncPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma analytic_kronecker {z : ℂ} {f : ℂ → Matrix ι ι ℂ} {g : ℂ → Matrix κ κ ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun t => f t ⊗ₖ g t) z :=
  analytic_bilinear kroneckerBilinear hf hg

section
variable {w : ι → ℤ} {w' : κ → ℤ} {F : ℂ → Fil ι} {G : ℂ → Fil κ} {z : ℂ}

lemma HolFilAt.tensor (hF : HolFilAt w F z) (hG : HolFilAt w' G z) :
    HolFilAt (tensorWeight w w') (fun t => tensorFil (F t) (G t)) z := by
  obtain ⟨f,hf,h⟩ := hF
  obtain ⟨g,hg,h'⟩ := hG
  exact ⟨_, analytic_kronecker hf hg, (h.and h').mono fun _ h => h.1.tensor h.2⟩

lemma HorizAt.tensor (hF : HorizAt F z) (hG : HorizAt G z)
    (hF' : HolFilAt w F z) (hG' : HolFilAt w' G z) :
    HorizAt (fun t => tensorFil (F t) (G t)) z := by
  obtain ⟨f,hf,h⟩ := hF'
  obtain ⟨g,hg,h'⟩ := hG'
  apply (horizAt_iff_columns (analytic_kronecker hf hg)
    ((h.and h').mono fun _ h => h.1.tensor h.2)).mpr
  rw [horizAt_iff_columns hf h] at hF
  rw [horizAt_iff_columns hg h'] at hG
  rintro ⟨i,j⟩
  have d := deriv_bilinear kronVec ((analytic_col_iff.mp hf i).differentiableAt.hasDerivAt)
    ((analytic_col_iff.mp hg j).differentiableAt.hasDerivAt)
  simp only [kronecker_col, d.deriv, tensorWeight]
  exact Submodule.add_mem _ (tensorFil_mem' (by omega) (hF i) (h'.self_of_nhds.col_mem j))
    (tensorFil_mem' (by omega) (h.self_of_nhds.col_mem i) (hG j))

lemma GoodAt.tensor {B : Matrix ι ι ℂ} {B' : Matrix κ κ ℂ}
    (hF : GoodAt w B F z) (hG : GoodAt w' B' G z) :
    GoodAt (tensorWeight w w') (B ⊗ₖ B') (fun t => tensorFil (F t) (G t)) z :=
  ⟨hF.polar.tensor hG.polar,hF.hol.tensor hG.hol,hF.horiz.tensor hG.horiz hF.hol hG.hol⟩

end

namespace System
variable {U : Set ℂ} {a : U} (V : System ι a) (W : System κ a)

/-- Tensor product on product coordinates. -/
def tensor : System (ι × κ) a where
  w := tensorWeight V.w W.w
  B := V.B ⊗ₖ W.B
  F := fun u => tensorFil (V.F u) (W.F u)
  M := kronHom.comp (V.M.prod W.M)
  opposed u := by
    rw [extendMat_kronecker]
    exact (V.opposed u).tensor (W.opposed u)
  invariant γ := by
    let M := extendMat ℚ (V.M γ ⊗ₖ W.M γ)
    change Mᵀ * _ * M = _
    unfold M
    rw [extendMat_kronecker, ← kroneckerMap_transpose, ← mul_kronecker_mul,
        ← mul_kronecker_mul, V.invariant, W.invariant]
  equivariant γ u := by
    change _ = pushFil (extendMat ℂ (V.M γ ⊗ₖ W.M γ)) _
    rw [extendMat_kronecker, V.equivariant, W.equivariant, tensor_pushFil]
  regular hf := by
    have h := (V.goodAt hf).tensor (W.goodAt hf)
    exact ⟨h.hol,h.horiz⟩

lemma tensor_F (u : Univ a) : (V.tensor W).F u = tensorFil (V.F u) (W.F u) := rfl

lemma tensor_M (γ : Loop a) : (V.tensor W).M γ = V.M γ ⊗ₖ W.M γ := rfl

lemma tensor_BC : (V.tensor W).BC = V.BC ⊗ₖ W.BC := extendMat_kronecker ..

lemma tensor_MC (γ : Loop a) : (V.tensor W).MC γ = V.MC γ ⊗ₖ W.MC γ := extendMat_kronecker ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
