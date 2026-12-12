module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatibleMatrix

/-!
# Vector actions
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
    {e : X → Matrix m n ℂ} {v : X → n → ℂ}

def vs (δ : CDer) (A : Matrix n n ℂ) : Slot δ (n → ℂ) where
  act := {
    toFun := fun v => δ ∘ v + A *ᵥ v
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [mulVec_add]; abel }
  rule c v := by
    change δ ∘ (c • v) + A *ᵥ (c • v) = c • (δ ∘ v + A *ᵥ v) + _
    ext; simp [mulVec_smul,δ.leibniz]; ring

lemma vs_act (δ : CDer) (A : Matrix n n ℂ) (v) :
    (vs δ A).act v = δ ∘ v + A *ᵥ v := rfl

lemma ms_col (δ : CDer) (A : Matrix m m ℂ) (E : Matrix m n ℂ) (j) :
    ((ms δ A 0).act E).col j = (vs δ A).act (E.col j) := by
  rw [ms_act,Matrix.mul_zero,sub_zero]
  rfl

lemma act_mulVec (δ : CDer) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (E : Matrix m n ℂ) (v) :
    (vs δ A).act (E *ᵥ v) = (ms δ A B).act E *ᵥ v + E *ᵥ (vs δ B).act v := by
  let V : Matrix n Unit ℂ := .of fun i _ => v i
  change (vs δ A).act ((E * V).col ()) = _ + E *ᵥ (vs δ B).act (V.col ())
  rw [← ms_col,← ms_col,ms_mul δ A B]; rfl

def vecS (δ : CDer) (b : X → Matrix n n ℂ) (x : X) :=
  vs δ (b x)

abbrev vectorDeriv (z : X → I → ℂ) (δ : CDer) (b : X → Matrix n n ℂ) :=
  coefficientDeriv z (vecS δ b)

variable [Plots X]

lemma coefficientDeriv_mulVec (hz : HolIsoAt z x) (he : HolAt e x) (hv : HolAt v x) (δ : CDer)
    (a : X → Matrix m m ℂ) (b : X → Matrix n n ℂ) :
    vectorDeriv z δ a (fun y => e y *ᵥ v y) x =
      matrixDeriv z δ a b e x *ᵥ v x + e x *ᵥ vectorDeriv z δ b v x := by
  simp only [vectorDeriv,matrixDeriv,coefficientDeriv,vecS,matS,chart_mulVec hz he hv,
             act_mulVec δ (a x) (b x),sub_mulVec,mulVec_sub]
  abel

lemma coefficientDeriv_col (hz : HolIsoAt z x) (he : HolAt e x) (δ : CDer) (a : X → Matrix m m ℂ) (j) :
    vectorDeriv z δ a (fun y => (e y).col j) x = (matrixDeriv z δ a 0 e x).col j := by
  simp only [vectorDeriv,matrixDeriv,coefficientDeriv,vecS,matS,chart_col hz he,← ms_col]; rfl

variable [DecidableEq I]

abbrev VectorCompatible (z : X → I → ℂ) (δ : CDer) (b : X → Matrix n n ℂ) :=
  DerivationCompatible z (vecS δ b)

lemma DerivationCompatible.col (h : MatrixCompatible z δ a 0 e x) (hz : HolIsoAt z x) (j) :
    VectorCompatible z δ a (fun y => (e y).col j) x :=
  h.linear hz (colCLM m j) _ (fun y v => (ms_col δ (a y) v j).symm)

lemma DerivationCompatible.of_apply (hz : HolIsoAt z x) (h : ∀ i, ScalarCompatible z δ (fun y => v y i) x) :
    VectorCompatible z δ 0 v x :=
  (DerivationCompatible.of_entry (e := fun y => .of fun i (_ : Unit) => v y i) hz (fun i _ => h i)).col hz ()

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
