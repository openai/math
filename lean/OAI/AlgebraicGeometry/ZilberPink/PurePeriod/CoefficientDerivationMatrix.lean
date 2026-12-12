module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeMatrix
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.DerivationCompatibleChange
import OAI.Analysis.FlatConnection
import OAI.Analysis.MatrixConnection

/-!
# Matrix actions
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

omit [Fintype m] [Fintype k] in
lemma δ_mul (δ : CDer) (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    (A * B).map δ = A.map δ * B + A * B.map δ :=
  OAI.Analysis.MatrixConnection.derivation_matrix_mul δ A B

def ms (δ : CDer) (A : Matrix m m ℂ) (B : Matrix n n ℂ) : Slot δ (Matrix m n ℂ) where
  act := {
    toFun := fun E => E.map δ + A * E - E * B
    map_zero' := by simp
    map_add' := by intros; rw [Matrix.map_add,Matrix.mul_add,Matrix.add_mul]; abel; exact map_add δ }
  rule t E := by
    change (t • E).map δ + A * (t • E) - (t • E) * B =
      t • (E.map δ + A * E - E * B) + _
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add]
    ext; simp [δ.leibniz]; ring

lemma ms_act (δ : CDer) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (E) :
    (ms δ A B).act E = E.map δ + A * E - E * B := rfl

lemma ms_mul (δ : CDer) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (C : Matrix k k ℂ)
    (E : Matrix m n ℂ) (F : Matrix n k ℂ) :
    (ms δ A C).act (E * F) = (ms δ A B).act E * F + E * (ms δ B C).act F := by
  simp only [ms_act,δ_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,
             Matrix.mul_assoc]
  abel

def matS (δ : CDer) (a : X → Matrix m m ℂ) (b : X → Matrix n n ℂ) (x : X) :=
  ms δ (a x) (b x)

abbrev matrixDeriv (z : X → I → ℂ) (δ : CDer) (a : X → Matrix m m ℂ) (b : X → Matrix n n ℂ) :=
  coefficientDeriv z (matS δ a b)

lemma matrixDeriv_const (z : X → I → ℂ) (δ : CDer) (a : X → Matrix m m ℂ)
    (b : X → Matrix n n ℂ) (E) (x) :
    matrixDeriv z δ a b (fun _ => E) x = E.map δ + a x * E - E * b x :=
  coefficientDeriv_const z (matS δ a b) E x

variable [Plots X]

lemma matrixDeriv_mul (hz : HolIsoAt z x) (he : HolAt e x) (hf : HolAt f x) (δ : CDer)
    (a : X → Matrix m m ℂ) (b : X → Matrix n n ℂ) (c : X → Matrix k k ℂ) :
    matrixDeriv z δ a c (fun y => e y * f y) x = matrixDeriv z δ a b e x * f x + e x * matrixDeriv z δ b c f x := by
  simp only [matrixDeriv,coefficientDeriv,matS,chart_matmul hz he hf,ms_mul δ (a x) (b x),Matrix.sub_mul,
             Matrix.mul_sub]
  abel

lemma matrixDeriv_mul_ev (hz : HolIsoAt z x) (he : HolAt e x) (hf : HolAt f x) (δ : CDer)
    (a : X → Matrix m m ℂ) (b : X → Matrix n n ℂ) (c : X → Matrix k k ℂ) :
    matrixDeriv z δ a c (fun y => e y * f y) =ᶠ[𝓝 x]
      fun y => matrixDeriv z δ a b e y * f y + e y * matrixDeriv z δ b c f y := by
  filter_upwards [hz.eventually,he.eventually,hf.eventually] with _ h p q
  exact matrixDeriv_mul h p q δ a b c

lemma matrixDeriv_entry (hz : HolIsoAt z x) (he : HolAt e x) (δ : CDer) (i j) :
    matrixDeriv z δ 0 0 e x i j = scalarDeriv z δ (fun y => e y i j) x := by
  simp only [matrixDeriv,coefficientDeriv,matS,ms_act,Pi.zero_apply,Matrix.zero_mul,Matrix.mul_zero,add_zero,
             sub_zero,scalarDeriv,chart_entry hz he]; rfl

variable [DecidableEq I]

abbrev MatrixCompatible (z : X → I → ℂ) (δ : CDer) (a : X → Matrix m m ℂ) (b : X → Matrix n n ℂ) :=
  DerivationCompatible z (matS δ a b)

lemma ax_matmul (hz : HolIsoAt z x) (he : HolAt e x) (hf : HolAt f x) (i) :
    ax z i (fun y => e y * f y) x = ax z i e x * f x + e x * ax z i f x :=
  chart_matmul hz he hf _

lemma ax_matmul_ev (hz : HolIsoAt z x) (he : HolAt e x) (hf : HolAt f x) (i) :
    ax z i (fun y => e y * f y) =ᶠ[𝓝 x] fun y => ax z i e y * f y + e y * ax z i f y := by
  filter_upwards [hz.eventually,he.eventually,hf.eventually] with _ h p q
  exact ax_matmul h p q _

lemma clash_mul (hz : HolIsoAt z x) (he : HolAt e x) (hf : HolAt f x)
    (p : HolAt (matrixDeriv z δ a b e) x) (q : HolAt (matrixDeriv z δ b c f) x) (i) :
    clash z (matS δ a c) i (fun y => e y * f y) x =
      clash z (matS δ a b) i e x * f x + e x * clash z (matS δ b c) i f x := by
  have u := ax_hol hz he i
  have v := ax_hol hz hf i
  rw [clash,ax_congr hz (matrixDeriv_mul_ev hz he hf δ a b c),
      ax_add hz (p.lit_matmul hf) (he.lit_matmul q),
      ax_matmul hz p hf,ax_matmul hz he q,
      coefficientDeriv_congr hz (ax_matmul_ev hz he hf i),
      coefficientDeriv_add hz (u.lit_matmul hf) (he.lit_matmul v)]
  change _ - (matrixDeriv z δ a c _ x + matrixDeriv z δ a c _ x) = _
  rw [matrixDeriv_mul hz u hf δ a b c,matrixDeriv_mul hz he v δ a b c,clash,clash,
      Matrix.sub_mul,Matrix.mul_sub]
  unfold matrixDeriv
  abel

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
