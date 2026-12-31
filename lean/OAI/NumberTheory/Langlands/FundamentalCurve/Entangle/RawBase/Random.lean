module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Average

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

namespace RawBase

open Probability.Langlands
open Gap
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {n : ℕ}

variable (R : RawBase C)

def amp : ℝ := √((√R.M.r)⁻¹)
lemma amp_sq : R.amp ^ 2 = (√R.M.r)⁻¹ := Real.sq_sqrt (by positivity)

def signs (ω : Sample R.I n) : Matrix (PortHalf R.I) (Fin n) ℝ :=
  of fun i k => bipolar ((if i.1 = 0 then ω.1 else ω.2) (i.2,k))

def pad (ω : Sample R.I n) : Matrix (PortHalf R.I) (Fin n) ℝ :=
  R.amp • R.signs ω

lemma pad_vec (ω : Sample R.I n) (q : Fin n → ℝ) (b i) :
    (R.pad ω *ᵥ q) (b,i) = R.amp * row (if b = 0 then ω.1 else ω.2) i q := by
  rw [pad, smul_mulVec]; rfl

def jack (ω : Sample R.I n) (a : Fin 2) : Matrix R.ι (Signed (Fin n)) ℝ :=
  R.wire a * signedMap (R.pad ω)

def portTrace (ω : Sample R.I n) : Test R.ι :=
  substitute (R.jack ω) ((n:ℝ)⁻¹ • 1)

lemma portTrace_mem (ω : Sample R.I n) : R.portTrace ω ∈ tests _ :=
  substitute_mem _ ((tests_cone _).smul (by positivity) (interior_subset one_interior))

lemma portTrace_eq (ω : Sample R.I n) :
    R.portTrace ω =
      substitute R.wire ((n:ℝ)⁻¹ • fun _ => signedMap (R.pad ω * (R.pad ω)ᵀ)) := by
  unfold portTrace
  rw [map_smul,map_smul]
  congr 1
  funext b
  simp [substitute_apply,jack,signedMap_mul,Matrix.mul_assoc]

lemma pad_move (p : SignedPerm n) (ω : Sample R.I n) (i k) :
    R.pad (p.move ω) i (p.2 k) = bipolar (p.1 k) * R.pad ω i k := by
  have e :
      (if i.1 = 0 then (p.move ω).1 else (p.move ω).2) =
      p.columns (if i.1 = 0 then ω.1 else ω.2) := by split <;> rfl
  simp only [pad,Matrix.smul_apply,smul_eq_mul,signs,of_apply,e,p.bipolar_columns]; ring

lemma portTrace_move (p : SignedPerm n) (ω : Sample R.I n) :
    R.portTrace (p.move ω) = R.portTrace ω := by
  have h : R.pad (p.move ω) * (R.pad (p.move ω))ᵀ = R.pad ω * (R.pad ω)ᵀ := by
    ext i j
    refine (Fintype.sum_equiv p.2 _ _ (fun k => ?_)).symm
    simp only [transpose_apply,pad_move]
    linear_combination -(R.pad ω i k * R.pad ω j k) * bipolar_sq (p.1 k)
  rw [portTrace_eq,portTrace_eq,h]

lemma expect_signs (i j) (k : Fin n) :
    (𝔼 ω, R.signs ω i k * R.signs ω j k) = if i = j then 1 else 0 := by
  rcases i with ⟨b,i⟩; rcases j with ⟨c,j⟩
  rw [expect_sample]
  fin_cases b <;> fin_cases c <;>
    simp [signs,expect_bipolar_mul,← Finset.mul_expect,← Finset.expect_mul]

lemma expect_gram (i j) :
    (𝔼 ω : Sample R.I n, (R.pad ω * (R.pad ω)ᵀ) i j) =
    if i = j then n * (√R.M.r)⁻¹ else 0 := by
  simp_rw [Matrix.mul_apply,transpose_apply,pad,Matrix.smul_apply,smul_eq_mul,
    mul_mul_mul_comm R.amp _ R.amp,Finset.expect_sum_comm, ← Finset.mul_expect,expect_signs,
    ←sq,amp_sq]
  split <;> simp

lemma portTrace_mean (hn : 0 < n) :
    (𝔼 ω : Sample R.I n, R.portTrace ω) = (√R.M.r)⁻¹ • rawTrace R.wire := by
  simp only [portTrace_eq, ← map_expect_real,rawTrace_eq, ← map_smul]
  congr 1
  ext b ⟨d,i⟩ ⟨e,j⟩
  have eval (f : Sample R.I n → Test (Port R.I)) :
      (𝔼 ω, f ω) b (d,i) (e,j) = 𝔼 ω, f ω b (d,i) (e,j) := by
    simp [expect_real,Finset.sum_apply,Matrix.sum_apply]
  rw [eval]
  by_cases h : d=e
  · subst e
    simp [signedMap_apply, ← Finset.mul_expect,expect_gram,one_apply]
    split <;> simp [show (n:ℝ) ≠ 0 by positivity]
  · simp [signedMap_apply,one_apply,h]

end RawBase
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
