module

public import OAI.NumberTheory.Langlands.ED.Code.StarProof.Discharge
public import OAI.NumberTheory.Langlands.ED.Code.Axes

/-!
# Paid splittings from unary splittings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

namespace StarProof

variable {n I J K : Type} [Fintype n]

def double (p : n → P) := (2 : ℚ) • p

omit [Fintype n] in
lemma twice_double (p : n → P) : twice (double p) = (8 : ℚ) • Width.sq p := by
  rw [twice,double,Width.sq_smul,smul_smul]
  norm_num

variable [Division] [TorsionData] [TorsionLaws] [Division.Laws]

lemma extract (p : n → P) {s} (hs : s ∈ gamma (twice (double p))) :
    ∃ h ∈ unary 8, s = fun x => h (p ⬝ᵥ x) := by
  rw [twice_double] at hs
  let W := (8 : ℚ) • (1 : Width Unit)
  by_cases hp : p = 0
  · subst p
    rw [Width.sq_zero, smul_zero] at hs
    obtain ⟨c,rfl⟩ := gamma_constants hs
    let e : Unit → P := fun _ => 1
    obtain ⟨u,hu,h0⟩ := twice_get (double e) 0
    have he : Width.sq e = 1 :=
      Width.ext (fun _ _ => by simp [e])
    rw [twice_double,he] at hu
    let v := fun t : P => u (fun _ => t)
    have hv : v ∈ unary 8 := by
      rw [mem_unary]
      exact hu
    refine ⟨c • v,(unary _).smul_mem c hv,funext fun x => ?_⟩
    have : v 0 = 1 := h0
    simp [this]
  have ew : W.pull (row p) = (8 : ℚ) • Width.sq p := by
    unfold W
    rw [Width.smul_pull]
    congr 1
    exact Width.ext (by simp [Width.pull_val,row,Matrix.mul_apply])
  rw [← ew] at hs
  obtain ⟨q,hq⟩ := rows_split (fun _ : Unit => p) (by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    simpa [hp] using h)
  obtain ⟨g,hg,rfl⟩ := gamma_of_split (row p) q hq W hs
  exact ⟨fun t => g (fun _ => t), (mem_unary ..).mpr hg,rfl⟩

variable [Fintype J] {W : Width n} {p : n → P}

lemma spend {M : J → I → Word n} (h : Splits W p M) :
    LM W (twice (double p)) (fun x => of (fun j i => M j i x)) := by
  classical
  refine ⟨h.mem,?_⟩
  intro s hs
  obtain ⟨u,hu,rfl⟩ := extract p hs
  choose c hc e using fun i => h.split i (by norm_num) hu
  rw [twice_double]
  refine ⟨fun x => of (fun i j => c i j x), hc, fun x => ?_⟩
  ext i k
  simp [mul_apply,e,cash,one_apply,eq_comm]

omit [Division.Laws] in
lemma pullSplits {M : J → I → Word n} (h : Splits W p M)
    {m : Type} [Fintype m] (L : Matrix n m P) :
    Splits (W.pull L) (p ᵥ* L) (fun j i x => M j i (L *ᵥ x)) := by
  refine ⟨fun j i => gamma_pull (h.mem j i) L, ?_⟩
  intro _ i d hd s hs
  obtain ⟨c,hc,e⟩ := h.split i hd hs
  refine ⟨fun j x => c j (L *ᵥ x), fun j => ?_, fun k x => ?_⟩
  · have e : (d • Width.sq p - W).pull L = d • Width.sq (p ᵥ* L) - W.pull L := by
      change Width.pullLinear ℚ L _ = _
      rw [map_sub,map_smul,Width.pullLinear_apply,Width.sq_pull]; rfl
    rw [← e]
    exact gamma_pull (hc j) L
  · rw [e,dotProduct_mulVec]

omit [TorsionLaws] [Division.Laws] in
lemma scaleSplits {M : J → I → Word n} (h : Splits W p M)
    (w : J → K0) (hw : ∀ j, w j ≠ 0) :
    Splits W p (fun j i => w j • M j i) := by
  refine ⟨fun j i => (gamma W).smul_mem _ (h.mem j i), ?_⟩
  intro _ i d hd s hs
  obtain ⟨c,hc,e⟩ := h.split i hd hs
  refine ⟨fun j => (w j)⁻¹ • c j, fun j => (gamma _).smul_mem _ (hc j), fun k x => ?_⟩
  rw [← e]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm, inv_mul_cancel₀ (hw j), one_mul]

end StarProof

end OAI.NumberTheory.Langlands.ED.Code
