module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Univariate

/-!
# Multiplication of sections and universal evaluation
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped PowerSeries
local notation "𝕂" => AlgebraicClosure ℚ

namespace Sec

variable {ι : Type} (P : ι → Pencil)

/-- Simple tensor in section space. -/
def tensor [Finite ι] (v : ∀ i, (P i).Mon →₀ 𝕂) : Sec P := by
  classical
  letI := Fintype.ofFinite ι
  exact ofCoeff P ⟨Fintype.piFinset (fun i => (v i).support),
    fun m => ∏ i, v i (m i), by simp [Finset.prod_ne_zero_iff]⟩

lemma coeff_tensor [f : Fintype ι] (v) (m) :
    (tensor P v).coeff m = ∏ i, v i (m i) := by
  unfold tensor
  rw [coeff_ofCoeff]
  change ∏ i ∈ @Finset.univ ι (Fintype.ofFinite ι), v i (m i) = _
  rw [Subsingleton.elim (Fintype.ofFinite ι) f]

@[simp] lemma support_tensor [Fintype ι] [DecidableEq ι] (v) :
    (tensor P v).support = Fintype.piFinset (fun i => (v i).support) := by
  ext m
  simp [mem_support, coeff_tensor, Finset.prod_ne_zero_iff]

def mulCore [Finite ι] (s t : Sec P) : Sec P :=
  ∑ m ∈ s.support, ∑ n ∈ t.support, (s.coeff m * t.coeff n) •
    tensor P (fun i => (P i).times (m i) (n i))

instance [Finite ι] : Mul (Sec P) := ⟨mulCore P⟩

variable {P}

lemma mul_def [Finite ι] (s t : Sec P) :
    s * t = ∑ m ∈ s.support, ∑ n ∈ t.support, (s.coeff m * t.coeff n) •
      tensor P (fun i => (P i).times (m i) (n i)) := by
  change mulCore P s t = _
  unfold mulCore
  rfl

lemma coeff_mul [Fintype ι] (s t : Sec P) (u) :
    (s * t).coeff u = ∑ m ∈ s.support, ∑ n ∈ t.support, s.coeff m * t.coeff n *
      ∏ i, (P i).times (m i) (n i) (u i) := by
  simp [mul_def, Finsupp.finsetSum_apply, coeff_tensor]

variable (P)

@[simp] lemma support_ofMon (m) : (ofMon P m).support = {m} := by
  classical
  ext n
  by_cases h : m = n
  · subst n; simp [mem_support]
  · simp [mem_support, Ne.symm h]

lemma ofMon_mul_ofMon [Finite ι] (m n) :
    ofMon P m * ofMon P n = tensor P (fun i => (P i).times (m i) (n i)) := by
  simp [mul_def]

lemma coeff_ofMon_mul_ofMon [Fintype ι] (m n u) :
    (ofMon P m * ofMon P n).coeff u = ∏ i, (P i).times (m i) (n i) (u i) := by
  rw [ofMon_mul_ofMon, coeff_tensor]

end Sec

variable {A B : Type*} [CommRing A] [CommRing B]
  [Algebra (AlgebraicClosure ℚ) A] [Algebra (AlgebraicClosure ℚ) B]

namespace Pencil

structure IsEval (P : Pencil) (f : P.Mon → A) : Prop where
  one : f P.mOne = 1
  mul (m n) : Finsupp.linearCombination 𝕂 f (P.times m n) = f m * f n

variable {P : Pencil} {f : P.Mon → A}

lemma IsEval.comp (hf : P.IsEval f) (φ : A →ₐ[𝕂] B) :
    P.IsEval (fun m => φ (f m)) := by
  constructor
  · rw [hf.one, map_one]
  intro m n
  rw [← map_mul, ← hf.mul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]

lemma IsEval.scale (hf : P.IsEval f) (a : A) :
    P.IsEval (fun m => f m * a ^ P.weight m) := by
  constructor
  · rw [hf.one, P.weight_mOne, pow_zero, one_mul]
  intro m n
  rw [mul_mul_mul_comm, ← pow_add, ← hf.mul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [P.pure_times _ _ u (Finsupp.mem_support_iff.mp hu), smul_mul_assoc]

lemma isEval_term (P : Pencil) (p) : P.IsEval (P.term p) :=
  ⟨P.term_mOne _, P.expansion_times p⟩

end Pencil

namespace Sec

variable {ι : Type} (P : ι → Pencil) (f : ∀ i, (P i).Mon → A)

/-- Evaluate by product expansion in a target algebra. -/
def eval : Sec P →ₗ[𝕂] A :=
  (Finsupp.linearCombination 𝕂 (fun m : MMon P => ∏ᶠ i, f i (m i))).comp
    (coeffEquiv P).toLinearMap

section

variable [Fintype ι]

lemma eval_apply (s) :
    eval P f s = ∑ m ∈ s.support, s.coeff m • ∏ i, f i (m i) := by
  simp [eval, Finsupp.linearCombination_apply, Finsupp.sum, finprod_eq_prod_of_fintype]

lemma eval_ofMon (m) : eval P f (ofMon P m) = ∏ i, f i (m i) := by
  simp [eval_apply]

lemma eval_tensor (v) :
    eval P f (tensor P v) = ∏ i, Finsupp.linearCombination 𝕂 (f i) (v i) := by
  classical
  rw [eval_apply, support_tensor]
  simp only [coeff_tensor, Finsupp.linearCombination_apply, Finsupp.sum, Finset.prod_univ_sum,
    Finset.prod_smul]

end

variable [Finite ι]

lemma eval_one (hf : ∀ i, (P i).IsEval (f i)) : eval P f 1 = 1 := by
  let := Fintype.ofFinite ι
  rw [one_def, eval_ofMon]
  exact Finset.prod_eq_one fun i _ => (hf i).one

lemma eval_mul (hf : ∀ i, (P i).IsEval (f i)) (s t) :
    eval P f (s * t) = eval P f s * eval P f t := by
  let := Fintype.ofFinite ι
  rw [mul_def, map_sum, eval_apply _ _ s, eval_apply _ _ t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, eval_tensor]
  simp_rw [fun i => (hf i).mul]
  rw [Finset.prod_mul_distrib, smul_mul_assoc, mul_smul_comm, mul_smul]

lemma eval_solo (hf : ∀ i, (P i).IsEval (f i)) (i u) :
    eval P f (ofMon P (MMon.solo P i u)) = f i u := by
  let := Fintype.ofFinite ι
  rw [eval_ofMon, Fintype.prod_eq_single i]
  · rw [MMon.solo_apply_self]
  · intro j hj
    rw [MMon.solo_apply_of_ne _ hj, (hf j).one]

end Sec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
