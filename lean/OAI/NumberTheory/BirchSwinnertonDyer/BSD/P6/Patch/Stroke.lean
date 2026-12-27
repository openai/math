module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Def

/-!
The adjugate pattern for transvection and Tate singular Frobenius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R S : Type} [CommRing R] [CommRing S]

/-- 1−A has determinant zero and adjugate the elementary matrix E_{i,j}. -/
structure Stroke (A : Matrix ι ι R) (i j : ι) : Prop where
  det : (1 - A).det = 0
  adj : (1 - A).adjugate = Matrix.single i j 1

namespace Stroke

variable {A : Matrix ι ι R} {i j : ι}

lemma map (h : Stroke A i j) (f : R →+* S) : Stroke (f.mapMatrix A) i j where
  det := by rw [← map_one f.mapMatrix, ← map_sub, ← RingHom.map_det, h.det, map_zero]
  adj := by
    rw [← map_one f.mapMatrix, ← map_sub, ← RingHom.map_adjugate, h.adj]
    change Matrix.map _ f = _
    rw [Matrix.map_single, map_one]

variable {M : Type} [AddCommGroup M] [Module R M]

lemma act_adj (h : Stroke A i j) (x : ι → M) :
    act (1 - A).adjugate x i = x j := by
  rw [h.adj]
  have : Matrix.single i j (1:R) i = Pi.single j 1 := by
    ext k; simp [Matrix.single, Pi.single_apply, eq_comm]
  rw [act, this, single_bill, one_smul]

lemma act_sub (h : Stroke A i j) (x : ι → M) :
    act (A - 1) x j = 0 := by
  rw [← h.act_adj (act (A - 1) x), ← mul_act]
  conv_lhs => arg 1; arg 2; rw [← neg_sub]
  rw [mul_neg, Matrix.adjugate_mul, h.det, zero_smul, neg_zero, zero_act]
  rfl

lemma tiny : Stroke (1 : Matrix Unit Unit R) () () where
  det := by simp
  adj := by rw [Matrix.adjugate_subsingleton]; ext; simp

private lemma shear₂ {a b : Fin 2} (ne : a ≠ b) :
    let E := Matrix.single a b (1:R)
    (-E).det = 0 ∧ (-E).adjugate = E := by
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals
    constructor
    · simp [Matrix.det_fin_two, Matrix.single]
    · rw [Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]

lemma shear (dim : Fintype.card ι = 2) (ne : i ≠ j) : Stroke (1 + Matrix.single i j (1:R)) i j := by
  let e := Fintype.equivFinOfCardEq dim
  have hb (s : R) : Matrix.reindex e e (Matrix.single i j s) = Matrix.single (e i) (e j) s := by
    ext k l
    simp [Matrix.single, Equiv.eq_symm_apply]
  have hc : Matrix.reindex e e (1 - (1 + Matrix.single i j (1:R))) =
      -Matrix.single (e i) (e j) 1 := by
    ext; simp [Matrix.single, Equiv.eq_symm_apply]
  obtain ⟨hd, ha⟩ := shear₂ (R := R) (e.injective.ne ne)
  constructor
  · rwa [← Matrix.det_reindex_self e, hc]
  · apply (Matrix.reindex e e).injective
    rwa [← Matrix.adjugate_reindex, hc, hb]

end Stroke

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
