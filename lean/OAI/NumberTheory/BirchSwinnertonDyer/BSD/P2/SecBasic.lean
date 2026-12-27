module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ring

/-!
# Pure sections, integral sections, generators
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

local notation "𝕂" => AlgebraicClosure ℚ

variable {ι : Type}

lemma MMon.weight_solo [DecidableEq ι] (P : ι → Pencil) (i u) :
    weight P (solo P i u) = Pi.single i ((P i).weight u) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [weight]
  · simp [weight, h]

namespace Sec

variable {P : ι → Pencil} {s t : Sec P} {d e : ι → ℕ}

lemma pure_iff : s.Pure d ↔ ∀ m, MMon.weight P m ≠ d → s.coeff m = 0 :=
  forall_congr' fun _ => not_imp_comm

lemma Pure.add (hs : s.Pure d) (ht : t.Pure d) : (s + t).Pure d := by
  rw [pure_iff] at *
  intro m hm; simp [hs m hm, ht m hm]

lemma Pure.neg (hs : s.Pure d) : (-s).Pure d := by
  rw [pure_iff] at *
  intro m hm; simp [hs m hm]

lemma Pure.sub (hs : s.Pure d) (ht : t.Pure d) : (s - t).Pure d :=
  sub_eq_add_neg s t ▸ hs.add ht.neg

lemma Pure.smul (hs : s.Pure d) (a : 𝕂) : (a • s).Pure d := by
  rw [pure_iff] at *
  intro m hm; simp [hs m hm]

lemma exists_coeff_ne_zero (hs : s ≠ 0) : ∃ m, s.coeff m ≠ 0 := by
  by_contra! h
  exact hs (by ext m; simp [h])

lemma Pure.unique (hd : s.Pure d) (he : s.Pure e) (hs : s ≠ 0) : d = e :=
  let ⟨m, hm⟩ := exists_coeff_ne_zero hs
  (hd m hm).symm.trans (he m hm)

section

variable (P)

@[simp] lemma pure_zero (d) : (0 : Sec P).Pure d := by simp [pure_iff]

lemma pure_ofMon (m) : (ofMon P m).Pure (MMon.weight P m) := by
  intro n hn
  have h : n = m := by
    by_contra he; simp [he] at hn
  rw [h]

lemma pure_single (m a) : (single P m a).Pure (MMon.weight P m) :=
  single_eq_smul P m a ▸ (pure_ofMon P m).smul a

@[simp] lemma pure_one : (1 : Sec P).Pure 0 := MMon.weight_one P ▸ pure_ofMon P _

lemma pure_solo [DecidableEq ι] (i u) :
    (ofMon P (MMon.solo P i u)).Pure (Pi.single i ((P i).weight u)) :=
  MMon.weight_solo P i u ▸ pure_ofMon P _

lemma pure_gen [DecidableEq ι] (i g) : (gen P i g).Pure (Pi.single i ((P i).start g)) :=
  pure_solo _ _ _

lemma pure_X [DecidableEq ι] (i) : (X P i).Pure (Pi.single i 1) := by
  simpa [X, Y] using pure_solo P i (P i).mX

lemma pure_Y [DecidableEq ι] (i) : (Y P i).Pure (Pi.single i 1) := by
  simpa [X, Y] using pure_solo P i (P i).mY

@[simp] lemma gen_ne_zero (i g) : gen P i g ≠ 0 := ofMon_ne_zero P _
@[simp] lemma X_ne_zero (i) : X P i ≠ 0 := ofMon_ne_zero P _
@[simp] lemma Y_ne_zero (i) : Y P i ≠ 0 := ofMon_ne_zero P _

@[simp] lemma gen_unit (i) : gen P i (P i).unit = 1 := by
  change ofMon P (MMon.solo _ _ (P i).mOne) = _
  rw [MMon.solo_mOne, one_def]

end

lemma pure_sum {I : Type*} {T : Finset I} {f : I → Sec P} (h : ∀ i ∈ T, (f i).Pure d) :
    (∑ i ∈ T, f i).Pure d :=
  Finset.sum_induction f (fun t => t.Pure d) (fun _ _ => Pure.add) (pure_zero _ _) h

section

variable [Finite ι]

lemma pure_tensor {v} (h : ∀ i, (P i).Pure (v i) (d i)) : (tensor P v).Pure d := by
  let := Fintype.ofFinite ι
  intro m hm
  rw [coeff_tensor, Finset.prod_ne_zero_iff] at hm
  exact funext fun i => h i _ (hm i (Finset.mem_univ i))

lemma Pure.mul (hs : s.Pure d) (ht : t.Pure e) : (s * t).Pure (d + e) := by
  rw [mul_def]
  refine pure_sum fun m hm => pure_sum fun n hn => Pure.smul ?_ _
  rw [← hs m ((s.mem_support m).mp hm), ← ht n ((t.mem_support n).mp hn)]
  exact pure_tensor fun i => (P i).pure_times _ _

lemma Pure.pow (hs : s.Pure d) (k : ℕ) : (s ^ k).Pure (k • d) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, succ_nsmul]; exact ih.mul hs

lemma pure_prod {I : Type*} {T : Finset I} {f : I → Sec P} {D : I → ι → ℕ}
    (h : ∀ i ∈ T, (f i).Pure (D i)) : (∏ i ∈ T, f i).Pure (∑ i ∈ T, D i) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h; exact h.1.mul (ih h.2)

lemma pure_algebraMap (P : ι → Pencil) (a : 𝕂) : (algebraMap 𝕂 (Sec P) a).Pure 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (pure_one P).smul a

end

/-! ### Integral sections -/

section

variable (P)

lemma entire_zero : (0 : Sec P).Entire := by simp [Entire, isIntegral_zero]

lemma entire_single (m) {a} (h : IsIntegral ℤ a) : (single P m a).Entire := by
  intro n
  rw [coeff_single]
  rcases eq_or_ne n m with rfl | hn
  · simpa using h
  · rw [Finsupp.single_eq_of_ne hn]; exact isIntegral_zero

lemma entire_ofMon (m) : (ofMon P m).Entire := entire_single P _ isIntegral_one
lemma entire_one : (1 : Sec P).Entire := entire_ofMon P _
lemma entire_gen (i g) : (gen P i g).Entire := entire_ofMon P _
lemma entire_X (i) : (X P i).Entire := entire_ofMon P _
lemma entire_Y (i) : (Y P i).Entire := entire_ofMon P _

end

lemma Entire.add (hs : s.Entire) (ht : t.Entire) : (s + t).Entire := by
  intro m; simpa using (hs m).add (ht m)

lemma Entire.neg (hs : s.Entire) : (-s).Entire := by
  intro m; simpa using (hs m).neg

lemma Entire.sub (hs : s.Entire) (ht : t.Entire) : (s - t).Entire :=
  sub_eq_add_neg s t ▸ hs.add ht.neg

lemma Entire.smul (hs : s.Entire) {a : 𝕂} (ha : IsIntegral ℤ a) : (a • s).Entire := by
  intro m; simpa using ha.mul (hs m)

lemma entire_sum {I : Type*} {T : Finset I} {f : I → Sec P} (h : ∀ i ∈ T, (f i).Entire) :
    (∑ i ∈ T, f i).Entire :=
  Finset.sum_induction f Entire (fun _ _ => Entire.add) (entire_zero P) h

section

variable [Finite ι]

lemma entire_tensor {v : ∀ i, (P i).Mon →₀ 𝕂} (h : ∀ i m, IsIntegral ℤ (v i m)) :
    (tensor P v).Entire := by
  let := Fintype.ofFinite ι
  intro m
  rw [coeff_tensor]
  exact IsIntegral.prod _ fun i _ => h i _

lemma Entire.mul (hs : s.Entire) (ht : t.Entire) : (s * t).Entire := by
  rw [mul_def]
  refine entire_sum fun m _ => entire_sum fun n _ => Entire.smul ?_ ((hs m).mul (ht n))
  exact entire_tensor fun i => (P i).integral_times _ _

lemma Entire.pow (hs : s.Entire) (k : ℕ) : (s ^ k).Entire := by
  induction k with
  | zero => rw [pow_zero]; exact entire_one _
  | succ k ih => rw [pow_succ]; exact ih.mul hs

lemma entire_prod {I : Type*} {T : Finset I} {f : I → Sec P} (h : ∀ i ∈ T, (f i).Entire) :
    (∏ i ∈ T, f i).Entire :=
  Finset.prod_induction f Entire (fun _ _ => Entire.mul) (entire_one P) h

lemma entire_algebraMap (P : ι → Pencil) {a : 𝕂} (ha : IsIntegral ℤ a) :
    (algebraMap 𝕂 (Sec P) a).Entire := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (entire_one P).smul ha

end

/-! ### Factorization of monomials -/

variable (P)

lemma isEval_solo [Finite ι] (i) :
    (P i).IsEval (fun u => ofMon P (MMon.solo P i u)) := by
  constructor
  · rw [MMon.solo_mOne, one_def]
  intro u v
  refine eval_ext P fun f hf => ?_
  rw [eval_mul _ _ hf, eval_solo _ _ hf, eval_solo _ _ hf, ← (hf i).mul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, eval_solo _ _ hf]

lemma ofMon_eq_prod [Fintype ι] (m) :
    ofMon P m = ∏ i, ofMon P (MMon.solo P i (m i)) := by
  refine eval_ext P fun f hf => ?_
  rw [eval_ofMon, ← evalHom_apply P f hf, map_prod]
  simp only [evalHom_apply, eval_solo _ _ hf]

end Sec

namespace Pencil

variable {Q : Pencil} {A : Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A] {f : Q.Mon → A}

lemma IsEval.shift (hf : Q.IsEval f) (m x y) :
    f (m.shift x y) = f m * f Q.mX ^ x * f Q.mY ^ y := by
  induction y with
  | zero =>
    rw [pow_zero, mul_one]
    induction x with
    | zero => simp
    | succ x ih =>
      rw [pow_succ, ← mul_assoc, ← ih, ← hf.mul, Q.times_mX,
        Finsupp.linearCombination_single, one_smul]
      rfl
  | succ y ih =>
    rw [pow_succ, ← mul_assoc, ← ih, ← hf.mul, Q.times_mY,
      Finsupp.linearCombination_single, one_smul]
    rfl

lemma IsEval.factor (hf : Q.IsEval f) (m) :
    f m = f (Q.mGen m.gen) * f Q.mX ^ m.x * f Q.mY ^ m.y := by
  rw [← hf.shift]
  simp [PencilMon.shift, PencilData.mGen]

end Pencil

namespace Sec

variable (P : ι → Pencil)

lemma ofMon_solo [Finite ι] (i u) :
    ofMon P (MMon.solo P i u) = gen P i u.gen * X P i ^ u.x * Y P i ^ u.y :=
  (isEval_solo P i).factor u

lemma ofMon_factor [Fintype ι] (m) :
    ofMon P m = ∏ i, gen P i (m i).gen * X P i ^ (m i).x * Y P i ^ (m i).y := by
  simp only [← ofMon_solo]
  exact ofMon_eq_prod _ _

variable [Finite ι] {A : Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A]

lemma hom_ext_ofMon (φ ψ : Sec P →ₐ[𝕂] A) (h : ∀ m, φ (ofMon P m) = ψ (ofMon P m)) :
    φ = ψ := by
  ext s
  rw [← s.sum_ofMon]
  simp only [map_sum, map_smul, h]

lemma hom_ext (φ ψ : Sec P →ₐ[𝕂] A) (hX : ∀ i, φ (X P i) = ψ (X P i))
    (hY : ∀ i, φ (Y P i) = ψ (Y P i)) (hG : ∀ i g, φ (gen P i g) = ψ (gen P i g)) : φ = ψ := by
  let := Fintype.ofFinite ι
  apply hom_ext_ofMon
  intro m
  rw [ofMon_factor]
  simp only [map_prod, map_mul, map_pow, hX, hY, hG]

end Sec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
