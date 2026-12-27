module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mul

/-!
# Ring laws and domain property

To avoid needing a geometric hypothesis about products of integral schemes,
we use generic point evaluations. For two nonzero sections, we can make an evaluation
by univariate solutions in the coefficient field that keeps both nonzero. Hence we can
transport the ring laws from the coefficient field; the same evaluations show
there are no zero divisors.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped PowerSeries
local notation "𝕂" => AlgebraicClosure ℚ

namespace Pencil

variable (P : Pencil)

/-- Point evaluation in a frame additionally scaled by `a`. -/
@[expose] def value (p : P.Point) (a : 𝕂) (m : P.Mon) : 𝕂 :=
  (P.term p m).constantCoeff * a ^ P.weight m

lemma isEval_value (p a) : P.IsEval (P.value p a) := by
  let φ : 𝕂⟦X⟧ →ₐ[𝕂] 𝕂 := { PowerSeries.constantCoeff with
    commutes' := by intro r; simp }
  exact ((P.isEval_term p).comp φ).scale a

private def poly (s : P.Mon →₀ 𝕂) (p : P.Point) : Polynomial 𝕂 :=
  ∑ m ∈ s.support, Polynomial.monomial (P.weight m) (s m * (P.term p m).constantCoeff)

private lemma poly_eval (s p a) :
    (P.poly s p).eval a = Finsupp.linearCombination 𝕂 (P.value p a) s := by
  simp [poly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Finsupp.linearCombination_apply, value, mul_assoc, Finsupp.sum]

private lemma poly_coeff (s p d) :
    (P.poly s p).coeff d =
    (P.expansion p (s.filter (fun m => P.weight m = d))).constantCoeff := by
  rw [poly, Polynomial.finsetSum_coeff, P.expansion_apply, map_sum, Finsupp.support_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : P.weight m = d <;>
    simp [Polynomial.coeff_monomial, h, PowerSeries.constantCoeff_smul]

private lemma poly_generic {s} (hs : s ≠ 0) : {p | P.poly s p = 0}.Finite := by
  rw [Ne, Finsupp.ext_iff, not_forall] at hs
  obtain ⟨m, hm⟩ := hs
  let d := P.weight m
  let t := s.filter (fun n => P.weight n = d)
  have ht : P.Pure t d := by
    apply PencilData.pure_iff.mpr
    intro u hu; simp [t, hu]
  have ht' : t ≠ 0 := by
    intro hz
    apply hm
    calc
      s m = t m := by simp [t, d]
      _ = 0 := by rw [hz]; rfl
  refine (P.finite_zeros ht ht').subset ?_
  intro p (hp : P.poly s p = 0)
  change (P.expansion p _).constantCoeff = 0
  rw [← poly_coeff, hp, Polynomial.coeff_zero]

lemma exists_value_nonzero {J : Type*} [Finite J] (s : J → P.Mon →₀ 𝕂)
    (hs : ∀ j, s j ≠ 0) :
    ∃ p a, ∀ j, Finsupp.linearCombination 𝕂 (P.value p a) (s j) ≠ 0 := by
  obtain ⟨p, hp⟩ := (Set.finite_iUnion fun j => P.poly_generic (hs j)).exists_notMem
  simp only [Set.mem_iUnion, _root_.Set.mem_ofPred, not_exists] at hp
  obtain ⟨a, ha⟩ := (Set.finite_iUnion fun j => _root_.Polynomial.finite_setOfPred_isRoot (hp j)).exists_notMem
  refine ⟨p, a, ?_⟩
  simpa only [Set.mem_iUnion, _root_.Set.mem_ofPred, not_exists, Polynomial.IsRoot, poly_eval] using ha

end Pencil

namespace Sec

variable {ι : Type} [Finite ι] (P : ι → Pencil)

private lemma exists_eval_nonzero {s : Sec P} (hs : s ≠ 0) :
    ∃ f : ∀ i, (P i).Mon → 𝕂, eval P f s ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨m, hm⟩ : ∃ m, s.coeff m ≠ 0 := by
    by_contra! h; exact hs (by ext m; simp [h])
  refine ⟨fun i u => if m i = u then 1 else 0, ?_⟩
  rw [eval_apply, Finset.sum_eq_single_of_mem m ((s.mem_support _).mpr hm)]
  · simpa using hm
  · intro n _ hn
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ n i := by
      by_contra! h; exact hn (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (_root_.ite_eq_right hi), smul_zero]

/-- When varying one member of an evaluation, we get a finite linear combination. -/
private lemma vary [DecidableEq ι] (s : Sec P) (f : ∀ i, (P i).Mon → 𝕂) (i) :
    ∃ v, ∀ g, eval P (Function.update f i g) s = Finsupp.linearCombination 𝕂 g v := by
  let := Fintype.ofFinite ι
  refine ⟨∑ m ∈ s.support, Finsupp.single (m i)
    (s.coeff m * ∏ j ∈ Finset.univ.erase i, f j (m j)), fun g => ?_⟩
  rw [map_sum, eval_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.linearCombination_single, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    Function.update_self, smul_eq_mul, smul_eq_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem detect {J : Type*} [Finite J] (s : J → Sec P) (hs : ∀ j, s j ≠ 0) :
    ∃ p : (∀ i, (P i).Point), ∃ a : ι → 𝕂, ∀ j,
      eval P (fun i => (P i).value (p i) (a i)) (s j) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  have aux (S : Finset ι) :
      ∃ f : J → (∀ i, (P i).Mon → 𝕂), (∀ j, eval P (f j) (s j) ≠ 0) ∧
        ∀ i ∈ S, ∃ p a, ∀ j, f j i = (P i).value p a := by
    induction S using Finset.induction with
    | empty =>
      choose f hf using fun j => exists_eval_nonzero P (hs j)
      exact ⟨f, hf, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f, hf, hf'⟩ := ih
      choose v hv using fun j => vary P (s j) (f j) i
      have hne (j) : v j ≠ 0 := by
        intro h
        apply hf j
        simpa [h] using hv j (f j i)
      obtain ⟨p, a, ha⟩ := (P i).exists_value_nonzero v hne
      refine ⟨fun j => Function.update (f j) i ((P i).value p a),
        fun j => by rw [hv]; exact ha j, ?_⟩
      intro k hk
      rcases eq_or_ne k i with rfl | h
      · exact ⟨p, a, fun _ => Function.update_self ..⟩
      · simp only [Function.update_of_ne h]
        exact hf' k ((Finset.mem_insert.mp hk).resolve_left h)
  obtain ⟨f, hf, hf'⟩ := aux Finset.univ
  choose p a h using fun i => hf' i (Finset.mem_univ i)
  refine ⟨p, a, fun j => ?_⟩
  have hj := funext (fun i => h i j)
  rw [← hj]
  exact hf j

theorem eval_ext {s t} (h : ∀ f : ∀ i, (P i).Mon → 𝕂, (∀ i, (P i).IsEval (f i)) →
    eval P f s = eval P f t) : s = t := by
  by_contra hne
  obtain ⟨p, a, ha⟩ := detect P (fun _ : Unit => s - t) (fun _ => sub_ne_zero.mpr hne)
  exact ha () (by rw [map_sub, sub_eq_zero]; exact h _ fun i => (P i).isEval_value ..)

instance : CommRing (Sec P) where
  toAddCommGroup := inferInstance
  mul_assoc _ _ _ := eval_ext P fun f hf => by simp [eval_mul _ _ hf, mul_assoc]
  mul_comm _ _ := eval_ext P fun f hf => by rw [eval_mul _ _ hf, eval_mul _ _ hf, mul_comm]
  zero_mul _ := eval_ext P fun f hf => by simp [eval_mul _ _ hf]
  mul_zero _ := eval_ext P fun f hf => by simp [eval_mul _ _ hf]
  one_mul _ := eval_ext P fun f hf => by simp [eval_mul _ _ hf, eval_one _ _ hf]
  mul_one _ := eval_ext P fun f hf => by simp [eval_mul _ _ hf, eval_one _ _ hf]
  left_distrib _ _ _ := eval_ext P fun f hf => by simp [eval_mul _ _ hf, mul_add]
  right_distrib _ _ _ := eval_ext P fun f hf => by simp [eval_mul _ _ hf, add_mul]

instance : Algebra 𝕂 (Sec P) :=
  Algebra.ofModule
    (fun _ _ _ => eval_ext P fun f hf => by rw [eval_mul _ _ hf, map_smul, map_smul,
      eval_mul _ _ hf, smul_mul_assoc])
    (fun _ _ _ => eval_ext P fun f hf => by rw [eval_mul _ _ hf, map_smul, map_smul,
      eval_mul _ _ hf, mul_smul_comm])

instance : NoZeroDivisors (Sec P) where
  eq_zero_or_eq_zero_of_mul_eq_zero {s t} h := by
    by_contra! hn
    obtain ⟨p, a, ha⟩ := detect P (fun b : Bool => if b then t else s)
      (fun b => by cases b; exact hn.1; exact hn.2)
    apply mul_ne_zero (ha false) (ha true)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← eval_mul _ _ (fun i => (P i).isEval_value ..), h, map_zero]

instance : IsDomain (Sec P) := NoZeroDivisors.to_isDomain _

instance : CharZero (Sec P) where
  cast_injective m n h := by
    have h' : (m : 𝕂) = n := (algebraMap 𝕂 (Sec P)).injective (by simpa using h)
    exact_mod_cast h'

variable {A : Type*} [CommRing A] [Algebra (AlgebraicClosure ℚ) A]

@[expose] def evalHom (f : ∀ i, (P i).Mon → A) (hf : ∀ i, (P i).IsEval (f i)) :
    Sec P →ₐ[𝕂] A :=
  AlgHom.ofLinearMap (eval P f) (eval_one _ _ hf) (eval_mul _ _ hf)

lemma evalHom_apply (f : ∀ i, (P i).Mon → A) (hf : ∀ i, (P i).IsEval (f i)) (s) :
    evalHom P f hf s = eval P f s := rfl

end Sec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
