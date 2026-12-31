module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Concert.Mechanism
import Mathlib.LinearAlgebra.Lagrange

/-!
Lagrange interpolation gives perfect copying patterns on the k-th power of
any alphabet. The parameter named `t` here is ε in the proof of Lemma Y:record; we interpolate at h equal to the output already known at
the first old site.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Concert

set_option autoImplicit false


open Polynomial Fintype Classical

variable {I S : Type} [Fintype I] [Fintype S]

def num (i : I) : ℚ := ((equivFin I i).val : ℚ) + 1

lemma num_inj : Function.Injective (num (I := I)) := by
  intro i j h
  simp [num] at h
  exact (equivFin I).injective (Fin.ext h)

lemma num_ne (i : I) : num i ≠ 0 := by unfold num; positivity

def L (i : I) : ℚ[X] := Lagrange.basis Finset.univ num i

lemma L_eval (i j : I) : (L i).eval (num j) = if i = j then 1 else 0 := by
  split
  · next h => subst j; exact Lagrange.eval_basis_self num_inj.injOn (Finset.mem_univ i)
  · next h => exact Lagrange.eval_basis_of_ne h (Finset.mem_univ j)

lemma sample (p : ℚ[X]) (hp : p.natDegree < card I) (u : ℚ) :
    ∑ i : I, p.eval (num i) * (L i).eval u = p.eval u := by
  have hd : p.degree < (Finset.univ : Finset I).card := by
    simpa using! p.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  simpa [Lagrange.interpolate_apply, eval_finsetSum, L] using
    congrArg (Polynomial.eval u) (Lagrange.eq_interpolate num_inj.injOn hd).symm

lemma L_degree (i : I) : (L i).natDegree ≤ card I := by
  unfold L
  rw [Lagrange.natDegree_basis num_inj.injOn (Finset.mem_univ i), Finset.card_univ]
  omega


lemma L_comp_degree (i : I) (q : ℚ[X]) (hq : q.natDegree ≤ 1) :
    ((L i).comp q).natDegree ≤ card I := by
  calc
    _ ≤ (L i).natDegree * q.natDegree := natDegree_comp_le
    _ ≤ card I * 1 := Nat.mul_le_mul (L_degree _) hq
    _ = _ := mul_one _

def lineP (x h : I) : ℚ[X] := C (num x) + X * C (num h)

def focus (t : ℚ) (x y : I) : ℚ[X] :=
  (L y).comp ((X - C (num x)) * C t⁻¹)

def frame (t : ℚ) (x : I) (y : S → I) (v : I) : ℚ[X] :=
  (∏ s, focus t x (y s)) * L v

lemma nd_prod {p : S → ℚ[X]} {d} (hp : ∀ s, (p s).natDegree ≤ d) :
    (∏ s, p s).natDegree ≤ card S * d := by
  calc
    _ ≤ ∑ s, (p s).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ : S, d := Finset.sum_le_sum fun s _ => hp s
    _ = _ := by simp

lemma frame_degree (t : ℚ) (x : I) (y : S → I) (v : I) :
    (frame t x y v).natDegree ≤ (card S + 1) * card I := by
  rw [add_mul, one_mul]
  refine natDegree_mul_le.trans (Nat.add_le_add (nd_prod ?_) (L_degree v))
  intro s
  apply L_comp_degree
  compute_degree!


def approx (o : S) (x : I) (y : S → I) (v : I) : ℚ[X] :=
  if ∀ s, y s = y o then (L v).comp (lineP x (y o)) else 0

lemma approx_degree (o : S) (x : I) (y : S → I) (v : I) :
    (approx o x y v).natDegree ≤ card I := by
  unfold approx
  split
  · apply L_comp_degree
    unfold lineP
    compute_degree!
  · simp

lemma approx_zero (o : S) (x : I) (y : S → I) (v : I) :
    (approx o x y v).eval 0 = if v = x ∧ ∀ s, y s = y o then 1 else 0 := by
  by_cases h : ∀ s, y s = y o
  · simp [approx, ite_eq_left h, lineP, L_eval, and_iff_left h]
  · simp [approx, h]

lemma frame_eval (o : S) {t : ℚ} (ht : t ≠ 0) (x : I) (y : S → I) (v : I) :
    (frame t x y v).eval ((lineP x (y o)).eval t) = (approx o x y v).eval t := by
  have hf (i : I) :
      (focus t x i).eval ((lineP x (y o)).eval t) = if i = y o then 1 else 0 := by
    simp [focus, lineP, ht, L_eval]
  simp only [frame, approx, eval_mul, eval_prod, hf]
  split
  · next h =>
      rw [Finset.prod_eq_one fun s _ => ite_eq_left (h s), one_mul, eval_comp]
  · next h =>
      push Not at h
      obtain ⟨s,hs⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs), zero_mul, eval_zero]


variable {J : Type} [Fintype J]

def step (o : S) (t : ℚ) : Parts S I J where
  a s x h z := (focus t x h).eval (num z) *
    (if s = o then (L z).eval ((lineP x h).eval t) else 1)
  b v z := (L v).eval (num z)

lemma accuracy (o : S) (hJ : (card S + 1) * card I < card J)
    {t : ℚ} (ht : t ≠ 0) (x : I) (y : S → I) (v : I) :
    ∑ z : J, (step o t).weight x y v z = (approx o x y v).eval t := by
  rw [← frame_eval _ ht, ← sample _ ((frame_degree ..).trans_lt hJ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [eval_mul, step, Parts.weight, frame, eval_prod, Finset.prod_mul_distrib]
  simp
  exact mul_right_comm ..

variable {K D : Type} [Fintype K] [Fintype D]

def boost (o : S) : Parts S (K → I) (D × (K → J)) where
  a s x y z := ∏ i, (step o (num z.1)).a s (x i) (y i) (z.2 i)
  b v z := (∏ i, (step o (num z.1)).b (v i) (z.2 i)) * (L z.1).eval 0


variable [DecidableEq K]

lemma precise (o : S) (hJ : (card S + 1) * card I < card J)
    (hD : card K * card I < card D) (x : K → I) (y : S → K → I) (v : K → I) :
    ∑ z : D × (K → J), (boost o).weight x y v z =
      (∏ i, approx o (x i) (fun s => y s i) (v i)).eval 0 := by
  have hp := nd_prod fun i => approx_degree o (x i) (fun s => y s i) (v i)
  rw [Fintype.sum_prod_type, ← sample _ (hp.trans_lt hD)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_prod]
  simp only [← accuracy o hJ (num_ne d)]
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [boost, Parts.weight]
  rw [Finset.prod_comm, ← mul_assoc, Finset.prod_mul_distrib]


/-- Exact interpolation gadget. `S` indexes old sites; `K` indexes copies;
`J` and `D` are auxiliary alphabets for first and second interpolation. -/
public theorem exists_perfect (o : S) (hJ : (card S + 1) * card I < card J)
    (hD : card K * card I < card D) :
    ∃ P : Parts S (K → I) (D × (K → J)), Perfect P := by
  refine ⟨boost o, ?_⟩
  intro x y v
  rw [precise o hJ hD, eval_prod]
  simp only [approx_zero]
  split
  · next h =>
      obtain ⟨rfl,h,e⟩ := h
      exact Finset.prod_eq_one fun i _ =>
        ite_eq_left ⟨rfl, fun s => congrFun ((e s).trans (e o).symm) i⟩
  · next h =>
      have hf : ¬ ∀ i, v i = x i ∧ ∀ s, y s i = y o i :=
        fun hh => h ⟨funext fun i => (hh i).1, y o, fun s => funext fun i => (hh i).2 s⟩
      obtain ⟨i,hi⟩ := not_forall.mp hf
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)


end Concert

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
