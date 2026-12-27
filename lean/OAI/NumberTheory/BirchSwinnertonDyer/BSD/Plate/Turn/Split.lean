module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TwoBasis

/-!
# Separating products by tangent planes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Turn

open Blade

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  (J : Turn E)
  {a b : Blade E} {u v : CVec E}


theorem scan_plus (ha : J.Right 0 a) (xs : List E) :
    scan (xs.map J.plus) a = eval xs a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, scan_cons, eval_cons, J.plus_of_right x ha]
    exact ih (J.right_cut x ha)

theorem scan_minus (hb : J.Left 0 b) (xs : List E) :
    scan (xs.map J.minus) b = eval xs b :=
  (-J).scan_plus (J.neg_right.mpr hb) xs

theorem scan_split (ha : J.Right 0 a) (hb : J.Left 0 b) (xs ys : List E) :
    scan (xs.map J.plus ++ ys.map J.minus) (a*b) = eval xs a * eval ys b := by
  rw [scan_append_mul, J.scan_plus ha, J.scan_minus hb]
  · intro v hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
    exact (J.minus_mem y).contract_eq_zero ha
  · intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact (J.plus_mem x).contract_eq_zero hb

variable {I : Type*} {s : Finset I} [FiniteDimensional ℝ E]
  {ξ η : I → Blade E}

theorem split_zero
    (h : LinearIndependent ℂ ξ)
    (hξ : ∀ i ∈ s, J.Right 0 (ξ i))
    (hη : ∀ i ∈ s, J.Left 0 (η i))
    (e : ∑ i ∈ s, ξ i * η i = 0) :
    ∀ i ∈ s, η i = 0 := by
  intro i hi
  apply eval_ext
  intro ys
  rw [map_zero]
  refine linearIndependent_iff'.mp h s (fun i => eval ys (η i)) ?_ i hi
  apply eval_ext
  intro xs
  rw [map_zero, map_sum, ← map_zero (scan (xs.map J.plus ++ ys.map J.minus)), ← e, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, J.scan_split (hξ i hi) (hη i hi), smul_eq_mul, mul_comm]


theorem split_inj
    {η' : I → Blade E}
    (h : LinearIndependent ℂ ξ)
    (hξ : ∀ i ∈ s, J.Right 0 (ξ i))
    (hη : ∀ i ∈ s, J.Left 0 (η i))
    (hη' : ∀ i ∈ s, J.Left 0 (η' i))
    (e : ∑ i ∈ s, ξ i * η i = ∑ i ∈ s, ξ i * η' i) :
    ∀ i ∈ s, η i = η' i := by
  intro i hi
  refine sub_eq_zero.mp (J.split_zero h hξ (fun i hi => (hη i hi).sub (hη' i hi)) ?_ i hi)
  simp only [mul_sub, Finset.sum_sub_distrib, e, sub_self]

namespace Coframe

variable {J} {K : Type} [Fintype K] [LinearOrder K] {z : K → Cov E}

/-- In the antiholomorphic algebra, the ordered holomorphic monomials are
independent coefficients. -/
theorem split_zero (h : J.Coframe z) {η : Finset K → Blade E}
    (hη : ∀ i, J.Left 0 (η i))
    (e : ∑ i, mono z i * η i = 0) (i) : η i = 0 :=
  J.split_zero h.linearIndependent_mono (fun _ _ => (J.both_mono h.blue _).right)
    (fun j _ => hη j) e i (Finset.mem_univ i)

omit [FiniteDimensional ℝ E] in
theorem split_exists (h : J.Coframe z) (c : Blade E) :
    ∃ η : Finset K → Blade E, (∀ i, J.Left 0 (η i)) ∧ ∑ i, mono z i * η i = c := by
  refine ⟨fun i => ∑ j, h.basis.repr c (i, j) • Blade.bar (mono z j), ?_, ?_⟩
  · intro i
    exact J.leftTint.deg_sum fun j _ => (J.left_bar (J.both_mono h.blue j).right).smul _
  · simpa only [Fintype.sum_prod_type, h.basis_apply, Finset.mul_sum, mul_smul_comm] using
      h.basis.sum_repr c

end Coframe

end Turn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
