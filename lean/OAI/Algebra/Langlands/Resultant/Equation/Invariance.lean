module

public import OAI.Algebra.Langlands.Resultant.Character

/-!
# Invariance of the resultant across triangular changes
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open MvPolynomial
variable {ι : Type} [Fintype ι] {q : ℕ}
variable {k : Type} [Field k]
variable [IsAlgClosed k]

namespace Equation

/-- If occurrence of a bad point is constant along the linear interpolation,
then the evaluations are equal. -/
lemma interpolate (r : Equation ι q k) (a b : Idx ι q → k)
    (h : ∀ t : k, Bad ((1-t) • a + t • b) ↔ Bad a) :
    eval b r.poly = eval a r.poly := by
  let f : Polynomial k := aeval (fun z => (1 - Polynomial.X) * Polynomial.C (a z) +
      Polynomial.X * Polynomial.C (b z)) r.poly
  have hf (t : k) : Polynomial.eval t f = eval ((1-t) • a + t • b) r.poly := by
    dsimp only [f]
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    congr 2
    ext
    simp
    exact mul_comm ..
  suffices Polynomial.eval 1 f = Polynomial.eval 0 f by simpa [hf] using this
  by_cases hd : f.degree = 0
  · rw [Polynomial.eq_C_of_degree_le_zero hd.le, Polynomial.eval_C, Polynomial.eval_C]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root f hd
  have hz s : Polynomial.eval s f = 0 ↔ Bad a := by rw [hf,r.root,h]
  exact ((hz 1).mpr ((hz t).mp ht)).trans ((hz 0).mpr ((hz t).mp ht)).symm

lemma triangular [LinearOrder ι] (r : Equation ι q k) (a b : Idx ι q → k)
    (h : ∀ (x : ι → k) i, (∀ j < i, run (row a j) x = 0) →
      run (row b i) x = run (row a i) x) :
    eval b r.poly = eval a r.poly := by
  apply r.interpolate
  intro t
  let c := (1-t) • a + t • b
  have e x i (hi : ∀ j < i, run (row a j) x = 0) :
      run (row c i) x = run (row a i) x := by
    rw [show row c i = (1-t) • row a i + t • row b i from rfl, run_add, run_smul,
      run_smul, h x i hi]
    ring
  constructor
  · rintro ⟨x,hx,hr⟩
    refine ⟨x,hx, fun i => ?_⟩
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [← e x i ih]
      exact hr i
  · rintro ⟨x,hx,hr⟩
    exact ⟨x,hx,fun i => (e x i (fun j _ => hr j)).trans (hr i)⟩

/-- Resultant transforms like a positive power of product of row scalars,
even if the new equations are as prescribed only on successive zero loci. -/
lemma transforms [LinearOrder ι] (r : Equation ι q k) (a b : Idx ι q → k)
    (t : ι → k) (hn : ∀ i, t i ≠ 0)
    (h : ∀ (x : ι → k) i, (∀ j < i, run (row a j) x = 0) →
      run (row b i) x = t i * run (row a i) x) :
    eval b r.poly = (∏ i, t i)^r.d * eval a r.poly := by
  rw [← r.weight]
  apply r.triangular
  intro x i hi
  let c (z : Idx ι q) := t z.1 * a z
  have e (j : ι) : run (row c j) x = t j * run (row a j) x :=
    run_smul (t j) (row a j) x
  refine (h x i (fun j hj => ?_)).trans (e i).symm
  exact (mul_eq_zero.mp ((e j).symm.trans (hi j hj))).resolve_left (hn j)

end Equation

end OAI.Algebra.Langlands.Resultant
