module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Check
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Spelling out multivariate polynomials

Including control on which monomials are used.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open MvPolynomial
open scoped Classical

variable {R S A I J : Type} [CommRing R] [CommRing S]

/-- A word's powers of each variable. -/
def powers (idx : I → J) (l : List I) : J →₀ ℕ :=
  (l.map fun i => Finsupp.single (idx i) 1).sum

variable (c : A → R) (idx : I → J)

@[simp] lemma degree_powers (l : List I) : (powers idx l).degree = l.length := by
  induction l with
  | nil => simp [powers]
  | cons i l ih =>
    rw [show powers idx (i :: l) = _ + powers idx l from List.sum_cons]
    simp [ih, add_comm]

lemma powers_apply [DecidableEq J] (l : List I) (j) :
    powers idx l j = l.countP (fun i => idx i = j) := by
  induction l with
  | nil => simp [powers]
  | cons i l ih =>
    rw [show powers idx (i :: l) = _ + powers idx l from List.sum_cons,
      Finsupp.add_apply,Finsupp.single_apply,ih,List.countP_cons]
    simp [add_comm]

lemma surjective_powers (hi : Function.Surjective idx) : Function.Surjective (powers idx) := by
  intro m
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨[],by simp [powers]⟩
  | add m n x y =>
    obtain ⟨l,rfl⟩ := x
    obtain ⟨k,rfl⟩ := y
    exact ⟨l ++ k,by simp [powers]⟩
  | single j b =>
    obtain ⟨i,rfl⟩ := hi j
    exact ⟨List.replicate b i,by simp [powers,Finsupp.smul_single]⟩

def spell (s : Terms A I) : MvPolynomial J R :=
  evalTerms (fun a => C (c a)) (fun i => X (idx i)) s

lemma spell_nil : spell c idx [] = 0 := by simp [spell,evalTerms]

lemma spell_cons (a : A) (l : List I) (s : Terms A I) :
    spell c idx ((a,l) :: s) = monomial (powers idx l) (c a) + spell c idx s := by
  have : C (c a) * (l.map fun i => X (idx i)).prod = monomial (powers idx l) (c a) := by
    induction l with
    | nil => rw [List.map_nil,List.prod_nil,mul_one]; rfl
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,mul_left_comm,ih,X,_root_.MvPolynomial.monomial_mul_monomial,one_mul]
      rfl
  simp only [spell,evalTerms,List.map_cons,List.sum_cons,this]

lemma spell_by (s : Terms A I) :
    spell c idx s = (s.map fun t => monomial (powers idx t.2) (c t.1)).sum := by
  induction s with
  | nil => rw [spell_nil,List.map_nil,List.sum_nil]
  | cons a t ih => rw [spell_cons c idx a.1 a.2,ih,List.map_cons,List.sum_cons]

lemma support_spell {s : Terms A I} {m} (h : m ∈ (spell c idx s).support) :
    ∃ a l, (a,l) ∈ s ∧ powers idx l = m := by
  induction s with
  | nil => simp [spell_nil] at h
  | cons p t ih =>
    rcases eq_or_ne (powers idx p.2) m with rfl | ne
    · exact ⟨_,_,List.mem_cons_self,rfl⟩
    rw [spell_cons c idx p.1 p.2, mem_support_iff, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial,_root_.ite_eq_right ne,zero_add] at h
    exact (ih (mem_support_iff.mpr h)).imp fun _ => Exists.imp fun _ => And.imp_left (List.mem_cons_of_mem p)

lemma eval_spell (f : R →+* S) (x : J → S) (s) :
    eval₂Hom f x (spell c idx s) = evalTerms (fun a => f (c a)) (fun i => x (idx i)) s := by
  simp only [spell,evalTerms,map_list_sum,map_list_prod,List.map_map,Function.comp_def,map_mul]
  simp

variable {c idx} (hc : Function.Surjective c) (hi : Function.Surjective idx)

include hc hi in
lemma exists_spell (p : MvPolynomial J R) :
    ∃ s, spell c idx s = p ∧ ∀ t ∈ s, powers idx t.2 ∈ p.support := by
  choose a ha using fun m => hc (p.coeff m)
  choose l hl using surjective_powers _ hi
  refine ⟨p.support.toList.map (fun m => (a m,l m)), ?_, ?_⟩
  · rw [spell_by,List.map_map,Finset.sum_map_toList]
    simp only [Function.comp_def,ha,hl]
    exact p.as_sum.symm
  · simp [hl]

lemma isHomogeneous_iff (p : MvPolynomial J R) (d) :
    p.IsHomogeneous d ↔ ∀ m ∈ p.support, m.degree = d := by
  simp [IsHomogeneous,IsWeightedHomogeneous,mem_support_iff,Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum]

lemma totalDegree_le_iff (p : MvPolynomial J R) (d) :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, m.degree ≤ d :=
  Finset.sup_le_iff

lemma isHomogeneous_spell (s : Terms A I) (d : ℕ) :
    (spell c idx (ofDegree d s)).IsHomogeneous d := by
  rw [isHomogeneous_iff]
  intro m h
  obtain ⟨a,l,hm,rfl⟩ := support_spell c idx h
  rw [degree_powers]
  simpa using (List.mem_filter.mp hm).2

include hc hi in
lemma spell_homogeneous {d : ℕ} {p : MvPolynomial J R} (hp : p.IsHomogeneous d) :
    ∃ s : Terms A I, spell c idx (ofDegree d s) = p := by
  obtain ⟨s,e,h⟩ := exists_spell hc hi p
  refine ⟨s, ?_⟩
  have : ofDegree d s = s := List.filter_eq_self.mpr fun t ht =>
    decide_eq_true (by simpa using (isHomogeneous_iff _ _).mp hp _ (h t ht))
  rw [this,e]

lemma fetch {n : ℕ} {α : Type} (f : Fin n → α) (k : Fin n) (x : α) :
    (List.ofFn f).getD k.val x = f k := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp),
    Option.getD_some,List.getElem_ofFn]

variable (M : Data)

@[simp] theorem idx_val (i : M.Ix) : M.idx i.val = i := by
  apply Fin.ext; exact min_eq_left (by omega)

theorem surj_idx : Function.Surjective M.idx :=
  fun i => ⟨_,M.idx_val i⟩

/-- Polynomials over ℤ for defining equations. -/
def polyEq (e : Equation) : MvPolynomial M.Ix ℤ :=
  spell id M.idx (ofDegree e.1 e.2)

lemma polyEq_hom (e) : (M.polyEq e).IsHomogeneous e.1 :=
  isHomogeneous_spell ..

lemma eval_polyEq (e) (x : M.Tuple R) :
    eval₂Hom (algebraMap ℤ R) x (M.polyEq e) = M.eval e x := by
  rw [polyEq, eval_spell]
  rfl


lemma map_eval (f : R →+* S) (e) (x : M.Tuple R) :
    f (M.eval e x) = M.eval e (f ∘ x) := by
  simp [eval,evalTerms,map_list_sum,map_list_prod,Function.comp_def]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
