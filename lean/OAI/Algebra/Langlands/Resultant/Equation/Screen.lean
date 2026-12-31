module

public import OAI.Algebra.Langlands.Resultant.Equation.Axis
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A grid of roots bounds the resultant from below

Hold all forms fixed except j. Any separated roots of the others
give linear factors; collapsing to an axis shows how many factors
there can be.
-/

noncomputable section
namespace OAI.Algebra.Langlands.Resultant.Equation

open Polynomial Classical
variable {k : Type} [Field k] [Infinite k]

section
variable {σ μ : Type}

local notation "R" => MvPolynomial σ k

private abbrev ev := MvPolynomial.eval («R» := k) (σ := σ)

omit [Infinite k] in
private lemma rep (g : (σ → k) → k → μ → k)
    (h : ∀ i, ∃ p : R[X], ∀ x t, (p.map (ev x)).eval t = g x t i)
    (f : MvPolynomial μ k) :
    ∃ p : R[X], ∀ x t, (p.map (ev x)).eval t = MvPolynomial.eval (g x t) f := by
  induction f using MvPolynomial.induction_on with
  | C b => exact ⟨C (MvPolynomial.C b), by simp [ev]⟩
  | add _ _ u v =>
    obtain ⟨p, hp⟩ := u
    obtain ⟨q, hq⟩ := v
    exact ⟨p+q, by simp [hp, hq]⟩
  | mul_X _ i u =>
    obtain ⟨p, hp⟩ := u
    obtain ⟨q, hq⟩ := h i
    exact ⟨p*q, by simp [hp, hq]⟩

omit [Infinite k] in
private lemma collapse (b : μ → R) (hb : Function.Injective b)
    (h0 : ∀ i, ev 0 (b i) = 0)
    (s : Finset μ) (p : R[X]) (h : ∀ i ∈ s, p.eval (b i) = 0) :
    X ^ s.card ∣ p.map (ev 0) := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr (h i (Finset.mem_insert_self ..))
    have e (u) (hu : u ∈ s) : g.eval (b u) = 0 := by
      have ne : u ≠ i := ne_of_mem_of_not_mem hu hi
      specialize h u (Finset.mem_insert_of_mem hu)
      rw [eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hb.ne ne))
    rw [Finset.card_insert_of_notMem hi, pow_succ', Polynomial.map_mul, Polynomial.map_sub,
      map_X, map_C, h0, map_zero, sub_zero]
    exact mul_dvd_mul_left _ (ih g e)

end
variable {ι I : Type} [Fintype ι] [Fintype I] {q : ℕ}
local notation "R" => MvPolynomial (Deg ι q) k
local notation "W" => Deg ι q → k

public lemma many (r : Equation ι q k) (j : ι) (a : Idx ι q → k)
    (ha : ¬ Bad a) (x : I → ι → k)
    (sep : Function.Injective (fun z i => x z i ^ q))
    (hnz : ∀ z, x z ≠ 0)
    (one : ∀ z, run (row a j) (x z) = 1)
    (zero : ∀ z i, i ≠ j → run (row a i) (x z) = 0) :
    Fintype.card I ≤ r.d := by
  let g (y : W) (t : k) (i : Idx ι q) :=
    if i.1 = j then y i.2 + t * a i else a i
  have repr (i : Idx ι q) :
      ∃ p : R[X], ∀ y t, (p.map (ev y)).eval t = g y t i := by
    by_cases e : i.1 = j
    · exact ⟨C (MvPolynomial.X i.2) + X * C (MvPolynomial.C (a i)),
        by simp [ev, g, e]; exact fun _ => mul_comm ..⟩
    · exact ⟨C (MvPolynomial.C (a i)), by simp [ev, g, e]⟩
  obtain ⟨p, hp⟩ := rep g repr r.poly
  have hz (y : W) (z : I) : (p.map (ev y)).eval (-run y (x z)) = 0 := by
    let t := -run y (x z)
    rw [hp, r.root]
    refine ⟨_, hnz z, fun i => ?_⟩
    by_cases e : i = j
    · rw [e, show row (g y t) j = y + t • row a j by ext; simp [row, g],
        run_add, run_smul, one, mul_one, add_neg_cancel]
    · rw [show row (g y t) i = row a i by ext; simp [row, g, e], zero z i e]

  let b (z : I) : R := -run MvPolynomial.X (MvPolynomial.C ∘ x z)
  have eb (y : W) (z) : ev y (b z) = -run y (x z) := by
    unfold b
    rw [map_neg, map_run]
    simp [ev, Function.comp_def]
  have inj : Function.Injective b := by
    intro u v h
    apply sep
    funext i
    have hh := congrArg (ev (Pi.single (eye q i) 1)) h
    rwa [eb, eb, run_single, run_single, neg_inj, one_mul, one_mul] at hh
  refine r.bound_below j a ha _ (p.map (ev 0)) ?_ ?_
  · intro t
    rw [hp, show g 0 t = dial j a t by ext; simp [g, dial, ite_mul]]
  · refine collapse b inj ?_ Finset.univ p (fun z _ => MvPolynomial.funext fun y => ?_)
    · intro z
      rw [eb]
      simp [run, form]
    · rw [map_zero, ← eval_map_apply, eb, hz]

end OAI.Algebra.Langlands.Resultant.Equation
