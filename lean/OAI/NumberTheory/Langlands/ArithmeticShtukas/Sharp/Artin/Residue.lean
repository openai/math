module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Artin
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Separating the Artin groups by coprimeness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp


namespace Artin

open Polynomial

variable {R K ι : Type*} [Field K] [CommRing R] [Nontrivial R] [Algebra K R]

omit [Nontrivial R] in
private lemma split_dvd (s : Finset ι) (f g : ι → R[X])
    (h : ∏ i ∈ s, f i = ∏ i ∈ s, g i)
    (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (hc : ∀ i j, p i → ¬ q j → IsCoprime (f i) (g j)) :
    ∏ i ∈ s.filter p, f i ∣ ∏ i ∈ s.filter q, g i := by
  have r : IsCoprime (∏ i ∈ s.filter p, f i) (∏ i ∈ s.filter fun i => ¬q i, g i) :=
    .prod_left fun i hi => .prod_right fun j hj =>
      hc i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  apply r.dvd_of_dvd_mul_right
  rw [Finset.prod_filter_mul_prod_filter_not, ← h]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

omit [Nontrivial R] in
private lemma antisymm {p q : R[X]} (hp : p.Monic) (hq : q.Monic)
    (h : p ∣ q) (k : q ∣ p) : p = q :=
  (le_total p.natDegree q.natDegree).elim
    (eq_of_monic_of_dvd_of_natDegree_le hq hp k)
    (fun e => (eq_of_monic_of_dvd_of_natDegree_le hp hq h e).symm)

/-- Combine the Artin budgets in one block. `e` is the residue tuple,
`r` the prescribed list. -/
theorem block [DecidableEq K] (s : Finset ι) (f : ι → R) (e r : ι → K)
    (hn : ∀ i, IsNilpotent (f i - algebraMap K R (e i)))
    (h : ∏ i ∈ s, (X - C (f i)) = ∏ i ∈ s, (X - C (algebraMap K R (r i)))) :
    Budget (s.sup fun i => Ideal.span {f i - algebraMap K R (e i)})
      (∑ z ∈ s.image r, (s.filter (r · = z)).card.choose 2) := by
  let g i := algebraMap K R (r i)
  have cop (i j) (ne : e i ≠ r j) : IsCoprime (X-C (f i)) (X-C (g j)) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map (algebraMap K R)
    rw [map_sub] at hu
    simpa using (hn i).isUnit_add_right_of_commute hu (Commute.all _ _)
  let U z := s.filter (e · = z)
  let V z := s.filter (r · = z)
  have eqn z : ∏ i ∈ U z, (X-C (f i)) = ∏ i ∈ V z, (X-C (g i)) := by
    refine antisymm (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) ?_ ?_
    · exact split_dvd _ _ _ h _ _ fun i j hi hj =>
        cop i j (hi ▸ Ne.symm hj)
    · exact split_dvd _ _ _ h.symm _ _ fun j i hj hi =>
        (cop i j (hj ▸ hi)).symm
  have number z : (U z).card = (V z).card := by
    rw [← root_degree f, eqn z, root_degree]
  let d i := f i - algebraMap K R (e i)
  let J i := Ideal.span {d i}
  have aux z : Budget ((U z).sup J) ((V z).card.choose 2) := by
    rw [← number]
    apply budget_roots d
    let y := X + C (algebraMap K R z)
    have h' := congrArg (fun p => comp p y) (eqn z)
    rw [prod_comp, prod_comp] at h'
    refine Eq.trans ?_ (h'.trans ?_)
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [d, (Finset.mem_filter.mp hi).2, y, sub_eq_add_neg, add_comm,
        add_left_comm]
    · rw [number, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [sub_comp, g, (Finset.mem_filter.mp hi).2, y]
  refine (budget_sup (s.image r) _ _ fun z _ => aux z).mono (Finset.sup_le ?_)
  intro i hi
  have hui : i ∈ U (e i) := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hv : 0 < (V (e i)).card := by
    rw [← number]; exact Finset.card_pos.mpr ⟨i, hui⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hv
  have him : e i ∈ s.image r := Finset.mem_image.mpr ⟨j, Finset.mem_filter.mp hj⟩
  exact (Finset.le_sup (f := J) hui).trans (Finset.le_sup (f := fun z => (U z).sup J) him)

end Artin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
