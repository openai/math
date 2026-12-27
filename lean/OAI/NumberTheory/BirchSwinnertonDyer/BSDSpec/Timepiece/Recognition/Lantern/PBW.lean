module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.MvPolynomial.CommRing


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSDSpec.Timepiece.Recognition

open Module MvPolynomial
namespace Lantern.PBW

variable {R σ : Type*} [CommRing R] (w : σ → ℕ) (r : σ → MvPolynomial σ R)
  (h : ∀ i, (r i).totalDegree < w i)

def rel (i : σ) : MvPolynomial σ R := X i ^ w i - r i
def U (e : σ →₀ ℕ) : MvPolynomial σ R :=
  e.prod fun i k => X i ^ (k % w i) * rel w r i ^ (k / w i)


def Low (e : σ →₀ ℕ) : Prop := ∀ i, e i < w i
lemma low {e} (he : Low w e) : U w r e = monomial e 1 := by
  rw [monomial_eq, map_one, one_mul]
  exact Finsupp.prod_congr fun i _ => by simp [Nat.mod_eq_of_lt (he i), Nat.div_eq_of_lt (he i)]

lemma high {e} (he : ¬ Low w e) : ∃ i d, e = d + Finsupp.single i (w i) := by
  unfold Low at he
  push Not at he
  obtain ⟨i,hi⟩ := he
  exact ⟨i,_,(tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)).symm⟩

def deg (e : σ →₀ ℕ) : ℕ := e.sum fun _ n => n

include h

lemma pos (i : σ) : 0 < w i := (Nat.zero_le _).trans_lt (h i)

lemma shift (e) (i : σ) :
    U w r (e + Finsupp.single i (w i)) = U w r e * rel w r i := by
  classical
  let s := insert i e.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  unfold U
  rw [Finsupp.prod_of_support_subset _ (s := s), Finsupp.prod_of_support_subset e
    (s := s) (Finset.subset_insert ..), ← s.prod_erase_mul _ hi, ← s.prod_erase_mul _ hi]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.add_mod_right,
    Nat.add_div_right _ (pos w r h _), pow_succ, ← mul_assoc]
  congr 3
  exact Finset.prod_congr rfl fun j hj => by simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  all_goals try simp
  exact Finsupp.support_add.trans (Finset.union_subset (Finset.subset_insert ..)
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hi)))

variable [Nontrivial R]

lemma triangle (e) : U w r e = monomial e 1 ∨
    (U w r e - monomial e 1).totalDegree < deg e := by
  induction e using (measure deg).wf.induction with
  | h e ih =>
    by_cases he : Low w e
    · exact .inl (low w r he)
    obtain ⟨i,d,rfl⟩ := high w he
    have hd : deg (d + Finsupp.single i (w i)) = deg d + w i := by
      simp [deg, Finsupp.sum_add_index']
    have hw := pos w r h i
    specialize ih d (show deg d < _ by omega)
    right
    rw [hd, shift w r h, monomial_add_single,
      show ∀ a b : MvPolynomial σ R,
        a * rel w r i - b * X i ^ w i = (a-b) * rel w r i - b * r i
        by intros; rw [sub_mul, rel, mul_sub _ _ (r i)]; ring]
    refine (totalDegree_sub ..).trans_lt (max_lt ?_ ((totalDegree_mul ..).trans_lt
      (add_lt_add_of_le_of_lt (totalDegree_monomial_le ..) (h i))))
    rcases ih with heq | lt
    · rw [heq, sub_self, zero_mul, totalDegree_zero]
      omega
    · exact (totalDegree_mul ..).trans_lt (add_lt_add_of_lt_of_le lt
        ((totalDegree_sub ..).trans (max_le (totalDegree_X_pow ..).le (h i).le)))

def basis : Basis (σ →₀ ℕ) R (MvPolynomial σ R) :=
  Basis.mk (v := U w r) (by
    classical
    rw [linearIndependent_iff]
    intro l hz
    by_contra hl
    obtain ⟨e,he,top⟩ := l.support.exists_max_image deg (by simpa using hl)
    have key d (hd : d ∈ l.support) : AddMonoidAlgebra.coeff (U w r d) e = if d = e then 1 else 0 := by
      rw [← coeff_monomial]
      rcases triangle w r h d with eq | lt
      · rw [eq]
      rw [← sub_eq_zero, ← coeff_sub]
      exact coeff_eq_zero_of_totalDegree_lt (lt.trans_le (top d hd))
    have hc := congrArg (AddMonoidAlgebra.coeff · e) hz
    rw [Finsupp.linearCombination_apply, Finsupp.sum, AddMonoidAlgebra.coeff_zero, coeff_sum,
      Finset.sum_eq_single_of_mem e he, coeff_smul, key _ he, _root_.ite_eq_left rfl, smul_eq_mul, mul_one] at hc
    · exact (Finsupp.mem_support_iff.mp he) hc
    · intros; rw [coeff_smul, key _ ‹_›, _root_.ite_eq_right ‹_›, smul_zero]) (by
    let S := Submodule.span R (Set.range (U w r))
    have sum (x) (ih : ∀ e ∈ x.support, monomial e 1 ∈ S) : x ∈ S := by
      rw [as_sum x]
      refine S.sum_mem fun d hd => ?_
      simpa [← map_smul] using S.smul_mem (AddMonoidAlgebra.coeff x d) (ih d hd)
    intro x _
    refine sum x (fun e he => ?_)
    clear he
    induction e using (measure deg).wf.induction with
    | h e ih =>
      have m : U w r e ∈ S := Submodule.subset_span ⟨_,rfl⟩
      rcases triangle w r h e with eq | lt
      · exact eq ▸ m
      rw [← sub_sub_cancel (U w r e) (monomial e 1)]
      refine S.sub_mem m (sum _ (fun d hd => ih d ?_))
      show deg d < _
      exact lt_of_not_ge fun h => (mem_support_iff.mp hd) (coeff_eq_zero_of_totalDegree_lt (lt.trans_le h)))

lemma shift_basis (e) (i) :
    basis w r h (e + Finsupp.single i (w i)) = basis w r h e * rel w r i := by
  simpa [basis] using shift w r h e i

def I : Ideal (MvPolynomial σ R) := Ideal.span (Set.range (rel w r))
abbrev RingQ := MvPolynomial σ R ⧸ I w r
abbrev qmap : MvPolynomial σ R →ₐ[R] RingQ w r := Ideal.Quotient.mkₐ ..

omit h [Nontrivial R] in
lemma qmap_rel (i) : qmap w r (rel w r i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)

lemma low_coord {e} (he : Low w e) {x} (hx : qmap w r x = 0) :
    (basis w r h).coord e x = 0 := by
  have mem : x ∈ Submodule.span (MvPolynomial σ R) (Set.range (rel w r)) :=
    (Ideal.Quotient.eq_zero_iff_mem (I := I w r)).mp hx
  suffices ∀ a, (basis w r h).coord e (a*x) = 0 by simpa using this 1
  clear hx
  induction mem using Submodule.span_induction with
  | zero => intro; simp
  | add _ _ _ _ h₁ h₂ => intro; rw [mul_add, map_add, h₁, h₂, add_zero]
  | smul _ _ _ ih => intro; rw [smul_eq_mul, ← mul_assoc, ih]
  | mem _ heq =>
    obtain ⟨i,rfl⟩ := heq
    suffices (basis w r h).coord e ∘ₗ LinearMap.mulRight R (rel w r i) = 0 from
      DFunLike.congr_fun this
    refine (basis w r h).ext fun d => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, ← shift_basis, Basis.coord_apply,
      Basis.repr_self]
    refine Finsupp.single_eq_of_ne ?_
    rintro rfl
    simpa using he i

def qbasis : Basis {e // Low w e} R (RingQ w r) :=
  Basis.mk (v := fun e => qmap w r (basis w r h e)) (by
    rw [linearIndependent_iff']
    intro s g he i hi
    have := low_coord w r h i.2 (x := ∑ d ∈ s, g d • basis w r h d) (by simpa using he)
    rw [map_sum, Finset.sum_eq_single_of_mem i hi] at this
    · simpa using this
    · intro d _ hne
      have : i.val ≠ d.val := fun e => hne (Subtype.ext e.symm)
      simp [Finsupp.single_eq_of_ne this]) (by
    intro y hy; clear hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective R (I w r) y
    have mem : x ∈ Submodule.span R (Set.range (basis w r h)) := by rw [Basis.span_eq]; trivial
    change qmap w r x ∈ _
    induction mem using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    | mem _ heq =>
      obtain ⟨e,rfl⟩ := heq
      by_cases he : Low w e
      · exact Submodule.subset_span ⟨⟨e,he⟩,rfl⟩
      · obtain ⟨i,d,rfl⟩ := high w he
        rw [shift_basis, map_mul, qmap_rel, mul_zero]
        exact Submodule.zero_mem _)

theorem ff : FaithfullyFlat R (RingQ w r) := by
  have : Nonempty {e // Low w e} := ⟨⟨0,pos w r h⟩⟩
  exact .of_linearEquiv _ _ (qbasis w r h).repr

end Lantern.PBW

open Lantern.PBW
universe u v

/-- Simultaneously adjoin roots, with a faithfully flat extension. -/
theorem Lantern.monics {R : Type u} {σ : Type v} [CommRing R] [Nontrivial R]
    (w : σ → ℕ) (r : σ → MvPolynomial σ R)
    (h : ∀ i, (r i).totalDegree < w i) :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra R S)
      (_ : FaithfullyFlat R S) (f : MvPolynomial σ R →ₐ[R] S),
      ∀ i, f (X i) ^ w i = f (r i) := by
  refine ⟨_,_,_,ff w r h,qmap w r,fun i => ?_⟩
  simpa [rel, sub_eq_zero] using qmap_rel w r i

end BSDSpec.Timepiece.Recognition

end OAI.NumberTheory.BirchSwinnertonDyer
