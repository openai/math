module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.AIC
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Quotients and localizations of rings with roots -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.HasRoots

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

private lemma get (h : HasRoots R) (f : R →+* S)
    (p : S[X]) (m : p.Monic) (d : 0 < p.natDegree)
    (c : ∀ i < p.natDegree, ∃ a, f a = p.coeff i) :
    ∃ b, p.eval b = 0 := by
  cases subsingleton_or_nontrivial S
  · exact ⟨0,Subsingleton.elim ..⟩
  choose a e using (fun i : Fin p.natDegree => c _ i.isLt)
  let q : R[X] := X ^ p.natDegree + ∑ i, C (a i) * X ^ (i : ℕ)
  have mq : q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have eq : q.map f = p := by
    refine Eq.trans ?_ m.as_sum.symm
    simp only [q,Polynomial.map_add,Polynomial.map_sum,Polynomial.map_mul,map_C,
      Polynomial.map_pow,map_X,e]
    rw [← Fin.sum_univ_eq_sum_range]
  obtain ⟨b,hb⟩ := h q mq (by rwa [← mq.natDegree_map f, eq])
  exact ⟨f b, (congrArg (eval (f b)) eq.symm).trans (by rw [eval_map_apply,hb,map_zero])⟩

public lemma quotient (h : HasRoots R) (f : R →+* S) (s : Function.Surjective f) :
    HasRoots S := fun p m d => get h f p m d (fun _ _ => s _)

public lemma loc (h : HasRoots R) (M : Submonoid R) [Algebra R S] [IsLocalization M S] :
    HasRoots S := by
  intro p m d
  let f := algebraMap R S
  obtain ⟨b,e⟩ := IsLocalization.exist_integer_multiples M (Finset.range p.natDegree) p.coeff
  have u : IsUnit (f b) := IsLocalization.map_units _ b
  obtain ⟨a,ha⟩ := get h f (p.scaleRoots (f b)) ((monic_scaleRoots_iff _).mpr m)
    (by rwa [natDegree_scaleRoots]) (by
      rw [natDegree_scaleRoots]
      intro i hi
      obtain ⟨c,hc⟩ := e i (Finset.mem_range.mpr hi)
      rw [Algebra.smul_def] at hc
      obtain ⟨j,hj⟩ : ∃ j, p.natDegree - i = 1 + j := ⟨p.natDegree-i-1,by omega⟩
      refine ⟨c * (b:R)^j, ?_⟩
      rw [coeff_scaleRoots,hj,pow_add,pow_one,_root_.map_mul,_root_.map_pow,hc]
      ring)
  obtain ⟨c,rfl⟩ := u.dvd (a := a)
  rw [scaleRoots_eval_mul] at ha
  exact ⟨c, (u.pow _).mul_right_eq_zero.mp ha⟩

public lemma pow (h : HasRoots R) {n : ℕ} (hn : n ≠ 0) (x : R) : ∃ y, y^n = x := by
  cases subsingleton_or_nontrivial R
  · exact ⟨0,Subsingleton.elim ..⟩
  obtain ⟨y,e⟩ := h (X ^ n - C x) (monic_X_pow_sub_C _ hn)
    (by rw [natDegree_X_pow_sub_C];omega)
  rw [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at e
  exact ⟨y,e⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.HasRoots
