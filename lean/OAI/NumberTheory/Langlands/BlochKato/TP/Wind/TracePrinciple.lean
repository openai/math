module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wind.WindRecurrence
import OAI.NumberTheory.Langlands.Linear
import OAI.NumberTheory.Langlands.Newton
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Data.Multiset.Fintype

/-!
# Integral characteristic polynomial from power traces

An elementary argument: interpolate to isolate each root;
its powers are then contained in a fixed finitely generated module.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Wind

open Extensions

open Matrix Polynomial

open Finset

private lemma isolated {J : Type} [Fintype J] (a : J → ℂ) (t : ℕ → ℤ)
    (h : ∀ n, ∑ j, a j ^ n = ↑(t n)) {x} (hx : x ∈ Set.range a) :
    IsIntegral ℤ x := by
  classical
  have interp (P : ℂ[X]) : ∃ M : Submodule ℤ ℂ, M.FG ∧
      ∀ n : ℕ, ∑ j, P.eval (a j) * (a j ^ n) ∈ M := by
    induction P using Polynomial.induction_on' with
    | add P Q hp hq =>
      obtain ⟨_,fg,hp⟩ := hp
      obtain ⟨_,fg',hq⟩ := hq
      refine ⟨_,fg.sup fg',fun n => ?_⟩
      simp only [eval_add, add_mul, sum_add_distrib]
      exact Submodule.add_mem_sup (hp n) (hq n)
    | monomial m b =>
      refine ⟨_,Submodule.fg_span_singleton b,fun n => ?_⟩
      simp only [eval_monomial, mul_assoc, ← pow_add, ← mul_sum, h]
      exact Submodule.mem_span_singleton.mpr ⟨_, by rw [mul_comm, ← zsmul_eq_mul]⟩
  let u := univ.image a
  let L := Lagrange.basis u id x
  have on : L.eval x = 1 :=
    Lagrange.eval_basis_self Function.injective_id.injOn (by simpa [u] using hx)
  have off j (hne : a j ≠ x) : L.eval (a j) = 0 :=
    Lagrange.eval_basis_of_ne (v := id) hne.symm (mem_image_of_mem _ (mem_univ _))
  let s := univ.filter fun j => a j = x
  have spos : 0 < s.card := by simpa [card_pos, Finset.Nonempty, s] using hx
  let c := (s.card : ℂ)⁻¹
  obtain ⟨M,fg,hM⟩ := interp (Polynomial.C c * L)
  have pow (n : ℕ) : x ^ n ∈ M := by
    have eq : ∑ j, (Polynomial.C c * L).eval (a j) * a j ^ n = ∑ _j ∈ s, c * x ^ n := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with e
      · rw [eval_mul, eval_C, e, on, mul_one]
      · rw [eval_mul, off j e, mul_zero, zero_mul]
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ (by exact_mod_cast spos.ne')] at eq
    exact eq ▸ hM n
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin ℤ {x}) (fg.of_le ?_) _
    (Algebra.subset_adjoin (Set.mem_singleton _))
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  rintro _ ⟨p,rfl⟩
  change aeval x p ∈ M
  rw [aeval_eq_sum_range]
  exact M.sum_mem (fun i _ => M.smul_mem _ (pow i))

private lemma symmetric (s : Multiset ℂ) (t : ℕ → ℤ)
    (h : ∀ n, s.powerSum n = ↑(t n)) (n : ℕ) : ∃ z : ℤ, s.esymm n = ↑z := by
  classical
  have hx x (hx : x ∈ s) : IsIntegral ℤ x := by
    apply isolated (fun j : s => j.1) t
    · intro n
      rw [← h, Multiset.powerSum, ← s.map_univ]
      rfl
    · exact ⟨⟨x,0, Multiset.count_pos.mpr hx⟩, rfl⟩
  let Q := (algebraMap ℚ ℂ).fieldRange
  have rat : s.esymm n ∈ Q := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      rw [← mul_div_cancel_left₀ (s.esymm n) (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0),
        s.mul_esymm_eq_sum]
      refine Q.div_mem (mul_mem (Q.pow_mem (by simp) _) (Q.sum_mem (fun i hi => ?_))) (by simp)
      rw [h]
      exact mul_mem (mul_mem (Q.pow_mem (by simp) _) (ih _ (mem_filter.mp hi).2)) (by simp)
  obtain ⟨q,hq⟩ := rat
  have qi : IsIntegral ℤ q := by
    apply (isIntegral_algHom_iff (algebraMap ℚ ℂ).toIntAlgHom (algebraMap ℚ ℂ).injective).mp
    change IsIntegral ℤ (algebraMap ℚ ℂ q)
    rw [hq]
    unfold Multiset.esymm
    apply IsIntegral.multiset_sum
    simp only [Multiset.mem_map, Multiset.mem_powersetCard]
    rintro _ ⟨u,⟨hu,_⟩,rfl⟩
    exact IsIntegral.multiset_prod fun _ hy => hx _ (Multiset.mem_of_le hu hy)
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp qi
  exact ⟨z, by rw [← hq]; simp⟩

variable {J : Type} [Fintype J] [DecidableEq J] {R : Type} [CommRing R] {t : ℕ → ℤ}

private lemma power (ι : R →+* ℂ)
    {A : Matrix J J R} (h : ∀ n, (A ^ n).trace = ↑(t n)) (n : ℕ) :
    (A.map ι).charpoly.roots.powerSum n = ↑(t n) := by
  calc
    _ = ((A.map ι) ^ n).trace := by
      rw [trace_eq_sum_roots_charpoly, ← charpoly_toLin' ((A.map ι) ^ n), toLin'_pow,
        LinearMap.roots_charpoly_pow _ (IsAlgClosed.splits _), charpoly_toLin']
      rfl
    _ = ι ((A ^ n).trace) := by rw [← Matrix.map_pow, Matrix.trace, Matrix.trace, map_sum]; rfl
    _ = _ := by rw [h, map_intCast]

private lemma via (s : Multiset ℂ) (hs : ∀ n, s.powerSum n = ↑(t n))
    (P : ℤ[X]) (hp : (s.map (fun x => X - Polynomial.C x)).prod = P.map (Int.castRingHom ℂ))
    (ι : R →+* ℂ) (hi : Function.Injective ι)
    (A : Matrix J J R) (h : ∀ n, (A ^ n).trace = ↑(t n)) (n : ℕ) :
    A.charpoly.coeff n = ↑(P.coeff n) := by
  have e := Multiset.eq_of_all_powerSum_eq _ _ (fun n => (power ι h n).trans (hs n).symm)
  apply hi
  rw [← coeff_map, ← charpoly_map, (IsAlgClosed.splits _).eq_prod_roots_of_monic
    (charpoly_monic _), e, hp, coeff_map, map_intCast]
  rfl

theorem tracePrinciple {p : ℕ} [Fact p.Prime] (ι : ℚ_[p] →+* ℂ) : TracePrinciple p := by
  intro J _ _ A t h
  let τ := Complex.ofRealHom
  let s := (A.map τ).charpoly.roots
  have hs := power τ h
  choose c hc using symmetric s t hs
  let P : ℤ[X] := ∑ j ∈ range (s.card + 1), (-1)^j * (Polynomial.C (c j) * X^(s.card - j))
  have hp : (s.map (fun x => X - Polynomial.C x)).prod = P.map (Int.castRingHom ℂ) := by
    rw [s.prod_X_sub_X_eq_sum_esymm]
    simp [P,Polynomial.map_sum,hc]
  exact ⟨P.coeff, via s hs P hp τ τ.injective A h,
    via s hs P hp (ι.comp PadicInt.Coe.ringHom) (ι.injective.comp Subtype.val_injective)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Wind
