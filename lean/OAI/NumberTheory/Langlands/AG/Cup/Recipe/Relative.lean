module

public import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Tie
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Relative algebraic dependence bounds slopes uniformly
-/

@[expose] public section

open MvPolynomial Cardinal

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe

variable {k R K L : Type} [Field k]
  [CommRing R] [Algebra k R]
  [Field K] [Algebra k K]
  [Field L] [Algebra k L]

omit [CommRing R] [Algebra k R] in
private lemma ker {ι : Type} (h : toENat (Algebra.trdeg k K) < toENat (#ι) + 2)
    (f : MvPolynomial (Fin 2) (MvPolynomial ι k) →ₐ[k] K) :
    ∃ P, P ≠ 0 ∧ f P = 0 := by
  by_contra hn
  have inj : Function.Injective f :=
    (injective_iff_map_eq_zero f).mpr fun P h ↦ by_contra fun he ↦ hn ⟨P,he,h⟩
  let e := sumAlgEquiv k (Fin 2) ι
  let g := f.comp e.toAlgHom
  have ai : AlgebraicIndependent k (fun i ↦ g (X i)) := by
    have : aeval (R := k) (fun i ↦ g (X i)) = g := by ext; simp
    rw [algebraicIndependent_iff_injective_aeval,this]
    exact inj.comp e.injective
  apply h.not_ge
  have l := ai.cardinalMk_le_trdeg
  simpa [mk_sum,add_comm] using (OrderHomClass.monotone toENat) l

private abbrev MonoKey := Fin 2 →₀ ℕ

private lemma relation (π : R →ₐ[k] L) (hs : Function.Surjective π)
    (hu : ∀ x, π x ≠ 0 → IsUnit x)
    (ψ : R →ₐ[k] K)
    (h : toENat (Algebra.trdeg k K) < toENat (Algebra.trdeg k L) + 2)
    (a b : R) :
    ∃ (s : Finset MonoKey) (c : MonoKey → R),
      s.Nonempty ∧ (∀ i ∈ s, IsUnit (c i)) ∧
      ψ (∑ i ∈ s, c i * (a^(i 0) * b^(i 1))) = 0 := by
  obtain ⟨ι,hi⟩ := exists_isTranscendenceBasis k L
  choose x hx using fun i : ι ↦ hs i.val
  let t : Fin 2 → R := fun i ↦ if i = 0 then a else b
  let g := aeval (R := k) x
  let f : MvPolynomial (Fin 2) (MvPolynomial ι k) →ₐ[k] R :=
    { eval₂Hom g.toRingHom t with
      commutes' := fun c ↦ by
        change eval₂ g.toRingHom t (C (algebraMap k _ c)) = _
        rw [eval₂_C]; exact g.commutes c }
  obtain ⟨P,hP,e⟩ := ker (by rw [hi.cardinalMk_eq_trdeg]; exact h) (ψ.comp f)
  have ai : Function.Injective (π.comp g) := by
    have : π.comp g = aeval (Subtype.val (p := (· ∈ ι))) := by
      ext; simp [g,hx]
    rw [this]; exact hi.1
  refine ⟨P.support,fun i ↦ g (P.coeff i),?_,?_,?_⟩
  · simpa [Finset.nonempty_iff_ne_empty] using hP
  · intro i hi
    refine hu _ ?_
    exact (map_ne_zero_iff (π.comp g) ai).mpr (mem_support_iff.mp hi)
  · change ψ (eval₂ g.toRingHom t P) = 0 at e
    rw [← e,eval₂_eq]
    refine congrArg ψ (Finset.sum_congr rfl fun i _ ↦ ?_)
    change _ = g (P.coeff i) * i.prod (fun j m ↦ t j ^ m)
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    rfl

lemma slope_bound (π : R →ₐ[k] L) (hs : Function.Surjective π)
    (hu : ∀ x, π x ≠ 0 → IsUnit x)
    (ψ : R →ₐ[k] K)
    (h : toENat (Algebra.trdeg k K) < toENat (Algebra.trdeg k L) + 2)
    (a b : R) :
    ∃ N, ∀ {S : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
      (φ : R →+* S), (∀ x, ψ x = 0 → φ x = 0) →
      φ a ≠ 0 → φ b ≠ 0 → ¬ IsUnit (φ a) → ¬ IsUnit (φ b) →
      Slope N (φ a) (φ b) := by
  obtain ⟨s,c,ne,u,e⟩ := relation π hs hu ψ h a b
  refine ⟨s.sup (· 0) + s.sup (· 1), ?_⟩
  intro S _ _ _ φ compat na nb ha hb
  have e := compat _ e
  simp only [map_sum,map_mul,map_pow] at e
  obtain ⟨i,hi,j,hj,ij,t⟩ := tie_of_sum ne _ (fun i hi ↦
    mul_ne_zero ((u i hi).map φ).ne_zero
      (mul_ne_zero (pow_ne_zero _ na) (pow_ne_zero _ nb))) e
  have assoc (i) (hi : i ∈ s) (x : S) : Associated (φ (c i)*x) x := by
    symm
    exact ⟨((u i hi).map φ).unit,mul_comm ..⟩
  refine (t.assoc (assoc _ hi _) (assoc _ hj _)).slope ha hb ?_ ?_
  · intro h
    exact ij (Finsupp.ext (Fin.forall_fin_two.mpr h))
  · exact max_le
      (add_le_add (Finset.le_sup (f := (· 0)) hi) (Finset.le_sup (f := (· 1)) hj))
      (add_le_add (Finset.le_sup (f := (· 0)) hj) (Finset.le_sup (f := (· 1)) hi))

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
