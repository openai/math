module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.API

/-!
Putting together local strings, weights and averaging.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian
open BSD BSD.Common

variable {ι F : Type} [NontriviallyNormedField F] [LocalFld F]

private lemma Generator.roots {J : Subgroup (GalAbs F)} [J.Normal]
    {t : GalAbs F} (ht : Generator J t) {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    (w : GalAbs F) (V : Rho (GalAbs F)) (hs : Soft ℓ V)
    (hk : J ⊓ localWild F ≤ V.ρ.ker) :
    KerRoots w t V ((fixed J V).roots w) :=
  ⟨inertiaSpace V.ρ J,
    (fun x hx => ((fixed J V).ρ w ⟨x,hx⟩).property), ht.inv V hs hk, rfl⟩

private lemma common_input (A : ι → AV F) (r : Recipe ι) (d : ℕ)
    (J : Subgroup (GalAbs F)) [J.Normal] (hc : IsClosed (J : Set (GalAbs F)))
    (hs : J ≤ localInertia F) (hi : J.relIndex (localInertia F) ≠ 0)
    (j : ℕ) (hj : 0 < j) (g : GalAbs F) (hg : g ∈ localInertia F) :
    let w := (geo F)^j * g
    ∃ K, ∀ {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {χ W},
      Scene ℓ A r d χ W → Quiet ℓ A χ J →
      StringInput r d (qsize F ^ j) w K ((fixed J W).roots w) := by
  intro w
  have hw : localDegreeMap F w = (ZHat.gen ^ j)⁻¹ := by
    unfold w geo
    rw [map_mul, localDegreeMap_eq_one_iff.mpr hg, mul_one, map_pow,
      map_inv, localDegreeMap_frob, inv_pow]
  choose K kw km ke using fun i => letter_inertia (A i) hj J hc hs hi w hw
  obtain ⟨t,ht⟩ : ∃ t, Generator J t := exists_tame_generator J hs hc
  refine ⟨K, ?_⟩
  intro ℓ _ χ W s q
  refine ⟨t, fun i => letter ℓ χ (A i), W, ?_, s.model.word, s.model.character,
    ht.roots w W (s.model.word.soft s.soft)
      (s.model.word.ker_le _ (fun i => (q i).2))⟩
  intro i
  obtain ⟨symm,fix⟩ := s.letter_roots j g hg J hs i
  refine ⟨?_, kw i, km i, (q i).1 t ht.1,
    tame_relation J hs _ (q i).2 j g hg t ht.1, symm⟩
  rw [← ke i ℓ s.res, ← fix]
  exact ht.roots w _ (s.soft i) (q i).2

abbrev spectrum (W τ : Rho (GalAbs F)) :=
  (fixed (localInertia F) (W.tprod τ)).roots (geo F)

theorem Scene.compare_spectrum [Finite ι] {A : ι → AV F} {r : Recipe ι} {d : ℕ}
    {ℓ ℓ' : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ]
    {χ χ' W W'} (s : Scene ℓ A r d χ W) (s' : Scene ℓ' A r d χ' W')
    (τ τ' : Rho (GalAbs F))
    [Finite ((GalAbs F) ⧸ τ.ρ.ker)] [Finite ((GalAbs F) ⧸ τ'.ρ.ker)]
    (σ : ℂ →+* ℂ) (hσ : ∀ g, σ (τ.char g) = τ'.char g) :
    Weights (qsize F) d (spectrum W τ) ∧ (spectrum W τ).map σ = spectrum W' τ' := by
  obtain ⟨S,ho,_,h⟩ := s.quiet
  obtain ⟨S',ho',_,h'⟩ := s'.quiet
  obtain ⟨J,_,hi,hk,hk',hS,hI,hic⟩ := shrink (S ⊓ S') (ho.inter ho') τ τ'
  have : J.topologicalClosure.Normal := J.is_normal_topologicalClosure
  apply compare _ J (J.le_topologicalClosure.trans hI) hi W W' τ τ' hk hk' σ hσ
  intro j hj g hg
  obtain ⟨K,a⟩ := common_input A r d J.topologicalClosure
    J.isClosed_topologicalClosure hI hic j hj g hg
  obtain ⟨hw,hm,e⟩ := strings (one_lt_pow₀ (qsize_gt F) hj.ne')
    (a s (h _ (le_inf (hS.trans inf_le_left) hI)))
  rw [(s.closed_iso J).roots_eq, (s'.closed_iso J).roots_eq]
  exact ⟨hw, (hm σ).trans (e _ (a s' (h' _ (le_inf (hS.trans inf_le_right) hI))))⟩

theorem exists_family [Finite ι] (A : ι → AV F) (r : Recipe ι) (d : ℕ) :
    ∃ L : Rho (GalAbs F) → Multiset ℂ,
      ∀ τ, Finite ((GalAbs F) ⧸ τ.ρ.ker) →
        Weights (qsize F) d (L τ) ∧
        (∀ {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {χ W},
          Scene ℓ A r d χ W → spectrum W τ = L τ) ∧
        ∀ τ' σ, Finite ((GalAbs F) ⧸ τ'.ρ.ker) →
          (∀ g, (σ : ℂ →+* ℂ) (τ.char g) = τ'.char g) → (L τ).map σ = L τ' := by
  by_cases h : ∃ (ℓ : Nat.Primes) (_ : Algebra ℚ_[ℓ] ℂ), ∃ χ W, Scene ℓ A r d χ W
  · obtain ⟨ℓ,_,χ,W,s⟩ := h
    refine ⟨spectrum W, fun τ _ =>
      ⟨(s.compare_spectrum s τ τ (.id _) (fun _ => rfl)).1,
        fun s' => ?_, fun τ' σ _ h => (s.compare_spectrum s τ τ' σ h).2⟩⟩
    simpa using (s'.compare_spectrum s τ τ (.id _) (fun _ => rfl)).2
  · refine ⟨fun _ => 0, fun τ _ => ⟨by simp [Weights], ?_, by simp⟩⟩
    intro ℓ _ χ W s; exact False.elim (h ⟨ℓ, inferInstance, χ, W, s⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
