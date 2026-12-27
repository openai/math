module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AVBlochPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex

/-!
# Integral Betti conjugation splitting
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open CategoryTheory Function GS

variable (A : AV ℚ) {ι : Type} [Finite ι]

public theorem bloch_csplit (Q : ι → A.dual.pts ℚ) {m : ℕ} (hm : Even m) :
    ∃ s : A.betti →ₗ[ℤ] (A.bloch (m • Q)).betti,
      (∀ x, (A.blochProj _).onBetti (s x) = x) ∧
      ∀ x, s (A.bettiConj x) = (A.bloch _).bettiConj (s x) := by
  obtain ⟨q,hq⟩ : ∃ q, m • Q = (2:ℕ) • q := by
    obtain ⟨n,rfl⟩ := hm
    exact ⟨n • Q, by rw [add_smul,two_smul]⟩
  rw [hq]
  have h := A.bloch_smoothExact ((2:ℕ) • q)
  have h' := A.bloch_smoothExact q
  let P := A.blochProj ((2:ℕ) • q)
  let k := A.blochTimes q 2
  have ki (x) : k.onBetti ((A.blochIncl _).onBetti x) = (A.blochIncl q).onBetti x := by
    rw [← LinearMap.comp_apply, ← comp_onBetti, A.blochTimes_incl]
  have ext {x y} (a : P.onBetti x = P.onBetti y)
      (b : k.onBetti x = k.onBetti y) : x = y := by
    obtain ⟨t,e⟩ := (h.exact_onBetti (x - y)).mp (by rw [map_sub,a,sub_self])
    have : t = 0 := h'.injective_onBetti (by rw [map_zero, ← ki,e,map_sub,b,sub_self])
    exact sub_eq_zero.mp (by rw [← e,this,map_zero])
  obtain ⟨s,hs⟩ := Module.projective_lifting_property _ LinearMap.id h'.surjective_onBetti
  have hs' (x) : (A.blochProj q).onBetti (s x) = x := LinearMap.congr_fun hs x
  let f := s + (A.bloch q).bettiConj ∘ₗ s ∘ₗ A.bettiConj
  have lift (x) : ∃ y, P.onBetti y = x ∧ k.onBetti y = f x := by
    obtain ⟨y,rfl⟩ := h.surjective_onBetti x
    have e (x) : (A.blochProj q).onBetti (f x) = x+x := by
      simp [f, NatHom.onBetti_bettiConj, hs']
    obtain ⟨t,ht⟩ := (h'.exact_onBetti (f (P.onBetti y) - k.onBetti y)).mp (by
      rw [map_sub,e, ← LinearMap.comp_apply, ← comp_onBetti, A.blochTimes_proj,
        comp_onBetti,LinearMap.comp_apply,two_smul ℕ (𝟙 A.toGS), add_onBetti]
      exact sub_self _)
    refine ⟨(A.blochIncl _).onBetti t + y,
      by rw [map_add,h.exact_onBetti.apply_apply_eq_zero,zero_add],
      by rw [map_add,ki,ht,sub_add_cancel]⟩
  choose g hg hg' using lift
  let u : A.betti →+ (A.bloch _).betti :=
    ⟨⟨g,ext (by simp [hg]) (by simp [hg'])⟩,
      fun _ _ => ext (by simp [hg]) (by simp [hg'])⟩
  refine ⟨u.toIntLinearMap,hg, fun x => ?_⟩
  change g (A.bettiConj x) = (A.bloch _).bettiConj (g x)
  apply ext
  · rw [NatHom.onBetti_bettiConj,hg,hg]
  · rw [NatHom.onBetti_bettiConj,hg',hg']
    simp only [f,LinearMap.add_apply,LinearMap.comp_apply,map_add,bettiConj_bettiConj]
    exact add_comm ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
