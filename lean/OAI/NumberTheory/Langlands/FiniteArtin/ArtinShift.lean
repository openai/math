module

public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
import OAI.NumberTheory.Langlands.FiniteArtin.ArtinInflation
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.LocalChar.ArchClass
import OAI.NumberTheory.Langlands.HeckeCharacterProduct

public section

open NumberField

namespace OAI.NumberTheory.Langlands.FiniteArtin

open Langlands

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (P : Param Gal(K/ℚ)) (i : K →ₐ[ℚ] AlgClosure ℚ)

private lemma sign_sum (m : Multiset ℂ) (f : ℂ → ℂ) (hs : ∀ a ∈ m, a ^ 2 = 1) :
    (m.map fun a ↦ f (if a = 1 then 0 else 1)).sum =
      (m.card + m.sum) / 2 * f 0 + (m.card - m.sum) / 2 * f 1 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih hs.2]
    rcases sq_eq_one_iff.mp hs.1 with rfl|rfl <;> norm_num <;> ring

lemma shiftSum [ArtinTheory] {φ : K →+* ℂ} {c : Gal(K/ℚ)}
    (hc : ComplexEmbedding.IsConj φ c) (f : ℂ → ℂ) :
    (artinEuler (P.comp (AbsGal.res i)) 1).explicit.shiftSum f =
      (P.char 1 + P.char c)/2 * f 0 + (P.char 1 - P.char c)/2 * f 1 := by
  let v : InfinitePlace ℚ := default
  have hv : absDegree v.Comp = 1 := by
    exact absDegree_eq_one_of_dense _ v.toPlace.denseRange
  let e := archAlgEquiv v.Comp
  obtain ⟨j,hj⟩ := exists_i (e.toRingHom.comp v.loc.bar) φ
  change ∀ x, e (v.loc.bar (j x)) = φ x at hj
  have h : AbsGal.res j (artinConj v) = c := by
    ext x
    apply φ.injective
    rw [← hj, AbsGal.map_res, artinConj, ClosureHom.bar_galMap,
      AbsGal.archAlgEquiv_archConj hv, hj]
    exact DFunLike.congr_fun hc x
  have cs : c ^ 2 = 1 := by
    rw [← h, artinConj, sq, ← map_mul, ← map_mul,
      show AbsGal.archConj v.Comp * AbsGal.archConj v.Comp = 1 by
        simpa [AbsGal.arch_inv] using mul_inv_cancel (AbsGal.archConj v.Comp),
      map_one, map_one]
  have hs (a) (ha : a ∈ P.roots c) : a ^ 2 = 1 := by
    have hm : a ^ 2 ∈ (P.roots c).map (· ^ 2) := Multiset.mem_map.mpr ⟨_,ha,rfl⟩
    rw [← Param.roots_pow, cs, Param.roots_one_group] at hm
    exact (Multiset.mem_replicate.mp hm).2
  rw [comp_res P i j]
  simp only [ExplicitData.shiftSum, EulerData.explicit, EulerData.shifts,
    Multiset.map_zero, Multiset.sum_zero, sub_zero, Fintype.sum_unique]
  rw [(artinLaws ..).arch_real v hv, Param.roots_comp, h, Multiset.map_map]
  simpa [Function.comp_def, artinShift] using sign_sum _ f hs

end OAI.NumberTheory.Langlands.FiniteArtin
