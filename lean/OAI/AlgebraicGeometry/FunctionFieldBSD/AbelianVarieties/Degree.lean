module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank

/-!
# Degrees of isogenies
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.AGp.Isogeny

lemma rank_kernel {S : Scheme.{0}} {K G H : AGp S}
    {f : G ⟶ H} {i : K ⟶ G} (hf : Isogeny f) (hi : IsKernel i f)
    (y : H.alg.X) :
    f.alg.hom.finrank y = K.alg.π.finrank (H.alg.π y) := by
  obtain ⟨_,_,_⟩ := hf
  obtain ⟨x,rfl⟩ := f.alg.hom.surjective y
  have pb := SFT.isPullback_hom (isPullback_alg (torsor_pb hi.isPullback))
  have : IsFinite K.alg.π := MorphismProperty.of_isPullback hi.pb inferInstance
  have : Flat K.alg.π := MorphismProperty.of_isPullback hi.pb inferInstance
  rw [← Scheme.Hom.comp_apply, f.alg.over, ← Scheme.Hom.finrank_of_isPullback _ _ _ _ pb.flip,
    fst_alg]
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ (SFT.prod_pb ..).flip x

variable {k : Type} [Field k] {G H I : AGp (Sp k)} {f : G ⟶ H}

lemma finrank (hf : Isogeny f) (y : H.alg.X) :
    f.alg.hom.finrank y = f.degree := by
  rw [Hom.degree, hf.rank_kernel (isKernel_ι f), hf.rank_kernel (isKernel_ι f)]
  exact congrArg _ (Subsingleton.elim ..)

lemma degree_pos (hf : Isogeny f) : 0 < f.degree := by
  obtain ⟨_,_,_⟩ := hf
  exact f.alg.hom.one_le_finrank_iff_surjective.mpr inferInstance _

lemma degree_comp {g : H ⟶ I} (hf : Isogeny f) (hg : Isogeny g) :
    (f ≫ g).degree = f.degree * g.degree := by
  have h := hf.finrank
  obtain ⟨_,_,_⟩ := hf
  obtain ⟨_,_,_⟩ := hg
  rw [Hom.degree, comp_alg, SFT.comp_hom, mul_comm]
  exact Scheme.Hom.finrank_comp _ _ _ (fun y _ => h y)

lemma isIso_iff (hf : Isogeny f) : IsIso f ↔ f.degree = 1 := by
  constructor
  · intro _
    rw [Hom.degree, Scheme.Hom.finrank_eq_one_of_isIso]
    rfl
  intro h
  have hk : f.alg.hom.finrank = 1 := funext fun y => (hf.finrank y).trans h
  obtain ⟨_,_,_⟩ := hf
  have := f.alg.hom.isIso_iff_finrank_eq.mpr hk
  have := SFT.isIso_of_hom f.alg
  apply isIso_of_alg

lemma residueDegree (hf : Isogeny f) [AlgebraicGeometry.IsReduced G.alg.X]
    (x : G.alg.X) (hx : IsGenericPoint x Set.univ) :
    f.alg.hom.residueDegree x = f.degree := by
  rw [← hf.finrank (f.alg.hom x)]
  obtain ⟨_,_,_⟩ := hf
  have gen (z : G.alg.X) : z ≤ x := hx.specializes trivial
  symm
  apply f.alg.hom.finrank_generic
  · exact isField_stalk_of_closure_mem_irreducibleComponents _ _
      (Scheme.isMax_iff_generic.mp fun _ _ => gen _)
  intro z hz
  by_contra ne
  have : z < x := lt_of_le_not_ge (gen z) fun ge => ne (Specializes.antisymm ge (gen z)).eq
  exact (f.alg.hom.strictMono_of_locallyQuasiFinite this).ne hz

end OAI.NumberTheory.Transcendence.AGp.Isogeny
