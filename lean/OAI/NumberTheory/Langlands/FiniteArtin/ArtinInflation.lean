module

public import OAI.NumberTheory.Langlands.ArtinAPI
public import OAI.NumberTheory.Langlands.AbsGal.ResAlg
import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict
import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.HeckeCharacterProduct

@[expose] public section
noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.FiniteArtin

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (P : Param Gal(K/ℚ)) (i : K →ₐ[ℚ] AlgClosure ℚ)

lemma comp_res (j) : P.comp (AbsGal.res i) = P.comp (AbsGal.res j) := by
  obtain ⟨g,h⟩ := AbsGal.res_conjugate i j
  ext σ
  rw [Param.char_comp, Param.char_comp, h, Param.char_conj]

lemma exists_i {M : Type} [Field M] (b : AlgClosure ℚ →+* M) (k : K →+* M) :
    ∃ j : K →ₐ[ℚ] AlgClosure ℚ, ∀ x, b (j x) = k x := by
  let s : K →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
  obtain ⟨g,h⟩ := ((RingHom.isGalois_algebraMap ℚ K).mpr inferInstance).exists_pre
    (b.comp s.toRingHom) k (Subsingleton.elim ..)
  exact ⟨s.comp (RingHom.galEquiv ℚ K g).toAlgHom, h⟩

open LocalWeil

def Reflects (v : Place ℚ) (r : AbsGal v.Comp →* Gal(K/ℚ)) : Prop :=
  ∀ g, (artinLocal (P.comp (AbsGal.res i)) 1 v).char g =
    P.char (r (toGalois _ g))

lemma exists_reflects (v : Place ℚ) (k : K →+* AlgClosure v.Comp) :
    ∃ r : AbsGal v.Comp →* Gal(K/ℚ), (∀ g x, g (k x) = k (r g x)) ∧ Reflects P i v r := by
  obtain ⟨j,hj⟩ := exists_i v.loc.bar k
  refine ⟨((AbsGal.res j).comp v.loc.galMap).toMonoidHom, ?_, ?_⟩
  · intro g x
    change g (k x) = k (AbsGal.res j (v.loc.galMap g) x)
    rw [← hj, ← hj, AbsGal.map_res, ClosureHom.bar_galMap]
  · intro g
    rw [comp_res P i j]
    simp [artinLocal_char]

lemma reflects (v : Place ℚ) (k : K →+* AlgClosure v.Comp)
    (r : AbsGal v.Comp →* Gal(K/ℚ)) (hr : ∀ g x, g (k x) = k (r g x)) :
    Reflects P i v r := by
  obtain ⟨s,hs,h⟩ := exists_reflects P i v k
  have : r = s := MonoidHom.ext fun g ↦ AlgEquiv.ext fun x ↦
    k.injective ((hr g x).symm.trans (hs g x))
  rwa [this]

end OAI.NumberTheory.Langlands.FiniteArtin
