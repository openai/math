module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Feeder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict

/-!
# All classes as a slice; action on Sha
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open CategoryTheory Function CRep

variable {F K L M : Type} [Field F] [Field K] [Field L] [Field M]
    (G : GS F) [G.LocallyFiniteType]

local notation "allC" => Slice.lev 0

lemma incl_all_bijective : Bijective ((allC).incl G.galPts).H1 := by
  have : IsIso ((allC).incl G.galPts) :=
    Hom.isIso_of_bijective_discrete _ ⟨fun _ _ h => Subtype.ext h,
      fun x => ⟨⟨x,zero_nsmul x⟩,rfl⟩⟩
  exact (h1Congr (asIso ((allC).incl G.galPts))).bijective

lemma selObs_all_bijective [NumberField F] [Places F] :
    Bijective (G.selObsSlice allC) := by
  refine ⟨fun _ _ h => Subtype.ext (G.incl_all_bijective.injective (Subtype.ext_iff.mp h)),?_⟩
  intro x
  obtain ⟨y,hy⟩ := G.incl_all_bijective.surjective x.val
  exact ⟨⟨y,by rw [mem_selSlice,hy]; exact x.property⟩,Subtype.ext hy⟩

variable [NumberField K] [Places K] [NumberField L] [Places L] [NumberField M] [Places M]

section

variable {a : F →+* K} {b : F →+* L}

def foam (f : K →+* L) (h : f.comp a = b) :
    (G.bc a).Sha →+ (G.bc b).Sha :=
  h ▸ (G.bc a).shaBc f

lemma foam_selObs (f : K →+* L) (h : f.comp a = b)
    (D : Slice) (x) :
    G.foam f h ((G.bc a).selObsSlice D x) =
      (G.bc b).selObsSlice D ⟨G.feed D f h x.val,G.feed_mem D f h x.property⟩ := by
  subst b
  exact ((G.bc a).selObs_selBc D f x).symm

end

variable [Algebra F K] [Algebra F L] [Algebra F M]

local notation "G_" X:max => G.bc (algebraMap F X)

/-- Functoriality on Sha. -/
def deckSha (f : K →ₐ[F] L) : (G_ K).Sha →+ (G_ L).Sha :=
  G.foam f.toRingHom f.comp_algebraMap

lemma deckSha_selObs (f : K →ₐ[F] L) (D : Slice) (x) :
    G.deckSha f ((G_ K).selObsSlice D x) =
      (G_ L).selObsSlice D (G.deckSel D f x) :=
  G.foam_selObs f.toRingHom f.comp_algebraMap D x

lemma deckSha_id : G.deckSha (.id F K) = .id _ :=
  (G_ K).shaBc_id

lemma deckSha_comp (f : K →ₐ[F] L) (g : L →ₐ[F] M) (x) :
    G.deckSha (g.comp f) x = G.deckSha g (G.deckSha f x) := by
  obtain ⟨x,rfl⟩ := (G_ K).selObs_all_bijective.surjective x
  simp only [deckSha_selObs, deckSel_comp]

lemma deckSha_shaBc [NumberField F] [Places F] (f : K →ₐ[F] L) (x) :
    G.deckSha f (G.shaBc (algebraMap F K) x) = G.shaBc (algebraMap F L) x := by
  obtain ⟨x,rfl⟩ := G.selObs_all_bijective.surjective x
  rw [← selObs_selBc, deckSha_selObs, deckSel_selBc, selObs_selBc]

lemma deckSha_natural {Y : GS F} [Y.LocallyFiniteType]
    (u : G.HomOver Y K) (f : K →ₐ[F] L) (x) :
    Y.deckSha f (u.onSha x) = (u.mapOver f).onSha (G.deckSha f x) := by
  obtain ⟨x,rfl⟩ := (G_ K).selObs_all_bijective.surjective x
  rw [← selObs_onSel, deckSha_selObs, deckSha_selObs,
    deckSel_natural, selObs_onSel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
