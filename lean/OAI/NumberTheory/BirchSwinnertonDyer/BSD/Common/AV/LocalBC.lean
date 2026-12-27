module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeutralImpl

/-!
# Base change of Néron models at good or unramified places
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry
open scoped LocalIntAlgebra LocalNorm

attribute [local instance] LocalInt.scalarTower

namespace AV

section Local

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  (A : AV F) (E : Type) [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E]

lemma localNeron_bc (h : A.Good ∨ localRam F E = 1) :
    (A.localNeron.bc (algebraMap (LocalInt F) (LocalInt E)) (algebraMap F E) rfl).IsNeron := by
  rcases h with h | h
  · let f := algebraMap (LocalInt F) (LocalInt E)
    let N := A.localNeron.bc f (algebraMap F E) rfl
    have : N.scheme.IsSmooth := inferInstanceAs (A.localNeron.scheme.bc f).IsSmooth
    have : IsProper N.scheme.scheme.hom :=
      MorphismProperty.of_isPullback (P := @IsProper)
        (A.localNeron.scheme.space.isPullback_bc f) h.proper
    have : IsIso N.generic := A.localNeron.bc_generic_isIso ..
    exact N.isNeron_of_proper
  · have := LocalFld.etale F E h
    apply A.localNeron_spec.bc_smooth
    · exact isPullback_SpecMap_of_isPushout _ _ _ _
        (CommRingCat.isPushout_of_isPushout (LocalInt F) (LocalInt E) F E)
    · exact HasRingHomProperty.Spec_iff.mpr <|
        RingHom.smooth_algebraMap.mpr inferInstance

/-- Special fibre compatibility. -/
def special_bc (h : A.Good ∨ localRam F E = 1) :
    A.special.bc (algebraMap (LocalRes F) (LocalRes E)) ≅
      (A.bc (algebraMap F E)).special :=
  (GS.baseChange (IsLocalRing.residue (LocalInt E))).mapIso
    ((A.localNeron_bc E h).mapIso (A.bc (algebraMap F E)).localNeron_spec (.refl _))

lemma localLie_bc (h : A.Good ∨ localRam F E = 1) :
    (A.bc (algebraMap F E)).localLie =
      Submodule.span (LocalInt E) (A.toGS.lieExtend E '' A.localLie) := by
  let f := algebraMap (LocalInt F) (LocalInt E)
  let N := A.localNeron.bc f (algebraMap F E) rfl
  refine ((A.bc _).localNeron_spec.lie_range_eq (A.localNeron_bc E h)).trans ?_
  have e (x) : N.lie (A.localNeron.scheme.lieBaseChange f x) =
      A.toGS.lieExtend E (A.localNeron.lie x) :=
    A.localNeron.lie_bc _ _ _ x
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change N.lie x ∈ _
    induction x using A.localNeron.scheme.lie_bc_induction with
    | bc x =>
      rw [e]
      exact Submodule.subset_span ⟨_, ⟨x, rfl⟩, rfl⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, e x⟩

lemma localLie_bc_of_span (h : A.Good ∨ localRam F E = 1) (t : Set A.toGS.Lie)
    (ht : A.localLie = Submodule.span (LocalInt F) t) :
    (A.bc (algebraMap F E)).localLie =
      Submodule.span (LocalInt E) (A.toGS.lieExtend E '' t) := by
  rw [A.localLie_bc E h, ht]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem _ hx => exact Submodule.subset_span ⟨_, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have e : A.toGS.lieExtend E (a • x) =
          algebraMap (LocalInt F) (LocalInt E) a • A.toGS.lieExtend E x :=
        (A.toGS.lieBaseChange (algebraMap F E)).map_smulₛₗ (a : F) x
      rw [e]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

private lemma index_neutral_dvd {k l : Type} [Field k] [Field l]
    (G : GS k) [G.IsSmooth] [G.FiniteType]
    (H : GS l) [H.IsSmooth] [H.FiniteType] (a : k →+* l) (e : G.bc a ≅ H) :
    (G.neutralι.app (RingHom.id k)).range.index ∣
      (H.neutralι.app (RingHom.id l)).range.index := by
  let u : G.pt (RingHom.id k) →+ H.pt (RingHom.id l) :=
    (e.hom.app _).comp (G.map a rfl)
  have eq : (G.neutralι.app (RingHom.id k)).range =
      (H.neutralι.app (RingHom.id l)).range.comap u := by
    ext x
    rw [AddSubgroup.mem_comap, G.isNeutral.range_app, H.isNeutral.range_app]
    let y : (G.bc a).pt (RingHom.id l) := G.map a rfl x
    have he : (G.bc a).originComp.contains y ↔ G.originComp.contains x := by
      rw [← G.originComp_rat_bc, G.originComp_contains, G.originComp_contains]
      exact iff_of_eq (congrArg (· ∈ connectedComponent G.origin)
        (Sch.support_map (X := G.space) a rfl x))
    rw [← he]
    refine ⟨(G.bc a).originComp_map e.hom, fun h => ?_⟩
    have := H.originComp_map e.inv h
    change (G.bc a).originComp.contains ((e.hom ≫ e.inv).app _ y) at this
    rw [e.hom_inv_id] at this
    exact this
  rw [eq, AddSubgroup.index_comap]
  exact AddSubgroup.relIndex_dvd_index_of_normal ..

lemma localTamagawa_dvd_bc (h : A.Good ∨ localRam F E = 1) :
    A.localTamagawa ∣ (A.bc (algebraMap F E)).localTamagawa :=
  index_neutral_dvd _ _ _ (A.special_bc E h)

end Local

section

variable {K L F : Type} [Field K] [Field L] [NontriviallyNormedField F] [LocalFld F]
    (A : AV K)

private lemma localLie_span_trans (i : K →+* L) (j : L →+* F) (t : Set A.toGS.Lie) :
    ((A.bc i).bc j).localLie =
        Submodule.span (LocalInt F)
          ((A.bc i).toGS.lieBaseChange j '' (A.toGS.lieBaseChange i '' t)) ↔
      (A.bc (j.comp i)).localLie =
        Submodule.span (LocalInt F) (A.toGS.lieBaseChange (j.comp i) '' t) := by
  have e : (A.bc i).toGS.lieBaseChange j ∘ A.toGS.lieBaseChange i =
      A.toGS.lieBaseChange (j.comp i) :=
    funext (A.toGS.lieMap_lieBaseChange j rfl)
  rw [← Set.image_comp, e]
  rfl

end

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (A : AV K) (w : FPlace L)

private lemma good_or_unram {v : FPlace K} [NormedAlgebra v.Completion w.Completion]
    (h : A.GoodAt v ∨ w.ramificationIdx K = 1) (ht : v.IsCompletionTower w) :
    (A.locAV v).Good ∨ localRam v.Completion w.Completion = 1 :=
  h.imp id (ht.localRam_eq.trans ·)

lemma kill_bc {m : ℤ} (h : A.KillsComponentAt (w.below K) m)
    (hw : A.GoodAt (w.below K) ∨ w.ramificationIdx K = 1) :
    (A.bc (algebraMap K L)).KillsComponentAt w m := by
  let v := w.below K
  let : NormedAlgebra v.Completion w.Completion := w.completionAlg rfl
  have ht : v.IsCompletionTower w := w.isCompletionTower rfl
  have sq : (algebraMap v.Completion _).comp (algebraMap K _) =
      (algebraMap L w.Completion).comp (algebraMap K L) :=
    RingHom.ext ht.comm_fin
  change (A.bc ((algebraMap L w.Completion).comp (algebraMap K L))).special.Kills m
  rw [← sq]
  exact (h.kills.bc _).iso ((A.locAV v).special_bc _ (A.good_or_unram w hw ht))

lemma localLie_span_bc (hw : A.GoodAt (w.below K) ∨ w.ramificationIdx K = 1)
    (t : Set A.toGS.Lie)
    (h : (A.locAV (w.below K)).localLie =
      Submodule.span (LocalInt (w.below K).Completion)
        (A.toGS.lieExtend (w.below K).Completion '' t)) :
    ((A.bc (algebraMap K L)).locAV w).localLie =
      Submodule.span (LocalInt w.Completion)
        ((A.bc (algebraMap K L)).toGS.lieExtend w.Completion '' (A.toGS.lieExtend L '' t)) := by
  let v := w.below K
  let : NormedAlgebra v.Completion w.Completion := w.completionAlg rfl
  have ht : v.IsCompletionTower w := w.isCompletionTower rfl
  apply (A.localLie_span_trans _ _ t).mpr
  have sq : (algebraMap v.Completion _).comp (algebraMap K _) =
      (algebraMap L w.Completion).comp (algebraMap K L) :=
    RingHom.ext ht.comm_fin
  rw [← sq]
  exact (A.localLie_span_trans _ _ t).mp
    ((A.locAV v).localLie_bc_of_span _ (A.good_or_unram w hw ht) _ h)

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
