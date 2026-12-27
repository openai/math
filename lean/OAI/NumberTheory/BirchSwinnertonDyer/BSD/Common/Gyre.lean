module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Feeder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LocalBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lang
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded

/-!
# Local Kummer over extensions at good reduction
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common
open CategoryTheory

variable {F E : Type} [NontriviallyNormedField F] [LocalFld F]
    [NontriviallyNormedField E] [LocalFld E]
    {A : AV F}

namespace AV.Good

open CRep

variable (h : A.Good) {n : ℕ}
    (hn : (n : LocalRes F) ≠ 0)

include h hn

theorem inertia_tors {σ} (hs : σ ∈ localInertia F) (x : A.torsGal n) :
    (A.torsGal n).ρ σ x = x := by
  exact DFunLike.congr_fun (show (A.torsGal n).ρ σ = 1 from (h.lang hn).unram hs) x

theorem coast_iff (z : (A.torsGal n).Z1) :
    A.coast (.lev n) (H1.mk z) = 0 ↔ ∀ σ ∈ localInertia F, z σ = 0 := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  refine (A.kummerMod_exact n (H1.mk z)).trans (Iff.trans ?_ (((h.lang hn).kummer (H1.mk z)).trans ?_))
  · constructor
    · rintro ⟨b,hb⟩
      exact ⟨⟨b,by rw [GS.bounded_eq_top_of_isAV]; trivial⟩,hb⟩
    · rintro ⟨b,hb⟩; exact ⟨_,hb⟩
  · rw [H1.ker_mk]
    exact ⟨fun h σ hs => (h hs).2,
      fun hz σ hs => ⟨(h.lang hn).unram hs,hz σ hs⟩⟩

variable [NormedAlgebra F E]
local notation "ι" => algebraMap F E

open AlgebraicGeometry
open scoped LocalIntAlgebra
attribute [local instance] LocalInt.scalarTower

variable (E) in
omit hn in
lemma far : (A.bc ι).Good := by
  have := h.isAV
  let f := algebraMap (LocalInt F) (LocalInt E)
  let N := A.localNeron.bc f ι rfl
  let e := (A.bc ι).localNeron_spec.mapIso (A.localNeron_bc E (.inl h)) (.refl _)
  let m := GS.modelOfIso e N.scheme.model
  refine ⟨.of_iso (A.special_bc E (.inl h)).symm, ?_⟩
  apply (Sch.prop_model_iff @IsProper m (A.bc ι).localNeron.scheme.model).mp
  exact MorphismProperty.of_isPullback (P := @IsProper)
    (A.localNeron.scheme.space.isPullback_bc f) h.proper

theorem far_iff (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
    (z : (A.torsGal n).Z1) :
    (A.bc ι).coast (.lev n) (A.bcSlice _ ι (H1.mk z)) = 0 ↔
      ∀ σ ∈ localInertia E, z (GalAbs.restrict j σ) = 0 := by
  have hr : (n : LocalRes E) ≠ 0 := by
    rw [← map_natCast (algebraMap (LocalRes F) _)]
    exact (map_ne_zero _).mpr hn
  rw [A.bcSlice_apply _ (.ofAlgHom j), mapH1_mk]
  refine ((h.far E).coast_iff hr
    (mapZ1 (GalLift.ofAlgHom j).restrict (A.liftSlice (.lev n) (.ofAlgHom j)) z)).trans ?_
  refine forall₂_congr fun σ _ => (map_eq_zero_iff (A.liftSlice (.lev n) (.ofAlgHom j)).hom ?_)
  exact fun _ _ t => Subtype.ext (A.galLift_injective _ (congrArg Subtype.val t))

theorem unram_pull (hu : localRam F E = 1) (x : A.S1 (.lev n))
    (hx : (A.bc ι).coast _ (A.bcSlice _ ι x) = 0) :
    A.coast _ x = 0 := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  let j := GalAbs.lift F E
  apply (h.coast_iff hn z).mpr
  intro σ hs
  obtain ⟨σ,rfl⟩ := (localInertia_le_iff j).mpr hu hs
  exact (h.far_iff hn j z).mp hx σ ((restrict_mem_localInertia j σ).mp hs)

end BSD.Common.AV.Good

namespace BSD.Common.GS
variable {K L : Type} [Field K] [Field L]
    (G : GS K) [G.LocallyFiniteType] {D : Slice}

attribute [local irreducible] galPts

lemma coast_twice {M : Type} [Field M] (i : K →+* L) (j : L →+* M)
    (x : G.S1 D) :
    ((G.bc i).bc j).coast _ ((G.bc i).bcSlice _ j (G.bcSlice _ i x)) = 0 ↔
    (G.bc (j.comp i)).coast _ (G.bcSlice _ (j.comp i) x) = 0 := by
  rw [bcSlice_comp]
  rfl

lemma coast_bcSlice (x : G.S1 D) (i : K →+* L) :
    (G.bc i).coast _ (G.bcSlice _ i x) = G.galBcH1 i (G.coast _ x) :=
  G.incl_bcSlice ..

variable [NumberField K] [Places K] [NumberField L] [Places L]

/-- The Selmer condition at v. -/
@[expose] def Wet (v : Place K) (x : G.S1 D) :=
  (G.bc (algebraMap K v.Completion)).coast _
    (G.bcSlice _ (algebraMap _ v.Completion) x) = 0

lemma wet_iff (v : Place K) (x : G.S1 D) :
    G.Wet v x ↔ G.galLocH1 v (G.coast _ x) = 0 := by
  rw [Wet, coast_bcSlice, galBcH1_algebraMap _ v.prolong]

lemma sel_wet (x : G.S1 D) :
    x ∈ G.selSlice _ ↔ ∀ v, G.Wet v x := by simp only [sel_coast, mem_sha_iff, wet_iff]

variable [Algebra K L]
local notation "ι" => algebraMap K L

lemma wet_tower (v : Place K) (w : Place L) (j : v.Completion →+* w.Completion)
    (hj : ∀ y, j (algebraMap K _ y) = algebraMap L _ (ι y))
    (x : G.S1 D) :
    (G.bc ι).Wet w (G.bcSlice _ ι x) ↔
      ((G.bc (algebraMap K v.Completion)).bc j).coast _
        ((G.bc _).bcSlice _ j (G.bcSlice _ _ x)) = 0 := by
  rw [Wet, coast_twice, coast_twice]
  have e : j.comp (algebraMap K _) = (algebraMap L _).comp ι := RingHom.ext hj
  rw [e]

lemma wet_over (w : Place L) {x : G.S1 D} (h : G.Wet (w.below K) x) :
    (G.bc ι).Wet w (G.bcSlice _ ι x) := by
  rw [G.wet_tower _ _ _ (w.completionMap_algebraMap (K := K) rfl)]
  rw [Wet] at h
  rw [coast_bcSlice, h, map_zero]

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
