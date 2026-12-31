module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atlas
public import OAI.NumberTheory.Langlands.LocalBasic

/-!
# Pairing finite and archimedean systems
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open Langlands.WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open _root_.NumberField

variable (K) in
class Atlas where
  finite : FiniteAtlas K
  infMap {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : InfinitePlace F} (P : Prolong K ι v) :
    LocalWeil v.Comp →ₜ* P.D
  infBasic {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : InfinitePlace F} (P : Prolong K ι v) :
    Bijective (infMap P) ∧
      (∀ x, P.toGal (infMap P x) = LocalWeil.toGalois _ x) ∧
      ∀ x, P.time (infMap P x) = LocalWeil.ntime _ x

namespace Atlas

variable [Atlas K]

abbrev chart {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) : Data P := finite.data P

scoped instance full : FullLocal K where
  finite P := (chart P).model
  infinite P := P.D.subtypeₜ.comp (infMap P)

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} (P : Prolong K ι v)

lemma locFin_eq (x) : P.locFin x = ((chart P).S.joint x : ZF K ι) := rfl

lemma locW_eq (x : (chart P).S.W) : P.locW x = (x.val : ZF K ι) := by
  change (((chart P).S.joint (x,1)) : ZF K ι) = _
  rw [Presentation.joint_apply]
  simp

lemma locSU_eq (u) : P.locSU u = ((chart P).S.s u : ZF K ι) := by
  change (((chart P).S.joint (1,u)) : ZF K ι) = _
  rw [Presentation.joint_apply]
  simp

lemma gal_joint (z : (chart P).S.W × SU2) :
    P.toGal ((chart P).S.joint z) = LocalWeil.toGalois _ ((chart P).S.π z.1) := by
  rw [← (chart P).S.toWeil_joint,P.toGalois_toWeil]

private lemma fin_law : P.FinLaw where
  range_locFin := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact ((chart P).S.joint x).2
    · intro x hx
      obtain ⟨y,hy⟩ := (chart P).S.joint_surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  locW_injective := by
    intro x y h
    erw [locW_eq,locW_eq] at h
    exact Subtype.ext (Subtype.ext h)
  proj_surjective := (chart P).S.π_surjective
  gal_locFin x := (P.galMap_toGal _).symm.trans (congrArg _ (gal_joint P x))
  time_locFin x := (P.ntime_toWeil _).symm.trans (congrArg _ ((chart P).S.toWeil_joint x))
  degree_proj _ := rfl
  q_eq := (chart P).S.q_eq
  left_cont := (chart P).left

private lemma inf_law {v : InfinitePlace F} (P : Prolong K ι v) : P.InfLaw where
  range_locInf := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact (infMap P x).2
    · intro x hx
      obtain ⟨y,hy⟩ := (infBasic P).1.surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  locInf_injective := Subtype.val_injective.comp (infBasic P).1.injective
  gal_locInf x := (P.galMap_toGal _).symm.trans (congrArg _ ((infBasic P).2.1 x))
  time_locInf := (infBasic P).2.2

scoped instance : FullLocalBasic K where
  finite := fin_law
  infinite := inf_law

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atlas
