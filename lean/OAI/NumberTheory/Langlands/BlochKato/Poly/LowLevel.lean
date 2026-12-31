module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Levels
public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.GeoAPI

import OAI.NumberTheory.Langlands.BlochKato.Poly.Split
import OAI.NumberTheory.Langlands.BlochKato.Poly.TwistForm
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.FRep.SelmerScalar
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteCocyclesBaire
import OAI.NumberTheory.Langlands.Representation.Stationary
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-!
# Finite-level corollaries (P9 art:split and art:plain)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Langlands

open scoped TensorProduct
open Langlands.FRep

section

variable {k H G : Type} [Field k] [Group H] [Group G]
  {X Y : FRep k (H × G)}

lemma iso_part (h : X.Iso Y) : (part X).Iso (part Y) :=
  let e := h.some
  let f : (X.comp (MonoidHom.inl ..)).Equiv (Y.comp (MonoidHom.inl ..)) :=
    .mk e.toLinearEquiv (fun _ => e.isIntertwining' _)
  ⟨.mk f.restrictToInvariants (fun g =>
    LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (e.isIntertwining' (1,g)) x.val))⟩

end

section

variable {k G Γ W l : Type} [Field k] [Group G] [Group Γ] [AddCommGroup W] [Module k W]
  (X : Model k G) (r : G →* Γ) (hr : Function.Surjective r)
  (e : W ≃ₗ[k] X.ρ.fixed r.ker)
  [Field l]

include hr in
lemma low_mult (f : k →+* l) (τ : FRep l Γ) :
    ((Model.of (X.ρ.descending r hr rfl e)).map f).mult τ =
      (X.map f).mult (τ.comp r) := by
  let := f.toAlgebra
  let Y := X.map f
  let d : l ⊗[k] W ≃ₗ[l] Y.ρ.fixed r.ker :=
    e.baseChange k l _ _ ≪≫ₗ X.ρ.extendFixed l _
  change τ.multIn ((X.ρ.descending r hr rfl e).extendScalars l) = _
  have eq : (X.ρ.descending r hr rfl e).extendScalars l =
      Y.ρ.descending r hr rfl d := by
    refine DFunLike.ext _ _ fun h => LinearMap.ext fun z => ?_
    obtain ⟨g,rfl⟩ := hr h
    induction z using TensorProduct.inductionOn with
    | add _ _ ih jh => rw [map_add,map_add,ih,jh]
    | tmul a x =>
      refine d.injective (Subtype.ext ?_)
      rw [Representation.descending_apply]
      exact congrArg (fun z => a ⊗ₜ[k] z) (X.ρ.descending_apply r hr rfl e g x)
  rw [eq]
  exact (Y.ρ.fromLevelEquiv r hr rfl d τ.ρ).finrank_eq

end

namespace Family

open Analysis.Langlands

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

variable (Y : Family E F H) (x : View E)

abbrev twistTensor (χ : FRep ℂ (H × AbsGal F)) :=
  part ((Y.split x).tensor (transferRep x χ).dual)

variable [PeriodRings] {D : Type} [Field D] [NumberField D]
  (v : FinPlace E) (i : ClosureHom F D) (h : i.base.IsGalois)

abbrev levelRes : H × AbsGal F →* H × i.base.Gal :=
  (MonoidHom.id H).prodMap (i.res i.finite h)

omit [PeriodRings] in
lemma levelRes_surj : Function.Surjective (levelRes (H:=H) i h) := by
  rintro ⟨j,u⟩
  obtain ⟨g,rfl⟩ := i.surjective_res i.finite h u
  exact ⟨(j,g),rfl⟩

lemma levelRes_fix :
    (Y.shadows v).ρ.fixed (levelRes i h).ker =
    ((Y.M0 v).selmerTower v.p.val ∅).fixed i.range := by
  rw [← i.ker_res i.finite h]
  ext z
  constructor
  · intro hz g
    have hh : (1,g.val) ∈ (levelRes (H:=H) i h).ker := Prod.ext rfl g.property
    refine Subtype.ext ?_
    exact (joint_right _ _ _).symm.trans (congrArg Subtype.val (hz ⟨_,hh⟩))
  · rintro hz ⟨⟨j,g⟩,hg⟩
    have hj : j = 1 := congrArg Prod.fst hg
    subst j
    refine Subtype.ext ((joint_right _ _ _).trans ?_)
    exact congrArg Subtype.val (hz ⟨g, congrArg Prod.snd hg⟩)

def levelFixed :
    Y.localLevel v i ≃ₗ[v.Comp] (Y.shadows v).ρ.fixed (levelRes i h).ker :=
  (Y.M0 v).selmerFixedEquiv _ _ i ≪≫ₗ
    LinearEquiv.ofEq _ _ (Y.levelRes_fix v i h).symm

def levelΓ :
    Representation v.Comp (H × i.base.Gal) (Y.localLevel v i) :=
  (Y.shadows v).ρ.descending _ (levelRes_surj i h) rfl (Y.levelFixed v i h)

lemma levelΓ_apply (j u z) :
    (Y.levelΓ v i h (j,u) z).val =
      (levelAct (Y.M v) i j).pushH1 ((Y.M0 v).selmerGal v.p.val ∅ i h u z) := by
  obtain ⟨g,rfl⟩ := i.surjective_res i.finite h u
  apply (Y.M0 v).atGerm_injective i.galMap.toMonoidHom (i.isOpenEmbedding_galMap i.finite)
  change (Y.M0 v).galAtGerm i _ = (Y.M0 v).galAtGerm i _
  rw [← joint_left_galAt, galAtGerm_selmerGal, ← joint_right, ← Module.End.mul_apply,
    ← map_mul]
  simp only [Prod.mk_mul_mk, one_mul, mul_one]
  exact congrArg Subtype.val ((Y.shadows v).ρ.descending_apply _
    (levelRes_surj i h) rfl (Y.levelFixed v i h) (j,g) z)

variable [LocalWDData] [TopologicalSpace H] [DiscreteTopology H] {Y}

lemma Common.localFinite (hy : Y.Common) :
    FiniteDimensional v.Comp (Y.localLevel v i) := by
  obtain ⟨s,hs⟩ := hy.existence
  have := hs.sound.finite i
  exact (levelIso (hs.iso v).some i).finiteDimensional

open Topology in
omit [PeriodRings] [LocalWDData] in
lemma levelOpen (χ : FRep ℂ (H × i.base.Gal)) : (χ.comp (levelRes i h)).OpenKer := by
  have hu : ∀ᶠ g in 𝓝 (1 : AbsGal F), i.res i.finite h g = 1 :=
    show ((i.res i.finite h).ker : Set (AbsGal F)) ∈ 𝓝 1 by
      rw [i.ker_res i.finite h]
      exact (i.isOpen_range i.finite).mem_nhds i.range.one_mem
  rw [openKer_iff_eventually]
  filter_upwards [
    (continuous_fst.tendsto (1 : H × AbsGal F)).eventually
      (show ∀ᶠ j in 𝓝 (1 : H), j = 1 by rw [nhds_discrete]; simp),
    (continuous_snd.tendsto (1 : H × AbsGal F)).eventually hu] with q hj hg
  exact (congrArg χ.ρ (show levelRes i h q = 1 from Prod.ext hj hg)).trans (map_one _)

omit [DiscreteTopology H] in
lemma Common.tensorInterpretation [GeoAPI] [AnalyticOrders]
    (hy : Y.Common) {χ : FRep ℂ (H × AbsGal F)} (hc : χ.OpenKer) :
    let N := Y.twistTensor x χ
    N.Iso (Y.twist x χ) ∧ N.Geometric ∧ N.HasWeight x.ι (-1) ∧
    N.ordL x.ι ∅ = Y.order x χ := by
  have e : (Y.twistTensor x χ).Iso (Y.twist x χ) :=
    iso_part ((tensor_comm ..).trans (dual_tensor_hom ..))
  obtain ⟨hg,hw⟩ := hy.twist x χ hc
  exact ⟨e, e.geometric_iff.mpr hg, e.hasWeight_iff.mpr hw,
    ((hg.normalization x.ι).iso e.symm _).symm⟩

lemma Common.lowLevel (hy : Y.Common) (χ : FRep ℂ (H × i.base.Gal)) :
    let U := χ.map x.ι.symm.toRingHom
    let V := (Model.of (Y.levelΓ x.v i h)).map x.τ.val
    FiniteDimensional (QpBar x.v.p.val) (U.ρ.IntertwiningMap V.ρ) ∧
    Y.order x (χ.comp (levelRes i h)) = V.mult U := by
  let χ' := χ.comp (levelRes i h)
  let X := (Y.shadows x.v).map x.τ.val
  constructor
  · let := x.τ.val.toAlgebra
    have := hy.localFinite x.v i
    exact Representation.intertwining_finite _ ((Y.levelΓ x.v i h).extendScalars (QpBar _))
  · rw [levelΓ, low_mult]
    change Y.order x χ' = X.mult (transferRep x χ')
    obtain ⟨s,hs⟩ := hy.existence
    rw [← hy.multiplicity s hs x χ' (levelOpen i h χ), hs.mult_eq]
    norm_cast
    obtain ⟨e⟩ : χ'.Iso ((transferRep x χ').map x.ι.toRingHom) := by
      refine ((χ'.map_map ..).trans ?_).symm
      have he : x.ι.toRingHom.comp x.ι.symm.toRingHom = RingHom.id _ :=
        RingHom.ext x.ι.apply_symm_apply
      rw [he]
      exact χ'.map_id
    calc
      _ = (X.map x.ι.toRingHom).mult χ' :=
        ((Y.shadows x.v).map_map ..).symm.mult _
      _ = (X.map x.ι.toRingHom).mult ((transferRep x χ').map _) :=
        ((X.map _).ρ.homFromCongr e).finrank_eq
      _ = _ := X.mult_map _ _

lemma Common.plain (hy : Y.Common) (hc : Central) :
    FiniteDimensional v.Comp ((Y.M0 v).selmerOver v.p.val ∅) ∧
    (Y.S x).ordL x.ι ∅ = Module.finrank v.Comp ((Y.M0 v).selmerOver v.p.val ∅) := by
  constructor
  · have h := hy.localFinite v (.id F)
    rw [localLevel, FRep.galRes_id, FinPlace.above_empty] at h
    exact h
  obtain ⟨s,hs⟩ := hy.existence
  have eq (w : FinPlace E) :
      Module.finrank w.Comp ((Y.M0 w).selmerOver w.p.val ∅) =
      Module.finrank E (s.level (.id F)) := by
    have d := (levelIso (hs.iso w).some (.id F)).symm.finrank_eq
    rw [localLevel, FRep.galRes_id, FinPlace.above_empty, Module.finrank_baseChange] at d
    exact d
  rw [← hc (hy.healthy.geometric x) (hy.healthy.weight x), eq, ← eq x.v]
  congr 1

  let := normedAlgebraOfIsometry _ x.τ.2
  have : IsScalarTower ℚ_[x.v.p.val] x.v.Comp (QpBar x.v.p.val) :=
    .of_algebraMap_eq fun a => (x.τ_comm a).symm
  have : IsAlgClosure x.v.Comp (QpBar x.v.p.val) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[x.v.p.val]) _⟩
  have h := (((Y.M0 x.v).baseChangePair_selmerOver x.v.p.val (QpBar x.v.p.val) ∅).equiv
    ((hy.healthy.continuous_down x.v).finiteCocycles _)).symm.finrank_eq
  rw [Module.finrank_baseChange] at h
  exact h

end Family
end OAI.NumberTheory.Langlands.BlochKato.Poly
