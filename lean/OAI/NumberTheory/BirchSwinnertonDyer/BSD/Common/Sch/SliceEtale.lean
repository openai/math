module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import Mathlib.RingTheory.Etale.Locus

/-!
# Slicing with étale parametrization
A dominant finite-type map to an integral separated finite-type target in
characteristic zero admits an étale slice, nonempty.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace Sch

open scoped nonZeroDivisors

section

variable (F : Type) [Field F] [CharZero F] {L : Type} [Field L]
variable [Algebra S F] [IsFractionRing S F]
variable [Algebra S L] [Algebra F L] [IsScalarTower S F L] [Algebra.IsAlgebraic F L]

include F

private lemma formally_etale {B : Type} [Field B] [Algebra S B] (i : B →ₐ[S] L) :
    Algebra.FormallyEtale S B := by
  have hinj : Function.Injective (algebraMap S L) := by
    rw [IsScalarTower.algebraMap_eq S F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective S F)
  have hb : Function.Injective (algebraMap S B) := fun x y e =>
    hinj (by rw [← i.commutes, ← i.commutes, e])
  let := (IsFractionRing.lift hb (K := F)).toAlgebra
  have : IsScalarTower S F B := .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hb x).symm
  have he : i.toRingHom.comp (algebraMap F B) = algebraMap F L :=
    IsFractionRing.ringHom_ext (A := S) fun x => by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
      exact i.commutes x
  have : Algebra.IsAlgebraic F B :=
    .of_injective ⟨i.toRingHom, RingHom.congr_fun he⟩ i.injective
  have := Algebra.FormallyEtale.of_isSeparable F B
  have : Algebra.FormallyEtale S F := .of_isLocalization S⁰
  exact .comp S F B

private lemma shrink_etale [IsNoetherianRing S]
    (A : Subalgebra S L) (h : A.FG) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra S B) (_ : A →ₐ[S] B),
      Nontrivial B ∧ Etale (spMap (algebraMap S B)) := by
  have := A.fg_iff_finiteType.mp h
  let p : Ideal A := ⊥
  have : Algebra.IsEtaleAt S p := by
    let B := Localization.AtPrime p
    have : IsFractionRing A B := by
      have e : A⁰ = p.primeCompl := by ext; exact mem_nonZeroDivisors_iff_ne_zero
      change IsLocalization A⁰ B
      rw [e]; infer_instance
    let : Field B := IsFractionRing.toField A
    exact formally_etale F (IsFractionRing.liftAlgHom (g := A.val) Subtype.val_injective)
  have : Algebra.FinitePresentation S A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨f, hf, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := S) p
  refine ⟨Localization.Away f, _, _, IsScalarTower.toAlgHom S A _, ?_, ?_⟩
  · exact (IsLocalization.Away.lift (S := Localization.Away f) f (g := A.val.toRingHom)
      (isUnit_iff_ne_zero.mpr fun h => hf (Subtype.ext h))).domain_nontrivial
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr he)

end


open TopologicalSpace

variable {K : Type} [Field K] {X Y : Sch K}

theorem slice_etale [CharZero K] [AlgebraicGeometry.IsIntegral Y.scheme.left]
    [IsSeparated Y.scheme.hom] (hX : X.FP) (hY : Y.FP)
    (u : X ⟶ Y) (h : IsDominant u.scheme.left) :
    ∃ (S : Type) (_ : CommRing S) (a : K →+* S) (x : X.pt a),
      Nontrivial S ∧ Etale (Y.probe (u.app a x)) := by
  have := hY.lfp
  have := hX.lfp
  have := hX.qc
  have : LocallyOfFiniteType (u.scheme.left ≫ Y.scheme.hom) := by rw [Over.w]; infer_instance
  have := locallyOfFiniteType_of_comp u.scheme.left Y.scheme.hom
  have : AlgebraicGeometry.IsNoetherian X.scheme.left := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
    have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
    exact ⟨⟩
  obtain ⟨c, _⟩ := Y.exists_affChart_nontrivial
  let := c.a.toAlgebra
  have : Algebra.FiniteType K c.S := c.finiteType
  have := Algebra.FiniteType.isNoetherianRing K c.S
  let F := FractionRing c.S
  let L := AlgebraicClosure F
  let y := Y.map (algebraMap c.S L) rfl c.pt
  have hy : Y.support y = genericPoint _ := by
    have : Y.Generic y := (c.generic_map_pt_iff _ _).mpr (fun t => by
      rw [IsScalarTower.algebraMap_apply _ F]
      exact (IsLocalization.map_units F t).map _)
    exact this _
  obtain ⟨q, _, hq⟩ := specializes_of_closure_image u.scheme.left isClosed_univ (genericPoint _)
    (by rw [Set.image_univ]; exact h.denseRange _)

  obtain ⟨x, hx⟩ := (range_app_ac u y).mpr
    ⟨q, ((hq.antisymm (genericPoint_specializes _)).eq).trans hy.symm⟩
  have := (hX.bc c.a).lfp
  obtain ⟨i, z, hz⟩ := (RingNet.finStageBase c.S L).exists_pt (X := X.bc c.a) x
  have hu : u.app _ z = Y.map (algebraMap c.S i.subalg) rfl c.pt := by
    apply Y.map_injective_sep (i := algebraMap i.subalg L)
      (b := (algebraMap c.S L).comp c.a) Subtype.val_injective rfl
    change X.map (g := (algebraMap c.S L).comp c.a) (algebraMap i.subalg L) rfl z = x at hz
    rw [← u.naturality, hz, hx]; symm; exact Y.map_map_eq rfl _
  have : CharZero F := ⟨fun _ _ e => Nat.cast_injective (R := K) ((algebraMap K F).injective (by simpa))⟩
  obtain ⟨B, _, _, k, hB, et⟩ := shrink_etale F i.subalg i.fg
  refine ⟨B, _, (algebraMap c.S B).comp c.a, X.map k.toRingHom ?_ z, hB, ?_⟩
  · exact RingHom.ext fun r => k.commutes _
  · rw [u.naturality, hu, Y.map_map_eq (hij := rfl) (RingHom.ext k.commutes), probe_map]
    infer_instance

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
