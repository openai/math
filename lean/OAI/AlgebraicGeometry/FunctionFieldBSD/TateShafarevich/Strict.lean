module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
public import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular

import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
/-!
# Strict-local geometry

* Preservation of regularity, same coheight.
* Pullback of generic point along strict localization.
* Strict localizations on curves are valuation rings.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom
variable {X Y Z W : Scheme.{0}}

-- taken from OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank
lemma exists_lift_flat_mono (g : Z ⟶ Y) [Flat g] [Mono g] [QuasiCompact g]
    (f : X ⟶ Y) (h : ∀ x, ∃ z, g z = f x) :
    ∃ l, l ≫ g = f := by
  have : Surjective (pullback.fst f g) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨z,hz⟩ := h x
    obtain ⟨w, he, -⟩ := exists_preimage_of_isPullback (IsPullback.of_hasPullback f g) x z hz.symm
    exact ⟨w, he⟩
  have := Flat.isIso_of_surjective_of_mono (pullback.fst f g)
  exact ⟨inv (pullback.fst f g) ≫ pullback.snd f g,
    by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩


lemma pb_flat_mono (g : X ⟶ Y)
    (a : W ⟶ X) [Flat a] [Mono a] [QuasiCompact a]
    (b : Z ⟶ Y) [Flat b] [Mono b] [QuasiCompact b]
    (h : ∀ x, x ∈ Set.range a ↔ g x ∈ Set.range b) :
    ∃ t : W ⟶ Z, IsPullback t a b g := by
  obtain ⟨t,e⟩ := b.exists_lift_flat_mono (a ≫ g) (fun _ => (h _).mp ⟨_,rfl⟩)
  refine ⟨t, .mk' e (fun _ _ _ _ h => (cancel_mono a).mp h) ?_⟩
  intro T u v c
  obtain ⟨l, hl⟩ := a.exists_lift_flat_mono v
    (fun x => (h _).mpr ⟨_, congr(($c) x)⟩)
  exact ⟨l, by rw [← cancel_mono b, Category.assoc, e, ← Category.assoc,hl,c], hl⟩

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  (g : X ⟶ Y) [StrictUniqueLift g]
open IsLocalRing Ideal

local instance os_noeth (x : X) : IsNoetherianRing (X.Os x) :=
  inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))

include g

lemma dim_Os_strict (x : X) :
    ringKrullDim (Y.Os (g x)) = ringKrullDim (X.Os x) := by
  rw [← OverPoint.center_ofPoint x]
  let y := OverPoint.ofPoint x
  change ringKrullDim (Y.Os (y.push g).center) = _
  rw [← y.ringKrullDim_O, ← (y.push g).ringKrullDim_O]
  exact ringKrullDim_eq_of_ringEquiv (.ofBijective _ (y.bijective_mapO g))


lemma regular_strict (reg : ∀ y, IsRegularLocalRing (Y.Os y)) (x : X) :
    IsRegularLocalRing (X.Os x) := by
  rw [← OverPoint.center_ofPoint x]
  let y := OverPoint.ofPoint x
  have e : (maximalIdeal _).map (g.mapOs' y.center (y.push g).center rfl) =
      maximalIdeal _ := by
    let := y.ofOs.toAlgebra
    have : Module.FaithfullyFlat (X.Os y.center) y.O := y.faithfullyFlat_ofOs
    apply Ideal.map_injective_of_faithfullyFlat (B := y.O)
    change Ideal.map y.ofOs _ = Ideal.map y.ofOs _
    rw [Ideal.map_map, ← y.ofOs_naturality, ← Ideal.map_map,
      OverPoint.map_maximalIdeal, OverPoint.map_maximalIdeal]
    exact map_maximalIdeal_of_surjective _ (y.bijective_mapO g).2
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← g.dim_Os_strict, ← (isRegularLocalRing_iff _).mp (reg _), ← e]
  exact Nat.cast_le.mpr (spanFinrank_map_le_of_fg _ (fg_of_isNoetherianRing _))

lemma coheight_strict (x : X) : Order.coheight (g x) = Order.coheight x := by
  apply WithBot.coe_injective
  rw [← ringKrullDim_stalk_eq_coheight, ← ringKrullDim_stalk_eq_coheight]
  exact g.dim_Os_strict x


omit g [IsLocallyNoetherian X] in
lemma mem_generic_iff_coheight_zero [IrreducibleSpace X] [Nonempty Z] [Subsingleton Z]
    (f : Z ⟶ X) [Flat f] (x : X) :
    x ∈ Set.range f ↔ Order.coheight x = 0 := by
  rw [Order.coheight_eq_zero]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨z, rfl⟩ y h
    obtain ⟨t,-,rfl⟩ := Flat.generalizingMap f h
    exact (Subsingleton.elim t z) ▸ le_rfl
  obtain ⟨z⟩ := ‹Nonempty Z›
  have sp (a : X) : a ≤ genericPoint X :=
    (genericPoint_spec X).specializes trivial
  obtain ⟨t,-,e⟩ := Flat.generalizingMap f (sp (f z))
  exact ⟨t,e.trans (Specializes.antisymm (sp x) (h (sp x))).eq⟩


lemma pb_generic_strict [IrreducibleSpace X] [IrreducibleSpace Y]
    {K L : Type} [Field K] [Field L]
    (a : Sp K ⟶ X) [Flat a] [Mono a] (b : Sp L ⟶ Y) [Flat b] [Mono b] :
    ∃ t, IsPullback t a b g :=
  g.pb_flat_mono a b fun x => by
    rw [mem_generic_iff_coheight_zero, mem_generic_iff_coheight_zero, coheight_strict]

end AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

lemma val_strict {B : Base} {X : Scheme.{0}} [IsLocallyNoetherian X]
    (j : X ⟶ B.X) [StrictUniqueLift j] (x : X.GeomPt) :
    ∃ _ : IsDomain x.O, IsNoetherianRing x.O ∧ ValuationRing x.O := by
  have := j.regular_strict (fun _ => (B.π.smoothAt _).isRegularLocalRing) x.center
  have := x.regular_O
  have := IsRegularLocalRing.isDomain x.O
  refine ⟨this, inferInstance, ?_⟩
  have le : Order.coheight x.center ≤ 1 := by
    rw [← j.coheight_strict, ← Nat.cast_one (R := ℕ∞), ← B.rdim (j x.center), B.π.rdim_eq]
    exact le_add_self
  have le' : embeddingDim x.O ≤ 1 := by
    rw [← Nat.cast_le (α := WithBot ℕ∞), ← IsRegularLocalRing.dim_eq,
      x.ringKrullDim_O, IsRegularLocalRing.dim_eq, Nat.cast_le]
    rw [Scheme.coheight_of_regular] at le
    exact_mod_cast le


  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := x.O)).out 6 2 rfl rfl).mp le'

lemma pb_frac {X : Scheme.{0}} [IsLocallyNoetherian X] [IrreducibleSpace X]
    {K : Type} [Field K] (a : Sp K ⟶ X) [Flat a] [Mono a]
    (x : X.GeomPt) [IsDomain x.O] [IsNoetherianRing x.O] :
    ∃ t, IsPullback t (Sp.map (algebraMap x.O (FractionRing x.O))) a x.locMap := by
  have : Flat (Sp.map (algebraMap x.O (FractionRing x.O))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Epi (CommRingCat.ofHom (algebraMap x.O (FractionRing x.O))) :=
    ⟨fun g h e => CommRingCat.hom_ext (IsLocalization.ringHom_ext
      (nonZeroDivisors x.O) (congrArg CommRingCat.Hom.hom e))⟩
  have : Mono (Sp.map (algebraMap x.O (FractionRing x.O))) :=
    Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap x.O (FractionRing x.O))).op
  exact x.locMap.pb_generic_strict _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD
