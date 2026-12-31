module

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.Dimension
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Pure dimensions and fibers

Stability of pure fiber dimension for compositions with flat morphisms,
and testing via jointly-surjective families.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k} {d e : ℕ}

instance : LocalRingProperty RingHom.FiniteExpansion where
  containsIdentities := fun _ _ =>
    (RingHom.FiniteType.of_surjective _ Function.surjective_id).finiteExpansion
  stableUnderComposition := RingHom.finiteExpansion_stableUnderComposition
  isStableUnderBaseChange := RingHom.finiteExpansion_isStableUnderBaseChange
  holdsForLocalizationAway := RingHom.finiteExpansion_holdsForLocalizationAway
  ofLocalizationSpanTarget := RingHom.finiteExpansion_ofLocalizationSpanTarget

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma LocallyFiniteExpansion.of_comp (h : LocallyFiniteExpansion (f ≫ g))
    (hg : Representable g) : LocallyFiniteExpansion f :=
  h.cancel_repr hg fun _ _ _ _ _ h => RingHom.FiniteExpansion.of_comp h

lemma IntegralMap.locallyFiniteExpansion (h : IntegralMap f) :
    LocallyFiniteExpansion f :=
  AffineWith.locally ⟨h.affine, fun _ _ _ _ _ sq => (h.ring sq).finiteExpansion⟩

lemma FibersPureDim.comp (hd : FibersPureDim f d) (he : FibersPureDim g e)
    (hf : LocallyFiniteExpansion f) (hg : LocallyFiniteExpansion g) (ha : Flat f) :
    FibersPureDim (f ≫ g) (d + e) := by
  intro K hK S u v t sq
  let p := pb.lift (u ≫ f) v ((Category.assoc ..).trans sq.w)
  have sq' : IsPullback u p f (pb.fst g t) :=
    .of_bot sq rfl (pb.isPullback g t)
  exact Flat.pureDim' (ha.base sq') (hf.base sq') ((hf.comp hg).base sq)
    (hg.pb_snd t) hK (hd.base sq') (he hK (pb.isPullback ..))

variable {K : CommAlgCat.{0} k}

lemma pt_exists_isMin_scheme [IsScheme X] (x : X.Pt) : ∃ y, IsMin y ∧ y ≤ x := by
  obtain ⟨A, s, hs, hx⟩ := IsScheme.exists_chart x
  rw [← range_ptMap_ofPoint] at hx
  obtain ⟨p, rfl⟩ := hx
  have : QuasiSober (Spec A).Pt := (ptSpec A).isOpenEmbedding.quasiSober
  obtain ⟨q, hq, h⟩ := pt_exists_isMin p
  exact ⟨_, (isMin_of_openEmbedding hs.pt q).mpr hq, ptMap_mono _ h⟩

lemma FibersPureDim.dimCl_base {g : Y ⟶ Spec K}
    (hd : FibersPureDim f d) (he : PureDim X (d + e))
    (hf : LocallyFiniteExpansion f) (hg : LocallyFiniteExpansion g)
    (hK : IsField K) {y : Y.Pt} (hy : IsMin y) (hy' : y ∈ Set.range (ptMap f)) :
    dimCl y = e := by
  have := hg.representable.scheme
  have := hf.representable.scheme
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨x', hx', h⟩ := pt_exists_isMin_scheme x
  have hle := ptMap_mono f h
  have heq : ptMap f x' = ptMap f x :=
    (Specializes.antisymm hle (hy hle)).eq
  obtain ⟨z, hz⟩ := fiber.exists_pt f (ptMap f x) x' heq
  rw [← hz] at hx'
  have ha := he _ hx'
  rw [hf.dimCl_formula' (hf.comp hg) hg hK, hd.fiber _ z (fiber.isMin _ hx'), add_comm,
    Nat.cast_add] at ha
  exact ENat.add_right_injective_of_ne_top (ENat.natCast_lt_top d).ne ha

lemma FibersPureDim.of_comp_cover (hg : LocallyFiniteExpansion g)
    (h : ∀ y : Y.Pt, ∃ (X : Space k) (f : X ⟶ Y) (d : ℕ),
      LocallyFiniteExpansion f ∧ FibersPureDim f d ∧ FibersPureDim (f ≫ g) (d + e) ∧
      y ∈ Set.range (ptMap f)) :
    FibersPureDim g e := by
  intro K hK Y' v g' t sq y hy
  obtain ⟨X, f, d, hf, hd, he, x, hx⟩ := h (ptMap v y)
  obtain ⟨w, _, hw⟩ := (pb.isPullback f v).exists_pt x y hx
  exact (hd.pb_snd v).dimCl_base (he hK ((pb.isPullback ..).paste_vert sq))
    (hf.pb_snd v) (hg.base sq) hK hy ⟨w, hw⟩

lemma IntegralMap.fibersPureDim (h : IntegralMap f) : FibersPureDim f 0 := by
  intro K hK T u p t sq
  let := hK.toField
  obtain ⟨B, φ, i, hi⟩ := (h.base sq).affine.exists_sq (𝟙 _)
  have := hi.isIso_fst_of_isIso
  refine PureDim.of_homeo ?_ (ptHomeo (asIso i))
  intro x _
  rw [dimCl_spec, ← ((h.base sq).ring hi).coheight_comap, Nat.cast_zero,
    Order.coheight_eq_zero]
  exact fun _ _ => le_of_eq (Subsingleton.elim _ _)

lemma pureDim_zero [T1Space X.Pt] : PureDim X 0 := by
  intro x _
  rw [Nat.cast_zero, dimCl_eq_zero, isMax_iff_closed]
  exact isClosed_singleton

lemma FormallyUnramified.discrete {f : X ⟶ Spec K} (h : FormallyUnramified f)
    (ht : LocallyFiniteType f) (hK : IsField K) : DiscreteTopology X.Pt := by
  let := hK.toField
  have := h.representable.scheme
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨A, s, hs, hx⟩ := IsScheme.exists_chart x
  rw [← range_ptMap_ofPoint] at hx
  obtain ⟨t, rfl⟩ := hx
  let a : K ⟶ A := f.app s
  let := a.hom.toRingHom.toAlgebra
  have : Algebra.FiniteType K A := ht.onCharts s hs
  have : Algebra.FormallyUnramified K A := h.onCharts s hs
  have := Algebra.QuasiFinite.discreteTopology_primeSpectrum K A
  rw [← Set.image_singleton]
  exact hs.pt.isOpenMap _ ((ptSpec A).isInducing.isOpen_iff.mpr
    ⟨_, isOpen_discrete _, (ptSpec A).injective.preimage_image _⟩)

lemma FormallyUnramified.fibersPureDim (h : FormallyUnramified f) (ht : LocallyFiniteType f) :
    FibersPureDim f 0 := by
  intro K hK T u p t sq
  have := discrete (h.base sq) (ht.base sq) hK
  exact pureDim_zero

lemma Etale.fibersPureDim (h : Etale f) : FibersPureDim f 0 :=
  h.formallyUnramified.fibersPureDim h.smooth.locallyFinitePresentation.locallyFiniteType

lemma Etale.locallyFiniteExpansion (h : Etale f) : LocallyFiniteExpansion f :=
  h.smooth.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion

lemma FibersPureDim.etale (hd : FibersPureDim g d) (hg : LocallyFiniteExpansion g)
    (hf : Etale f) : FibersPureDim (f ≫ g) d := by
  simpa only [zero_add] using hf.fibersPureDim.comp hd hf.locallyFiniteExpansion hg hf.smooth.flat

lemma FibersPureDim.of_etale_cover (hg : LocallyFiniteExpansion g)
    (h : ∀ y : Y.Pt, ∃ (X : Space k) (f : X ⟶ Y), Etale f ∧ FibersPureDim (f ≫ g) d ∧
      y ∈ Set.range (ptMap f)) :
    FibersPureDim g d := by
  apply of_comp_cover hg
  intro y
  obtain ⟨X, f, hf, hd, hy⟩ := h y
  exact ⟨X, f, 0, hf.locallyFiniteExpansion, hf.fibersPureDim, by rwa [zero_add], hy⟩

lemma PureDim.zero_iff [IsScheme X] :
    PureDim X 0 ↔ ∀ x : X.Pt, dimCl x = 0 := by
  refine ⟨fun h x => ?_, fun h x _ => (h x).trans (Nat.cast_zero).symm⟩
  obtain ⟨y, hy, hxy⟩ := pt_exists_isMin_scheme x
  exact nonpos_iff_eq_zero.mp ((AG.dimCl_le hxy).trans_eq ((h y hy).trans Nat.cast_zero))

lemma FibersPureDim.dimCl_spec {g : Y ⟶ Spec K}
    (hd : FibersPureDim f 0) (hf : LocallyFiniteExpansion f)
    (hg : LocallyFiniteExpansion g) (hK : IsField K) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x := by
  have := hg.representable.scheme
  have := hf.representable.scheme
  have : IsScheme (AG.fiber f (ptMap f x)) := hf.representable (pb.isPullback ..)
  obtain ⟨z, hz⟩ := fiber.exists_pt f _ x rfl
  have e := hf.dimCl_formula' (hf.comp hg) hg hK _ z
  rw [hz, PureDim.zero_iff.mp (hd.fiber _) z, add_zero] at e
  exact e.symm

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}

lemma FibersPureDim.dimCl_eq
    (hd : FibersPureDim f 0) (hf : LocallyFiniteExpansion f)
    (hg : LocallyFiniteExpansion (toPt Y)) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x :=
  hd.dimCl_spec hf hg.toBase (Field.toIsField k) x

lemma Etale.dimCl_eq (h : Etale f)
    (hg : LocallyFiniteExpansion (toPt Y)) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x :=
  h.fibersPureDim.dimCl_eq h.locallyFiniteExpansion hg x

lemma IntegralMap.dimCl_eq (h : IntegralMap f)
    (hg : LocallyFiniteExpansion (toPt Y)) (x : X.Pt) :
    dimCl (ptMap f x) = dimCl x :=
  h.fibersPureDim.dimCl_eq h.locallyFiniteExpansion hg x

end OAI.NumberTheory.Langlands.AG
