module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeight
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.FiberFlat
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Multiplication on finite height models

Over a DVR, consider a smooth separated model of finite type, with finite height
on both fibers. Multiplication by positive integers is flat. The torsion schemes
are flat, finite type, with finitely many points. Multiplication is surjective
on points over valuation rings with algebraically closed fraction field.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight
open CategoryTheory Limits AlgebraicGeometry IsLocalRing

section valuation
variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  (L : Type) [Field L] [Algebra V L] [IsFractionRing V L]
  {X : Scheme.{0}}

-- A generic point specializing over the closed point gives a section;
-- compare the proof of `ValuativeCriterion.Existence.of_specializingMap`.
lemma section_specializes (f : X ⟶ Spec (.of V)) (x : X) (hx : f x = closedPoint V)
    (q : Spec (.of L) ⟶ X) (hq : q ≫ f = spMap (algebraMap V L))
    (h : q (closedPoint L) ⤳ x) : ∃ i, i ≫ f = 𝟙 _ := by
  let a := Spec.preimage (X.fromSpecStalk x ≫ f)
  have ea : Spec.map a = _ := Spec.map_preimage _
  have local_a : IsLocalHom a.hom := by
    apply (isLocalHom_iff_comap_closedPoint _).mpr
    rw [← Spec.map_apply, ea, Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint, hx]
  let b := X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo q
  have eb : Spec.map b ≫ X.fromSpecStalk x = q := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have e : a ≫ b = CommRingCat.ofHom (algebraMap V L) :=
    Spec.map_injective (by rw [Spec.map_comp, ea, ← Category.assoc, eb]; exact hq)
  let u := RingEquiv.ofBijective _
    (bijective_rangeRestrict_comp_of_valuationRing (R := V) (K := L) a.hom b.hom
      (CommRingCat.hom_ext_iff.mp e))
  let c := CommRingCat.ofHom (u.symm.toRingHom.comp b.hom.rangeRestrict)
  have ec : a ≫ c = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext u.symm_apply_apply)
  exact ⟨Spec.map c ≫ _, by rw [Category.assoc, ← ea, ← Spec.map_comp, ec, Spec.map_id]⟩

lemma pb_range {Y P S : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback a b f g) : Set.range a = f ⁻¹' (Set.range g) := by
  simpa using Scheme.image_preimage_eq_of_isPullback h.flip Set.univ

lemma valuation_section [IsAlgClosed L] (f : X ⟶ Spec (.of V)) [Flat f]
    (hg : IsFinite (pullback.snd f (spMap (algebraMap V L))))
    (hs : Surjective (pullback.snd f (spMap (residue V)))) : ∃ i, i ≫ f = 𝟙 _ := by
  obtain ⟨x,hx⟩ := (pullback.snd f (spMap (residue V))).surjective (closedPoint _)
  let y := pullback.fst f _ x
  have hy : f y = closedPoint V := by
    rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply,hx]
    exact comap_closedPoint (residue V)
  let g := spMap (algebraMap V L)
  have h : g (closedPoint L) ⤳ f y := hy.symm ▸ specializes_closedPoint _
  obtain ⟨z,hz,e⟩ := Flat.generalizingMap f h
  have : z ∈ Set.range (pullback.fst f g) := by
    rw [pb_range (.of_hasPullback _ _)]
    exact ⟨_,e.symm⟩
  obtain ⟨t,rfl⟩ := this
  have := IsLocallyArtinian.of_locallyQuasiFinite (pullback.snd f g)
  apply section_specializes L f y hy (pointOfClosedPoint (pullback.snd f g) t
    isClosed_singleton ≫ pullback.fst f g)
  · rw [Category.assoc,pullback.condition,← Category.assoc,pointOfClosedPoint_comp,
      Category.id_comp]
  · rwa [Scheme.Hom.comp_apply,pointOfClosedPoint_apply]

end valuation

variable {R : Type} [CommRing R]

lemma along_bc {G H : GS R} (u : G ⟶ H) (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] {S : Type} [CommRing S] (a : R →+* S)
    (h : P (u.bc a).scheme.left) :
    Along P u.scheme.left H.scheme.hom (spMap a) :=
  along_of_isPullback P (Sch.isPullback_bcProj u.space a).flip
    (H.space.isPullback_bc a) h

public lemma tors_prop (G : GS R) (n : ℕ) (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] (h : P (n • 𝟙 G).scheme.left) :
    P (G.tors n).scheme.hom :=
  (GS.prop_to_trivial P 0).mp (P.of_isPullback (GS.kerSquare _).scheme h)

lemma finite_range_bc (X : Sch R) {k : Type} [Field k] (a : R →+* k)
    (h : IsFinite (X.bc a).scheme.hom) :
    (X.scheme.hom ⁻¹' Set.range (spMap a)).Finite := by
  rw [← pb_range (X.isPullback_bc a)]
  have hu : (Set.univ : Set (X.bc a).scheme.left).Finite :=
    (X.bc a).scheme.hom.finite_preimage Set.finite_univ
  rw [← Set.image_univ]
  exact hu.image _

variable [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "gen" => algebraMap R K

lemma finite_both (X : Sch R) (hg : IsFinite (X.bc gen).scheme.hom)
    (hs : IsFinite (X.bc (residue R)).scheme.hom) : Finite X.scheme.left := by
  refine Set.finite_univ_iff.mp (((finite_range_bc X _ hg).union
    (finite_range_bc X _ hs)).subset ?_)
  intro x _
  let y := X.scheme.hom x
  by_cases h : y.asIdeal = ⊥
  · left
    refine ⟨closedPoint K,PrimeSpectrum.ext ?_⟩
    change (maximalIdeal K).comap gen = y.asIdeal
    rw [h,maximalIdeal_eq_bot,Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]
  · right
    refine ⟨closedPoint _,(comap_closedPoint (residue R)).trans (PrimeSpectrum.ext ?_)⟩
    exact (eq_maximalIdeal (y.isPrime.isMaximal h)).symm

variable (G : GS R)
    (hg : (G.bc (algebraMap R K)).FiniteHeight)
    (hs : (G.bc (residue R)).FiniteHeight)
    {n : ℕ} (hn : 0 < n)
include hg hs hn

public theorem finite_tors_space : Finite (G.tors n).scheme.left :=
  finite_both K (G.tors n).space
    (tors_prop (G.bc gen) n _ (hg n hn).1)
    (tors_prop (G.bc (residue R)) n _ (hs n hn).1)

variable [G.IsSmooth]

public theorem flat_multiplication : Flat (n • 𝟙 G).scheme.left :=
  flat_of_dvr K _ G.scheme.hom inferInstance (by rw [Over.w]; infer_instance)
    (along_bc (n • 𝟙 G) _ (residue R) (hs n hn).2.1)
    (along_bc (n • 𝟙 G) _ gen (hg n hn).2.1)

public theorem flat_tors : Flat (G.tors n).scheme.hom :=
  tors_prop G n _ (flat_multiplication K G hg hs hn)

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (L : Type) [Field L] [IsAlgClosed L] [Algebra V L] [IsFractionRing V L]
    (a : R →+* V) [IsLocalHom a]
    (b : K →+* L) (e : b.comp (algebraMap R K) = (algebraMap V L).comp a)
include e

omit hg hs hn [IsFractionRing R K] in
lemma lift_sch {X Y : Sch R} (u : X ⟶ Y) [Flat u.scheme.left]
    (hf : Along @IsFinite u.scheme.left Y.scheme.hom (spMap gen))
    (hs : Along @Surjective u.scheme.left Y.scheme.hom (spMap (residue R))) :
    Function.Surjective (u.app a) := by
  intro y
  let f := u.scheme.left
  let g := Y.probe y
  obtain ⟨i,hi⟩ : ∃ i, i ≫ pullback.snd f g = 𝟙 _ := by
    refine valuation_section L _ ?_ ?_
    · apply hf ((IsPullback.of_hasPullback _ _).paste_horiz (.of_hasPullback f g)) (spMap b)
      rw [Category.assoc,Sch.probe_over,← spMap_comp,← spMap_comp,e]
    · apply hs ((IsPullback.of_hasPullback _ _).paste_horiz (.of_hasPullback f g))
        (spMap (ResidueField.map a))
      rw [Category.assoc,Sch.probe_over,← spMap_comp,← spMap_comp,ResidueField.map_comp_residue]
  have : (i ≫ pullback.fst f g) ≫ f = g := by
    rw [Category.assoc,pullback.condition,← Category.assoc,hi,Category.id_comp]
  have he : (i ≫ pullback.fst f g) ≫ X.scheme.hom = spMap a := by
    rw [← Over.w u.scheme, ← Category.assoc,this]
    exact Sch.probe_over y
  obtain ⟨x,hx⟩ := Sch.exists_probe_of_over _ he
  exact ⟨x,Y.probe_injective (by rw [Sch.probe_app,hx]; exact this)⟩

/-- Surjectivity of multiplication on valuation-ring points. -/
public theorem nsmul_surjective :
    Function.Surjective (fun x : G.pt a => n • x) := by
  have := flat_multiplication K G hg hs hn
  exact lift_sch K L a b e (n • 𝟙 G).space
    (along_bc (n • 𝟙 G) _ gen (hg n hn).1)
    (along_bc (n • 𝟙 G) _ (residue R) (hs n hn).2.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight
