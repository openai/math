module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Local properties of ring maps and open immersions

Here local properties are stable under composition and base change, hold for
basic localizations and are local on the source of Spec. They hold for open
immersions Spec B → Spec A by covering by common principal opens.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {A B C D : CommAlgCat.{0} k}

/-- Ring properties stable under composition and base change. -/
class StableRingProperty (P : RingProperty) : Prop where
  containsIdentities : RingHom.ContainsIdentities P
  stableUnderComposition : RingHom.StableUnderComposition P
  isStableUnderBaseChange : RingHom.IsStableUnderBaseChange P

/-- Stable local ring property -/
class LocalRingProperty (P : RingProperty) : Prop extends StableRingProperty P where
  holdsForLocalizationAway : RingHom.HoldsForLocalizationAway P
  ofLocalizationSpanTarget : RingHom.OfLocalizationSpanTarget P

/-- Test a ring property on an algebra morphism -/
abbrev RingProperty.holds (P : RingProperty) (f : A ⟶ B) : Prop :=
  P f.hom.toRingHom

namespace RingProperty

open Langlands

section
variable (P : RingProperty) [StableRingProperty P]

lemma id (A : CommAlgCat.{0} k) : P.holds (𝟙 A) :=
  StableRingProperty.containsIdentities (P := P) A

lemma comp {f : A ⟶ B} {g : B ⟶ C} (hf : P.holds f) (hg : P.holds g) :
    P.holds (f ≫ g) :=
  StableRingProperty.stableUnderComposition (P := P) _ _ hf hg

lemma base {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPushout f g i j) (hf : P.holds f) : P.holds j := by
  have : (RingHom.toMorphismProperty P).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      StableRingProperty.isStableUnderBaseChange
  exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty P)
    sq.flip.cr hf

lemma of_isIso (f : A ⟶ B) [IsIso f] : P.holds f :=
  P.base (IsPushout.of_horiz_isIso (g := 𝟙 A) (inl := f) ⟨rfl⟩) (P.id A)

end

variable (P : RingProperty) [LocalRingProperty P]

lemma away (s : A) : P.holds (toAway s) :=
  LocalRingProperty.holdsForLocalizationAway (P := P) (AwayAlg s) s

lemma of_away {f : A ⟶ B}
    (h : ∀ q : PrimeSpectrum B, ∃ t ∉ q.asIdeal, P.holds (f ≫ toAway t)) :
    P.holds f := by
  let S := {t : B | P.holds (f ≫ toAway t)}
  refine LocalRingProperty.ofLocalizationSpanTarget (P := P) _ S (span_top_iff.mpr ?_)
    (fun r => r.property)
  intro q
  obtain ⟨t, ht, ht'⟩ := h q
  exact ⟨t, ht', ht⟩

end RingProperty

/-- Map on principal localizations -/
def awayMap (f : A ⟶ B) (s : A) : AwayAlg s ⟶ AwayAlg (f s) :=
  liftAway s (f ≫ toAway (f s)) (isUnit_toAway _)

@[reassoc (attr := simp)]
lemma toAway_awayMap (f : A ⟶ B) (s : A) :
    toAway s ≫ awayMap f s = f ≫ toAway (f s) :=
  toAway_liftAway ..

lemma isPushout_toAway (f : A ⟶ B) (s : A) :
    IsPushout f (toAway s) (toAway (f s)) (awayMap f s) := by
  refine IsPushout.mk' (toAway_awayMap _ _).symm
    (fun _ _ _ h _ => (cancel_epi _).mp h) ?_
  intro D a b w
  obtain ⟨g, h⟩ := exists_liftAway (f s) a (by
    change IsUnit ((f ≫ a) s)
    rw [w]
    exact isUnit_comp_toAway _ _)
  exact ⟨g, h, (cancel_epi (toAway s)).mp (by rw [toAway_awayMap_assoc, h, w])⟩

lemma epi_of_mono_spec {f : A ⟶ B} (h : Mono (Spec.map f)) : Epi f where
  left_cancellation _ _ e := app_injective (Spec.map f) e

lemma OpenImm.exists_awayIso {f : A ⟶ B}
    (h : OpenImm (Spec.map f)) (q : PrimeSpectrum B) :
    ∃ s : A, f s ∉ q.asIdeal ∧ IsIso (awayMap f s) := by
  have mem : point (X := Spec A) (𝟙 A) (primeMap f q) ∈ Set.range (ptMap (Spec.map f)) :=
    ⟨point (𝟙 B) q, by erw [← point_map]; rfl⟩
  obtain ⟨s, hs, a, ha⟩ := (h.near mem).exists_away
  have : Epi f := epi_of_mono_spec h.mono
  obtain ⟨b, e, e'⟩ := (isPushout_toAway f s).exists_desc a (𝟙 _) ha
  refine ⟨s, hs, ⟨b, e', ?_⟩⟩
  apply (cancel_epi (toAway (f s))).mp
  apply (cancel_epi f).mp
  rw [← toAway_awayMap_assoc, ← Category.assoc (awayMap f s), e', Category.id_comp,
    toAway_awayMap, Category.comp_id]

namespace RingProperty

variable (P : RingProperty) [LocalRingProperty P]

lemma of_open {f : A ⟶ B} (h : OpenImm (Spec.map f)) : P.holds f := by
  refine P.of_away fun q => ?_
  obtain ⟨s, hs, iso⟩ := h.exists_awayIso q
  exact ⟨_, hs, toAway_awayMap f s ▸ P.comp (P.away s) (P.of_isIso (awayMap f s))⟩

lemma of_chart {x : X A} {y : X B} (hx : IsChart x) (hy : IsChart y)
    {f : A ⟶ B} (e : X.map f x = y) :
    P.holds f :=
  P.of_open (chart_transition hx hy e)

end RingProperty

lemma RingProperty.of_open_cover (P : RingProperty) [LocalRingProperty P] {f : A ⟶ B}
    (h : ∀ q : PrimeSpectrum B,
      ∃ (C : _) (g : B ⟶ C), OpenImm (Spec.map g) ∧
        q ∈ Set.range (primeMap g) ∧ P.holds (f ≫ g)) :
    P.holds f := by
  refine P.of_away fun q => ?_
  obtain ⟨C, g, og, ⟨r, rfl⟩, hg⟩ := h q
  obtain ⟨s, hs, iso⟩ := og.exists_awayIso r
  have H := P.comp (P.comp hg (P.away (g s))) (P.of_isIso (inv (awayMap g s)))
  rw [Category.assoc, Category.assoc, ← toAway_awayMap_assoc,
    IsIso.hom_inv_id, Category.comp_id] at H
  exact ⟨s, hs, H⟩

instance : LocalRingProperty RingHom.Flat where
  containsIdentities := RingHom.Flat.containsIdentities
  stableUnderComposition := RingHom.Flat.stableUnderComposition
  isStableUnderBaseChange := RingHom.Flat.isStableUnderBaseChange
  holdsForLocalizationAway := RingHom.Flat.holdsForLocalizationAway
  ofLocalizationSpanTarget := RingHom.Flat.ofLocalizationSpanTarget

lemma OpenImm.ring_flat {f : A ⟶ B} (h : OpenImm (Spec.map f)) :
    f.hom.toRingHom.Flat :=
  RingProperty.of_open RingHom.Flat h

lemma IsChart.ring_flat {x : X A} {y : X B} (hx : IsChart x) (hy : IsChart y)
    {f : A ⟶ B} (e : X.map f x = y) :
    f.hom.toRingHom.Flat :=
  (chart_transition hx hy e).ring_flat

end OAI.NumberTheory.Langlands.AG
