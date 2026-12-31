module

public import OAI.NumberTheory.Langlands.AG.Locally
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Smooth, étale, flat morphisms

Basic closure and implications. Flat and locally of finite presentation implies
openness. Covers by such maps are covers for the fpqc topology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable {f : X ⟶ Y}


instance : LocalRingProperty RingHom.Smooth where
  containsIdentities := RingHom.Smooth.id
  stableUnderComposition := RingHom.Smooth.stableUnderComposition
  isStableUnderBaseChange := RingHom.Smooth.isStableUnderBaseChange
  ofLocalizationSpanTarget := RingHom.Smooth.ofLocalizationSpanTarget
  holdsForLocalizationAway := RingHom.Smooth.holdsForLocalizationAway


instance : LocalRingProperty RingHom.FormallyUnramified where
  containsIdentities := fun _ _ =>
    RingHom.FormallyUnramified.of_surjective Function.surjective_id
  stableUnderComposition := RingHom.FormallyUnramified.stableUnderComposition
  isStableUnderBaseChange := RingHom.FormallyUnramified.isStableUnderBaseChange
  ofLocalizationSpanTarget := RingHom.FormallyUnramified.ofLocalizationSpanTarget
  holdsForLocalizationAway := RingHom.FormallyUnramified.holdsForLocalizationAway


instance : LocalRingProperty RingHom.Etale where
  containsIdentities := RingHom.Etale.containsIdentities
  stableUnderComposition := RingHom.Etale.stableUnderComposition
  isStableUnderBaseChange := RingHom.Etale.isStableUnderBaseChange
  ofLocalizationSpanTarget := RingHom.Etale.ofLocalizationSpanTarget
  holdsForLocalizationAway := by
    intro R S _ _ _ s _
    rw [RingHom.etale_iff_formallyUnramified_and_smooth]
    exact ⟨RingHom.FormallyUnramified.holdsForLocalizationAway S s,
      RingHom.Smooth.holdsForLocalizationAway S s⟩


lemma Locally.flat (h : Smooth f) : Flat f :=
  h.imp fun _ _ _ => RingHom.Smooth.flat

lemma Locally.locallyFinitePresentation (h : Smooth f) :
    LocallyFinitePresentation f :=
  h.imp fun _ _ _ => RingHom.Smooth.finitePresentation

lemma Locally.smooth (h : Etale f) : Smooth f :=
  h.imp fun _ _ _ h => ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp h).2

lemma Locally.formallyUnramified (h : Etale f) : FormallyUnramified f :=
  h.imp fun _ _ _ h => ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp h).1

lemma OpenImm.etale (h : OpenImm f) : Etale f :=
  h.locally _

lemma etale_iff : Etale f ↔ Flat f ∧ FormallyUnramified f ∧ LocallyFinitePresentation f := by
  constructor
  · exact fun h => ⟨h.smooth.flat, h.formallyUnramified, h.smooth.locallyFinitePresentation⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a.representable, fun _ _ _ _ _ sq _ x hx =>
      RingHom.Etale.iff_flat_and_formallyUnramified.mpr
        ⟨a.charts sq x hx, b.charts sq x hx, c.charts sq x hx⟩⟩

variable {A B : CommAlgCat.{0} k}

lemma isOpenMap_primeMap {φ : A ⟶ B} (flat : φ.hom.toRingHom.Flat)
    (fp : φ.hom.toRingHom.FinitePresentation) :
    IsOpenMap (primeMap φ) := by
  let := φ.hom.toRingHom.toAlgebra
  have : Module.Flat A B := flat
  have : Algebra.FinitePresentation A B := fp
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

lemma Locally.exists_flat_lift (h : Flat f) (hp : LocallyFinitePresentation f)
    {t : X.Pt} {y : Y A} {p : PrimeSpectrum A} (e : ptMap f t = point y p) :
    ∃ (B : _) (φ : A ⟶ B) (x : X B) (q : PrimeSpectrum B),
      f.app x = Y.map φ y ∧ primeMap φ q = p ∧ point x q = t ∧
      φ.hom.toRingHom.Flat ∧ φ.hom.toRingHom.FinitePresentation := by
  obtain ⟨s, a, b⟩ := (pb.isPullback f (ofPoint y)).exists_pt t ((ptSpec A).symm p)
    (by rw [e, ptMap_ofPoint, Homeomorph.apply_symm_apply])
  have := h.representable (pb.isPullback f (ofPoint y))
  obtain ⟨B, z, hz, q, rfl⟩ := IsScheme.exists_chart s
  refine ⟨_, _, _, q, z.property, ?_, a, (h.pb_snd _).onCharts z hz,
    (hp.pb_snd _).onCharts z hz⟩
  exact (congrArg (ptSpec A) b).trans ((ptSpec A).apply_symm_apply p)

lemma Locally.isOpenMap (h : Flat f) (hp : LocallyFinitePresentation f) :
    IsOpenMap (ptMap f) := by
  intro S hS
  refine (pt_isOpen _).mpr fun A y => isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨t, ht, e⟩
  obtain ⟨B, φ, x, q, w, eq, rfl, a, b⟩ := h.exists_flat_lift hp e
  refine ⟨_, ?_, isOpenMap_primeMap a b _ (hS.preimage (continuous_point x)), q, ht, eq⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨_, hq, by rw [ptMap_point, w, point_map]⟩

lemma FpqcJoint.of_flat_lfp {ι : Type*} {Z : ι → Space k} {g : ∀ i, Z i ⟶ Y}
    (h : ∀ i, Flat (g i)) (hp : ∀ i, LocallyFinitePresentation (g i))
    (cover : ∀ t : Y.Pt, ∃ i, t ∈ Set.range (ptMap (g i))) :
    FpqcJoint g := by
  intro A y
  choose i t e using fun p => cover (point y p)
  choose B φ x q w hq _ a b using fun p => (h _).exists_flat_lift (hp _) (e p)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p => Set.range (primeMap (φ p)))
    (fun p => (isOpenMap_primeMap (a p) (b p)).isOpen_range)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, q p, hq p⟩)
  let c : FlatCover A := {
    I := s
    B := fun p => B p
    f := fun p => φ p
    flat := fun p => a p
    cover := fun p =>
      let ⟨r, hr, q, e⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
      ⟨⟨r, hr⟩, q, e⟩
  }
  exact ⟨c, fun p _ α => ⟨i p, (Z _).map α (x p), by rw [Y.map_comp, Space.Hom.naturality, w]⟩⟩

end OAI.NumberTheory.Langlands.AG
