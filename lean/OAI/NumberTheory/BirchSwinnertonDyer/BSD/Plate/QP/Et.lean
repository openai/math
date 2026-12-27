module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.RET
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite étale covers, QP wrapper

Includes a criterion at the end using RET: étale plus finite topological cover
implies finite.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common
open scoped Analytic

namespace BSD.Plate.QP

variable {R S : Type} [CommRing R] [CommRing S]
variable {X Y Z W : QP R}

/-- Finite étale, not required to be surjective or of constant degree. -/
abbrev Hom.IsEtCover (f : X ⟶ Y) : Prop := f.hom.IsEtCover

namespace Hom.IsEtCover

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma toSch (hf : f.IsEtCover) : f.hom.IsEtCover := hf

lemma finite (hf : f.IsEtCover) : IsFinite f.hom.scheme.left := hf.toSch.finite

lemma etale (hf : f.IsEtCover) : Etale f.hom.scheme.left := hf.toSch.etale

lemma smooth (hf : f.IsEtCover) : Smooth f.hom.scheme.left :=
  have := hf.etale; inferInstance

lemma of_isIso (f : X ⟶ Y) [IsIso f] : f.IsEtCover :=
  Sch.NatHom.IsEtCover.of_isIso _

lemma id (X : QP R) : (𝟙 X : X ⟶ X).IsEtCover := .of_isIso _

lemma comp (hf : f.IsEtCover) (hg : g.IsEtCover) : (f ≫ g).IsEtCover :=
  hf.toSch.comp hg

lemma of_comp (hf : (f ≫ g).IsEtCover) (hg : g.IsEtCover) : f.IsEtCover :=
  Sch.NatHom.IsEtCover.of_comp hf hg

lemma bc (hf : f.IsEtCover) (a : R →+* S) : (f.bc a).IsEtCover :=
  hf.toSch.bc a

lemma of_bc {a : R →+* S} (hf : (f.bc a).IsEtCover) (ha : a.FaithfullyFlat) : f.IsEtCover :=
  ⟨Sch.descend_left @IsFinite ha _ hf.finite, Sch.descend_left @Etale ha _ hf.etale⟩

lemma prod (hf : f.IsEtCover) {g : W ⟶ Z} (hg : g.IsEtCover) : (f.prod g).IsEtCover :=
  ⟨f.prop_prod g @IsFinite hf.finite hg.finite, f.prop_prod g @Etale hf.etale hg.etale⟩

lemma fiberSmooth (hf : f.IsEtCover) (b : Z ⟶ Y) : FiberSmooth f b :=
  QP.fiberSmooth f b hf.smooth

lemma fiberSmooth' (hf : f.IsEtCover) (b : Z ⟶ Y) : FiberSmooth b f :=
  QP.fiberSmooth' b f hf.smooth

lemma pull (hf : f.IsEtCover) {b : Z ⟶ Y} {p : W ⟶ X} {q : W ⟶ Z}
    (h : PB p q f b) : q.IsEtCover :=
  hf.toSch.of_ptPullback h

lemma fiberFst (hf : f.IsEtCover) (b : Z ⟶ Y) : (QP.fiberFst (hf.fiberSmooth' b)).IsEtCover :=
  hf.pull (fiberSquare _).flip

lemma fiberSnd (hf : f.IsEtCover) (b : Z ⟶ Y) : (QP.fiberSnd (hf.fiberSmooth b)).IsEtCover :=
  hf.pull (fiberSquare _)

lemma top (hf : f.IsEtCover) (σ : R →+* ℂ) : IsFiniteCover (f.hom.app σ) :=
  hf.toSch.top σ

private lemma isoSquare {f' : W ⟶ Z} (e : X ≅ W) (d : Y ≅ Z)
    (he : f ≫ d.hom = e.hom ≫ f') (h : f'.IsEtCover) : f.IsEtCover :=
  .of_comp (he.symm ▸ ((of_isIso e.hom).comp h)) (of_isIso d.hom)

lemma piMap {I : Type} [Finite I] {A B : I → QP R} {u : ∀ i, A i ⟶ B i}
    (hu : ∀ i, (u i).IsEtCover) : (QP.piMap u).IsEtCover := by
  let P (I : Type) := ∀ [Finite I] {A B : I → QP R} {u : ∀ i, A i ⟶ B i},
    (∀ i, (u i).IsEtCover) → (QP.piMap u).IsEtCover
  refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ I hu
  · intro I J e ih _ A B u hu
    have := Finite.of_equiv _ e.symm
    apply isoSquare (W := pi (A ∘ e)) (Z := pi (B ∘ e))
      (isoMk (GeoOps.piReindex _ e)) (isoMk (GeoOps.piReindex _ e))
      _ (ih (u := fun i => u (e i)) (fun i => hu _))
    rfl
  · intro _ A B u hu
    exact isoSquare (isoMk (GeoOps.piEmpty _)) (isoMk (GeoOps.piEmpty _))
      (Subsingleton.elim ..) (id (trivial R))
  · intro I _ ih _ A B u hu
    exact isoSquare (isoMk (GeoOps.piOption _)) (isoMk (GeoOps.piOption _))
      (by rfl) ((hu none).prod (ih (u := fun i => u (some i)) (fun i => hu _)))


end Hom.IsEtCover

variable {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

lemma PB.top (h : PB p q f g) (σ : R →+* ℂ) :
    TopPB (p.hom.app σ) (q.hom.app σ) (f.hom.app σ) (g.hom.app σ) where
  continuous_fst := p.hom.continuous_app σ
  continuous_snd := q.hom.continuous_app σ
  continuous_right := f.hom.continuous_app σ
  continuous_bottom := g.hom.continuous_app σ
  w x := congrArg (fun t => t.app σ x) h.w
  exists_lift := h.lift
  ext := h.ext
  continuous ha hb := h.continuous_iff.mpr ⟨ha,hb⟩


variable {k : Type} [Field k]

lemma complex_ext {X Y : QP k} {f g : X ⟶ Y} {σ : k →+* ℂ}
    (h : ∀ x, f.hom.app σ x = g.hom.app σ x) : f = g :=
  hom_ext (Sch.hom_ext_complex h)

section

variable {X Y Z W : QP k} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {σ : k →+* ℂ}

lemma Hom.IsEtCover.isIso (hf : f.IsEtCover) (h : Function.Bijective (f.hom.app σ)) : IsIso f :=
  have := hf.etale
  (isIso_iff f).mpr (f.hom.isIso_of_etale_bijective h)

/-- To check a square of finite covers is Cartesian suffices to compare on complex points. -/
lemma PB.of_bijOn (hf : f.IsEtCover) (hq : q.IsEtCover)
    (h : ∀ y, Set.BijOn (p.hom.app σ) (q.hom.app σ ⁻¹' {y})
      (f.hom.app σ ⁻¹' {g.hom.app σ y})) :
    PB p q f g := by
  have e : p ≫ f = q ≫ g :=
    complex_ext (σ := σ) fun x => (h _).1 (show x ∈ _ from rfl)
  let r := fiberLift (hf.fiberSmooth g) p q e
  have hr : r.IsEtCover := .of_comp (by exact hq) (hf.fiberSnd g)
  have : IsIso r := hr.isIso (σ := σ) (by
    constructor
    · intro a b hab
      obtain ⟨e1,e2⟩ := Prod.mk.inj (congrArg (fun x => x.1) hab)
      exact (h _).2.1 (show a ∈ _ from e2) (show b ∈ _ from rfl) e1
    · rintro ⟨⟨x,y⟩,e⟩
      obtain ⟨a,e2,e1⟩ := (h y).2.2 (show x ∈ _ from e)
      exact ⟨a, Subtype.ext (Prod.ext e1 e2)⟩)
  refine Sch.PtPullback.of <| (fiberSquare (hf.fiberSmooth g)).pb.of_iso
    (asIso r.hom).symm (.refl _) (.refl _) (.refl _) ?_ ?_ rfl rfl
  all_goals
    apply (cancel_epi (asIso r.hom).hom).mp
    rw [Iso.symm_hom, Iso.hom_inv_id_assoc]
    rfl

lemma PB.of_top (hf : f.IsEtCover) (hq : q.IsEtCover)
    (h : TopPB (p.hom.app σ) (q.hom.app σ) (f.hom.app σ) (g.hom.app σ)) :
    PB p q f g := .of_bijOn hf hq h.bijOn

end


namespace Hom.IsEtCover

private lemma crit0 [IsAlgClosed k] {X Y : QP k} {f : X ⟶ Y} (hf : Etale f.hom.scheme.left)
    {σ : k →+* ℂ} (h : IsFiniteCover (f.hom.app σ)) :
    f.IsEtCover := by
  obtain ⟨Z,g,hg,e,eq⟩ := Y.space.exists_etCover σ _ h
  obtain ⟨u,hu,eu⟩ := hg.full σ f.hom e.symm e.symm.continuous (by
    intro x
    rw [← eq, Function.comp_apply, e.apply_symm_apply])
  have := hg.etale
  have : LocallyOfFiniteType Z.scheme.hom := by rw [← Over.w g.scheme]; infer_instance
  have : Etale (u.scheme.left ≫ g.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, hu]
    exact hf
  have : Etale u.scheme.left := Etale.of_comp _ g.scheme.left
  have : IsIso u := u.isIso_of_etale_bijective (eu.symm ▸ e.symm.bijective)
  change f.hom.IsEtCover
  rw [← hu]
  exact .comp (.of_isIso _) hg


lemma of_etale_top {X Y : QP k} {f : X ⟶ Y} (hf : Etale f.hom.scheme.left)
    {σ : k →+* ℂ} (h : IsFiniteCover (f.hom.app σ)) :
    f.IsEtCover :=
  .of_bc (crit0 (f.prop_bc @Etale hf σ) (σ := RingHom.id ℂ) h) (ff_field σ)

end Hom.IsEtCover

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
