module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Support
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Injectivity implies universal injectivity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Limits
open Scheme.pt

variable {X Y : Type} [Var X] [Var Y] {f : X → Y}

/-- Detect universal injectivity by density on the fiber product.

Adapted from `OAI.NumberTheory.Transcendence.Geo.An.SmoothUniversal`,
`iso_of_geom_bijective_proper` (modified here). -/
lemma Morph.universallyInjective (hf : Morph f) (hi : Function.Injective f) :
    UniversallyInjective hf.arrow.hom := by
  have inj : Function.Injective (hf.arrow.pt : (model X).ratPt → (model Y).ratPt) := by
    intro x y e
    obtain ⟨x,rfl⟩ := (points X).surjective x
    obtain ⟨y,rfl⟩ := (points X).surjective y
    rw [hf.arrow_points, hf.arrow_points] at e
    rw [hi ((points Y).injective e)]
  let a := hf.arrow.hom
  rw [UniversallyInjective.iff_diagonal, surjective_iff, ← Set.range_eq_univ]
  rw [← (pullback.diagonal a).isClosedMap.isClosed_range.closure_eq]
  refine (((pullback.fst a a ≫ (model X).π).denseRange_geom
    (Sp.pt (RingHom.id ℂ))).mono ?_).closure_eq
  rintro _ ⟨y,rfl⟩
  have e : (pullback.fst a a).pt y.1 = (pullback.snd a a).pt y.1 := by
    refine congrArg Subtype.val (@inj ⟨(pullback.fst a a).pt _,?_⟩ ⟨(pullback.snd a a).pt _,?_⟩ ?_)
    · rw [← pt_comp]; exact y.2
    · rw [← pt_comp, show pullback.snd a a ≫ _ = pullback.fst a a ≫ (model X).π by
        rw [← hf.arrow.over, pullback.condition_assoc]]
      exact y.2
    · apply Subtype.ext
      change a.pt ((pullback.fst a a).pt _) = a.pt ((pullback.snd a a).pt _)
      rw [← pt_comp, ← pt_comp, pullback.condition]
  have e' : (pullback.diagonal a).pt ((pullback.fst a a).pt y.1) = y.1 := by
    apply Scheme.pt.ext
    apply pullback.hom_ext <;> simp [hom_pt]
    exact congrArg Scheme.pt.hom e
  beta_reduce
  rw [← e', support_pt]
  exact mem_range_self _

end OAI.AlgebraicGeometry.ZilberPink.AG
