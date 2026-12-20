module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Image
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Relative models

Extend an integral regular variety over a qc flat mono to a smooth
projective total space.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

variable {k : Type} [Field k] {X B S Z : Scheme.{0}}

/-- Projective closure along a flat mono. -/
public lemma projective_closure [IsIntegral X] (u : S ⟶ B) [Mono u] [Flat u]
    [QuasiCompact u] (f : X ⟶ S) [IsProjective f] :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ B) (j : X ⟶ Z), IsIntegral Z ∧ IsProjective q ∧
      IsPullback j f q u := by
  obtain ⟨ι, _, g, h⟩ := IsProjective.embedding (f := f)
  let P := B ⨯ PSpace ι
  let b : X ⟶ P := prod.lift (f ≫ u) g
  let a : P ⟶ B := prod.fst
  have e : b ≫ a = f ≫ u := prod.lift_fst ..
  have := IsProjective.isProper f
  have : QuasiCompact (b ≫ a) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp b a
  refine ⟨_, b.imageι ≫ a, b.toImage, integral_image b, ?_,
    b.isPullback_toImage_of_lift_closed _ _ _ e ?_⟩
  · have := IsProjective.of_isClosedImmersion b.imageι
    infer_instance
  · exact IsClosedImmersion.of_comp_sep _
      (prod.lift (pullback.snd a u) (pullback.fst a u ≫ prod.snd)) _ _
      (prod.lift_fst ..)
      (by simpa [b, pullback.lift_fst_assoc, pullback.lift_snd, prod.lift_snd] using h)

variable [Available] [PerfectField k] (pos : 0 < ringChar k)
include pos

public lemma relative_modification
    (s : B ⟶ Sp k) [IsProjective s]
    {u : S ⟶ B} [Flat u] [Mono u]
    {f : X ⟶ S}
    {q : Z ⟶ B} [IsIntegral Z] [IsProjective q]
    {j : X ⟶ Z} (sq : IsPullback j f q u)
    (reg : ∀ x, IsRegularLocalRing (X.Os x)) :
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Z) (i : X ⟶ Y), IsIntegral Y ∧ IsProjective g ∧
      Smooth ((g ≫ q) ≫ s) ∧ IsPullback i f (g ≫ q) u ∧ i ≫ g = j := by
  have : Flat j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Mono j := sq.mono_fst_of_mono inferInstance
  obtain ⟨Y, g, i, hi, hp, hs, sq'⟩ := preserving pos (q ≫ s) j reg
  refine ⟨Y, g, i, hi, hp, (Category.assoc g q s).symm ▸ hs, ?_,
    sq'.w.trans (Category.id_comp _)⟩
  simpa using sq'.paste_vert sq

public lemma relative_model
    (s : B ⟶ Sp k) [IsProjective s]
    (u : S ⟶ B) [Flat u] [Mono u] [QuasiCompact u]
    [IsIntegral X] (f : X ⟶ S) [IsProjective f]
    (reg : ∀ x, IsRegularLocalRing (X.Os x)) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ B) (i : X ⟶ Y), IsIntegral Y ∧ IsProjective p ∧
      Smooth (p ≫ s) ∧ IsPullback i f p u := by
  obtain ⟨Z, q, j, _, _, sq⟩ := projective_closure u f
  obtain ⟨Y, g, i, hi, _, hs, pb, -⟩ := relative_modification pos s sq reg
  exact ⟨Y, g ≫ q, i, hi, by infer_instance, hs, pb⟩

/-- Smooth projective model, relative to a projective base. -/
public lemma smooth_model {K : Type} [Field K]
    (s : B ⟶ Sp k) [IsProjective s]
    (η : Sp K ⟶ B) [Flat η] [Mono η]
    [IsIntegral X] (f : X ⟶ Sp K) [IsProjective f] [Smooth f] :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ B) (i : X ⟶ Y), IsIntegral Y ∧ IsProjective p ∧
      Smooth (p ≫ s) ∧ IsPullback i f p η :=
  relative_model pos s η f f.isRegularLocalRing

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
