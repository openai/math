module
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-! Packaged setup for regularity. -/

public section

open _root_.AlgebraicGeometry CategoryTheory
namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {L K : X.Line}
  {A : Type} [CommRing A] [IsNoetherianRing A]

/-- Ample and proper over some noetherian affine. -/
structure Polarized (L : X.Line) : Prop where
  ample : L.IsAmple
  proper : ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A)
    (f : X ⟶ Sp A), IsProper f

lemma IsAmple.polarized (h : L.IsAmple) (f : X ⟶ Sp A) [IsProper f] :
    L.Polarized := ⟨h, _, inferInstance, inferInstance, f, inferInstance⟩

lemma IsVeryAmple.polarized {f : X ⟶ Sp A} [IsProper f] (h : L.IsVeryAmple f) :
    L.Polarized := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  exact h.isAmple.polarized f

lemma Polarized.noetherian (h : L.Polarized) : AlgebraicGeometry.IsNoetherian X := by
  obtain ⟨_,_,_,f,_⟩ := h.proper
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨⟩

lemma Polarized.pull (h : L.Polarized) (g : Y ⟶ X) [IsFinite g] :
    (g.lineMap L).Polarized := by
  obtain ⟨_,_,_,f,_⟩ := h.proper
  exact (h.ample.pull_affine g).polarized (g ≫ f)

end OAI.NumberTheory.Transcendence.LineBundle
