module

public import OAI.NumberTheory.EffectiveVojta.HeightPresentation
import OAI.NumberTheory.Vojta.Comparison.GeneralType
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Availability of presentations

* Along an isomorphism of lines, transport preserving literally the same
  generating data.
* A presentation always exists on a projective scheme.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

namespace OAI.NumberTheory.EffectiveVojta.Presentation

variable {Y : Scheme.{0}} {L L' : Y.Modules}

theorem rebase_lemma (P : Presentation L) (e : L ≅ L') :
    Nonempty (tensor L' P.neg.L ≅ P.pos.L) := by
  -- Transport the tensor factor along the line bundle isomorphism.
  let F := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
  let i : presheaf L' ≅ presheaf L :=
    (Scheme.Modules.toPresheafOfModules Y).mapIso e.symm
  open MonoidalCategory in
  exact ⟨F.mapIso (i ⊗ᵢ Iso.refl _) ≪≫ P.presents.some⟩

/-- Transport along a bundle isomorphism, preserving all other data. -/
@[expose] def rebase (P : Presentation L) (e : L ≅ L') : Presentation L' where
  pos := P.pos
  neg := P.neg
  presents := rebase_lemma P e

/-- Present instead the identity pullback (for direct projective input). -/
@[expose] def identity (P : Presentation L) : Presentation (pb (𝟙 Y) L) :=
  P.rebase ((Scheme.Modules.pullbackId Y).app L).symm

private theorem of_global [CompactSpace Y] {M : Y.Line} (h : M.GloballyGenerated) :
    ∃ G : Generator Y, OAI.NumberTheory.Vojta.Comparison.Represents M G.L := by
  obtain ⟨ι, _, v, hv⟩ := h.exists_generates
  let e := Iso.refl (sheaf M)
  choose s hs using fun i => lift_global e (hv.reg i)
  let := Fintype.ofFinite ι
  let f := Fintype.equivFin ι
  refine ⟨⟨_, (represents_sheaf M).line, _, s ∘ f.symm, ?_⟩, represents_sheaf M⟩
  intro y
  obtain ⟨i, hi⟩ := hv.exists_isUnit y
  refine ⟨f i, ?_⟩
  rw [Function.comp_apply, f.symm_apply_apply, raw_generates e (s i) y trivial, hs]
  exact hi

/-- Existence on a projective scheme. -/
theorem nonempty {R : Type} [CommRing R] {ρ : Y ⟶ sp R}
    (proj : Projective ρ) (line : IsLine L) :
    Nonempty (Presentation L) := by
  -- Use powers of an ample line bundle.
  have : IsProjective ρ := (projective_iff _).mp proj
  obtain ⟨M, hM⟩ := isLine_iff_exists_representation.mp line
  obtain ⟨N, hN⟩ := IsProjective.exists_isAmple ρ
  have := hN.compactSpace
  obtain ⟨n, g, g'⟩ := ((hN.eventually_globallyGenerated_mul M).and
    hN.eventually_globallyGenerated).exists
  rw [mul_comm] at g
  obtain ⟨G, ⟨i⟩⟩ := of_global g
  obtain ⟨H, h⟩ := of_global g'
  obtain ⟨j⟩ := hM.mul h
  exact ⟨⟨G, H, ⟨j ≪≫ i.symm⟩⟩⟩

end OAI.NumberTheory.EffectiveVojta.Presentation
