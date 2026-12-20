module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteDetect
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteMatrix

/-!
# Perfectness by fiberwise duality
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y : AGp (Sp k)} {s : k →+* R} {t : k →+* S}

open Function

private lemma matrix_unit {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι k)
    (inj : ∀ {L : Type} [Field L] (p : k →+* L),
      Injective (Q.map p).mulVec) :
    IsUnit Q := by
  rw [Matrix.isUnit_iff_isUnit_det, ← Ideal.span_singleton_eq_top]
  by_contra h
  obtain ⟨m,hm,hq⟩ := Ideal.exists_le_maximal _ h
  rw [Ideal.span_singleton_le_iff_mem] at hq
  let := Ideal.Quotient.field m
  let p := Ideal.Quotient.mk m
  have e := Matrix.mulVec_injective_iff_isUnit.mp (inj p)
  change IsUnit (p.mapMatrix Q) at e
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at e
  exact e.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr hq)

private lemma natural_vec {ι : Type} [Fintype ι] (b : Y.TanBasis ι)
    (Q : Matrix ι ι k) (φ : R →+* S) (h : φ.comp s = t) (v : Y.TanAt s) :
    (Q.map t).mulVec (b.coord t (Y.tanMapPt φ h v)) =
      φ ∘ (Q.map s).mulVec (b.coord s v) := by
  subst t
  rw [tanMapPt, b.coord_tanMap]
  exact (funext (φ.map_mulVec _ _)).symm

private def rebase {ι : Type} [Fintype ι] [DecidableEq ι] (b : Y.TanBasis ι)
    (Q : Matrix ι ι k) (unit : IsUnit Q) : Y.TanBasis ι where
  coord s := (b.coord s).trans <| LinearEquiv.ofBijective (Q.map s).mulVecLin
    ⟨Matrix.mulVec_injective_of_isUnit (unit.map s.mapMatrix),
      Matrix.mulVec_surjective_iff_isUnit.mpr (unit.map s.mapMatrix)⟩
  naturality := natural_vec b Q

lemma exists_lieNote [DualTheory] [IsLocallyNoetherian (Sp k)]
    (B : Biext X Y) (dual : DualPair X Y B.pic) (U : X.UVE)
    (b : Y.TanBasis (Fin U.n)) :
    Nonempty (LieNote B U) := by
  obtain ⟨n,Q,h⟩ := InkNote.exists_note B U b
  have unit : IsUnit Q := by
    apply matrix_unit
    intro L _ p
    apply (injective_iff_map_eq_zero (Q.map p).mulVecLin).mpr
    intro x hx
    obtain ⟨v,rfl⟩ := (b.coord p).surjective x
    change (Q.map p).mulVec (b.coord p v) = 0 at hx
    suffices v = 0 by rw [this, map_zero]
    apply n.right_zero dual
    intros
    rw [h, natural_vec, hx]
    simp
  exact ⟨⟨n,rebase b Q unit, h _⟩⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
