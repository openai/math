module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.ECoord
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Flat cut coordinates -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme Hom

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

private lemma fflat {R T : Type} [CommRing R] [CommRing T] [IsNoetherianRing R] [IsLocalRing T]
    (f : R →+* T) (h : f.EssFiniteType) (g : f.FormallySmooth) : f.Flat := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R T := h
  have : Algebra.FormallySmooth R T := g
  exact Algebra.FormallySmooth.flat_of_local R T

lemma coordFlat {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    {f : X ⟶ Sp R} {x : X} {ι : Type} {t : ι → X.Os x} (h : f.Coord x t) :
    ((Ideal.Quotient.mk (Ideal.span (Set.range t))).comp (aloc f x)).Flat := by
  let I := Ideal.span (Set.range t)
  rw [show aloc f x = (f.pt (X.ptOs x)).toRingHom from RingHom.ext
    (fun a => f.spCoord_apply a x)]
  cases subsingleton_or_nontrivial (X.Os x ⧸ I)
  · let g := (Ideal.Quotient.mk I).comp (f.pt (X.ptOs x)).toRingHom
    let := g.toAlgebra
    exact inferInstanceAs (Module.Flat R (X.Os x ⧸ I))
  · change ((Ideal.Quotient.mk I).comp _).Flat
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have := IsLocalRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    exact fflat _ (h.fpAt.essFiniteType_affine.comp
      (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).essFiniteType)
      ((Sp.coord_iff.mp h).2.formallySmooth_quotient Ideal.Quotient.mk_surjective
        (Ideal.mk_ker ..))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
