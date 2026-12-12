module

public import OAI.NumberTheory.EffectiveVojta.AffinePatchCover
public import OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

/-!
# Coordinate ring of an affine patch

Section pullback gives the scalar map on the coordinate ring. Substitution of the
coordinate sections identifies the relation ideal and expresses the complement
of the exceptional set as the basic open of the returned polynomial.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X : Scheme.{0}} {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)

/-- The ordinary sections giving the patch coordinates. -/
@[expose] def sections (i : Fin P.n) : Γ(X, P.U) :=
  (P.reg i).sectionOf

lemma corr_sections (i : Fin P.n) : Corr (P.z i) (P.sections i) :=
  (P.reg i).germOs_sectionOf

section
variable {U : X.Opens} (h : IsAffineOpen U) {n : ℕ} (a : Fin n → Γ(X, U))
  (ha : Function.Surjective (eval₂ (scalar π U) a))

/-- Start with ordinary sections instead. -/
@[expose] def ofSections : Patch π where
  U := U
  aff := h
  n := n
  z i := X.rawOf U (a i)
  reg i := (of_section (a i)).reg
  gen := (corr_gen π (fun i => of_section (a i))).mpr ha

lemma sections_ofSections : (ofSections h a ha).sections = a :=
  funext fun i => ((ofSections h a ha).corr_sections i).unique (of_section _)

end

/-- The usual map from a polynomial ring, substituting the sections. -/
@[expose] def substitution : MvPolynomial (Fin P.n) R →+* Γ(X, P.U) :=
  eval₂Hom (scalar π P.U) P.sections

lemma substitution_surjective : Function.Surjective P.substitution :=
  (corr_gen π P.corr_sections).mp P.gen

lemma corr_substitution (p : MvPolynomial (Fin P.n) R) :
    Corr (P.eval p) (P.substitution p) :=
  corr_poly π P.corr_sections p

lemma outside_eq {K : Type} [Field K] {f : X ⟶ Sp K}
    (Q : Patch f) (α : K) (p : Poly) :
    Q.outside α p = X.basicOpen (Q.substitution (p.val α Q.n)) := by
  let q := p.val α Q.n
  have h : X.RegOn Q.U (Q.eval q) := Q.chart.reg_eval q
  exact h.unitOpen_eq.trans <| congrArg X.basicOpen
    ((Q.corr_substitution q).unique h.germOs_sectionOf).symm

/-- The relation ideal. -/
@[expose] def ideal : Ideal (MvPolynomial (Fin P.n) R) :=
  RingHom.ker P.substitution

variable {F : Type} [CommRing F] [IsLocalRing F] [Algebra R F]

/-- Solutions of the relation ideal are exactly coordinates of points.

The generic-point argument adapts the proof of `solution_iff` from the
exponential periods formalization to the ordinary kernel and a local test ring.
-/
lemma ideal_le_ker_iff (v : Fin P.n → F) :
    P.ideal ≤ RingHom.ker (aeval v) ↔
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap R F) ∧ x.support ∈ P.U ∧ P.ev x = v := by
  constructor
  · intro h
    let g := P.substitution.liftOfSurjective P.substitution_surjective
      ⟨(aeval v).toRingHom, h⟩
    let x := P.aff.genericPt.map g
    have e p : eval₂ (π.pt x).toRingHom (P.ev x) p = aeval v p := by
      have reads : P.aff.genericPt.Reads (P.eval p) (P.substitution p) := by
        refine (P.aff.generic_reads _).congr fun y => ?_
        rw [X.rawOf_apply _ (P.aff.generic_mem y), P.corr_substitution]
      exact (P.chart.eval_ev x p).symm.trans <|
        (reads.map g).eval.trans (RingHom.liftOfSurjective_comp_apply ..)
    have base : (π.pt x).toRingHom = algebraMap R F :=
      RingHom.ext fun a => by simpa using e (C a)
    refine ⟨x, ?_, P.aff.generic_mem _, funext fun i => ?_⟩
    · rw [← base, Sp.pt_toRingHom]
    · simpa using e (MvPolynomial.X i)
  · rintro ⟨x, h, hx, rfl⟩ p hp
    have ker : P.substitution p = 0 := hp
    rw [RingHom.mem_ker, ← P.eval_ev h p, Scheme.pt.eval_def,
      ← P.corr_substitution p _ hx, ker, map_zero, map_zero]

end OAI.NumberTheory.EffectiveVojta.Patch
