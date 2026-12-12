module

public import OAI.NumberTheory.Transcendence.Groups.Group.Model
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalSubgroups
import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Points on ℚ-algebras

Partly adapted from `OAI.NumberTheory.Transcendence.MumfordTate.J.Unique.Adelic` (`QSurjection` section
there, especially for continuity).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H J : QGrp}

abbrev ptsOn (G : QGrp) (R : Type) [CommRing R] [Algebra ℚ R] :=
  G.rational.modelSubgroup R

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

abbrev post (G : QGrp) (r : R →ₐ[ℚ] S) : G.ptsOn R →* G.ptsOn S :=
  G.rational.modelPost r

lemma post_injective (G : QGrp) (r : R →ₐ[ℚ] S) (hr : Function.Injective r) :
    Function.Injective (G.post r) := fun _ _ e =>
  Subtype.ext (Units.ext (Matrix.ext fun i j => hr
    (congrArg (fun x : G.ptsOn S => x.val.val i j) e)))

/-- Functoriality on R-points. -/
def Hom.onPts (f : G.Hom H) (R : Type) [CommRing R] [Algebra ℚ R] :
    G.ptsOn R →* H.ptsOn R :=
  f.regular_rep.mapModelSubgroup f.rationalOn_rep _ _ (fun g => (f g).property) R

lemma Hom.onPts_post (f : G.Hom H) (r : R →ₐ[ℚ] S) (x) :
    f.onPts S (G.post r x) = H.post r (f.onPts R x) :=
  Subtype.ext (f.regular_rep.evalModel_post f.rationalOn_rep G.rational r x)

lemma Hom.onPts_complex (f : G.Hom H) (x) :
    f.onPts ℂ (G.rational.modelOf x) = H.rational.modelOf (f x) :=
  Subtype.ext (f.regular_rep.evalModel_of f.rationalOn_rep G.rational x)

lemma onPts_id (x : G.ptsOn R) : G.id.onPts R x = x :=
  Subtype.ext (regular_subtype_val.evalModel_val rationalOn_val G.rational x)

lemma QSub.inc_onPts (P : G.QSub) (x) : (P.inc.onPts R x).val = x.val :=
  regular_subtype_val.evalModel_val rationalOn_val P.rational x

lemma Hom.onPts_comp (f : H.Hom J) (g : G.Hom H) (x : G.ptsOn R) :
    (f.comp g).onPts R x = f.onPts R (g.onPts R x) :=
  Subtype.ext (g.regular_rep.evalModel_comp g.rationalOn_rep G.rational
    (fun x => (g x).property) H.rational f.regular_rep f.rationalOn_rep
    (f.comp g).regular_rep (f.comp g).rationalOn_rep (fun _ => rfl) x).symm

section
variable [TopologicalSpace R] [IsTopologicalRing R]


private lemma cont_eval (t : modelCoords ℚ (G.sub : Set (GL G.n ℂ))) :
    Continuous (fun x : G.ptsOn R => modelPoints.eval (R := ℚ) (A := R) (s := (G.sub : Set (GL G.n ℂ))) x t) := by
  obtain ⟨P,rfl⟩ := modelCoords.surjective_subst ℚ _ t
  change Continuous (fun x : modelPoints ℚ (G.sub : Set (GL G.n ℂ)) R =>
    modelPoints.eval x (modelCoords.subst ℚ _ P))
  simp only [modelPoints.eval_subst]
  simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
  exact (MvPolynomial.map (algebraMap ℚ R) P).continuous_eval.comp
    (OAI.NumberTheory.Transcendence.MumfordTate.J.continuous_glEntries.comp continuous_subtype_val)

lemma Hom.continuous_onPts (f : G.Hom H) : Continuous (f.onPts R) := by
  refine Continuous.subtype_mk ((OAI.NumberTheory.Transcendence.MumfordTate.J.continuous_GL_iff _).mpr (fun i => ?_)) _
  change Continuous (fun x : G.ptsOn R =>
    glEntries (f.regular_rep.evalModel f.rationalOn_rep G.rational x) i)
  simp only [Regular.evalModel, glEntries_map]
  exact cont_eval (G.rational.modelCoordsEquiv.symm
    (glEntries (f.regular_rep.rcoordGL f.rationalOn_rep) i))

lemma Hom.isEmbedding_onPts (f : G.Hom H) (hf : Function.Injective f) :
    IsEmbedding (f.onPts R) := by
  obtain ⟨r,hr,-⟩ := f.toIm.inverse
    ⟨fun _ _ e => hf (congrArg f.im.inc.hom e), f.surj_toIm⟩
  have h : IsEmbedding (f.toIm.onPts R) := by
    refine .of_leftInverse ?_ r.continuous_onPts f.toIm.continuous_onPts
    intro x
    rw [← Hom.onPts_comp, show r.comp f.toIm = G.id from Hom.ext_fun hr, onPts_id]
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  have he : Subtype.val ∘ f.onPts R = Subtype.val ∘ f.toIm.onPts R := by
    ext1 x
    exact (congrArg Subtype.val (f.im.inc.onPts_comp f.toIm x)).trans
      (f.im.inc_onPts (f.toIm.onPts R x))
  rw [he]
  exact IsEmbedding.subtypeVal.comp h
