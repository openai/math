module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.ReducedImage
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Image
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Cart
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import all Mathlib.AlgebraicGeometry.Group.Smooth

/-!
# Every proper geometrically connected commutative group is projective
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open AGp

variable {k : Type} [Field k] (D : AGp (Sp k))
  [IsProper D.alg.π] [GeometricallyConnected D.alg.π]

lemma target {Q : AGp (Sp k)} {K : Type} [Field K] [IsAlgClosed K] (i : Sp K ⟶ Sp k)
    (f : D ⟶ Q) [Surjective f.alg.hom]
    (h : IsReduced (Q.baseChange i).alg.X) : Q.AbVar := by
  let c := (D.cart i).alg
  let d := (Q.cart i).alg
  have : ConnectedSpace (D.baseChange i).alg.X :=
    GeometricallyConnected.geometrically_connectedSpace i _ _ c.pb
  have : Surjective (c.liftMap d f.alg).hom :=
    MorphismProperty.of_isPullback (c.comm_liftMap d _).pb inferInstance
  have hconn := (c.liftMap d f.alg).hom.surjective.connectedSpace
    (c.liftMap d f.alg).hom.continuous
  let : GrpObj (Over.mk (Q.baseChange i).alg.π) := (Q.baseChange i).overGrp
  have hg : Q.Good := (Q.cart i).desc_good
    ⟨smooth_of_grpObj_of_isAlgClosed _,
     (Scheme.Hom.geometricallyConnected_iff_of_algClosed _).mpr hconn⟩
  have : IsProper (f.alg.hom ≫ Q.alg.π) := by rw [f.alg.over]; infer_instance
  have := UniversallyClosed.of_comp_surjective f.alg.hom Q.alg.π
  exact Q.abVar_iff_of_field.mpr ⟨{}, hg.geomIntegral⟩

-- As in Frob.Relative.
lemma univInj {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : UniversallyInjective (f ≫ g)) : UniversallyInjective f := by
  apply ((tfae_universallyInjective f).out 1 2).mpr
  intro K _ a b e
  have hi := ((tfae_universallyInjective (f ≫ g)).out 1 2).mp h
  exact hi K
    ((Category.assoc ..).symm.trans ((congrArg (· ≫ g) e).trans (Category.assoc ..)))

lemma quotient_pos (p : ℕ) [Fact p.Prime] [CharP k p]
    {K : Type} [Field K] [IsAlgClosed K] [CharP K p] (i : Sp K ⟶ Sp k) :
    ∃ (Q : AGp (Sp k)) (f : D ⟶ Q), Q.AbVar ∧ Isogeny f ∧ UniversallyInjective f.alg.hom := by
  let h := Scheme.natCast_zero_Sp p (CharP.cast_eq_zero k p)
  obtain ⟨n,hn⟩ := reduced_image p (D.cart i).alg h
  let e := D.cart ((Sp k).iterateFrobenius p h n)
  obtain ⟨Q,f,j,hfj,hf,hj⟩ := e.fr.factor_image
  have eq : f.alg.hom ≫ j.alg.hom = e.fr.alg.hom := by rw [← hfj, comp_alg]; rfl
  have : IsFinite (f.alg.hom ≫ j.alg.hom) := by rw [eq]; infer_instance
  have := IsFinite.of_comp f.alg.hom j.alg.hom
  have hs : Surjective f.alg.hom :=
    ⟨fun y => f.alg.hom.isClosedMap.isClosed_range.closure_subset (f.alg.hom.denseRange y)⟩
  have hQ := target D i f (hn e.alg f.alg j.alg (eq.trans e.fr_alg) (Q.cart i).alg)
  exact ⟨Q, f, hQ, ⟨this, hQ.flat_surj f hs, hs⟩, univInj _ j.alg.hom
    (by rw [eq]; infer_instance)⟩

/-- A finite radicial quotient which is an abelian variety. -/
public theorem exists_av_quotient :
    ∃ (Q : AGp (Sp k)) (f : D ⟶ Q), Q.AbVar ∧ Isogeny f ∧ UniversallyInjective f.alg.hom := by
  obtain ⟨p,h⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp|rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact quotient_pos D p (Sp.map (algebraMap k (AlgebraicClosure k)))
  · have := CharP.charP_to_charZero k
    have hg : D.Good := ⟨D.cartier, inferInstance⟩
    exact ⟨D, 𝟙 D, D.abVar_iff_of_field.mpr ⟨inferInstance, hg.geomIntegral⟩,
      Isogeny.of_isIso _, by rw [id_alg]; infer_instance⟩

public theorem proper_projective : IsProjective D.alg.π := by
  obtain ⟨Q,f,hQ,hf,_⟩ := exists_av_quotient D
  have := hf.finite
  have := hQ.projective
  obtain ⟨L,hL⟩ := IsProjective.exists_isAmple Q.alg.π
  exact (hL.pull_affine f.alg.hom).isProjective _

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
