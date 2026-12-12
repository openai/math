import OAI.Geometry.ExoticSphere.Annulus.MixedEvaluation
import OAI.Geometry.Skein.SolidTorus.OrientedCores

/-!
The evaluation of a straight coil agrees with that of parallel cores placed at arbitrary ordered
heights.
-/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open ExoticSphere.AnnularWords EnhancedSewing Skein ExoticSphere.Holonomy
  ExoticSphere.Pages.PlanarCurves TangleCategory ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases

private local instance : T2Space annulusInterior.X := annulusInterior.hausdorff

open TorusSlopes
private local instance : T2Space (smoothCircle.prod R).X := inferInstanceAs (T2Space (Circle × ℝ))
open TopologicalSpace
private local instance : SecondCountableTopology (smoothCircle.prod R).X :=
  inferInstanceAs (SecondCountableTopology (Circle × ℝ))

private abbrev infiniteAnnulus : Manifold.Collars.OrientedManifold 2 :=
  ⟨smoothCircle.prod R, Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
      Manifold.Orientation.realOrientation⟩

/-- Tilt to make projection injective. -/
private def shearedCylinder :
    Manifold.Collars.OrientedEmbedding annulusInterior infiniteAnnulus.cylinder.inside where
  f p := ((p.1.1, p.2.val + p.1.2.val), p.2)
  inj := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨⟨a, b⟩, d⟩ h
    obtain ⟨h0, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj h0
    cases (Subtype.ext (add_left_cancel h1) : y = b)
    rfl
  preservesOrientation := by
    rw [Manifold.Collars.cylinder_orientation, models.annulus_dir,
        Manifold.Collars.cylinder_orientation]
    refine Manifold.Orientation.positive_of ?_
    rintro ⟨⟨x, y⟩, z⟩
    have s : SmoothAt ((smoothCircle.prod openBand).prod openBand) R
        (fun p => p.2.val + p.1.2.val) ((x, y), z) :=
      ((localDiffeoAt_band z).smoothAt.comp smoothAt_snd).add ((localDiffeoAt_band y).smoothAt.comp smoothAt_fst.snd)
    exact Manifold.Orientation.positiveAt_skew_left (smoothAt_fst.fst.pair s)
      (((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod
        (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real_add z.val))).pointwise _)
      ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.bandOrientation).pointwise _)

private lemma shearedCylinder_d (p : annulusInterior.X) (v) :
    (derivAt annulusInterior.toOpenManifold infiniteAnnulus.cylinder.inside.toOpenManifold
        shearedCylinder.f p v).2 = v.2 := by
  have s : SmoothAt (ExoticSphere.AnnularWords.annulusModel.prod openBand)
      ((smoothCircle.prod R).prod openBand) shearedCylinder.f p := (placeHere shearedCylinder p).smoothAt
  have eq := smoothAt_snd.d_comp s
  rw [show Prod.snd ∘ shearedCylinder.f = Prod.snd from rfl, d_snd, d_snd] at eq
  exact DFunLike.congr_fun eq.symm v

lemma wr_rows (g : FramedDiagrams) {x : Signs} {s f} (h : ParallelCircles x s f)
    (e : cohomologyClass _ f = 0) :
    g.writhe annulusInterior (ColoredLink.blueLink f (rows_regular h)) = 0 := by
  let m := ColoredLink.blueLink f (rows_regular h)
  have s0 : (m.place shearedCylinder).s = shearedCylinder.f '' {p | ∃ i z, p = ((z,0),s i)} := by
    rw [ColoredLink.place_s, ColoredLink.blueLink_s, h.axis]
    rfl
  have w : m.charge = 0 := (ColoredLink.charge_blueLink ..).trans e
  rw [← g.writhe_place shearedCylinder w]
  apply g.writhe_graph
  · rw [ColoredLink.charge_place, w, map_zero]
  · rw [s0]
    rintro _ ⟨_, ⟨i, z, rfl⟩, rfl⟩ _ ⟨_, ⟨j, y, rfl⟩, rfl⟩ h
    refine Prod.ext h ?_
    exact Subtype.ext (add_right_cancel (Prod.mk.inj h).2)

  · rw [s0]
    rintro _ ⟨_, ⟨i, z, rfl⟩, rfl⟩
    have r : (m.place shearedCylinder).red = 0 := pushesFrame_zero _
    rw [r, add_zero]
    obtain ⟨v, k⟩ := (placeHere shearedCylinder ((z, 0), s i)).bij.2 (0, (1 : ℝ))
    rw [← k]
    change pullFrame _ shearedCylinder.f (pushFrame shearedCylinder f) _ v 0 ≠ _
    rw [(PushesFrame.canonical ..).back', (h.form i z v).1,
      ← shearedCylinder_d ((z, 0), s i), k]
    exact one_ne_zero

variable {F : TangleOperad} {h : PhaseMode}

lemma rows_eval_place (g : MixedEvaluation F) {M : Manifold.Collars.CollaredPiece 2}
    (p : Manifold.Collars.OrientedEmbedding annulusInterior M.inside)
    {x : Signs} {s f} (r : ParallelCircles x s f)
    (y : EnhancedSewing.PhasedTangle (nil h M)) (c : PushesFrame p f y.tangle.w)
    {a} (hax : Parallel ExoticSphere.VertexCharge.orientedOpenDisk x.n a)
    (k : pushCharge p (chargeIso.symm x.weight) = 0 → x.weight = 0) :
    F.objectOfBasedTangle y ∈ g.normalizedValues (TangleOperad.Color.empty h M)
      (pushCharge p (chargeIso.symm x.weight))
      ((a.place cylinderEquiv).place p) 0 := by
  let u := pushCharge p (chargeIso.symm x.weight)
  have wy : (decoratedTangle y).wt = u := by
    have e : cohomologyClass _ f = chargeIso.symm x.weight :=
      chargeIso.eq_symm_apply.mpr (rows_charge r)
    exact (c.cohomologyClass_eq (rows_regular r)).trans (congrArg (pushCharge p) e)

  obtain ⟨b, bx, bf⟩ := parallel_rows r
  rw [g.move _ _ (((hax.move bx preconnected_disc).place cylinderEquiv).place p)]
  have fit : ((b.place cylinderEquiv).place p).CompatibleFrame y.tangle.w := c.eq.symm ▸ bf.place p
  have j := g.normalizedValues_actual (TangleOperad.Color.empty h M) (decoratedTangle y) rfl fit
  rw [wy] at j
  by_cases w : u = 0
  · have e : cohomologyClass _ f = 0 :=
      chargeIso.injective ((rows_charge r).trans ((k w).trans (map_zero chargeIso).symm))
    let m := ColoredLink.blueLink f (rows_regular r)
    have ay (t) : ColoredLink.blueLink y.tangle.w t = m.place p :=
      ColoredLink.ext c.eq (pushesFrame_zero _).symm
    change F.objectOfBasedTangle y ∈ g.normalizedValues (TangleOperad.Color.empty h M) u _
      (-g.writhe _ (ColoredLink.blueLink y.tangle.w _)) at j
    rw [ay, g.writhe_place p ((ColoredLink.charge_blueLink ..).trans e),
      wr_rows _ r e, neg_zero] at j
    exact j
  rw [g.normalizedValues_const w]
  exact g.normalizedValues_val j

lemma rows_eval (g : MixedEvaluation F) {x : Signs} {s} {y : EnhancedSewing.PhasedTangle
      (nil h annulusSlab)}
    (r : ParallelCircles x s y.tangle.w) {a} (hax : Parallel ExoticSphere.VertexCharge.orientedOpenDisk x.n
        a) :
    F.objectOfBasedTangle y ∈ g.normalizedValues (TangleOperad.Color.empty h annulusSlab)
      (chargeIso.symm x.weight)
      (a.place cylinderEquiv) 0 := by
  let p := Manifold.Collars.OrientedEmbedding.refl annulusInterior
  have c : PushesFrame p y.tangle.w y.tangle.w :=
    ⟨by
      change pullFrame _ id _ = _
      funext z
      rw [pullFrame_eq, d_id]
      rfl, fun z n => (n ⟨z, rfl⟩).elim⟩
  have e : pushCharge p (chargeIso.symm x.weight) = _ := Topology.HermitianLine.Hc.push_id _
  have k := rows_eval_place g p r y c hax
  erw [e, Ribbon.place_refl] at k
  apply k
  simp

lemma coil_eval (g : MixedEvaluation F)
    {c : WordRealization h models.annulus} (hc : HasStraightRows models c)
    (x : Word h) {a} (hax : Parallel ExoticSphere.VertexCharge.orientedOpenDisk x.n a) :
    F.objectOfBasedTangle (c.obj x) ∈ g.normalizedValues (TangleOperad.Color.empty h annulusSlab)
      (chargeIso.symm x.weight)
      (a.place cylinderEquiv) 0 := by
  obtain ⟨_, r⟩ := (straight_iff _).mp hc x
  exact rows_eval g r hax

theorem along_eval (g : MixedEvaluation F) (z : AnnulusInTorus models) (R : PhasedCategories)
    {c : WordRealization h models.annulus} (hc : HasStraightRows models c)
    (x : Word h) (s : OrderedSlopes) (hs : StraightStack s)
    (hn : s.framedSlopes.length = x.n) :
    F.objectOfBasedTangle ((onTorus z R c).obj x) ∈ g.normalizedValues
      (TangleOperad.Color.empty h models.torus.cylinder)
      (ExoticSphere.VertexCharge.torusBandChargeClass.symm (x.weight, 0)) s.link 0 := by
  let p := R.emptyBoundaryOps.one h _ _ z.strip
  have e : (onTorus z R c).obj x = p.obj (c.obj x) := by
    by_cases e : x.n = 0
    · simp only [WordRealization.obj, e, ite_true]; exact (R.emptyBoundaryOps.unary_empty ..).symm
    simp only [WordRealization.obj, onTorus, e, ite_false]
    rfl
  rw [e]
  obtain ⟨j, r⟩ := (straight_iff _).mp hc x
  obtain ⟨a, k, -⟩ := parallel_rows r
  have carried : PushesFrame z.strip (c.obj x).tangle.w (p.obj (c.obj x)).tangle.w := by
    obtain ⟨e, d⟩ := R.emptyBoundaryOps.unary_supported h _ _ z.strip
    let w := c.obj x
    have t : PushesFrame p.embedding w.tangle.w (p.obj w).tangle.w :=
      ⟨p.underlying.inner w.tangle, fun _ h => not_not.mp fun t => h (d.1 w.tangle t)⟩
    change p.embedding = _ at e
    rw [e] at t
    exact t

  have ch : pushCharge z.strip (chargeIso.symm x.weight) =
      ExoticSphere.VertexCharge.torusBandChargeClass.symm (x.weight, 0) := stripe_charge _ _
  rw [← ch]
  rw [← g.move _ _ (diskEmbedding_slide z s hs (hn.symm ▸ k))]
  apply rows_eval_place g _ r _ carried k
  rw [ch]
  intro h
  have e : (x.weight, (0 : ℤ)) = 0 :=
    ExoticSphere.VertexCharge.torusBandChargeClass.symm.injective (by rw [map_zero, h])
  exact congrArg Prod.fst e

end

end OAI.Geometry.Skein.SolidTorus
