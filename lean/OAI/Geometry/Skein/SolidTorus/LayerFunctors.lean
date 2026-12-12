import OAI.Geometry.ExoticSphere.Annulus.FrameRotation
import OAI.Geometry.Skein.SolidTorus.CableBounds
import OAI.Geometry.Skein.SolidTorus.ParallelPowers
import OAI.Geometry.Skein.SolidTorus.TwistedTriangles
import OAI.Geometry.Skein.SolidTorus.WeightGeneration

/-!
Adjoining a framed slope in a concentric collar gives the layer functors used for the solid torus.
-/

namespace OAI.Geometry.Skein.SolidTorus.AnnularOperations

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes ExoticSphere.Charge.Collar
open PhasedTangle hiding Fiber LocalPhases
open ExoticSphere.Annulus.MixedDiagrams
open ParallelReduction hiding SlopePair triple
open EnhancedSewing ExoticSphere.AnnularWords ExoticSphere.Annulus.SimpleObjects
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace Collar
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc TangleCategory CylinderReparam
  ExoticSphere.Annulus.BandDuality

abbrev annularEmbedding : Manifold.Collars.OrientedEmbedding thickenedTorus AnnularDomain.inside :=
  radial.comp cylinderEquiv

abbrev low := stripEmbedding models.torus OrderedPair.half.l

abbrev high := stripEmbedding models.torus OrderedPair.half.r

def damp :
    Manifold.Collars.OrientedEmbedding ExoticSphere.VertexCharge.diskBundle
      ExoticSphere.VertexCharge.diskBundle where
  f := Prod.map id (fun q =>
    ⟨(1/2 : ℝ) • q.val, by
      change ‖(1/2 : ℝ) • q.val‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [show ‖q.val‖ < 1 from q.prop]⟩)
  preservesOrientation :=
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod (ExoticSphere.VertexCharge.positive_disk.of_comp_left Subtype.val_injective
      (ExoticSphere.VertexCharge.positive_disk.comp (Manifold.Orientation.positive_complex_mul
        (show ((1/2:ℝ):ℂ) ≠ 0 by norm_num))))
  inj := injective_id.prodMap (fun _ _ h => Subtype.ext (smul_right_injective ℂ
    (show (1/2:ℝ) ≠ 0 by norm_num) (congrArg Subtype.val h)))

def inner : Manifold.Collars.OrientedEmbedding AnnularDomain.inside AnnularDomain.inside :=
  inverseCylinderEquiv.comp (damp.comp cylinderEquiv)

def outer : Manifold.Collars.OrientedEmbedding thickenedTorus AnnularDomain.inside :=
  Collar.high.comp annularEmbedding

lemma radial_inner : annularEmbedding.comp inner = Collar.low.comp annularEmbedding := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨⟨x, y⟩, w⟩
  change cylinderEquiv.f (damp.f (inverseCylinderEquiv.f (cylinderEquiv.f _))) = cylinderEquiv.f _
  rw [leftInverse_cylinderEquiv]
  refine congrArg cylinderEquiv.f (Prod.ext rfl (Subtype.ext ?_))
  change (1/2 : ℝ) • (level w • (y : ℂ)) =
    ((OrderedPair.half.l.f w.val + 1)/2) • (y : ℂ)
  rw [smul_smul, OrderedPair.half_l]
  congr 1
  unfold level; ring

def split : SplitPlace AnnularDomain.inside thickenedTorus AnnularDomain.inside where
  l := inner
  r := outer
  disjointRanges := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨p, e⟩
    let q := (inverseCylinderEquiv.f x).2
    have f : radial.f (Collar.high.f p) = damp.f (inverseCylinderEquiv.f x) := cylinderEquiv.inj e
    have g := congrArg (fun z : ExoticSphere.VertexCharge.diskBundle.X => ‖z.2.val‖) f
    change ‖(polar (p.1.2, (Collar.high.f p).2)).val‖ = ‖(1/2 : ℝ) • q.val‖ at g
    rw [polar_norm, norm_smul, Real.norm_of_nonneg (by norm_num)] at g
    change (OrderedPair.half.r.f p.2.val + 1)/2 = _ at g
    rw [OrderedPair.half_r] at g
    linarith [show ‖q.val‖ < 1 from q.property, p.2.property.1]

private lemma wt_then {X Y Z : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding X Y) (g : Manifold.Collars.OrientedEmbedding Y Z) (u) :
    pushCharge (f.comp g) u = pushCharge g (pushCharge f u) :=
  push_comp f.embedding g.embedding u

lemma weight_annularEmbedding (u) :
    pushCharge annularEmbedding u = ParallelReduction.chargeClass
      (ExoticSphere.VertexCharge.torusBandChargeClass u).1 := by
  apply chargeIso.injective
  rw [wt_then, chargeIso_cylinderEquiv, ParallelReduction.chargeClass, chargeIso.apply_symm_apply]
  exact ExoticSphere.VertexCharge.diskBundleChargeClass_diskCollar u

lemma wt_outer (u) :
    pushCharge outer u = ParallelReduction.chargeClass
      (ExoticSphere.VertexCharge.torusBandChargeClass u).1 := by
  rw [outer, wt_then, stripEmbedding_push, weight_annularEmbedding]

lemma wt_inner (n) :
    pushCharge inner (ParallelReduction.chargeClass n) = ParallelReduction.chargeClass n := by
  let u := ExoticSphere.VertexCharge.torusBandChargeClass.symm (n, 0)
  have e : pushCharge annularEmbedding u = ParallelReduction.chargeClass n := by
    rw [weight_annularEmbedding, show ExoticSphere.VertexCharge.torusBandChargeClass u =
        (n, 0) from ExoticSphere.VertexCharge.torusBandChargeClass.apply_symm_apply _]
  rw [← e, ← wt_then, radial_inner, wt_then, stripEmbedding_push]

lemma seq (g : Interval) {s ps} (a : HasSlopes s ps) :
    ∃ t, HasSlopes t ps ∧ s.link.place (stripEmbedding models.torus g) = t.link ∧
      t.Fits {x | g.lo < x.val ∧ x.val < g.hi} := by
  have m : StrictMono g.bandMap := fun _ _ h => g.mono h
  let c := TorusReparametrization.level g.bandMap m (Cylinder.Rect.positive_endpoint g).regular
  have e : s.link.place (stripEmbedding models.torus g) = (c.orderedSlopes s).link :=
    c.orderedSlopes_place TorusReparametrization.level_fn.symm s
  refine ⟨_, (TorusReparametrization.level_slopes _).trans a, e, OrderedSlopes.fits_iff.mpr ?_⟩
  rw [← e]
  rintro _ ⟨x, _, rfl⟩
  exact stripEmbedding_z g (mem_range_self x)

lemma pair {s t ps qs} (a : HasSlopes s ps) (b : HasSlopes t qs) :
    ∃ u, HasSlopes u (ps ++ qs) ∧ ∀ d,
      ((s.link.place annularEmbedding).place inner).union (t.link.place outer) d =
        u.link.place annularEmbedding := by
  obtain ⟨v, c, e, l⟩ := seq OrderedPair.half.l a
  obtain ⟨w, h, f, r⟩ := seq OrderedPair.half.r b
  have lt : v.Before w :=
    fun _ i _ j => ((l _ i).2.trans_le OrderedPair.half.le).trans (r _ j).1
  refine ⟨_, c.join (l := lt) h, ?_⟩
  simp only [← Ribbon.place_then, outer, radial_inner]
  simp only [Collar.low, Collar.high, Ribbon.place_then, e, f, OrderedSlopes.link_join,
      Ribbon.place_union]
  exact fun _ => trivial

variable {F : TangleOperad} (g : MixedEvaluation F)

lemma slopeValues_eq {s ps} (a : HasSlopes s ps) (n) :
    slopeValues g n ps = g.val AnnularUnit (ParallelReduction.chargeClass n)
      (s.link.place annularEmbedding) := by
  rw [a.slopeValues, annularEmbedding, Ribbon.place_then]; rfl

abbrev torusBoundary := TangleOperad.Color.empty .bare models.torus.cylinder

abbrev insertSlope :=
  emptyInsertions.binaryOp .bare AnnularDomain models.torus.cylinder AnnularDomain split

lemma placements_supported :
    insertSlope.leftEmbedding = inner ∧ insertSlope.rightEmbedding = outer ∧
      insertSlope.Supported :=
  emptyInsertions.binary_supported .bare AnnularDomain models.torus.cylinder AnnularDomain split

def framedSlope {p : AnnularOperations.SlopePair} (h : Primitive p) : FramedSlope :=
  ⟨p, (1, 1), 0, 1, h, by norm_num⟩

include g in
lemma castFramedSlope {p : AnnularOperations.SlopePair} (h : Primitive p) :
    ∃ t : DecoratedTangle torusBoundary.background, (framedSlope h).link.CompatibleFrame
      t.tangle.w ∧ ExoticSphere.VertexCharge.torusBandChargeClass t.wt = p := by
  obtain ⟨w, k, f, c⟩ := (framedSlope h).exists_framing_with_charge
  obtain ⟨t, e⟩ := g.exists_tangle_with_framing (i := torusBoundary.background) k (g.live_bare (by rfl) _)
  exact ⟨t, by rwa [e], by rw [DecoratedTangle.wt, e]; exact c⟩

def slope {p : AnnularOperations.SlopePair} (h : Primitive p) :=
  F.objectOfTangle torusBoundary (castFramedSlope g h).choose

lemma slope_val {p : AnnularOperations.SlopePair} (h : Primitive p) :
    slope g h ∈ g.val torusBoundary (ExoticSphere.VertexCharge.torusBandChargeClass.symm p)
      (OrderedSlopes.one (framedSlope h)).link := by
  obtain ⟨a, b⟩ := (castFramedSlope g h).choose_spec
  have e := g.val_actual _ _ (by rfl) a
  erw [ExoticSphere.VertexCharge.torusBandChargeClass.eq_symm_apply.mpr b] at e
  rwa [OrderedSlopes.link_one]

end Collar

open Collar

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {F : TangleOperad.PerfectAction H R}
variable (P : F.action.OperadLaws) (g : MixedEvaluation F.action)

def adjoinSlope {p : AnnularOperations.SlopePair} (h : Primitive p) :
    annularCategory F.action ⥤ₕ annularCategory F.action :=
  (P.inducedFunctorTwo insertSlope).binary.right (slope g h)

lemma adjoinSlope_transportsSlopes {p : AnnularOperations.SlopePair} (h : Primitive p) :
    TransportsSlopes (slopeValues g) (adjoinSlope P g h) p.1 [p] := by
  intro w l x hx
  have b : HasSlopes (OrderedSlopes.one (framedSlope h)) [p] := hasSlopes_self _
  obtain ⟨u, c, e⟩ := pair (choose_hasSlopes l) b
  rw [slopeValues_eq _ (choose_hasSlopes l)] at hx
  rw [slopeValues_eq _ c, ParallelReduction.chargeClass, map_add]
  have t := g.val_two insertSlope placements_supported.2.2 hx (slope_val g h)
  simp only [placements_supported.1, placements_supported.2.1] at t
  rw [e, wt_inner, wt_outer, ExoticSphere.VertexCharge.torusBandChargeClass.apply_symm_apply] at t
  exact t

structure Realization (F : TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action) where
  P : F.action.OperadLaws
  full : P.Full
  fits : F.Comparison P
  b : CylinderOps
  dualityLaws : ExoticSphere.Annulus.BandDuality.DualityLaws R b
  k : AnnularModelAt R b models .bare
  parallelEvaluation : ParallelEvaluation F g k
  lines : (annularCategory F.action).PositiveGenerators (k.simpleSystem H).simple
  ridge : Morita.BundledCategory.HasShiftSupport
  transportGeneration : TransportGeneration g

namespace Realization

variable {g} (U : Realization F g)

abbrev v := U.k.simpleSystem H

lemma mem_longitudeValues (i : Tag) :
    U.v.power i ∈ slopeValues g i.charge (AnnularOperations.longitudes i.symmetricDegree) :=
  U.parallelEvaluation i _ (parallel_slopeLink _)

abbrev stackProductLaw := stackProduct U.P U.b

lemma wordProductLaw : TensorDecomposition U.v U.stackProductLaw := wordProduct U.P U.fits U.k

private lemma word :
    (annularCategory F.action).Isomorphic (U.v.power (1, 0)) (U.k.wordInHull H (.letter true)) := by
  rw [show ((1, 0) : Tag) = (Word.letter true).weightLabel by rw [Word.weightLabel_letter_true]]
  exact U.v.word_eq_power _

def L : annularCategory F.action ⥤ₕ annularCategory F.action :=
  U.stackProductLaw.left (U.k.wordInHull H (.letter true))

def D (r : ℤ) : annularCategory F.action ⥤ₕ annularCategory F.action :=
  U.stackProductLaw.left (U.v.power (0, r))

lemma longitude (i : Tag) :
    (annularCategory F.action).Isomorphic (U.L.obj (U.v.power i)) (U.v.power (more i)) := by
  have e : more i = HighestWeight.join (h := .bare) (1, 0) i := by
    refine Prod.ext (Nat.add_comm _ _) (zero_add _).symm
  rw [e]
  exact (U.wordProductLaw.congr U.word.symm (.refl ..)).trans (U.wordProductLaw.join _ _)

lemma raise (r : ℤ) (i : Tag) :
    (annularCategory F.action).Isomorphic ((U.D r).obj (U.v.power i))
      (U.v.power (raiseBy r i)) := by
  have e : raiseBy r i = HighestWeight.join (h := .bare) (0, r) i :=
    Prod.ext (Nat.zero_add _).symm (add_comm _ _)
  rw [e]
  exact U.wordProductLaw.join _ _

lemma adjoinLongitude : TransportsSlopes (slopeValues g) U.L 1 [AnnularOperations.longitude] :=
  fun hx => bind_slopeValues U.P U.b (.inr rfl) hx (slopeValues_like (U.mem_longitudeValues (1, 0))
      U.word)

lemma changeCharge (r) : TransportsSlopes (slopeValues g) (U.D r) (2*r) [] := by
  intro w l x hx
  have c := U.mem_longitudeValues (0, r)
  rw [show HighestWeight.charge (h := .bare) (0, r) = 2*r from zero_add _] at c
  exact bind_slopeValues U.P U.b (.inl rfl) hx c

/-! ## Reflection on a single row -/

open ExoticSphere.Pages.PlanarCurves ExoticSphere.Annulus.BandDuality Cylinder

abbrev Speck := BandLabel .bare models.annulus

open scoped ContDiff

lemma smoothAtBounce (z) : SmoothAt openBand openBand reverseBand z := by
  have b :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation.neg reverseBand :=
    Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.negative_real (f := Neg.neg) contDiff_id.neg
        (by intro x; simpa only [deriv_neg, deriv_id'', neg_lt_zero]
          using (zero_lt_one' ℝ))))
  exact LocalDiffeoAt.smoothAt (b.regular z)

lemma d_bounce (z) (v : ℝ) : (derivAt openBand openBand reverseBand z v : ℝ) = -v := by
  have k :=
    (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)).d_comp
      (smoothAtBounce z)
  let g := fun x : ℝ => -x
  have s : SmoothAt R R g z.val :=
    smoothAt_of_global (show ContDiff ℝ ∞ g from contDiff_id.neg).contMDiff _
  have q := s.d_comp (LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular z))
  erw [d_band] at k q
  refine (DFunLike.congr_fun (k.symm.trans q) v).trans ?_
  change derivAt R R g z.val v = _
  have w : derivAt R R g z.val = fderiv ℝ g z.val := d_self ..
  rw [w]
  change fderiv ℝ g z.val v = _
  have a : HasDerivAt g (-1) z.val := (hasDerivAt_id' z.val).neg
  rw [fderiv_eq_smul_deriv, a.deriv, smul_eq_mul, mul_neg_one]

private lemma d_flip (p : AnnularDomain.inside.X) (v) :
    derivAt AnnularDomain.inside.toOpenManifold AnnularDomain.inside.toOpenManifold
      (flipBand models.annulus) p v = (v.1, -(v.2 : ℝ)) := by
  have h :
      SmoothAt (models.annulus.toOpenManifold.prod openBand) openBand (reverseBand ∘ Prod.snd) p :=
    (smoothAtBounce _).comp smoothAt_snd
  have d := (smoothAt_fst (A := models.annulus.toOpenManifold) (B := openBand)).d_pair h
  rw [d_fst, (smoothAtBounce _).d_comp smoothAt_snd, d_snd] at d
  exact (DFunLike.congr_fun d v).trans (Prod.ext rfl (d_bounce _ _))

private abbrev bit (s : Bool) : Signs := ⟨1, fun _ => s⟩

private lemma row_back (b : CylinderOps) {x : Speck} {s : Fin 1 → Band}
    (a : ParallelCircles (bit true) s x.tangle.w) :
    ParallelCircles (bit false) (reverseBand ∘ s) (-(dualLabel b x).tangle.w) := by
  have c : PushesFrame (unflipPlacement models.annulus) x.tangle.w (dualLabel b x).tangle.w :=
    ⟨congrArg Field.frame (look_dualLabel b x),
      fun y h => (h ⟨_, flipBand_involutive y⟩).elim⟩
  refine ⟨fun i j e => (e.ne (Subsingleton.elim (α := Fin 1) i j)).elim, ?_, ?_⟩
  · apply Set.ext
    intro p
    obtain ⟨q, rfl⟩ := (flipBand_involutive (Y := models.annulus)).surjective p
    change -(dualLabel b x).tangle.w ((unflipPlacement models.annulus).f q) ≠ 0 ↔ _
    rw [Ne, neg_eq_zero]
    refine c.iff_mem.symm.trans ?_
    rw [a.axis]
    apply exists_congr; intro i; apply exists_congr; intro z
    exact flipBand_involutive.injective.eq_iff.symm
  · intro i z v
    let p : AnnularDomain.inside.X := ((z, 0), s i)
    let u : ModelSpace AnnularDomain.inside.toOpenManifold := (v.1, -(v.2 : ℝ))
    have d : derivAt AnnularDomain.inside.toOpenManifold AnnularDomain.inside.toOpenManifold
        (flipBand models.annulus) p u = v := by
      rw [d_flip]
      exact Prod.ext rfl (neg_neg _)
    have k : (dualLabel b x).tangle.w (flipBand models.annulus p) v = x.tangle.w p u := by
      rw [← d]

      exact DFunLike.congr_fun (congrFun c.back' p) u
    change (-((dualLabel b x).tangle.w (flipBand models.annulus p) v) 0) = v.2 ∧
      (-((dualLabel b x).tangle.w (flipBand models.annulus p) v) 1) = -v.1.2
    rw [k, (a.form i z u).1, (a.form i z u).2]
    exact ⟨neg_neg _, rfl⟩

lemma opposites :
    ∃ x : Speck,
      F.action.objectOfBasedTangle x ∈ slopeValues g 1 [AnnularOperations.longitude] ∧
      F.action.objectOfBasedTangle (dualLabel U.b x) ∈ slopeValues g (-1)
        [AnnularOperations.longitude] := by
  let x := U.k.words.obj (.letter true)
  refine ⟨x, slopeValues_like (U.mem_longitudeValues (1, 0)) U.word, ?_⟩
  obtain ⟨s, l, p, q⟩ := U.k.straight (.letter true)
  have a := row_back U.b (x := x) (s := s) ⟨l, p, q⟩
  obtain ⟨ink, h, k⟩ := parallel_rows a
  let t := decoratedTangle (dualLabel U.b x)
  have b := g.coloredValues_actual AnnularUnit t (by rfl)
  rw [g.coloredValues_move _ (NegatedFrame.move_neg _)] at b
  have v := g.val_coloredValues k b
  rw [ColoredLink.charge_blueLink] at v
  rw [show [AnnularOperations.longitude] = ParallelReduction.longitudes
      1 by rfl, parallel_slopeValues _ _ h]
  have c : cohomologyClass _ (-(dualLabel U.b x).tangle.w) = ParallelReduction.chargeClass (-1) :=
    chargeIso.eq_symm_apply.mpr ((rows_charge a).trans (by decide))
  rwa [← c]

private lemma fraction {F₀ : TangleOperad} {g₀ : MixedEvaluation F₀} {w l x y}
    (a : x ∈ slopeValues g₀ w l) (b : y ∈ slopeValues g₀ w l) :
    ∃ d, totalDegree d = 0 ∧ Nonempty ((annularCategory F₀).ShiftedIso x y d) := by
  obtain ⟨d, e⟩ := slopeValues_unique a b
  exact ⟨writheShift d, add_neg_cancel d, e⟩

private lemma swap {x y z w l}
    (a : x ∈ slopeValues g w l) (b : y ∈ slopeValues g w l)
    (c : HomLowerBound (annularCategory F.action) x z) : HomLowerBound
      (annularCategory F.action) y z := by
  obtain ⟨_, free, ⟨e⟩⟩ := fraction a b
  exact c.change e free

private abbrev uns (n : ℕ) := List.replicate n minus

include U in
private lemma preWordObject (i : Tag) (s : i.charge = 0 ∨ i.charge = 1) :
    ∃ a : Speck, F.action.objectOfBasedTangle a ∈ slopeValues g i.charge
      (uns i.symmetricDegree) := by
  have := i.n_mod
  obtain ⟨word, e⟩ := i.exists_word (by rw [abs_of_nonneg (by omega)]; omega)
  have l := U.v.word_eq_power word
  rw [e] at l
  have h := twistFunctor_slopeValues U.P (-1) (slopeValues_like (U.mem_longitudeValues i) l)
  rw [AnnularOperations.longitudes, List.map_replicate] at h
  exact ⟨_, slopeValues_like h (U.P.insertOne_objectOfBasedTangle (twistOp (-1))
        (U.k.words.obj word))⟩

private abbrev spiral (x : Speck) : annularCategory F.action :=
  (twistFunctor U.P 1).obj (F.action.objectOfBasedTangle x)

private lemma forward {w n} {a : Speck} (h : F.action.objectOfBasedTangle a ∈
      slopeValues g w (uns n)) :
    U.spiral a ∈ slopeValues g w (AnnularOperations.longitudes n) := by
  have c := twistFunctor_slopeValues U.P 1 h
  rw [uns, List.map_replicate] at c
  exact c

private lemma forward_bite {w v n} {x a : Speck}
    (l : F.action.objectOfBasedTangle x ∈ slopeValues g (v-w) [AnnularOperations.longitude])
    (h : F.action.objectOfBasedTangle a ∈ slopeValues g w (uns n)) :
    U.spiral (composeLabels U.b x a) ∈ slopeValues g v (AnnularOperations.longitudes n ++
        [plus]) := by
  have c := twistFunctor_slopeValues U.P 1 (slopeValues_like
    (bind_slopeValues U.P U.b (.inr rfl) h l)
    (U.P.insertTwo_objectOfBasedTangle (stackingOperation U.b models.annulus .bare) x a))
  rw [List.map_append, uns, List.map_replicate, show w+(v-w) = v by omega] at c
  exact c

private lemma spiral_iff {x y} : HomLowerBound (SurfaceCategory R .bare models.annulus) x y ↔
    HomLowerBound (annularCategory F.action) (U.spiral x) (U.spiral y) :=
  let h := H.hull (R.emptyBoundaryCategory .bare AnnularDomain)
  (HomLowerBound.iff_map h.inclusionFunctor h.fullyFaithful).trans (HomLowerBound.iff_map _
      (twistFunctor_ff U.P U.full 1))

private lemma jaw_step (x a b : Speck)
    (h : HomLowerBound (annularCategory F.action) (U.spiral a)
        (U.spiral (composeLabels U.b (dualLabel U.b x) b))) :
    HomLowerBound (annularCategory F.action) (U.spiral (composeLabels U.b x a)) (U.spiral b) := by
  obtain ⟨f, gf⟩ := U.dualityLaws.adj (x := x) (.refl ..) a b
  obtain ⟨u, gu⟩ := U.dualityLaws.adj (x := dualLabel U.b x) (x' := x)
    (by rw [dualLabel_dualLabel]; exact .refl ..) b a
  have c := U.spiral_iff.mpr h
  exact U.spiral_iff.mp ⟨(HomLowerBound.depth_iff f gf).mpr c.1,
    (HomLowerBound.depth_iff u gu).mp c.2⟩

lemma bend (i j : Tag)
    (alt : (i.charge = 0 ∧ j.charge = 1) ∨ (i.charge = 1 ∧ j.charge = 0))
    (h : ∀ x ∈ slopeValues g i.charge (AnnularOperations.longitudes j.symmetricDegree ++ [plus]),
        HomLowerBound (annularCategory F.action) x (U.v.power i)) :
    ∀ x ∈ slopeValues g j.charge (AnnularOperations.longitudes i.symmetricDegree ++ [plus]),
      HomLowerBound (annularCategory F.action) x (U.v.power j) := by
  obtain ⟨a, p⟩ := U.preWordObject i (by omega)
  obtain ⟨b, q⟩ := U.preWordObject j (by omega)
  obtain ⟨x, u, v⟩ :
      ∃ x : Speck, F.action.objectOfBasedTangle x ∈ slopeValues g (j.charge-i.charge)
        [AnnularOperations.longitude] ∧
      F.action.objectOfBasedTangle (dualLabel U.b x) ∈ slopeValues g (i.charge-j.charge) [AnnularOperations.longitude] := by
    obtain ⟨z, l, r⟩ := U.opposites
    rcases alt with ⟨e,d⟩ | ⟨e,d⟩ <;> rw [e,d]
    · exact ⟨z, l, r⟩
    · exact ⟨_, r, by rw [dualLabel_dualLabel]; exact l⟩
  have d := h _ (U.forward_bite v q)
  have c := U.jaw_step x a b (swap (U.mem_longitudeValues i) (U.forward p) d.symm)
  exact fun _ y => swap (U.forward_bite u p) y
    (swap (U.forward q) (U.mem_longitudeValues j) c.symm).symm

lemma skeinTriple {p q l r} (h : SkeinRelation l p q r) :
    ParallelReduction.SkeinTriple p q l r := by
  unfold ParallelReduction.SkeinTriple intersectionNumber
  rw [mul_comm q.2, mul_comm q.1]
  exact h

include U in
private lemma meridianReduction {w x} (hx : x ∈ slopeValues g w [meridian]) :
    (annularCategory F.action).GeneratedInDegrees id (fun y _ => y ∈ slopeValues g w []) x := by
  obtain ⟨y, k, z, c, ⟨b⟩⟩ := (slopeValues_peel g w []).mp hx
  exact .biproduct U.v.isComplete b fun i => .cell y _ k _ (c i).some

include U in
private lemma diagonalShift {w x y} (hx : x ∈ slopeValues g w [AnnularOperations.longitude])
    (hy : y ∈ slopeValues g w [plus]) :
    ∃ d, totalDegree d = -1 ∧ Nonempty ((annularCategory F.action).ShiftedIso x y d) := by
  let c := U.v.isComplete.shift.some.iso (0, -1) x
  have a := (slopeValues_curl g w [] 0 1 c).mp hx
  obtain ⟨_, cost, ⟨f⟩⟩ := fraction a hy
  exact ⟨_, by rw [AnnularOperations.totalDegree_add, cost]; rfl, ⟨c.trans f⟩⟩

lemma primitive_plus : Primitive plus := by unfold Primitive; decide

lemma primitive_double : Primitive double := by unfold Primitive; decide

lemma primitive_triple : Primitive triple := by unfold Primitive; decide

def tube : SlopeFunctors (annularCategory F.action) where
  words := U.k.wordInHull H
  v := U.v
  lines := U.lines
  peaks := U.ridge.shiftSupport _ U.lines
  addLongitude := U.L
  addDiagonal := adjoinSlope U.P g primitive_plus
  addMeridian := adjoinSlope U.P g primitive_secondSlope
  addDouble := adjoinSlope U.P g primitive_double
  addTriple := adjoinSlope U.P g primitive_triple
  shiftCharge := U.D
  longitude := U.longitude
  raise := U.raise
  slopeValues := slopeValues g
  mem_longitudeValues := U.mem_longitudeValues
  ratio := fraction
  skeinRelation w ps _ _ _ _ h := ParallelReduction.triple g w ps [] (skeinTriple h)
  diagonalShift := U.diagonalShift
  meridianReduction := U.meridianReduction
  adjoinLongitude := U.adjoinLongitude
  adjoinDiagonal := adjoinSlope_transportsSlopes U.P g primitive_plus
  adjoinMeridian := adjoinSlope_transportsSlopes U.P g primitive_secondSlope
  adjoinDouble := adjoinSlope_transportsSlopes U.P g primitive_double
  adjoinTriple := adjoinSlope_transportsSlopes U.P g primitive_triple
  changeCharge := U.changeCharge
  bend := U.bend

end Realization

end

end OAI.Geometry.Skein.SolidTorus.AnnularOperations

/-!
## Ambient use of the tube generation theorem

Carry out the reduction at a fixed weight of the *tube* (output parity automatic).
-/

namespace OAI.Geometry.Skein.SolidTorus.AnnularOperations

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes ExoticSphere.Charge.Collar
open PhasedTangle hiding Fiber LocalPhases
open ExoticSphere.Annulus.MixedDiagrams
open ParallelReduction hiding SlopePair triple
open EnhancedSewing ExoticSphere.AnnularWords ExoticSphere.Annulus.SimpleObjects
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

def Marked (a : SolidTorus.FramedLink) (n : ℤ) : Prop :=
  a.AdmitsFraming (ExoticSphere.VertexCharge.diskBundleChargeClass.symm n)

lemma exists_mark (g : FramedDiagrams) (a : SolidTorus.FramedLink) : ∃ n, Marked a n := by
  obtain ⟨w, t, f⟩ := g.orient ExoticSphere.VertexCharge.diskBundle a
  exact ⟨ExoticSphere.VertexCharge.diskBundleChargeClass (cohomologyClass _ w), by rw [Marked, ExoticSphere.VertexCharge.diskBundleChargeClass.symm_apply_apply]; exact f.accept t⟩

lemma Marked.onCylinder {a n} (h : Marked a n) :
    (a.place cylinderEquiv).AdmitsFraming (ParallelReduction.chargeClass n) := by
  have c := Ribbon.AdmitsFraming.place h cylinderEquiv
  rwa [chargeIso.eq_symm_apply.mpr
    ((chargeIso_cylinderEquiv _).trans (ExoticSphere.VertexCharge.diskBundleChargeClass.apply_symm_apply n))] at c

lemma mark_stack (s : OrderedSlopes) : Marked (layers s) s.slopes.sum.1 := by
  have c := s.accept.place radial
  have e :
      pushCharge radial (ExoticSphere.VertexCharge.torusBandChargeClass.symm s.slopes.sum) =
        ExoticSphere.VertexCharge.diskBundleChargeClass.symm s.slopes.sum.1 :=
    ExoticSphere.VertexCharge.diskBundleChargeClass.eq_symm_apply.mpr ((ExoticSphere.VertexCharge.diskBundleChargeClass_diskCollar _).trans (by
      rw [ExoticSphere.VertexCharge.torusBandChargeClass.apply_symm_apply]))
  rw [Marked, ← e]
  exact c

lemma Marked.parity {a n} (g : FramedDiagrams) (h : Marked a n) :
    a.AdmitsFraming 0 ↔ n % 2 = 0 := by
  obtain ⟨w, t, p, v, e⟩ := h
  have b := congrArg ExoticSphere.VertexCharge.diskBundleChargeClass e
  rw [ExoticSphere.VertexCharge.diskBundleChargeClass.apply_symm_apply, map_add, map_add] at b
  constructor
  · intro z
    obtain ⟨u, k⟩ := g.parity ExoticSphere.VertexCharge.diskBundle z t p
    have c := congrArg ExoticSphere.VertexCharge.diskBundleChargeClass k
    rw [map_zero, map_add, map_add] at c
    omega
  · intro l
    exact ⟨w, t, p, v - ExoticSphere.VertexCharge.diskBundleChargeClass.symm (n/2),
        ExoticSphere.VertexCharge.diskBundleChargeClass.injective (by
      rw [map_zero, map_add, map_add, map_sub, ExoticSphere.VertexCharge.diskBundleChargeClass.apply_symm_apply]; omega)⟩

private lemma framedLink_odd (l : List FramedSlope) (h : ∀ p ∈ l, Odd p.slope.1) :
    (l.map FramedSlope.slope).sum.1 % 2 = (l.length : ℤ) % 2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have := Int.odd_iff.mp (h _ (List.mem_cons_self (a := p)))
    have := ih (fun x a => h _ (List.mem_cons_of_mem _ a))
    rw [List.map_cons, List.sum_cons, Prod.fst_add, List.length_cons]
    omega

lemma odd_stack (g : FramedDiagrams) (s : OrderedSlopes) (h : ∀ p ∈ s.framedSlopes, Odd p.slope.1) :
    (layers s).AdmitsFraming 0 ↔ Even s.framedSlopes.length := by
  rw [(mark_stack s).parity g, Nat.even_iff, OrderedSlopes.slopes, framedLink_odd _ h]
  omega

namespace Realization

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {F : TangleOperad.PerfectAction H R}
  {g : MixedEvaluation F.action} (U : Realization F g)

lemma linksWithCore {a w p} (h : Marked a w) (out : SlopeFunctors.Output w p) :
    ∃ b : SolidTorus.FramedLink, PositiveCabling a b ∧ U.tube.iteratedCable p ∈
      g.val AnnularUnit (ParallelReduction.chargeClass w) (b.place cylinderEquiv) := by
  obtain ⟨i, e⟩ := p
  let l := List.replicate e double
  let s := chooseStack l
  have prints : HasSlopes s l := choose_hasSlopes l
  have slopes : s.slopes = l := by
    calc
      _ = (List.replicate e double).map ParallelReduction.primitiveOrMeridian := prints
      _ = l := by rw [List.map_replicate,primitiveOrMeridian_eq primitive_double]
  have x :
      U.tube.iteratedCable (i, e) ∈ slopeValues g w (AnnularOperations.longitudes
          i.symmetricDegree ++ l) :=
    U.tube.iteratedCable_slopeValues out
  obtain ⟨n, w'⟩ : i.symmetricDegree ≤ 1 ∧ i.charge + 2*e = w := out
  let f := decide (i.symmetricDegree = 1)
  refine ⟨coreWithLayers f s, ⟨f, s, rfl, ?_, ?_⟩, ?_⟩
  · intro p m
    have : p.slope ∈ s.slopes := List.mem_map_of_mem m
    rw [slopes] at this
    exact (List.mem_replicate.mp this).2
  · rw [h.parity g.toFramedDiagrams]
    have := i.n_mod
    simp only [f, decide_eq_false_iff_not]
    omega
  · rw [flag_slopeValues g w prints]
    have yl :
        (if f then firstSlope :: l else l) = AnnularOperations.longitudes i.symmetricDegree ++
          l := by
      unfold f
      interval_cases i.symmetricDegree <;> rfl
    rwa [yl]

lemma all_evaluate (K : AnnularModelAt R U.b models .lifted)
    {a : SolidTorus.FramedLink} {w x} (h : x ∈ g.val AnnularUnit (ParallelReduction.chargeClass w)
        (a.place cylinderEquiv)) :
    (annularCategory F.action).GeneratedInDegrees U.tube.iteratedCable
      (fun p _ => SlopeFunctors.Output w p) x := by
  have b :=
    (loose_build (F.action.closedUnderConesAndRetracts AnnularUnit)).mp (match_val g U.P U.k K h)
  refine U.tube.transferGeneration_words (b.of_generators U.tube.shift ?_)
  rintro _ _ ⟨word, e, rfl⟩
  exact Morita.BundledCategory.GeneratedInDegrees.self word e

private lemma longitudes_sum (n : ℕ) : (AnnularOperations.longitudes n).sum.1 = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [longitudes_succ, List.sum_append, Prod.fst_add, ih, Nat.cast_succ]
    rfl

lemma longitudesWithOptionalCable_evaluate {a} (c : LongitudesWithOptionalCable a) :
    ∃ w, Marked a w ∧ ∀ x ∈ g.val AnnularUnit (ParallelReduction.chargeClass w)
      (a.place cylinderEquiv),
      U.tube.CableGeneration w 0 x := by
  obtain ⟨s, rfl, n, h⟩ := c
  refine ⟨_, mark_stack s, ?_⟩
  rw [← (hasSlopes_self s).slopeValues]
  let i : Tag := (n, 0)
  have wi : i.charge = n := by
    change (n : ℤ) + 2*0 = _
    omega
  change s.slopes = AnnularOperations.longitudes n ∨ s.slopes = AnnularOperations.longitudes n ++
    [AnnularOperations.triple] at h
  rcases h with h | h
  · rw [h, longitudes_sum, ← wi]
    exact fun _ hx => SlopeFunctors.GeneratedBy.per (U.tube.mem_longitudeValues i) hx
      (U.tube.cableGeneration i)
  · rw [h, List.sum_append, Prod.fst_add, longitudes_sum, ← wi]
    exact fun _ hx => U.tube.generateTriple i hx

lemma evaluated (K : AnnularModelAt R U.b models .lifted) (a : SolidTorus.FramedLink) :
    ∃ w, Marked a w ∧ ∀ x ∈ g.val AnnularUnit (ParallelReduction.chargeClass w)
      (a.place cylinderEquiv),
      U.tube.GeneratedBy U.tube.iteratedCable (fun p t => SlopeFunctors.Output w p ∧
          (LongitudesWithOptionalCable a → 0 ≤ t)) x := by
  by_cases c : LongitudesWithOptionalCable a
  · obtain ⟨w, h, b⟩ := U.longitudesWithOptionalCable_evaluate c
    exact ⟨_, h, fun x hx => (b x hx).mono fun _ _ f => ⟨f.1, fun _ => f.2⟩⟩
  · obtain ⟨w, h⟩ := exists_mark g.toFramedDiagrams a
    exact ⟨_, h, fun _ hx => (U.all_evaluate K hx).monotone fun _ _ f => ⟨f, fun t => (c t).elim⟩⟩

theorem cableGeneration (K : AnnularModelAt R U.b models .lifted) : CableGeneration g where
  parity := odd_stack g.toFramedDiagrams
  growth P a free := by
    obtain ⟨w, h, q⟩ := U.evaluated K a
    let allow := fun b (t : ℤ) => PositiveCabling a b ∧ (LongitudesWithOptionalCable a → 0 ≤ t)
    have in_tube :
        ∀ x ∈ g.val AnnularUnit (ParallelReduction.chargeClass w) (a.place cylinderEquiv),
        GeneratedBy g AnnularUnit (ParallelReduction.chargeClass w)
          (fun ink t => ∃ b, allow b t ∧ ink = b.place cylinderEquiv) x := by
      intro x hx
      refine Morita.BundledCategory.GeneratedInDegrees.of_generators U.tube.shift (q x hx) ?_
      rintro p d ⟨out, c⟩
      obtain ⟨b, k, v⟩ := U.linksWithCore h out
      refine Morita.BundledCategory.GeneratedInDegrees.self (U.tube.iteratedCable p) ?_
      exact ⟨_, ⟨b, ⟨k, by rwa [add_zero]⟩, rfl⟩, v⟩
    intro x hx
    have r := U.transportGeneration.build h.onCylinder in_tube P free x hx
    refine Morita.BundledCategory.GeneratedInDegrees.monotone r ?_
    rintro _ _ ⟨ink, ⟨b, ⟨k, c⟩, e⟩, v⟩
    exact ⟨ink, ⟨b, k, e, c⟩, v⟩

end Realization

end

end OAI.Geometry.Skein.SolidTorus.AnnularOperations
