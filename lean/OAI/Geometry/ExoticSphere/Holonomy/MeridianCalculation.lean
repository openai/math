import OAI.Geometry.ExoticSphere.AnnularWords.SheetFactorization
import OAI.Geometry.ExoticSphere.Holonomy.CupsAndCaps
import OAI.Geometry.ExoticSphere.Holonomy.SheetRule
import OAI.Geometry.Skein.CylinderMovie.FrameEnds
import OAI.Geometry.Skein.SeamNormalization.CircularFilms

/-!
Explicit placements around the circle identify the unphased sheet matrix with meridian transport or
its inverse.
-/

/-! The placements around the torus used in the bare sheet calculation. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Holonomy.StrandDiagrams

open Set Function
open Manifold.Gluing Manifold.Cutting
open Skein Skein.EnhancedSewing AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.PhasedTangle Skein.CylinderMovie Skein.BallGerm Skein.Cylinder Skein.CylinderReparam
  LittleDisks

open Skein.SeamNormalization.CircleProduct (periodTwoAngle periodTwoAngle_ct)

abbrev annulusModel := models.annulus

lemma bounce_neg :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation.neg reverseBand := by
  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation.neg Neg.neg :=
    Manifold.Orientation.negative_real contDiff_id.neg (by
      intro x
      simpa only [deriv_neg, deriv_id'', neg_lt_zero] using (zero_lt_one' ℝ))
  exact Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp h)

lemma bounce_inv : Involutive reverseBand := fun _ => Subtype.ext (neg_neg _)

variable (s : Circle)

/-- Turn product coordinates. -/
def meridianPlacement :
    SeamNormalization.CircleProduct StrandDiagrams.annulusModel torus.cylinder.inside where
  chart := {
    f := fun ((x, v), y) => ((x, s*y), reverseBand v)
    preservesOrientation := by
      have mid :
          Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
              Manifold.Orientation.bandOrientation Manifold.Orientation.circleOrientation)
            (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
              Manifold.Orientation.bandOrientation)
          (Prod.map (s * ·) reverseBand ∘ Prod.swap) := by
        have h :=
          Manifold.Orientation.positive_swap Manifold.Orientation.bandOrientation
            Manifold.Orientation.circleOrientation
        rw [ite_eq_right (by decide)] at h
        have p := (Manifold.Orientation.positive_rotation s).prod bounce_neg
        rw [Manifold.Orientation.rightFirst_neg_right] at p
        exact h.comp p.negL
      have assoc :=
        Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
          Manifold.Orientation.bandOrientation Manifold.Orientation.circleOrientation
      have h : (SeamNormalization.circleProduct StrandDiagrams.annulusModel).orientation =
          Manifold.Orientation.rightFirst (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation) Manifold.Orientation.circleOrientation := by
        change Manifold.Orientation.rightFirst models.annulus.orientation _ = _
        rw [models.annulus_dir]
      rw [h]
      exact (assoc.comp ((Manifold.Orientation.PreservesOrientation.identity
              Manifold.Orientation.circleOrientation).prod mid)).comp
        torus.chart.preservesOrientation
    inj := by
      rintro ⟨⟨x, v⟩, y⟩ ⟨⟨x', v'⟩, y'⟩ e
      obtain ⟨p, q⟩ := Prod.mk.inj e
      exact Prod.ext (Prod.ext (Prod.mk.inj p).1 (bounce_inv.injective q))
        (mul_left_cancel (Prod.mk.inj p).2)
  }
  onto := by
    rintro ⟨⟨x, y⟩, w⟩
    exact ⟨((x, reverseBand w), s⁻¹*y),
      Prod.ext (Prod.ext rfl (mul_inv_cancel_left ..)) (bounce_inv _)⟩

def toBase : Manifold.Collars.OrientedEmbedding torus.cylinder.inside (total torus.surface) where
  f := Equiv.prodAssoc Circle Circle Band
  preservesOrientation := torus.chart.preservesOrientation.inverse (fun _ => rfl) torus.surjective
  inj := (Equiv.prodAssoc ..).injective

def band : DirectEmbedding Holonomy.disk torus where
  flip := false
  base z := (s * periodTwoAngle z.2, reverseBand z.1)
  place := Holonomy.disk.chart.comp ((meridianPlacement s).band.comp toBase)
  base_eq _ _ := rfl
  equivariant _ _ _ := rfl
  direct := rfl

def join : DirectEmbedding Holonomy.disk torus where
  flip := false
  base z := (s * periodTwoAngle (1 + z.2.val), reverseBand z.1)
  place := Holonomy.disk.chart.comp ((meridianPlacement s).join.comp toBase)
  base_eq _ _ := rfl
  equivariant _ _ _ := rfl
  direct := rfl

lemma band_place : (StrandDiagrams.band s).toCylinderPlacement = (meridianPlacement s).band := by
  refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun z => ?_)
  obtain ⟨p, rfl⟩ := Holonomy.disk.surjective z
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  rfl

lemma join_place : (StrandDiagrams.join s).toCylinderPlacement = (meridianPlacement s).join := by
  refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun z => ?_)
  obtain ⟨p, rfl⟩ := Holonomy.disk.surjective z
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  rfl

variable (d : SeamNormalization.Depth)

/-- Closing up the loop. -/
def ring : LoopPlacement (StrandDiagrams.pairAt d.cupFork) (StrandDiagrams.pairAt d.capFork) where
  band := StrandDiagrams.band s
  join := StrandDiagrams.join s
  left_eq_right := DirectEmbedding.ext (funext fun z =>
    Prod.ext rfl (Prod.ext (congrArg (s * ·) (by
      change periodTwoAngle (d.west.f _) = periodTwoAngle (1 + d.rightEnd.f _)
      rw [d.rightEnd_f, show 1 + (d.west.f z.2.2.val + 1) = d.west.f _ + 2 by ring,
        Skein.SeamNormalization.CircleProduct.periodTwoAngle_add_two])) rfl))
  right_eq_left := DirectEmbedding.ext (funext fun z =>
    Prod.ext rfl (Prod.ext (congrArg (s * ·) (by
      change periodTwoAngle (d.east.f _) = periodTwoAngle (1 + d.leftEnd.f _)
      rw [d.leftEnd_f, add_sub_cancel])) rfl))

def left : Interval := ⟨⟨0, 1/2, by norm_num⟩,
  by change ‖(0:ℝ)‖ + 1/2 ≤ _; norm_num⟩

def right : Interval := OrderedPair.half.r

lemma left_f (x) : left.f x = x/2 := by
  change 0 + 1/2 * x = _
  ring

lemma right_f (x) : right.f x = (x+1)/2 := OrderedPair.half_r _

def lhs : OrderedPair where
  l := left
  r := right * d.capFork.r
  le := by
    rw [Homothety.hi, left_f, Homothety.lo, LittleDisk.mul_f, right_f]
    have h : 0 < d.capFork.r.f (-1) := d.rightEnd_fit.1
    linarith

def rhs : OrderedPair where
  l := left * d.cupFork.l
  r := right
  le := by
    rw [Homothety.hi, LittleDisk.mul_f, left_f, Homothety.lo, right_f]
    change d.west.hi /2 ≤ _
    rw [d.west_hi]; linarith [d.pos]

lemma cup_cap_alignment : CupCap.Align d.cupFork (lhs d) (rhs d) d.capFork := by
  refine ⟨rfl, Interval.ext_f (fun x => ?_), rfl⟩
  unfold lhs rhs
  rw [LittleDisk.mul_f, LittleDisk.mul_f, left_f, right_f]
  change d.east.f _ /2 = (d.leftEnd.f _+1)/2
  rw [d.leftEnd_f]
  ring

lemma snake (t : unitInterval) (x) :
    2 * ((lhs d).r.slide (rhs d).l t).f x = d.west.f x - 2*t.val + 2 := by
  rw [Interval.slide_f, cutoff_eq t.prop]
  unfold lhs rhs
  rw [LittleDisk.mul_f, LittleDisk.mul_f, left_f, right_f]
  change 2 * ((1-t.val)*((d.rightEnd.f _+1)/2)+t.val*(d.west.f _/2)) = _
  rw [d.rightEnd_f]
  ring

def diskToAnnulus : C(Holonomy.disk.surface.X, torus.surface.X) where
  toFun z := (s * periodTwoAngle (2 * z.2.val), reverseBand z.1)
  continuous_toFun :=
    (continuous_const.mul (periodTwoAngle_ct.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).prodMk
      ((continuous_subtype_val.comp continuous_fst).neg.subtype_mk _)

lemma wide_left (z) : diskToAnnulus s ((placeAt left).base z) = (StrandDiagrams.band s).base z := by
  refine Prod.ext ?_ rfl
  change s * periodTwoAngle (2 * left.f _) = s * periodTwoAngle _
  rw [left_f, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

lemma wide_right (z) :
    diskToAnnulus s ((placeAt right).base z) = (StrandDiagrams.join s).base z := by
  refine Prod.ext ?_ rfl
  change s * periodTwoAngle (2 * right.f _) = s * periodTwoAngle (1+_)
  rw [right_f]
  congr 2
  ring

/-- Offset used so the track of a strand projects onto the meridian. -/
def offset (q : Band) : Circle := periodTwoAngle (-d.west.f q)

lemma projection (q : Band) (t : unitInterval) :
    diskToAnnulus (offset d q) ((placeAt ((lhs d).r.slide (rhs d).l t)).base (0, q)) =
      meridian t := by
  refine Prod.ext ?_ (Subtype.ext (by change -(0 : ℝ) = 0; norm_num))
  change offset d q * periodTwoAngle (2 * ((lhs d).r.slide (rhs d).l t).f q) =
    Circle.exp _
  rw [snake, Skein.SeamNormalization.CircleProduct.periodTwoAngle_add_two]
  unfold offset periodTwoAngle FramedCurve.spin
  rw [← Circle.exp_add]
  congr 1
  ring

section Holonomy
variable {X : Type} [TopologicalSpace X]

private lemma see_eq (ρ : LocalSystem X) {a b c d : X} (p : Path a b) (q : Path c d)
    (h : ∀ t, p t = q t) : ρ.transport ⟦p⟧ = ρ.transport ⟦q⟧ := by
  have hs : a = c := by simpa using h 0
  have ht : b = d := by simpa using h 1
  subst c d
  rw [Path.ext (funext h)]

private lemma localSystem_ext (ρ τ : LocalSystem X)
    (h : ∀ (a b : X) (p : Path a b), ρ.transport ⟦p⟧ = τ.transport ⟦p⟧) : ρ = τ := by
  have : @LocalSystem.transport _ _ ρ = @LocalSystem.transport _ _ τ := by
    funext x y p
    exact Path.Homotopic.Quotient.ind (motive := fun q => ρ.transport q = τ.transport q) (h x y) p
  cases ρ; cases τ; cases this; rfl

private lemma pull_eq (ρ : LocalSystem torus.surface.X)
    (p : DirectEmbedding Holonomy.disk Holonomy.disk) (q : DirectEmbedding Holonomy.disk torus)
    (h : ∀ z, diskToAnnulus s (p.base z) = q.base z) :
    p.pull (ρ.pull (diskToAnnulus s)) = q.pull ρ :=
  localSystem_ext _ _ (fun _ _ r =>
    see_eq ρ ((r.map p.cont).map (diskToAnnulus s).continuous) (r.map q.cont) (fun _ => h _))

end Holonomy

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModelAt R b models .bare}
variable {K : BallOperations} {Q : FilmEvaluation K R}

def meridianMatrix (ρ : LocalSystem torus.surface.X) (t : Bool) : ℂ :=
  (if t then (ρ.transport ⟦meridian⟧).val else (ρ.transport ⟦meridian⟧).inv).trace

lemma walk_trace (x : Label D Holonomy.disk 1) (q : Band) (hx : x.centers 0 = (0, q))
    (ρ : LocalSystem torus.surface.X) :
    (transportMatrix x (lhs d).r (rhs d).l (ρ.pull (diskToAnnulus (offset d q)))).trace =
      meridianMatrix ρ (x.word 0) := by
  let g := (lhs d).r
  let h := (rhs d).l
  let τ := ρ.pull (diskToAnnulus (offset d q))
  let u (i : Fin 1) := τ.transport ⟦route (placeAt_slide g h) (x.centers i)⟧
  have hu : u 0 = ρ.transport ⟦meridian⟧ := by
    dsimp only [u]
    rw [hx]
    exact see_eq ρ ((route (placeAt_slide g h) (0, q)).map (diskToAnnulus _).continuous)
      meridian (projection d q)
  rw [Matrix.trace, meridianMatrix, Matrix.trace]
  rw [← (Equiv.funUnique (Fin 1) BasisIndex).sum_comp (fun i : BasisIndex => _)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change (∏ i : Fin 1, if x.word i then (u i).val (a i) (a i)
    else (u i).inv (a i) (a i)) = _
  rw [Fin.prod_univ_one, hu]
  cases x.word 0 <;> rfl

abbrev diskLabel : EnhancedSewing.PhasedTangle (nil .bare torus.cylinder) := emptyTangle

structure Turn (D : AnnularModelAt R b models .bare) where
  x : Label D Holonomy.disk 1
  y : Label D Holonomy.disk 1
  opposed : (image x).mirror = image y
  q : Band
  center_eq : x.centers 0 = (0, q)

variable (t : Turn D)
variable [IntervalOperations] [HasMovieOperations]

def loopRestrictToAtlas (K : BallOperations) :
    StrandDiagrams.Isotopy K (.vac D torus) (.vac D torus) :=
  StrandDiagrams.loop (cup K t.opposed _) (cap K t.opposed _) (ring s d)

variable (hs : torus.Decomposable)
variable (A : HolonomyReader D) (P : GradedEvaluation Q) (sw : SymmetricOnDisks A)
variable (meter : WireTransport R .bare) (step : MotionCompatible A meter)
  (evaluationTransportLaw : TransportsEvaluation meter P)

include hs sw step evaluationTransportLaw in
lemma loop_value (ρ : LocalSystem torus.surface.X) :
    (loopRestrictToAtlas (offset d t.q) d t K).value A P ρ = meridianMatrix ρ (t.x.word 0) • 1 := by
  rw [loopRestrictToAtlas, loop_trace_zig _ _ hs A P sw (bends (cup_cap_alignment d)) _ _ _
    (pull_eq _ ρ _ _ (wide_left _)) (pull_eq _ ρ _ _ (wide_right _)),
    zig_value t.opposed A P meter step evaluationTransportLaw (cup_cap_alignment d),
    walk_trace d t.x t.q t.center_eq]

def arm (R : PhasedCategories) (p : DirectEmbedding Holonomy.disk torus) :
    SeamNormalization.CylinderOperation torus.cylinder o :=
  (phasedUnary (p.unaryOperation R .bare)).retag (fun _ => edge_eq.symm) rfl

section INSTALL
omit [IntervalOperations] [HasMovieOperations]

lemma install (R : PhasedCategories) (p : DirectEmbedding Holonomy.disk torus) :
    SeamNormalization.RealizesInsertion (arm R p) p.toCylinderPlacement (decoratedTangle diskLabel) where
  slot := congrArg Manifold.Collars.OrientedEmbedding.f (R.emptyBoundaryOps.unary_supported _ _ _ _).1
  phase := rfl
  unit := by
    change applyUnary (arm R p) (constantDecoration markedCircle.src) = _
    rw [← lift_vacuum]
    exact congrArg decoratedTangle (R.emptyBoundaryOps.unary_empty ..)

lemma band_inst (R : PhasedCategories) :
    SeamNormalization.RealizesInsertion (arm R (StrandDiagrams.band s)) (meridianPlacement s).band
      (decoratedTangle diskLabel) := by
  rw [← band_place]; exact install R _

lemma join_inst (R : PhasedCategories) :
    SeamNormalization.RealizesInsertion (arm R (StrandDiagrams.join s)) (meridianPlacement s).join
      (decoratedTangle diskLabel) := by
  rw [← join_place]; exact install R _

end INSTALL

omit [IntervalOperations] in
lemma loop_negative {i j : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk}
    {x y : Label D Holonomy.disk 1}
    (q : LoopPlacement i j)
    (cup : StrandDiagrams.Isotopy K (.vac D Holonomy.disk) (x.join i y))
    (cap : StrandDiagrams.Isotopy K (y.join j x) (.vac D Holonomy.disk))
    {a b c d : DecoratedTangle markedCircle.signature}
    (p : Movie K a b) (r : Movie K c d)
    (hp : cup.movie.val = p.val) (hr : cap.movie.val = r.val)
    (ea : applyUnary (arm R q.band) a = decoratedTangle diskLabel)
    (e : applyUnary (arm R q.band) b = applyUnary (arm R q.join) c)
    (ed : applyUnary (arm R q.join) d = decoratedTangle diskLabel) :
    (StrandDiagrams.loop cup cap q).movie =
      splice (castEnds (placeUnary (arm R q.join) r) rfl ed)
             (castEnds (placeUnary (arm R q.band) p) ea e) := by
  refine Subtype.ext ?_
  unfold StrandDiagrams.loop StrandDiagrams.Isotopy.comp
  refine neg_splice rfl _ _ _ _ ?_ ?_
  · exact neg_plant (p := phasedUnary (q.join.unaryOperation R .bare)) (q := arm R q.join)
      edge_eq.symm rfl
      (cap.changeSource (x' := x.join j.switch y) (Label.wire_switch j y x).symm).movie
      r rfl hr
  · exact neg_plant (p := phasedUnary (q.band.unaryOperation R .bare)) (q := arm R q.band)
      edge_eq.symm rfl cup.movie p rfl hp

omit [IntervalOperations] in
private lemma evaluate_eq_of_classOf_eq {x y z : WireMovie K diskLabel diskLabel}
    (h : classOf x = classOf y) (e : z = y) :
    P.evaluate x = P.evaluate z := by
  rw [← (P.respectsRelations diskLabel diskLabel).lift_classOf x, h, ← e,
    (P.respectsRelations diskLabel diskLabel).lift_classOf z]

lemma evaluation_of_matches (F : WireMovie K diskLabel diskLabel)
    (h : SeamNormalization.CupCapFactorization d (image t.x) F (band_inst s R) (join_inst s R)) :
    P.evaluate F = P.evaluate (loopRestrictToAtlas s d t K).movie := by
  exact evaluate_eq_of_classOf_eq P h.eval (loop_negative (ring s d)
    (cup K t.opposed _) (cap K t.opposed _)
    (CupCap.cupMovie K (image t.x) d.cupFork) (CupCap.capMovie K (image t.x) d.capFork)
    rfl rfl (band_inst s R).unit h.seam (join_inst s R).unit)

include hs sw step evaluationTransportLaw in
theorem turn_value (ρ : LocalSystem torus.surface.X) (F : WireMovie K diskLabel diskLabel)
    (h : SeamNormalization.CupCapFactorization d (image t.x) F
      (band_inst (offset d t.q) R) (join_inst (offset d t.q) R)) :
    A.read ρ (.vac D torus) (.vac D torus) (P.evaluate F) = meridianMatrix ρ (t.x.word 0) • 1 := by
  rw [evaluation_of_matches _ d t P F h]
  exact loop_value d t hs A P sw meter step evaluationTransportLaw ρ

end Holonomy.StrandDiagrams

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Holonomy.StrandDiagrams

open Set Function
open Manifold.Gluing Manifold.Cutting
open Skein Skein.EnhancedSewing AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.PhasedTangle Skein.CylinderMovie Skein.BallGerm Skein.Cylinder Skein.CylinderReparam
  LittleDisks

open scoped ContDiff Real

section Glitter

variable {m n : ℕ}
variable {A : OpenManifold m} {B : OpenManifold n}

/-- An affine coordinate. -/
structure AffineCoordinate (A : OpenManifold m) where
  f : A.X → ℝ
  lin : A.atlas.E →L[ℝ] ℝ
  smooth (z) : FramedFamily.SmoothAt A FramedFamily.R f z
  d (z) : FramedFamily.derivAt A FramedFamily.R f z = lin

namespace AffineCoordinate

open Skein.FramedFamily

def band : AffineCoordinate openBand :=
  ⟨Subtype.val, .id ℝ ℝ, TorusSheets.smooth_band, Orientation.mfderiv_band⟩

def pos : AffineCoordinate openUnitInterval :=
  ⟨Subtype.val, .id ℝ ℝ, TorusSheets.smooth_pos, Orientation.mfderiv_pos⟩

def fst (x : AffineCoordinate A) (B : OpenManifold n) : AffineCoordinate (A.prod B) where
  f := x.f ∘ Prod.fst
  lin := x.lin.comp (.fst ℝ A.atlas.E B.atlas.E)
  smooth _ := (x.smooth _).comp smoothAt_fst
  d _ := by rw [(x.smooth _).d_comp smoothAt_fst,x.d,d_fst]

def snd (x : AffineCoordinate B) (A : OpenManifold m) : AffineCoordinate (A.prod B) where
  f := x.f ∘ Prod.snd
  lin := x.lin.comp (.snd ℝ A.atlas.E B.atlas.E)
  smooth _ := (x.smooth _).comp smoothAt_snd
  d _ := by rw [(x.smooth _).d_comp smoothAt_snd,x.d,d_snd]

def line (c b : ℝ) : AffineCoordinate R where
  f t := c * ((show ℝ from t)-b)
  lin := c • ContinuousLinearMap.id ℝ ℝ
  smooth _ := by
    rw [smoothAt_self_iff]
    exact .of_forall fun _ =>
      (show ContDiff ℝ ∞ (fun t => c * (t-b)) by fun_prop).contDiffAt
  d _ := by
    rw [d_self]
    exact (((hasFDerivAt_id _).sub_const b).const_mul c).fderiv

def affine (x : AffineCoordinate A) (c b : ℝ) : AffineCoordinate A where
  f := (AffineCoordinate.line c b).f ∘ x.f
  lin := (AffineCoordinate.line c b).lin.comp x.lin
  smooth _ := ((AffineCoordinate.line c b).smooth _).comp (x.smooth _)
  d _ := by rw [((AffineCoordinate.line c b).smooth _).d_comp (x.smooth _), (AffineCoordinate.line c b).d, x.d]

def grow (x : AffineCoordinate A) (c : ℝ) : AffineCoordinate A :=
  { x.affine c 0 with
    f := fun z => c * x.f z
    smooth := by
      rw [show (fun z => c * x.f z) = (x.affine c 0).f from
        funext fun z => (by change _ = c * (_ - 0); rw [sub_zero])]
      exact (x.affine c 0).smooth
    d := by
      rw [show (fun z => c * x.f z) = (x.affine c 0).f from
        funext fun z => (by change _ = c * (_ - 0); rw [sub_zero])]
      exact (x.affine c 0).d }

lemma lin_at (x : AffineCoordinate A) (y : AffineCoordinate B) {p : A.X → B.X} {z}
    (hp : SmoothAt A B p z) (h : ∀ z, y.f (p z) = x.f z) (v) :
    y.lin (derivAt A B p z v) = x.lin v := by
  have e := (y.smooth _).d_comp hp
  rw [show y.f ∘ p = x.f from funext h, x.d, y.d] at e
  exact DFunLike.congr_fun e.symm v

end AffineCoordinate

variable (x y : AffineCoordinate A)

/-- The simultaneous zero locus of two coordinates, marked by their differentials. -/
def zeroLocusField : Field A := fun z =>
  ⟨if x.f z = 0 ∧ y.f z = 0 then
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (.pi (φ := fun _ => ℝ) ![x.lin, y.lin])
    else 0, 1⟩

lemma zeroLocusField_frame {z} (h : x.f z = 0 ∧ y.f z = 0) (v) :
    (zeroLocusField x y z).frame v 0 = x.lin v ∧ (zeroLocusField x y z).frame v 1 = y.lin v := by
  simp only [zeroLocusField, ite_eq_left h]
  exact ⟨rfl, rfl⟩

lemma zeroLocusField_eq_zero {z} (h : ¬ (x.f z = 0 ∧ y.f z = 0)) :
    zeroLocusField x y z = 0 := by simp only [zeroLocusField,ite_eq_right h]; rfl

lemma eq_zeroLocusField (a : Field A) (phase : ∀ z, (a z).phase = 1)
    (off : ∀ z, ¬ (x.f z = 0 ∧ y.f z = 0) → (a z).frame = 0)
    (mark : ∀ z, (x.f z = 0 ∧ y.f z = 0) → ∀ v,
      (a z).frame v 0 = x.lin v ∧ (a z).frame v 1 = y.lin v) :
    a = zeroLocusField x y := by
  refine funext (fun z => Fiber.ext ?_ (phase z))
  by_cases h : x.f z = 0 ∧ y.f z = 0
  · ext v i
    obtain ⟨b, c⟩ := mark z h v
    obtain ⟨d, e⟩ := zeroLocusField_frame x y h v
    fin_cases i
    · exact b.trans d.symm
    · exact c.trans e.symm
  · rw [zeroLocusField_eq_zero x y h]
    exact off z h

lemma gaugePull_zeroLocusField (x' y' : AffineCoordinate B) {p : A.X → B.X}
    (hp : ∀ z, FramedFamily.SmoothAt A B p z)
    (hx : ∀ z, x'.f (p z) = x.f z) (hy : ∀ z, y'.f (p z) = y.f z) :
    gaugePull A p 1 (zeroLocusField x' y') = zeroLocusField x y := by
  refine eq_zeroLocusField _ _ _ (fun _ => div_one _) ?_ ?_
  · intro z h
    exact congrArg Fiber.frame (show gaugePull A p 1 (zeroLocusField x' y') z = 0 from
      pullField_blank (zeroLocusField_eq_zero _ _ (by rw [hx,hy]; exact h)))
  · intro z h v
    rw [← x.lin_at x' (hp z) hx, ← y.lin_at y' (hp z) hy]
    exact zeroLocusField_frame x' y' (by rw [hx, hy]; exact h) _

end Glitter

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModelAt R b models .bare}
variable {K : BallOperations} {Q : FilmEvaluation K R}

abbrev AnnulusSmooth := StrandDiagrams.annulusModel.cylinder.inside.toOpenManifold

lemma after_shift (x : Label D Holonomy.disk 1) (p : DirectEmbedding Holonomy.disk Holonomy.disk)
    (a : Field AnnulusSmooth)
    (read : gaugePull AnnulusSmooth p.toCylinderPlacement.f 1 a = (image x).field)
    (off : ∀ z ∉ range p.toCylinderPlacement.f, a z = 0) :
    (image (x.pushforward p)).field = a := by
  let u := p.unaryOperation R .bare
  let op := phasedUnary u
  have slot : op.placements () = p.toCylinderPlacement := (R.emptyBoundaryOps.unary_supported ..).1
  let foggy :=
    decoratedTangle (emptyTangle : EnhancedSewing.PhasedTangle (nil .bare Holonomy.disk.cylinder))
  have fv : (applyUnary op foggy).field = 0 := by
    rw [show applyUnary op foggy = foggy from congrArg decoratedTangle
        (R.emptyBoundaryOps.unary_empty ..)]
    rfl
  funext z
  by_cases h : z ∈ range p.toCylinderPlacement.f
  · obtain ⟨w, rfl⟩ := h
    apply (gaugePull_cancel (g := 1) (FramedFamily.LocalDiffeoAt.bij
          (p.toCylinderPlacement.preservesOrientation.regular w)).2).mp
    rw [read, ← slot]
    exact congrFun (op.pull_insert (fun _ => decoratedTangle x.boundaryLabel) ()) w
  · rw [off z h, ← show (applyUnary op foggy).field z = 0 from congrFun fv z]
    refine op.insert_eq_off (fun _ => decoratedTangle x.boundaryLabel) (fun _ => foggy) (x := z) ?_
    intro g
    obtain ⟨⟨⟩, e⟩ := mem_iUnion.mp g
    exact h (slot ▸ e)

def sign (t : Bool) : ℝ := if t then 1 else -1

def scale (t : Bool) : ℝ := StrandDiagrams.sign t * (π*2)

lemma sign_ne (t) : StrandDiagrams.sign t ≠ 0 := by cases t <;> norm_num [StrandDiagrams.sign]

lemma scale_ne (t) : scale t ≠ 0 :=
  mul_ne_zero (sign_ne t) (by positivity)

lemma scale_not (t) : scale (!t) = -scale t := by
  cases t <;> simp [scale, StrandDiagrams.sign]

def along : AffineCoordinate AnnulusSmooth := (AffineCoordinate.band.snd _).fst _

def across : AffineCoordinate AnnulusSmooth := AffineCoordinate.band.snd _

def seedAcross (h : Band) := across.affine 1 h

def seedAlong (t : Bool) := StrandDiagrams.along.grow (StrandDiagrams.sign t)

lemma seed_cross (h : Band) (t : Bool) (z : AnnulusSmooth.X) :
    ((seedAcross h).f z = 0 ∧ (seedAlong t).f z = 0) ↔
      z.2 = h ∧ z.1.2 = 0 := by
  change (1 * (z.2.val - h.val) = 0 ∧ StrandDiagrams.sign t * z.1.2.val = 0) ↔ _
  rw [one_mul, sub_eq_zero, mul_eq_zero, or_iff_right (sign_ne t)]
  exact and_congr Subtype.ext_iff.symm ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

def singletonLabel (D : AnnularModelAt R b models .bare) (t : Bool) : Label D Holonomy.disk 1 :=
  Label.ofWord D (fun _ => t)

lemma seed_profile (D : AnnularModelAt R b models .bare) (t : Bool) :
    ∃ h, (image (singletonLabel D t)).field = zeroLocusField (seedAcross h) (seedAlong t) := by
  obtain ⟨g, -, shape, lin⟩ := D.straight (singletonLabel D t).configuration.word
  let i : Fin (singletonLabel D t).configuration.word.n := (0 : Fin 1)
  refine ⟨g i, eq_zeroLocusField _ _ _ (fun z => ((image (singletonLabel D t)).compatible z).unphased rfl)
      ?_ ?_⟩
  · intro z hz
    by_contra hn
    obtain ⟨j, x, rfl⟩ := Set.ext_iff.mp shape z |>.mp hn
    exact hz ((seed_cross ..).mpr
      ⟨congrArg g (Subsingleton.elim (α := Fin 1) j i), rfl⟩)
  · rintro ⟨⟨x, v⟩, u⟩ hz w
    obtain ⟨rfl, rfl⟩ : u = g i ∧ v = 0 := (seed_cross ..).mp hz
    obtain ⟨a, b⟩ := lin i x w
    refine ⟨a.trans (one_mul (show ℝ from w.2)).symm, b.trans ?_⟩
    change (if t then (show ℝ from w.1.2) else -(show ℝ from w.1.2)) =
      StrandDiagrams.sign t * (show ℝ from w.1.2)
    simp [StrandDiagrams.sign, ite_mul]

def recenteringInterval (h : Band) : Interval :=
  ⟨⟨-h.val/2, 1/2, by norm_num⟩, by
    change ‖-h.val/2‖ + 1/2 ≤ _
    rw [Real.norm_eq_abs, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith [h.prop.1, h.prop.2]⟩

def shrinkingInterval : Interval :=
  ⟨⟨0, (π*2)⁻¹, by positivity⟩, by
    change ‖(0 : ℝ)‖ + (π*2)⁻¹ ≤ _
    rw [norm_zero, zero_add, inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith [Real.two_le_pi]⟩

lemma foot_inj (g : Interval) : Injective g.bandMap :=
  fun _ _ h => Subtype.ext (g.inj (congrArg Subtype.val h))

def center (h : Band) : DirectEmbedding Holonomy.disk disk :=
  DirectEmbedding.straight _ _ {
    f := Prod.map shrinkingInterval.bandMap (recenteringInterval h).bandMap
    preservesOrientation := (Rect.positive_endpoint _).prod (Rect.positive_endpoint _)
    inj := (foot_inj _).prodMap (foot_inj _)
  }

lemma toCylinderPlacement_center (h : Band) (z) :
    (center h).toCylinderPlacement.f z =
      ((z.1.1, shrinkingInterval.bandMap z.1.2), (recenteringInterval h).bandMap z.2) := by
  obtain ⟨z, rfl⟩ := Holonomy.disk.surjective z
  rw [DirectEmbedding.toCylinderPlacement, into_frame]; rfl

lemma shrink_zero : shrinkingInterval.bandMap 0 = 0 :=
  Subtype.ext (by change 0 + (π*2)⁻¹ * 0 = 0; ring)

def first := across.grow 2

def second (t : Bool) := StrandDiagrams.along.grow (scale t)

def signedChart (t : Bool) := zeroLocusField StrandDiagrams.first (StrandDiagrams.second t)

lemma strand (D : AnnularModelAt R b models .bare) (t : Bool) :
    ∃ (x : Label D Holonomy.disk 1) (q : Band),
      x.centers 0 = (0, q) ∧ x.word 0 = t ∧ (image x).field = signedChart t := by
  obtain ⟨h, e⟩ := seed_profile D t
  refine ⟨(singletonLabel D t).pushforward (center h), (recenteringInterval h).bandMap 0,
    Prod.ext shrink_zero rfl, rfl, after_shift _ _ _ ?_ ?_⟩
  · rw [e]
    refine gaugePull_zeroLocusField _ _ _ _
      (fun _ => FramedFamily.LocalDiffeoAt.smoothAt ((center h).toCylinderPlacement.preservesOrientation.regular _)) ?_ ?_
    · intro z
      rw [toCylinderPlacement_center]
      change 2 * (-h.val/2 + 1/2*z.2.val) = 1 * (z.2.val - h.val)
      ring
    · intro z
      rw [toCylinderPlacement_center]
      change scale t * (0 + (π*2)⁻¹ * z.1.2.val) = StrandDiagrams.sign t * z.1.2.val
      rw [zero_add, scale, mul_assoc, mul_inv_cancel_left₀ (by positivity)]
  · intro z hz
    refine zeroLocusField_eq_zero _ _ (fun e => hz ⟨((z.1.1, 0), h), ?_⟩)
    rw [toCylinderPlacement_center, shrink_zero]
    change 2 * z.2.val = 0 ∧ scale t * z.1.2.val = 0 at e
    rw [mul_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
      or_iff_right (scale_ne t)] at e
    refine Prod.ext (Prod.ext rfl (Subtype.ext e.2.symm)) (Subtype.ext ?_)
    rw [e.1]
    change -h.val/2 + 1/2 * h.val = 0
    ring

/-! The opposite strand and reflection. -/

def reversal : DirectEmbedding Holonomy.disk disk :=
  DirectEmbedding.straight _ _ {
    f := Prod.map reverseBand reverseBand
    preservesOrientation := by
      have h := bounce_neg.prod bounce_neg
      rw [Manifold.Orientation.rightFirst_neg_right, Manifold.Orientation.rightFirst_neg_left,
          Manifold.TangentOrientation.AtlasOrientation.neg_neg] at h
      exact h
    inj := bounce_inv.injective.prodMap bounce_inv.injective
  }

lemma toCylinderPlacement_reversal (z) :
    reversal.toCylinderPlacement.f z = ((z.1.1, reverseBand z.1.2), reverseBand z.2) := by
  obtain ⟨z, rfl⟩ := Holonomy.disk.surjective z
  rw [DirectEmbedding.toCylinderPlacement, into_frame]; rfl

lemma reversal_onto : Surjective reversal.toCylinderPlacement.f := by
  intro z
  refine ⟨reversal.toCylinderPlacement.f z, ?_⟩
  simp only [toCylinderPlacement_reversal, bounce_inv _]
  rfl

lemma exists_single_mark (D : AnnularModelAt R b models .bare) (t : Bool) :
    ∃ T : Turn D, T.x.word 0 = t ∧ (image T.x).field = signedChart t := by
  obtain ⟨x, q, e, h, hx⟩ := strand D t
  obtain ⟨y, _, _, _, hy⟩ := strand D (!t)
  refine ⟨⟨x, y.pushforward reversal, ?_, q, e⟩, h, hx⟩
  symm
  refine DecoratedTangle.ext (after_shift _ _ _ ?_ (fun z hn => (hn (reversal_onto z)).elim))
  rw [mirror_field, hx, hy]
  have a (z) := FramedFamily.LocalDiffeoAt.smoothAt (reversal.toCylinderPlacement.preservesOrientation.regular z)
  have b (z) := (flipBand_here (Y := StrandDiagrams.annulusModel) z).smoothAt
  refine Eq.trans (funext fun z => pullField_comp (a z) (b _) _) ?_
  refine gaugePull_zeroLocusField _ _ _ _ (fun z => (b _).comp (a z)) ?_ ?_
  · intro z
    rw [Function.comp_apply, toCylinderPlacement_reversal]
    change 2 * - -z.2.val = 2 * z.2.val
    rw [neg_neg]
  · intro z
    rw [Function.comp_apply, toCylinderPlacement_reversal]
    change scale t * -z.1.2.val = scale (!t) * z.1.2.val
    rw [scale_not, mul_neg, neg_mul]

/-! ## The product profile and its read -/

def moment {n} (A : OpenManifold n) :=
  (AffineCoordinate.pos.snd A).affine 4 (1/2)

def waist : AffineCoordinate (Ambient torus.cylinder) :=
  (AffineCoordinate.band.snd _).fst _

def width (t : Bool) := waist.grow (scale t)

def orientedField (t : Bool) : Field (Ambient torus.cylinder) :=
  zeroLocusField (moment _) (width t)

open AnnularWords.TorusSheets AnnularWords.TorusSheets.Profile

lemma foil_cross (t : Bool) (z : (Ambient Holonomy.torus.cylinder).X) :
    ((moment _).f z = 0 ∧ (width t).f z = 0) ↔
      z.2 = Profile.midpoint ∧ z.1.2.val = 0 := by
  change (4 * (z.2.val - 1/2) = 0 ∧ scale t * z.1.2.val = 0) ↔ _
  rw [mul_eq_zero, or_iff_right (by norm_num : (4 : ℝ) ≠ 0), sub_eq_zero,
    mul_eq_zero, or_iff_right (scale_ne t)]
  exact and_congr (by rw [Subtype.ext_iff]; rfl) .rfl

lemma dry_foil (K : BallOperations) (t : Bool) (s : Profile)
    (shape : ∀ w, s.heightRamp w = 1/2 ↔ w = 0)
    (lin : ∀ w, π * s.slope w = scale t) :
    markOfDiagram (s.bareSheet models K).toPhasedDiagram = orientedField t := by
  refine eq_zeroLocusField _ _ _ (fun _ => rfl) ?_ ?_
  · intro z hz
    by_contra hn
    obtain ⟨a, b⟩ := (s.footprint' z).mp hn
    exact hz ((foil_cross ..).mpr ⟨a, (shape _).mp b⟩)
  · rintro ⟨⟨z, w⟩, r⟩ hz v
    obtain ⟨rfl, h⟩ : r = Profile.midpoint ∧ w.val = 0 := (foil_cross ..).mp hz
    have k := s.span (w := w) ((shape _).mpr h) z v
    rw [lin] at k
    exact k

lemma simple_foil (K : BallOperations) (t : Bool) :
    markOfDiagram (AnnularWords.bareSheet models K t).toPhasedDiagram = orientedField t := by
  cases t
  · exact dry_foil K false .down down_half (by simp [scale, StrandDiagrams.sign, Profile.slope])
  · exact dry_foil K true .up up_half (by simp [scale, StrandDiagrams.sign, Profile.slope])

def openUnitToBand (r : OpenUnit) : Band :=
  ⟨2 * r.val - 1, by constructor <;> linarith [r.prop.1, r.prop.2]⟩

lemma openUnitToBand_preservesOrientation :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.bandOrientation openUnitToBand :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.positive_real
          (f := fun z => 2 * z - 1)
      (by fun_prop) (fun z => by
        rw [deriv_sub_const, deriv_const_mul_field, deriv_id'']; norm_num)))

lemma cloth_smooth (z) :
    FramedFamily.SmoothAt (Ambient Holonomy.disk.cylinder) AnnulusSmooth
      (SeamNormalization.projectTime StrandDiagrams.annulusModel) z :=
  FramedFamily.smoothAt_fst.fst.pair ((FramedFamily.LocalDiffeoAt.smoothAt
        (openUnitToBand_preservesOrientation.regular _)).comp FramedFamily.smoothAt_snd)

lemma weave_foil {a : SeamNormalization.CylinderTangle o o} {t : Bool}
    (ha : a.field = signedChart t)
    (p : Manifold.Collars.OrientedEmbedding Holonomy.disk.cylinder.inside
        Holonomy.torus.cylinder.inside)
    (hp : ∀ z, (p.f z).2 = reverseBand z.1.2) :
    sample AnnulusSmooth p.f (orientedField (!t)) = SeamNormalization.suspendedFrame a := by
  trans zeroLocusField (moment AnnulusSmooth) ((StrandDiagrams.second t).fst _)
  · refine gaugePull_zeroLocusField _ _ _ _
      (fun _ => sample_smooth (FramedFamily.LocalDiffeoAt.smoothAt (p.preservesOrientation.regular _))) (fun _ => rfl) ?_
    intro z
    change scale (!t) * (p.f z.1).2.val = scale t * z.1.1.2.val
    rw [hp, scale_not]
    exact neg_mul_neg ..
  · symm
    rw [SeamNormalization.suspendedFrame, ha]
    refine gaugePull_zeroLocusField _ _ _ _ cloth_smooth ?_ (fun _ => rfl)
    intro z
    change 2 * (2 * z.2.val - 1) = 4 * (z.2.val - 1/2)
    ring

lemma realizes_closing (s : Circle) {a : SeamNormalization.CylinderTangle o o} {t : Bool}
    (ha : a.field = signedChart t) {F : WireMovie K diskLabel diskLabel}
    (h : RepresentsGerms F.val (AnnularWords.bareSheet models K (!t)).toPhasedDiagram) :
    SeamNormalization.CircularMovie (meridianPlacement s) a F := by
  have emp := (singleSheet_bareSheet models K (!t)).1
  have hf : F.val.field = orientedField (!t) := by
    rw [← simple_foil K]
    exact funext (fun z => h.field (by simp [TangleCategory.Filling.exterior, emp]))
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.labeledGerms, emp]; rfl
  · rw [hf]; exact weave_foil ha _ (fun _ => rfl)
  · rw [hf]; exact weave_foil ha _ (fun _ => rfl)

/-! ## Bare torus sheet calculation -/

variable [HasMovieOperations] [IntervalOperations] [BallRealization]
variable {C : CylinderAlgebra .bare} (std : SkeinPresentation K C)
variable (hs : Holonomy.torus.Decomposable) (P : GradedEvaluation Q)
variable (meter : WireTransport R .bare) (pr : TransportsEvaluation meter P)
variable (A : HolonomyReader D) (step : MotionCompatible A meter) (sw : SymmetricOnDisks A)

include std hs pr step sw

lemma read_simple (ρ : LocalSystem Holonomy.torus.surface.X) (t : Bool) :
    A.read ρ (.vac D Holonomy.torus) (.vac D Holonomy.torus)
      (Q.eval (AnnularWords.bareSheet models K (!t))) =
      meridianMatrix ρ t • 1 := by
  obtain ⟨F, hF⟩ :=
    (moviePresentation K diskLabel diskLabel).to_generator (AnnularWords.bareSheet models K (!t))
  rw [← P.via F _ hF]
  obtain ⟨T, e, h⟩ := exists_single_mark D t
  let d : SeamNormalization.Depth := ⟨1/8, by norm_num, by norm_num⟩
  have k := (realizes_closing (offset d T.q) h hF).product std d
    (band_inst (offset d T.q) R) (join_inst (offset d T.q) R)
  rw [turn_value d T hs A P sw meter step pr ρ F k, e]

/-- Bare sheet reading for any `HolonomyReader` with disk swap and motion. -/
theorem read_single_loop : SheetRule Q A := by
  intro ρ p t hp
  rw [hp.equal_value (singleSheet_bareSheet models K t) Q]
  cases t
  · exact read_simple std hs P meter pr A step sw ρ true
  · exact read_simple std hs P meter pr A step sw ρ false

end Holonomy.StrandDiagrams

end

end OAI.Geometry.ExoticSphere
