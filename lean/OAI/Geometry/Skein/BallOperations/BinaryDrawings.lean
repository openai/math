import OAI.Geometry.Skein.ArityExtension.ProductCompatibility
import OAI.Geometry.Skein.BallOperations.LowArity

/-!
Moving two cylinders into opposite half-balls realizes a split product as a binary drawing with zero
Euler shift.
-/

/-! Explicit degree and value. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

/-- True product cylinder. Here, `t` is the time at the input rim in log-radius, viewing the
output as time 0. -/
def cylinder (L : FramedLink) (t : ℝ) (h : t < 0) : UnaryDrawing L L where
  ball _ := roundPort t
  surface := L.cone
  disjoint_balls {i j} h := (h (Subsingleton.elim i j)).elim
  interior i := body_roundPort t ▸ Metric.closedBall_subset_ball
    (Real.exp_lt_one_iff.mpr h)
  center_not_mem _ := ((roundPort_center _).symm : 0 = (roundPort t).center _) ▸ L.zero_not_mem_cone
  collar _ _ _ _ := Eventually.of_forall fun w => by
    change (L.cone.frame (radialDilation t w)).comp ((ofLinearEquiv _).tangent w) = _
    rw [tangent_ofLinearEquiv, cyl_pull]
  outer_collar _ _ := EventuallyEq.rfl
  compact_exterior := by
    have k : L.cone.support ∩ (roundPort t).insideᶜ =
        closure L.cone.support ∩ (roundPort t).insideᶜ := by
      ext z
      exact ⟨fun i => ⟨subset_closure i.1, i.2⟩, fun i => ⟨L.cone_closed_away_from_zero
        (fun e => i.2 (by rw [e,inside_roundPort];simp [Real.exp_pos])) i.1,i.2⟩⟩

    unfold PuncturedSurface.exteriorSurface PuncturedSurface.outside PuncturedSurface.ballInteriors
    dsimp only
    rw [iUnion_const]
    change IsCompact (L.cone.support ∩ (roundPort t).insideᶜ ∩ _)
    rw [k]
    exact (isCompact_closedBall _ _).inter_left
      (isClosed_closure.inter (roundPort t).inside_open.isClosed_compl)

namespace Cylinder
variable (L : FramedLink) (t : ℝ)
open OAI.Topology.AlexanderSpanier

private lemma hasEuler_zero (h : t ≤ 0) : HasEuler (L.sheet.support × Icc t 0) 0 := by
  let I := Icc t 0
  have : ContractibleSpace I := (convex_Icc t 0).contractibleSpace
    (nonempty_Icc.mpr h)
  have : CompactSpace L.sheet.support := isCompact_iff_compactSpace.mp L.closed.isCompact
  let e := fun i => LinearEquiv.ofBijective _
      (bijective_fst ℚ (Y:=↥I) L.sheet.support i)
  have a := Topology.NeighborhoodRetract.euler_link L.sheet L.closed.isCompact
  exact ⟨Complex.FiniteCohomology.of_equiv (fun i => (e i).symm) a.1,
    (Complex.euler_equiv (fun i => (e i).symm)).trans a.2⟩

def parametrize : L.sheet.support × Icc t 0 → AmbientSpace :=
  fun p => RadialCoordinates.radial (p.2.val, p.1.val)

private lemma isEmbedding_parametrize : Topology.IsEmbedding (parametrize L t) := by
  have u (x : L.sheet.support × Icc t 0) :
      (x.2.val, x.1.val) ∈ RadialCoordinates.radial.source := trivial

  have : CompactSpace L.sheet.support := isCompact_iff_compactSpace.mp L.closed.isCompact
  have c : Continuous (parametrize L t) := continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.comp (g := RadialCoordinates.radial) (f := fun x : L.sheet.support × Icc t 0 => (x.2.val, x.1.val))
      (RadialCoordinates.radial.continuousAt (u x)) (by fun_prop)
  exact (c.isClosedEmbedding fun x y e =>
    let a := RadialCoordinates.radial.injOn_source (u x) (u y) e
    Prod.ext (Subtype.ext (congrArg Prod.snd a)) (Subtype.ext (congrArg Prod.fst a))
    ).isEmbedding

private lemma ballSurface_eq_range (d : UnaryDrawing L L) (p : d.ball 0 = roundPort t)
    (m : d.surface = L.cone) : ballSurface d = range (parametrize L t) := by
  have e : d.ballInteriors = Metric.ball 0 (Real.exp t) := by
    have v i : d.ball i = d.ball 0 := congrArg d.ball (Subsingleton.elim i _)
    unfold PuncturedSurface.ballInteriors; simp_rw [v, p]; rw [iUnion_const, inside_roundPort]
  rw [ballSurface, PuncturedSurface.exteriorSurface, PuncturedSurface.outside, e, m]
  ext x; constructor
  · rintro ⟨⟨k, y⟩, z⟩
    have nz : x ≠ 0 := fun r => L.zero_not_mem_cone (r ▸ k)
    have b : Real.exp t ≤ ‖x‖ := by simpa using y
    have r : ‖x‖ ≤ Real.exp 0 := by simpa [closedDisk] using z

    have w := Real.exp_log (norm_pos_iff.mpr nz)
    exact ⟨(⟨_, (L.mem_cone nz).mp k⟩,
      ⟨_, Real.exp_le_exp.mp (show Real.exp t ≤ Real.exp (Real.log ‖x‖) from b.trans_eq w.symm),
          Real.exp_le_exp.mp (w.trans_le r)⟩), RadialCoordinates.radial.apply_symm_apply nz⟩
  rintro ⟨⟨x, a⟩, rfl⟩
  have i : ‖parametrize L t (x, a)‖ = Real.exp a.val := by
    simp [parametrize, norm_smul]
  exact ⟨⟨(L.cone_radial _ _).mpr x.prop,
    by simpa [i,Real.exp_lt_exp] using a.prop.1⟩,
    by simpa [closedDisk,i] using a.prop.2⟩

theorem shift_eq_zero (d : UnaryDrawing L L) (p : d.ball 0 = roundPort t)
    (m : d.surface = L.cone) (u : t ≤ 0) : ballShift d = 0 := by
  unfold ballShift
  rw [ballSurface_eq_range _ _ d p m]
  exact neg_eq_zero.mpr (hasEuler_range (isEmbedding_parametrize L t) (hasEuler_zero L t u)).2

theorem shift_cylinder (u : t < 0) : ballShift (cylinder L t u) = 0 :=
  shift_eq_zero L t _ rfl rfl u.le

end Cylinder

variable {V : GradedSpaces} {L : FramedLink}

lemma heq_of_incl {j k : Bidegree}
    (h : j = k) {x : V.Component L j} {y : V.Component L k}
    (e : V.includeComponent L j x = V.includeComponent L k y) :
    HEq x y := by
  cases h; exact heq_of_eq (V.include_injective L j e)

end

end OAI.Geometry.Skein.BallOperations

/-! ## Push by a diffeotopy supported inside the disk -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open _root_.OAI.Geometry.Skein.ArityExtension (DiskIsotopy frame_move_germ_iff)

noncomputable section

namespace Movement
variable {L R : FramedLink}
variable {n : ℕ} {l : Fin n → FramedLink}
    (d : DiskIsotopy)

set_option backward.isDefEq.respectTransparency false in
def pushDrawing (v : BallDiagram l R) : BallDiagram l R where
  toPuncturedSurface := v.toPuncturedSurface.push d.diffeo.toPartialDiffeomorph d.oriented (fun _ _ => trivial)
  interior i := by
    rw [PuncturedSurface.push, EmbeddedBall.place_body]
    exact image_subset_iff.mpr fun x h => (d.mem_disk_iff x).mpr (v.interior i h)
  outer_collar x i := by
    have k :=
      (frame_move_germ_iff (U := v.surface) (V := v.surface) (f := d.diffeo.toPartialDiffeomorph)
      (g := refl AmbientSpace AmbientSpace) trivial trivial (d.eventuallyEq_id i)).mpr EventuallyEq.rfl
    rw [FramedSubmanifold.pushforward_refl, show d.diffeo.toPartialDiffeomorph x =
        x from (d.eventuallyEq_id i).self_of_nhds] at k
    exact k.trans (v.outer_collar x i)
  compact_exterior := by
    erw [PuncturedSurface.push_exteriorSurface]
    convert v.compact_exterior.image d.diffeo.continuous using 1
    ext x; obtain ⟨x, rfl⟩ := d.diffeo.surjective x
    change d.diffeo x ∈ d.diffeo '' (univ ∩ _) ∩ _ ↔ d.diffeo x ∈ d.diffeo '' _
    simp only [univ_inter, (show Injective d.diffeo from d.diffeo.injective).mem_set_image,
      mem_inter_iff, d.mem_closedDisk_iff]

def chart : BallChart := ⟨d.diffeo.toPartialDiffeomorph, subset_univ _, d.oriented⟩

variable (v : BallDiagram l R)

set_option backward.isDefEq.respectTransparency false in
lemma shift_pushDrawing : ballShift (pushDrawing d v) = ballShift v := by
  have e : ballSurface (pushDrawing d v) = d.diffeo '' ballSurface v := by
    rw [ballSurface, pushDrawing, PuncturedSurface.push_exteriorSurface, ballSurface]
    ext x; obtain ⟨x, rfl⟩ := d.diffeo.surjective x
    change d.diffeo x ∈ d.diffeo '' (univ ∩ _) ∩ _ ↔ d.diffeo x ∈ d.diffeo '' _
    simp only [univ_inter, (show Injective d.diffeo from d.diffeo.injective).mem_set_image,
      mem_inter_iff, d.mem_closedDisk_iff]
  have g := Topology.AlexanderSpanier.homeomorphEquiv (R := ℚ)
    (d.diffeo.toHomeomorph.isEmbedding.homeomorphImage (ballSurface v))
  unfold ballShift
  rw [e]
  exact congrArg Neg.neg (Topology.AlexanderSpanier.Complex.euler_equiv g).symm

lemma transports : (chart d).TransportsDrawing (.refl R)
    (fun i => .refl (l i)) v (pushDrawing d v) where
  boundary := ⟨(by
    change d.diffeo '' _ = _
    rw [Diffeomorph.image_eq_preimage_symm]
    ext x; exact Iff.trans (d.mem_closedDisk_iff _).symm (by rw [d.diffeo.apply_symm_apply])),
    (by
    change d.diffeo '' _ = _
    rw [Diffeomorph.image_eq_preimage_symm]
    ext x; exact Iff.trans (d.mem_disk_iff _).symm (by rw [d.diffeo.apply_symm_apply])),
    fun x => (d.eventuallyEq_id (disjoint_left.mp Metric.sphere_disjoint_ball x.prop)).self_of_nhds⟩
  inputs _ := .of_same (.refl _)
  frame x _ _ := DFunLike.ext _ _ (v.surface.pushforward_frame_apply _ trivial)

lemma unary_pushDrawing {V : GradedSpaces} (m : Axioms.LowArityOperations V)
    (v : UnaryDrawing L R) :
    m.unaryMap (pushDrawing d v) = m.unaryMap v := by
  simpa only [m.reparam_id, LinearMap.id_comp, LinearMap.comp_id] using
    (m.unary_natural v _ (.refl L) (.refl R) (chart d) (transports d v)).symm

end Movement

end

end OAI.Geometry.Skein.BallOperations

/-! ## Cylinder shifted left -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open _root_.OAI.Geometry.Skein.ArityExtension (DiskIsotopy exists_height_decreasing_isotopy negativeLink AvoidsEquator)

noncomputable section

variable {V : GradedSpaces} {L : FramedLink} {q : Axioms.Normal}

structure HalfBallMotion (q : Axioms.Normal) where
  motion : DiskIsotopy
  nonincreasing (x : AmbientSpace) : q (motion.diffeo x) ≤ q x
  logRadius : ℝ
  logRadius_neg : logRadius < 0
  moved_negative : ∀ x ∈ (roundPort logRadius).body, q (motion.diffeo x) < 0

theorem exists_halfBallMotion (h : q ≠ 0) : Nonempty (HalfBallMotion q) := by
  obtain ⟨d, k, m⟩ := exists_height_decreasing_isotopy q h
  obtain ⟨r, y, t⟩ := Metric.mem_nhds_iff.mp
    ((q.continuous.comp d.diffeo.continuous).continuousAt.eventually (Iio_mem_nhds m))
  obtain ⟨w, a, rw'⟩ := ((Real.tendsto_exp_atBot.eventually (gt_mem_nhds y)).and
    (eventually_lt_atBot 0)).exists
  refine ⟨⟨d, k, w, rw', ?_⟩⟩
  rw [body_roundPort]
  exact fun x i => t (Metric.closedBall_subset_ball a i)

namespace HalfBallMotion
variable (d : HalfBallMotion q)

def cylinder (L : FramedLink) : UnaryDrawing L L :=
  Movement.pushDrawing d.motion (BallOperations.cylinder L d.logRadius d.logRadius_neg)

lemma shift_zero : ballShift (d.cylinder L) = 0 :=
  (Movement.shift_pushDrawing d.motion _).trans (Cylinder.shift_cylinder _ _ _)

lemma unary_eq_id (m : Axioms.LowArityOperations V) :
    m.unaryMap (d.cylinder L) = LinearMap.id :=
  (Movement.unary_pushDrawing d.motion m _).trans (m.unit _ _ d.logRadius_neg rfl rfl)

lemma input_oneSide (L : FramedLink) (i) : Axioms.OnOneSide q ((d.cylinder L).ball i) := by
  dsimp only [Axioms.OnOneSide, HalfBallMotion.cylinder, Movement.pushDrawing,
      PuncturedSurface.push]
  rw [EmbeddedBall.place_body]
  rintro _ ⟨x, i, rfl⟩
  exact d.moved_negative x i

/-- Global proof of containment in the left open half-space. -/
lemma negative_on_support (h : AvoidsEquator q L)
    {y : AmbientSpace} (a : y ∈ (d.cylinder (negativeLink q L)).surface.support) : q y < 0 := by
  change y ∈ ((negativeLink q L).cone.pushforward _).support at a
  rw [FramedSubmanifold.pushforward_diff_support] at a
  obtain ⟨z, i, rfl⟩ := a
  have nz : z ≠ 0 := fun e => (FramedLink.zero_not_mem_cone (negativeLink q L)) (e ▸ i)
  have t := ((negativeLink q L).mem_cone nz).mp i
  rw [←FramedSubmanifold.frame_ne, ArityExtension.frame_negativeLink h] at t
  have l : q (RadialCoordinates.direction z).val < 0 := by by_contra m; exact t (ite_eq_right m)
  rw [RadialCoordinates.direction_val nz, map_smul, smul_eq_mul] at l
  exact (d.nonincreasing z).trans_lt ((mul_neg_iff.mp l).resolve_right
    (fun p => not_lt_of_ge (inv_nonneg.mpr (norm_nonneg z)) p.1) |>.2)

end HalfBallMotion

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift
open _root_.OAI.Geometry.Skein.ArityExtension (AvoidsEquator negativeLink)

noncomputable section

variable {V : GradedSpaces} {q : Axioms.Normal} {L : FramedLink}

namespace GradedSpaces

def castEquiv {A B : FramedLink} (V : GradedSpaces) (a : A = B) :
    V.Total A ≃ₗ[ℂ] V.Total B :=
  a ▸ LinearEquiv.refl ℂ _

end GradedSpaces

namespace Axioms.SplitProduct

variable (m : SplitProduct V)

def reindex {q L A B}
    (a : negativeLink q L = A) (b : negativeLink (-q) L = B) :
    V.Total A →ₗ[ℂ] V.Total B →ₗ[ℂ] V.Total L := by
  subst A B
  exact m.product q L

lemma reindex_apply {q L A B}
    (a : negativeLink q L = A) (b : negativeLink (-q) L = B) x y :
    m.reindex a b x y = m.product q L (V.castEquiv a.symm x) (V.castEquiv b.symm y) := by
  cases a; cases b; rfl

end Axioms.SplitProduct

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
variable {L R K : FramedLink}

structure BinaryDrawing (L R K : FramedLink) where
  normal : Normal
  leftLink : FramedLink
  rightLink : FramedLink
  split : RimSplit normal K leftLink rightLink
  left : UnaryDrawing L leftLink
  right : UnaryDrawing R rightLink
  left_supported : SupportedOnSide normal left
  right_supported : SupportedOnSide (-normal) right

namespace BinaryDrawing
variable (p : BinaryDrawing L R K)

def sheet : Surface := p.left_supported.sheet.union p.right_supported.sheet

lemma disjoint : Disjoint (p.left.ball 0).body (p.right.ball 0).body :=
  disjoint_left.mpr fun _ a b => not_both_negative
    (p.left_supported.inputs 0 _ a) (p.right_supported.inputs 0 _ b)

abbrev inputs (L R : FramedLink) : Fin 2 → FramedLink := ![L, R]

private lemma frame_at_input (v : UnaryDrawing L K)
    (s : Surface) (e : ∀ x ∈ (v.ball 0).body, v.surface.frame =ᶠ[𝓝 x] s.frame) :
    ((v.ball 0).center ℬ ∉ s.support) ∧
    ∀ z ∈ closedDisk 4, z ≠ 0 → ∀ᶠ y in 𝓝 z,
      (s.frame ((v.ball 0).chart y)).comp ((v.ball 0).chart.tangent y)
      = L.cone.frame y := by

  constructor
  · rw [←FramedSubmanifold.frame_ne, ← (e _ ((v.ball 0).center_body ℬ)).self_of_nhds,
      FramedSubmanifold.frame_ne]
    exact v.center_not_mem 0
  intro z hz nz
  filter_upwards [v.collar 0 z hz nz,
    ((v.ball 0).chart.continuousAt ((v.ball 0).disk_subset_source hz)).eventually
     (e _ (mem_image_of_mem _ hz))] with y r h
  rw [show s.frame _ = v.surface.frame ((v.ball 0).chart y) from h.symm]; exact r

lemma left_frame_germ (x) (e : x ∈ (p.left.ball 0).body) :
    p.left.surface.frame =ᶠ[𝓝 x] p.sheet.frame :=
  (p.right_supported.sheet.by_left (p.left_supported.inputs 0 _ e)).symm

lemma right_frame_germ (x) (e : x ∈ (p.right.ball 0).body) :
    p.right.surface.frame =ᶠ[𝓝 x] p.sheet.frame :=
  (p.left_supported.sheet.by_right (p.right_supported.inputs 0 _ e)).symm

def punctured : PuncturedSurface ℬ (inputs L R) where
  ball := ![p.left.ball 0, p.right.ball 0]
  disjoint_balls := by
    intro i j h; fin_cases i <;> fin_cases j
    exacts [(h rfl).elim, p.disjoint, p.disjoint.symm, (h rfl).elim]
  surface := p.sheet
  center_not_mem := by
    intro i; fin_cases i
    exacts [(frame_at_input p.left _ p.left_frame_germ).1, (frame_at_input p.right _ p.right_frame_germ).1]
  collar := by
    intro i; fin_cases i
    exacts [(frame_at_input p.left _ p.left_frame_germ).2, (frame_at_input p.right _ p.right_frame_germ).2]

lemma ballInteriors_unary (v : UnaryDrawing L K) : v.ballInteriors = (v.ball 0).inside := by
  ext x; change x ∈ ⋃ _, _ ↔ _
  simp [Fin.exists_fin_one]

lemma ballInteriors_eq_union :
    p.punctured.ballInteriors =
      (p.left.ball 0).inside ∪ (p.right.ball 0).inside := by
  ext x; simp only [punctured, PuncturedSurface.ballInteriors, mem_iUnion, Fin.exists_fin_two, mem_union]; rfl

lemma support :
    p.sheet.support = p.left.surface.support ∪ p.right.surface.support :=
  p.left_supported.sheet.support p.right_supported.sheet _ rfl

lemma ballSurface_eq_union :
    p.punctured.exteriorSurface ∩ closedDisk 4 = ballSurface p.left ∪ ballSurface p.right := by
  simp only [ballSurface, PuncturedSurface.exteriorSurface, PuncturedSurface.outside,
      p.ballInteriors_eq_union, ballInteriors_unary]
  rw [show p.punctured.surface.support = _ from p.support]
  ext x
  have a : x ∈ p.left.surface.support → x ∉ (p.right.ball 0).inside :=
    fun v h => not_both_negative (p.left_supported.sheet _ v)
      (p.right_supported.inputs 0 _ ((p.right.ball 0).inside_sub h))
  have b : x ∈ p.right.surface.support → x ∉ (p.left.ball 0).inside :=
    fun v h => not_both_negative (p.left_supported.inputs 0 _ ((p.left.ball 0).inside_sub h))
      (p.right_supported.sheet _ v)
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

def drawing : BallDiagram (inputs L R) K where
  toPuncturedSurface := p.punctured
  interior i := by fin_cases i; exacts [p.left.interior 0,p.right.interior 0]
  outer_collar x h := by
    rw [←p.split.cone_add]
    exact EventuallyEq.add (p.left.outer_collar _ h) (p.right.outer_collar _ h)
  compact_exterior := p.ballSurface_eq_union.symm ▸ (p.left.compact_exterior.union p.right.compact_exterior)

def swap : BinaryDrawing R L K where
  normal := -p.normal
  leftLink := p.rightLink
  rightLink := p.leftLink
  split := p.split.swap
  left := p.right
  right := p.left
  left_supported := p.right_supported
  right_supported := (neg_neg p.normal).symm ▸ p.left_supported

lemma swap_sheet : p.swap.drawing.surface = p.drawing.surface :=
  FramedSubmanifold.ext_frame _ _ (add_comm _ _)

lemma shift_add : ballShift p.drawing = ballShift p.left + ballShift p.right := by
  have c : Topology.AlexanderSpanier.HasEuler ↥(ballSurface p.left ∩ ballSurface p.right) 0 := by
    rw [eq_empty_iff_forall_notMem.mpr
      (show ∀ x, x ∉ ballSurface p.left ∩ ballSurface p.right from fun _ a =>
        not_both_negative (p.left_supported.sheet _ a.1.1.1) (p.right_supported.sheet _ a.2.1.1))]
    exact Topology.AlexanderSpanier.hasEuler_empty
  unfold ballShift
  rw [show ballSurface p.drawing = _ from p.ballSurface_eq_union]
  rw [(Topology.AlexanderSpanier.hasEuler_union (A := ballSurface p.left)
        (B := ballSurface p.right) p.left.compact_exterior p.right.compact_exterior
      ⟨ballSurface_finiteCohomology _, rfl⟩ ⟨ballSurface_finiteCohomology _, rfl⟩ c).2]
  abel

def labeledDrawing (H : BallOperations) (i j) (x : H.Label L i) (y : H.Label R j) :
    IndexedFilling H K :=
  ⟨2, inputs L R, ![i, j], p.drawing, Fin.cases x (Fin.cases y (fun a => a.elim0))⟩

end BinaryDrawing

end

end OAI.Geometry.Skein.BallOperations

/-! ## The signed disjoint evaluation on the actual presentations `BinaryDrawing` -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink)

noncomputable section

open Axioms
variable {V : GradedSpaces} {q : Axioms.Normal} {K A B L R : FramedLink}

namespace RimSplit
variable (e : RimSplit q K A B)
variable (m : SplitProduct V)

abbrev product := m.reindex e.left e.right

lemma graded_swap {i j x y} (a : V.HasDegree i x) (b : V.HasDegree j y) :
    e.product m x y =
      SeparatingCut.koszulSign i.1 j.1 • e.swap.product m y x := by
  obtain rfl := e.left; obtain rfl := e.right

  refine (m.graded_swap e.separated e.normal_ne_zero a b).trans ?_
  rw [product, m.reindex_apply]
  have u {A B} (d : A = B) (v : V.Total A) :
      V.castEquiv d v = V.cast d v := by cases d; rfl
  rw [u e.swap.right.symm x]
  rfl

end RimSplit

namespace BinaryDrawing
variable (p : BinaryDrawing L R K) (m : LowArityOperations V)
open Axioms.LowArityOperations

def product :=
  ((LinearMap.llcomp ℂ (V.Total R) (V.Total p.rightLink) (V.Total K)).flip
    (m.unaryMap p.right)).comp
      ((p.split.product m.toSplitProduct).comp (m.unaryMap p.left))

abbrev InputSpace (V : GradedSpaces) (L R : FramedLink) (u : Fin 2 → Bidegree) (i : Fin 2) :=
  V.Component (inputs L R i) (u i)

abbrev inputLabels {V : GradedSpaces} {i j : Bidegree}
    (x : V.Component L i) (y : V.Component R j) :
    ∀ p, InputSpace V L R ![i, j] p :=
  Fin.cases x (Fin.cases y (fun a => a.elim0))

end BinaryDrawing

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
variable {V : GradedSpaces} {K L R : FramedLink} {q : Normal}

namespace HalfBallMotion

lemma supportedOnSide (d : HalfBallMotion q) (e : RimSplit q K L R) :
    SupportedOnSide q (d.cylinder L) :=
  ⟨d.input_oneSide L, by obtain rfl := e.left; exact fun _ h => d.negative_on_support e.separated h⟩

end HalfBallMotion

namespace RimSplit
variable (e : RimSplit q K L R) (w : HalfBallMotion q) (u : HalfBallMotion (-q))

def binaryDrawing : BinaryDrawing L R K :=
  ⟨_, _, _, e, w.cylinder _, u.cylinder _, w.supportedOnSide e, u.supportedOnSide e.swap⟩

theorem shift_binaryDrawing : ballShift (e.binaryDrawing w u).drawing = 0 :=
  (BinaryDrawing.shift_add _).trans ((congrArg₂ (·+·) w.shift_zero u.shift_zero).trans (add_zero _))

variable (m : LowArityOperations V)

lemma product_binaryDrawing : (e.binaryDrawing w u).product m = e.product m.toSplitProduct :=
  LinearMap.ext fun v => LinearMap.ext fun z => congrArg₂
    (fun x y => e.product m.toSplitProduct x y)
    (DFunLike.congr_fun (w.unary_eq_id (L := L) m) v)
    (DFunLike.congr_fun (u.unary_eq_id (L := R) m) z)

end RimSplit

end

end OAI.Geometry.Skein.BallOperations
