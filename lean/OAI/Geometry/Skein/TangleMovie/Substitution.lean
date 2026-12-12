import OAI.Geometry.Skein.BallOperations.BinaryDrawings
import OAI.Geometry.Skein.BallOperations.SplitDrawings
import OAI.Geometry.Skein.BallSubstitution

/-!
Grafting labeled drawings into a pair of disjoint input balls defines a bilinear operation.
Substitution through a compatible unary drawing preserves the separation.
-/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

variable {L K A B : FramedLink} {q : Axioms.Normal}

def unaryDrawing (f : UnaryDrawing L K) (i) (x : H.Label L i) :=
  (LowArityDrawing.labeledUnary f H i x).list

lemma unaryDrawing_in_halfSpace (f : UnaryDrawing L K) (h : SupportedOnSide q f) (i)
    (x : H.Label L i) :
    LiesOnSide q (unaryDrawing f i x) :=
  ⟨fun _ m => List.mem_singleton.mp m ▸ h.inputs 0, h.sheet⟩

lemma unaryDrawing_degree (e : EulerShift.HasEulerShift H) (f : UnaryDrawing L K) (i) (x : H.Label L i) :
    (unaryDrawing f i x).degree = i + (0, ballShift f) := by
  rw [DiskReading.Filling.degree, unaryDrawing, DiskReading.Filling.list_toIndexed, IndexedFilling.degree]
  change outputDegree (fun _ : Fin 1 => i) (H.qShift f) = _
  rw [e]
  simp [outputDegree]

structure IsPostcomposition (f : UnaryDrawing L K) (a : DiskReading.Filling H L)
    (b : DiskReading.Filling H K) :
    Prop where
  inputs_match : List.Forall₂ Slot.Same (a.toIndexed.children (f.ball 0)) b.holes
  frame_outside : EqOn f.surface.frame b.sheet.frame (f.ball 0).insideᶜ
  frame_inside : EqOn (a.sheet.pushforward (f.ball 0).chart).frame b.sheet.frame (f.ball 0).inside

lemma evaluate_of_postcomposition (s : EvaluationLaws H)
    {f : UnaryDrawing L K} {a : DiskReading.Filling H L} {b : DiskReading.Filling H K}
    (g : IsPostcomposition f a b) :
    b.evaluation = (unaryDrawing f a.degree a.label).evaluation :=
  Eq.symm (s.substitute ⟨L,a.toIndexed,f.ball 0,[],[],rfl,by simpa only [List.append_nil,List.nil_append]
    using g.inputs_match, g.frame_outside, g.frame_inside⟩)

def postcompose (a : DiskReading.Filling H L) (f : UnaryDrawing L K) : DiskReading.Filling H K :=
  let u := a.toIndexed
  (IndexedFilling.mk u.n u.link u.deg
        (f.graft u.ball (Equiv.sumEmpty ..)) u.labels).list

lemma isPostcomposition_postcompose (a : DiskReading.Filling H L) (f : UnaryDrawing L K) :
    IsPostcomposition f a (postcompose a f) where
  inputs_match := List.forall₂_refl _
  frame_outside := fun _ h => (f.merge_outside a.toIndexed.ball h).self_of_nhds.symm
  frame_inside := fun _ h =>
    (f.merge_inside a.toIndexed.ball ((f.ball 0).inside_sub h)).self_of_nhds.symm

open Classical in
def placeInput (p : BallChart) (x : DiskReading.Slot H) : DiskReading.Slot H :=
  if h : x.port.body ⊆ disk 4 then
    x.rechart (p.nested x.port h) else x

lemma inputs_postcompose (a : DiskReading.Filling H L) (f : UnaryDrawing L K) :
    (postcompose a f).holes = a.holes.map (placeInput (f.ball 0)) := by
  have e : a.holes = List.ofFn a.toIndexed.slot :=
    (congrArg Filling.holes a.toIndexed_list).symm
  rw [e, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [comp_apply, placeInput]
  rw [dite_eq_left (a.toIndexed.ball.interior i)]
  rfl

lemma mem_inputs_postcompose {a : DiskReading.Filling H L} (f : UnaryDrawing L K)
    {t : DiskReading.Slot H}
    (m : t ∈ (postcompose a f).holes) :
    ∃ u ∈ a.holes, ∃ h : u.port.body ⊆ disk 4,
      t = u.rechart ((f.ball 0).nested u.port h) := by
  rw [inputs_postcompose] at m
  obtain ⟨u, h, rfl⟩ := List.mem_map.mp m
  exact ⟨u, h, _, dite_eq_left (a.valid.fits u h)⟩

lemma evaluate_cylinder (s : EvaluationLaws H) {t : ℝ} (h : t < 0) (a : DiskReading.Filling H K) :
    (postcompose a (cylinder K t h)).evaluation = a.evaluation :=
  (evaluate_of_postcomposition s (isPostcomposition_postcompose _ _)).trans (s.id t _ _ _ h rfl rfl)

lemma evaluate_halfBallMotion (s : EvaluationLaws H) (w : HalfBallMotion q) (i) (x : H.Label L i) :
    (unaryDrawing (w.cylinder L) i x).evaluation = includeLabel H _ _ x :=
  (s.isotopy
    (show Filling.Isotopy (unaryDrawing (cylinder L w.logRadius w.logRadius_neg) i x)
      (unaryDrawing (w.cylinder L) i x) from
     ⟨w.motion.diffeo, w.motion.oriented, w.motion.isotopy, w.motion.supported,
      .cons (Slot.Same.refl _) .nil, rfl⟩)).symm.trans
    (s.id w.logRadius _ i x w.logRadius_neg rfl rfl)

end Locality

end

end OAI.Geometry.Skein.TangleMovie

/-! ## Two-input evaluation in a `BinaryDrawing` -/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

variable {K L R A B : FramedLink} {q : Axioms.Normal}

abbrev binaryDrawing (p : BinaryDrawing L R K) (i j) (x : H.Label L i) (y : H.Label R j) :=
   (p.labeledDrawing H i j x y).list

lemma divides_binaryDrawing (p : BinaryDrawing L R K) (i j) (x : H.Label L i) (y : H.Label R j) :
    SplitsAs p.normal (binaryDrawing p i j x y) (unaryDrawing p.left i x)
      (unaryDrawing p.right j y) :=
  (unaryDrawing_in_halfSpace _ p.left_supported i x).splitsAs_pair
    (unaryDrawing_in_halfSpace _ p.right_supported j y) p.split

def binaryAtDegree (s : EvaluationLaws H) (p : BinaryDrawing L R K) (i j) :
    H.Label L i →ₗ[ℂ] H.Label R j →ₗ[ℂ] Fiber H K := by
  have a (c d) (x x' : H.Label L i) (y : H.Label R j) :=
    s.linear (c := c) (d := d) (f := binaryDrawing p i j (c • x + d • x') y)
      (g := binaryDrawing p i j x y) (t := binaryDrawing p i j x' y)
      ⟨[],[⟨p.right.ball 0, R, j, y⟩], p.left.ball 0, L, i, x, x', rfl, rfl, rfl, rfl, rfl⟩
  have b (c d) (x : H.Label L i) (y y' : H.Label R j) :=
    s.linear (c := c) (d := d) (f := binaryDrawing p i j x (c • y + d • y'))
      (g := binaryDrawing p i j x y) (t := binaryDrawing p i j x y')
      ⟨[⟨p.left.ball 0, L, i, x⟩],[], p.right.ball 0, R, j, y, y', rfl, rfl, rfl, rfl, rfl⟩
  exact LinearMap.mk₂ ℂ (fun x y => (binaryDrawing p i j x y).evaluation)
    (fun u v r => by simpa using a 1 1 u v r)
    (fun c u r => by simpa using a c 0 u u r)
    (fun r u v => by simpa using b 1 1 r u v)
    (fun c r v => by simpa using b c 0 r v v)

def binary (s : EvaluationLaws H) (p : BinaryDrawing L R K) :
    Fiber H L →ₗ[ℂ] Fiber H R →ₗ[ℂ] Fiber H K :=
  DirectSum.toModule ℂ _ _ fun i =>
    (DirectSum.toModule ℂ _ _ fun j =>
       (binaryAtDegree s p i j).flip).flip

lemma binary_incl (s : EvaluationLaws H) (p : BinaryDrawing L R K) (i j) (x : H.Label L i)
    (y : H.Label R j) :
    binary s p (includeLabel H L i x) (includeLabel H R j y) =
      (binaryDrawing p i j x y).evaluation := by
  rw [binary, includeLabel, includeLabel, DirectSum.toModule_lof, LinearMap.flip_apply,
      DirectSum.toModule_lof]
  rfl

section

variable (e : RimSplit q K A B)
variable {f : UnaryDrawing L A} {a : DiskReading.Filling H A} {t : DiskReading.Filling H L}
    (g : SupportedOnSide q f)
    (u : LiesOnSide q a)
    (p : IsPostcomposition f t a)
    {b : DiskReading.Filling H B} (v : LiesOnSide (-q) b)

abbrev unaryHalfDrawing := unaryDrawing_in_halfSpace f g t.degree t.label

def substitute_left :
    ((unaryHalfDrawing g (t := t)).pair v e).Substitution (u.pair v e) where
  L := L
  u := t.toIndexed
  t := f.ball 0
  l := []
  r := b.holes
  first := rfl
  second := by rw [List.nil_append]; exact List.rel_append p.inputs_match (List.forall₂_refl _)
  unchange _ i := congrArg (· + _) (p.frame_outside i)
  within _ i := (p.frame_inside i).trans ((v.sheet.by_left
      (g.inputs 0 _ ((f.ball 0).inside_sub i))).self_of_nhds.symm)

end

def substitute_right (e : RimSplit q K A B)
    {a : DiskReading.Filling H A} {b : DiskReading.Filling H B} {t : DiskReading.Filling H R}
    {f : UnaryDrawing R B} (g : SupportedOnSide (-q) f)
    (u : LiesOnSide q a) (v : LiesOnSide (-q) b)
    (p : IsPostcomposition f t b) :
    (u.pair (unaryHalfDrawing g (t := t)) e).Substitution (u.pair v e) where
  L := R
  u := t.toIndexed
  t := f.ball 0
  l := a.holes
  r := []
  first := rfl
  second := by rw [List.append_nil]; exact List.rel_append (List.forall₂_refl _) p.inputs_match
  unchange _ i := congrArg (_ + ·) (p.frame_outside i)
  within _ i := (p.frame_inside i).trans ((u.sheet.by_right
      (g.inputs 0 _ ((f.ball 0).inside_sub i))).self_of_nhds.symm)

lemma unique_of_divides {a : DiskReading.Filling H A} {b : DiskReading.Filling H B}
    {d d' : DiskReading.Filling H K}
    (p : SplitsAs q d a b) (g : SplitsAs q d' a b) :
    d = d' := Filling.ext (p.inputs.trans g.inputs.symm) <|
  FramedSubmanifold.ext_frame _ _ (funext fun x => by
    by_cases i : x ∈ closedDisk 4; swap
    · have v : x ∉ disk 4 := mt (fun u => Metric.ball_subset_closedBall u) i
      exact ((d.valid.outerCollar _ v).trans (d'.valid.outerCollar _ v).symm).self_of_nhds
    rcases lt_trichotomy (q x) 0 with h|h|h
    · exact (p.left_frame x i |>.trans (ite_eq_left h)).symm.trans
        ((g.left_frame x i).trans (ite_eq_left h))
    · exact (d.sheet.frame_zero_off_support _ (fun v => p.avoidsPlane _ i v h)).trans
        (d'.sheet.frame_zero_off_support _ (fun v => g.avoidsPlane _ i v h)).symm
    let k : (-q) x < 0 := neg_lt_zero.mpr h
    exact ((p.right_frame x i).trans (ite_eq_left k)).symm.trans
        ((g.right_frame x i).trans (ite_eq_left k)))

theorem binary_substitution (s : EvaluationLaws H)
    (p : BinaryDrawing L R K)
    {x : DiskReading.Filling H L} {y : DiskReading.Filling H R}
    {a : DiskReading.Filling H p.leftLink} {b : DiskReading.Filling H p.rightLink}
      {d : DiskReading.Filling H K}
    (w : IsPostcomposition p.left x a) (z : IsPostcomposition p.right y b)
    (l : SplitsAs p.normal d a b) :
    d.evaluation = binary s p x.evaluation y.evaluation := by
  have u := liesOnSide l p.split
  have v := liesOnSide l.swap p.split.swap
  rw [unique_of_divides l (u.splitsAs_pair v p.split), ← s.substitute
      (substitute_right p.split p.right_supported u v z),
      ← s.substitute (substitute_left p.split p.left_supported u w (unaryHalfDrawing p.right_supported (t := y)))]
  exact (binary_incl s p x.degree y.degree x.label y.label).symm

end Locality

end

end OAI.Geometry.Skein.TangleMovie

/-!
## Unary bisected inclusion

Respecting both sides is required only on the closed disk.
-/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

variable {L K A B P Q : FramedLink} {r q : Axioms.Normal}

structure SplitsUnaryDrawing (r q : Axioms.Normal) (d : UnaryDrawing L K) (f : UnaryDrawing A P)
    (g : UnaryDrawing B Q)
    : Prop where
  left_port_eq : d.ball 0 = f.ball 0
  right_port_eq : d.ball 0 = g.ball 0
  preserves_sides : ∀ x ∈ closedDisk 4, (r x < 0 ↔ q ((d.ball 0).chart x) < 0) ∧
    (0 < r x ↔ 0 < q ((d.ball 0).chart x))
  avoids_plane : AvoidsPlane q d
  negative_side : SideRestriction q d f
  positive_side : SideRestriction (-q) d g

namespace SplitsUnaryDrawing

variable {d : UnaryDrawing L K} {f : UnaryDrawing A P} {g : UnaryDrawing B Q}
  (p : SplitsUnaryDrawing r q d f g)
include p

lemma swap : SplitsUnaryDrawing (-r) (-q) d g f where
  left_port_eq := p.right_port_eq
  right_port_eq := p.left_port_eq
  preserves_sides := fun x h => by
    rw [neg_apply, neg_apply,
      neg_lt_zero, neg_lt_zero, neg_pos, neg_pos, and_comm]
    exact p.preserves_sides x h
  avoids_plane := fun x h i j => neg_ne_zero.mpr (p.avoids_plane x h i j)
  negative_side := p.positive_side
  positive_side := (neg_neg q).symm ▸ p.negative_side

variable {a : DiskReading.Filling H L} {u : DiskReading.Filling H A} {v : DiskReading.Filling H B}

lemma inputs_postcompose_oneSide
    (m : ∀ t ∈ u.holes, Axioms.OnOneSide r t.port) :
    ∀ t ∈ (postcompose u f).holes, Axioms.OnOneSide q t.port := by
  intro t i
  obtain ⟨s, h, n, rfl⟩ := mem_inputs_postcompose f i
  dsimp only [Axioms.OnOneSide, Slot.rechart_port]
  rw [EmbeddedBall.nested_body, ← p.left_port_eq]
  rintro _ ⟨x, i, rfl⟩
  exact (p.preserves_sides x (Metric.ball_subset_closedBall (n i))).1.mp (m s h x i)

lemma frame_postcompose
    (m : ∀ x ∈ closedDisk 4, u.sheet.frame x =
        if r x < 0 then a.sheet.frame x else 0) :
    ∀ x ∈ closedDisk 4, (postcompose u f).sheet.frame x =
      if q x < 0 then (postcompose a d).sheet.frame x else 0 := by
  intro x hx
  by_cases w : x ∈ (d.ball 0).inside
  · rw [← (isPostcomposition_postcompose _ _).frame_inside (p.left_port_eq ▸ w),
        ← (isPostcomposition_postcompose _ _).frame_inside w, ← p.left_port_eq]
    obtain ⟨x, k, rfl⟩ := w
    have l := Metric.ball_subset_closedBall k
    have z := (d.ball 0).disk_subset_source l
    have j := (d.ball 0).chart.mem_target z
    rw [FramedSubmanifold.pushforward_frame _ _ j, FramedSubmanifold.pushforward_frame _ _ j,
        (d.ball 0).chart.symm_apply_apply z, m x l]
    simp only [← (p.preserves_sides x l).1]
    split <;> simp
  have y : x ∉ (f.ball 0).inside := p.left_port_eq ▸ w
  rw [← (isPostcomposition_postcompose _ _).frame_outside y,
      ← (isPostcomposition_postcompose _ _).frame_outside w]
  exact p.negative_side x hx fun i => Subsingleton.elim (0 : Fin 1) i ▸ w

theorem divides_postcompose (m : SplitsAs r a u v) :
    SplitsAs q (postcompose a d) (postcompose u f) (postcompose v g) where
  inputs := by rw [inputs_postcompose,inputs_postcompose,inputs_postcompose,m.inputs,List.map_append,← p.left_port_eq,← p.right_port_eq]
  left := p.inputs_postcompose_oneSide m.left
  right := p.swap.inputs_postcompose_oneSide m.right
  left_frame := p.frame_postcompose m.left_frame
  right_frame := p.swap.frame_postcompose m.right_frame
  avoidsPlane x h k := by
    by_cases w : x ∈ (d.ball 0).inside
    · rw [← FramedSubmanifold.frame_ne, ← (isPostcomposition_postcompose _ _).frame_inside w,
          FramedSubmanifold.frame_ne] at k
      obtain ⟨x, s, rfl⟩ := w
      have l := Metric.ball_subset_closedBall s
      exact ((m.avoidsPlane x l
        ((a.sheet.mem_pushforward_apply (d.ball 0).chart ((d.ball 0).disk_subset_source l)).mp k)).lt_or_gt).elim
        (fun y => ((p.preserves_sides _ l).1.mp y).ne) (fun y => ((p.preserves_sides _ l).2.mp y).ne')
    rw [← FramedSubmanifold.frame_ne, ← (isPostcomposition_postcompose _ _).frame_outside w,
        FramedSubmanifold.frame_ne] at k
    exact p.avoids_plane x h (fun i => Subsingleton.elim (0 : Fin 1) i ▸ w) k

end SplitsUnaryDrawing

lemma splits_cylinder {t : ℝ} (h : t < 0) (e : RimSplit q K A B) :
    SplitsUnaryDrawing q q (cylinder K t h) (cylinder A t h) (cylinder B t h) where
  left_port_eq := rfl
  right_port_eq := rfl
  negative_side := e.left ▸ fun x _ _ => OrderedCut.cone_eq e.separated x
  positive_side := e.right ▸ fun x _ _ => OrderedCut.cone_eq e.swap.separated x
  preserves_sides x _ := by
    have c : q (((cylinder K t h).ball 0).chart x) = Real.exp t * q x :=
      map_smul q (Real.exp t) _
    rw [c]
    simpa only [mul_zero] using
      (show (q x < 0 ↔ Real.exp t * q x < Real.exp t * 0) ∧
        (0 < q x ↔ Real.exp t * 0 < Real.exp t * q x) from
       ⟨(mul_lt_mul_iff_right₀ (Real.exp_pos _)).symm,
        (mul_lt_mul_iff_right₀ (Real.exp_pos _)).symm⟩)
  avoids_plane x _ _ v z := K.cone.frame_ne.mpr v (by
    have w := congrFun e.cone_add x
    rw [Pi.add_apply, ←e.left, ←e.right,
      OrderedCut.cone_eq e.separated, OrderedCut.cone_eq e.swap.separated, neg_apply,
      z] at w
    simpa using w.symm)

end Locality

end

end OAI.Geometry.Skein.TangleMovie
