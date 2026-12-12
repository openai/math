import OAI.Geometry.Skein.BallOperations.Packing
import OAI.Geometry.Skein.BallOperations.SplitDrawings

/-!
Opposed half-ball motions realize the product on split links. The product is independent of these
motions and satisfies graded interchange.
-/

/-!
## The geometric split from the evaluated disjoint cylinders

No freeness argument is used in identifying the map.
-/

namespace OAI.Geometry.Skein.BallOperations.Packing

open scoped ContDiff _root_.Topology _root_.Manifold DirectSum Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein DiskReading Axioms
open OAI.Geometry.Skein.SeparatingCut (koszulSign weight SignedPerm)
open OAI.Geometry.Skein.ArityExtension (Normal DiskIsotopy negativeLink AvoidsEquator avoidsEquator_neg)

variable {L K A B : FramedLink} {q t : Axioms.Normal} (H : BallOperations)
open Substitution

namespace SplitMap

private def curry {M : Fin 2 → Type} {N : Type}
    [(i : _) → AddCommGroup (M i)] [(i : _) → Module ℂ (M i)]
    [AddCommGroup N] [Module ℂ N] (g : MultilinearMap ℂ M N) :
    M 0 →ₗ[ℂ] M (Fin.succ 0) →ₗ[ℂ] N where
  toFun x := {
    toFun := fun y => (g.curryLeft x).curryLeft y (fun i => i.elim0)
    map_add' := fun y z => by simp only [_root_.map_add,add_apply]
    map_smul' := fun c y => by simp only [_root_.map_smul,smul_apply,RingHom.id_apply] }
  map_add' x y := by
    apply LinearMap.ext; intro z
    suffices ∀ i j : MultilinearMap ℂ (fun k : Fin 1 => M k.succ) N,
        (i+j).curryLeft z (fun i => i.elim0) = i.curryLeft z (fun i => i.elim0) + j.curryLeft z (fun i => i.elim0) by
      change ((g.curryLeft (x+y)).curryLeft _ _) = _
      rw [_root_.map_add]; exact this ..
    intro _ _; rfl
  map_smul' c y := by
    apply LinearMap.ext; intro z
    change ((g.curryLeft (c • y)).curryLeft _ _) = _
    rw [_root_.map_smul]; rfl

variable (v : OpposedMotions q) (e : RimSplit q K A B)

def binaryDrawing :=
  e.binaryDrawing (v.left.toHalfBallMotion v.logRadius_neg)
    (v.right.toHalfBallMotion v.logRadius_neg)

def homogeneousProduct (i j : Bidegree) : H.Label A i →ₗ[ℂ] H.Label B j →ₗ[ℂ] Fiber H K :=
  curry ((includeLabel H K _).compMultilinearMap (H.enclose (binaryDrawing v e).drawing ![i, j]))

def product : Fiber H A →ₗ[ℂ] Fiber H B →ₗ[ℂ] Fiber H K :=
  LinearMap.flip (DirectSum.toModule ℂ _ _ (fun j =>
    (DirectSum.toModule ℂ _ _ (fun i => homogeneousProduct H v e i j)).flip))

lemma product_include (i j) (x : H.Label A i) (y : H.Label B j) :
    product H v e (includeLabel H A i x) (includeLabel H B j y) =
    ((binaryDrawing v e).labeledDrawing H i j x y).list.evaluation := by
  rw [product, LinearMap.flip_apply]
  unfold includeLabel; rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rw [Filling.evaluation_list]
  rfl

lemma evaluation_join (a : DiskReading.Filling H A) (b : DiskReading.Filling H B)
    (x : InHalfBall q a) (y : InHalfBall (-q) b) (h : EvaluationLaws H) :
    (x.join y e).evaluation = product H v e a.evaluation b.evaluation := by
  rw [joinedEvaluation v e h]
  change _ = product H v e (includeLabel _ _ _ a.label) (includeLabel _ _ _ b.label)
  rw [product_include]
  apply congrArg Filling.evaluation
  apply InHalfBall.script_ext
  · rfl
  rfl

variable {H v e}

lemma hasDegree_product (b : EulerShift.HasEulerShift H)
    {i j p r} (a : GradedSpaces.HasDegree H.group i p) (l : GradedSpaces.HasDegree H.group j r) :
    GradedSpaces.HasDegree H.group (i+j) (product H v e p r) := by
  obtain ⟨x, rfl⟩ := a; obtain ⟨y, rfl⟩ := l
  change GradedSpaces.HasDegree H.group (i+j) (product H v e (includeLabel H A i x)
      (includeLabel H B j y))
  rw [product_include]
  have w : ((binaryDrawing v e).labeledDrawing H i j x y).degree = i+j := by
    change outputDegree ![i, j] (H.qShift (binaryDrawing v e).drawing) = i+j
    rw [b, binaryDrawing, e.shift_binaryDrawing]
    simp [outputDegree, Fin.sum_univ_two]
  rw [Filling.evaluation_list]; exact w ▸ LinearMap.mem_range_self _ _

lemma separated_cone (a : AvoidsEquator q K) : Separated q (negativeLink q K).cone := by
  intro x i
  have k := (FramedSubmanifold.frame_ne _).mpr i
  rw [OrderedCut.cone_eq a] at k
  exact of_not_not fun p => k (ite_eq_right p)

lemma inHalfBall_cylinder {z} (w : InwardMotion z q) (a : z < 0) (i : Separated q A.cone)
    (x) (h : H.Label A x) : InHalfBall q (parentDrawing (w.cylinder A a) x h).list := by
  apply inHalfBall_of_drawing; refine ⟨(w.toHalfBallMotion a).input_oneSide _, fun y u => ?_⟩
  change y ∈ (A.cone.pushforward w.motion.diffeo.toPartialDiffeomorph).support at u
  rw [FramedSubmanifold.pushforward_diff_support] at u
  obtain ⟨u, h, rfl⟩ := u
  exact (w.end_nonincreasing u).trans_lt (i u h)

lemma evaluation_cylinder {z} (w : InwardMotion z q) (h : z < 0) (c : EvaluationLaws H)
    (b : EulerShift.HasEulerShift H)
    (i : Bidegree) (x : H.Label A i) :
    (parentDrawing (w.cylinder A h) i x).list.evaluation = includeLabel _ _ i x ∧
    (parentDrawing (w.cylinder A h) i x).list.degree = i := by
  let y := parentDrawing (cylinder A z h) i x
  change (pushDrawing w.motion y).list.evaluation = _ ∧ _
  constructor
  · rw [← pushScript_list, evaluation_pushScript _ _ c]; exact c.id z _ i x h rfl rfl
  rw [DiskReading.Filling.degree, Filling.list_toIndexed]
  change outputDegree (fun _ : Fin 1 => i) (H.qShift ((w.toHalfBallMotion h).cylinder A)) = i
  rw [b, HalfBallMotion.shift_zero]; simp [outputDegree]

lemma exists_representative {s : ℝ} (d : InwardMotion s q) (a : s < 0) (i : Bidegree)
    (x : H.Label A i) (c : EvaluationLaws H)
    (b : EulerShift.HasEulerShift H) (e : RimSplit q K A B) :
    ∃ v : DiskReading.Filling H A, InHalfBall q v ∧ v.evaluation = includeLabel _ _ i x ∧ v.degree =
      i := by
  exact ⟨_, inHalfBall_of_drawing ((d.toHalfBallMotion a).supportedOnSide e),
      evaluation_cylinder d a c b i x⟩

lemma graded_swap {d : OpposedMotions (-q)} (c : EvaluationLaws H) (b : EulerShift.HasEulerShift H)
    {i j p r} (a : GradedSpaces.HasDegree H.group i p) (l : GradedSpaces.HasDegree H.group j r) :
    product H v e p r = koszulSign i.1 j.1 • product H d e.swap r p := by
  obtain ⟨p, rfl⟩ := a; obtain ⟨r, rfl⟩ := l
  obtain ⟨s, x, g, k⟩ := exists_representative v.left v.logRadius_neg i p c b e
  obtain ⟨u, y, h, n⟩ := exists_representative v.right v.logRadius_neg j r c b e.swap
  let t : InHalfBall (- -q) s := (neg_neg q).symm ▸ x
  change product _ _ _ (includeLabel H _ _ _) (includeLabel H _ _ _) = _ • product _ _ _
    (includeLabel H _ _ _) (includeLabel H _ _ _)
  rw [←g, ←h, ←evaluation_join H v e s u x y c, ←evaluation_join H d e.swap u s y t c]
  exact c.exchange (by rw [← k, ← n, ←s.h_degree, ←u.h_degree]; exact SignedPerm.block ..) (FramedSubmanifold.ext_frame _ _ (add_comm _ _))

lemma independent_of_motion {u : OpposedMotions q} (c : EvaluationLaws H)
    (b : EulerShift.HasEulerShift H) :
    product H u e = product H v e := by
  apply DirectSum.linearMap_ext
  intro i; apply LinearMap.ext; intro p; apply DirectSum.linearMap_ext
  intro j; apply LinearMap.ext; intro r
  obtain ⟨s, x, g, k⟩ := exists_representative v.left v.logRadius_neg i p c b e
  obtain ⟨y, a, h, n⟩ := exists_representative v.right v.logRadius_neg j r c b e.swap
  change product H _ _ (includeLabel H _ _ p) (includeLabel H _ _ r) = product H _ _
    (includeLabel H _ _ p) (includeLabel H _ _ r)
  rw [←g, ←h, ←evaluation_join H v e s y x a c, ←evaluation_join H u e s y x a c]

-- More intrinsic hypotheses, in *closed* ball.
variable {s : DiskReading.Filling H A} {u : DiskReading.Filling H B} {w : DiskReading.Filling H K}

lemma exists_join (e : RimSplit q K A B) (p : SplitsAs q w s u) :
    ∃ x : InHalfBall q s, ∃ y : InHalfBall (-q) u, x.join y e = w := by
  have f {q} {w : DiskReading.Filling H K} {A B} (e : RimSplit q K A B)
      {s : DiskReading.Filling H A} {u : DiskReading.Filling H B} (p : SplitsAs q w s u) : InHalfBall q s := by
    refine ⟨p.left, fun x i => ?_⟩; by_cases h : x ∈ closedDisk 4
    · exact of_not_not fun h' => s.sheet.frame_ne.mpr i ((p.left_frame _ h).trans (ite_eq_right h'))
    have z : A.cone.frame x ≠ 0 :=
      (s.valid.outerCollar _ (mt (fun x => Metric.ball_subset_closedBall x) h)).self_of_nhds ▸
        s.sheet.frame_ne.mpr i
    rw [←e.left] at z
    exact separated_cone e.separated x (FramedSubmanifold.frame_ne _ |>.mp z)
  refine ⟨f e p, f e.swap p.swap, InHalfBall.join_eq _ _ _ _ p.inputs ?_⟩
  funext x
  by_cases k : x ∈ closedDisk 4
  · rw [Pi.add_apply, p.left_frame x k, p.right_frame x k]
    by_cases i : q x < 0
    · rw [ite_eq_left i, ite_eq_right (not_both_negative i), add_zero]
    by_cases l : 0 < q x
    · rw [ite_eq_left (show (-q) x < 0 from neg_lt_zero.mpr l), ite_eq_right i, zero_add]
    rw [ite_eq_right i, ite_eq_right (show ¬((-q) x < 0) from mt pos_of_neg_neg l), zero_add]
    exact w.sheet.frame_zero_off_support _ (fun h => p.avoidsPlane x k h
        (le_antisymm (not_lt.mp l) (not_lt.mp i)))
  have i : x ∉ disk 4 := mt (fun x => Metric.ball_subset_closedBall x) k
  exact (w.valid.outerCollar x i).self_of_nhds.trans ((congrFun e.cone_add x).symm.trans
    ((EventuallyEq.add (s.valid.outerCollar x i) (u.valid.outerCollar x i)).self_of_nhds.symm))

theorem evaluation_split (v : OpposedMotions q) (e : RimSplit q K A B) (p : SplitsAs q w s u)
    (c : EvaluationLaws H) :
    w.evaluation = product H v e s.evaluation u.evaluation :=
  let ⟨x, y, k⟩ := exists_join e p
  k ▸ evaluation_join H v e s u x y c

open BallSplitting

lemma spans (c : EvaluationLaws H) (r : SplitFillingsSpan H) (v : OpposedMotions q)
    (e : RimSplit q K A B) (y : Fiber H K) :
    y ∈ Submodule.span ℂ {z | ∃ i j p r, z=product H v e (includeLabel H _ i p) (includeLabel H _ j r)} := by
  obtain rfl := e.left; obtain rfl := e.right
  let Y := { z | ∃ i j p r, z=product H v e (includeLabel H _ i p) (includeLabel H _ j r)}
  have k := r q K ⟨e.normal_ne_zero, disjoint_left.mpr fun _ i => e.separated _ i⟩ y
  refine (show _ ≤ Submodule.span ℂ Y from Submodule.span_le.mpr ?_) k
  rintro z ⟨d, h, rfl⟩
  let s := d.list
  have p : ∀ t ∈ s.holes, ∀ x ∈ t.port.body, q x ≠ 0 := by
    intro w v x h'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp v
    exact fun z => disjoint_left.mp h (show x ∈ closedDisk 4 ∩
        q ⁻¹' {0} from ⟨Metric.ball_subset_closedBall (d.ball.interior _ h'), z⟩)
      (Or.inr (mem_iUnion.mpr ⟨_, h'⟩))
  obtain ⟨l, a, y, f, g⟩ :=
    OrderedCut.exists_sorted s p (fun x v h' => disjoint_left.mp h ⟨v.2, h'⟩ (Or.inl v.1.1))
  rw [show d.list.evaluation = y • (s.perm _ f.perm).evaluation from c.exchange f rfl,
      evaluation_split v e g.splitsAs c]
  exact (Submodule.span ℂ Y).smul_mem y (Submodule.subset_span ⟨_, _, _, _, rfl⟩)

end SplitMap

end

end OAI.Geometry.Skein.BallOperations.Packing

namespace OAI.Geometry.Skein.BallOperations.Packing.Grid

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein DiskReading Axioms SplitMap
open OAI.Geometry.Skein.ArityExtension (Normal DiskIsotopy AvoidsEquator negativeLink)
open OAI.Geometry.Skein.SeparatingCut (SignedPerm weight koszulSign)
open EulerShift

variable {H : BallOperations} {L K A B C D G R S U V : FramedLink} {q t : ArityExtension.Normal}

lemma quadrant_or_empty (i : Separated q K.cone) (j : Separated t K.cone) :
    (∃ u, q u < 0 ∧ t u < 0) ∨ K = FramedLink.empty := by
  refine or_iff_not_imp_left.mpr fun h => FramedLink.ext (FramedSubmanifold.ext_frame _ _ ?_)
  funext x; apply K.sheet.frame_zero_off_support
  intro l
  have k := (K.cone_radial 0 x).mpr l
  exact h ⟨_, i _ k, j _ k⟩

lemma tube_eq {s : ℝ} (e : InwardMotion s q) (f : InwardMotion s t) (i : e.motion = f.motion)
    (h : s < 0) :
    e.cylinder K h = f.cylinder K h := congrArg (fun d => Movement.pushDrawing d (cylinder K s h)) i

def empty (H : BallOperations) : DiskReading.Filling H FramedLink.empty :=
  DiskReading.Filling.mk [] (FramedSubmanifold.empty AmbientSpace AmbientSpace 2)
    (by
      apply IsFilling.mk
      · simp
      · simp
      · simp
      · intro x h; rw [FramedLink.empty_cone]
      simp [FramedSubmanifold.empty])

lemma empty_list (H) :
    empty H = (IndexedFilling.mk (H := H) 0 Diagram.vacuumLinks 0 BallOperations.emptyDiagram
        (Diagram.vacuumVal H)).list :=
  InHalfBall.script_ext _ _ rfl rfl

lemma inHalfBall_empty (q) (H) : InHalfBall q (empty H) := by
  constructor
  · intro _ a; simp [empty] at a
  rintro _ ⟨⟩

lemma empty_evaluation (k : H.VacuumAxioms) :
    (empty H).degree = 0 ∧ (empty H).evaluation = includeLabel H _ 0 k.unitLabel := by
  rw [empty_list, DiskReading.Filling.degree, Filling.list_toIndexed]
  let s :=
    IndexedFilling.mk (H := H) 0 Diagram.vacuumLinks 0 BallOperations.emptyDiagram
      (Diagram.vacuumVal H)
  have z : s.degree=0 := by simp [s,IndexedFilling.degree,outputDegree,k.shift_zero]
  refine ⟨z, (Filling.evaluation_list s).trans ?_⟩
  have aux {x y u} (e : x = y) (v : H.Label FramedLink.empty y)
      (p : HEq (u : H.Label FramedLink.empty x) v) :
      includeLabel H FramedLink.empty x u=includeLabel H FramedLink.empty y v := by subst x; rw [eq_of_heq p]
  exact aux z k.unitLabel k.unit_eval

lemma exists_quadrant_representative (u : RimSplit q R A L) (v : RimSplit t S A G)
    (e : EvaluationLaws H) (b : HasEulerShift H) (j : H.VacuumAxioms) (p) (x : H.Label A p)
      (c : x ≠ 0) :
    ∃ s : DiskReading.Filling H A, InHalfBall q s ∧ InHalfBall t s ∧ s.degree = p ∧ ∃ r : ℂ,
      includeLabel H A p x = r • s.evaluation := by
  have i := separated_cone u.separated; rw [u.left] at i
  have g := separated_cone v.separated; rw [v.left] at g
  rcases quadrant_or_empty i g with ⟨y,i',j'⟩ | rfl
  · obtain ⟨d, h, s⟩ := exists_inward_motion y
    obtain ⟨z, w, ⟨a, r⟩, a', r'⟩ := ((eventually_lt_atBot (0 : ℝ)).and
        ((InwardMotion.eventually_exists_for_motion h (s _ i').1 (s _ i').2).and
         (InwardMotion.eventually_exists_for_motion h (s _ j').1 (s _ j').2))).exists
    obtain ⟨h, k⟩ := evaluation_cylinder a w e b p x
    exact ⟨_, inHalfBall_cylinder a w i p x, by rw [tube_eq a a' (r.trans r'.symm) w]; exact inHalfBall_cylinder a' w g p x, k, 1, by rw [h, one_smul]⟩
  obtain rfl : p = 0 := by_contra fun h => c ((j.subsingleton_of_ne_zero p h).elim ..)
  obtain ⟨r, h⟩ := j.exists_smul_unitLabel x
  exact ⟨empty H, inHalfBall_empty _ _, inHalfBall_empty _ _, (empty_evaluation j).1,
      r, by rw [h, map_smul, (empty_evaluation j).2]⟩

variable (p : OpposedMotions q) (r : OpposedMotions t) (e : EvaluationLaws H) (b : HasEulerShift H)
  (j : H.VacuumAxioms)
variable (a : RimSplit q K R S) (c : RimSplit t R A B) (d : RimSplit t S C D)
    (a' : RimSplit t K U V) (c' : RimSplit q U A C) (d' : RimSplit q V B D)

include e

lemma interchange_evaluation (s : DiskReading.Filling H A) (u : DiskReading.Filling H B)
    (y : DiskReading.Filling H C) (w : DiskReading.Filling H D)
    (hp : InHalfBall q s) (hq : InHalfBall q u) (ht : InHalfBall (-q) y) (hr : InHalfBall (-q) w)
    (hx : InHalfBall t s) (hy : InHalfBall t y) (hm : InHalfBall (-t) u) (hn : InHalfBall (-t) w) :
    product H p a (product H r c s.evaluation u.evaluation)
      (product H r d y.evaluation w.evaluation) =
    koszulSign u.degree.1 y.degree.1 •
     product H r a' (product H p c' s.evaluation y.evaluation)
       (product H p d' u.evaluation w.evaluation) := by
  let z := InHalfBall.inHalfBall_join hx hm c hp hq
  let v := InHalfBall.inHalfBall_join hy hn d ht hr
  let i := InHalfBall.inHalfBall_join hp ht c' hx hy
  let f := InHalfBall.inHalfBall_join hq hr d' hm hn
  simp only [← evaluation_join H r c _ _ hx hm e, ← evaluation_join H r d _ _ hy hn e,
       ← evaluation_join H p c' _ _ hp ht e, ←evaluation_join H p d' _ _ hq hr e,
       ← evaluation_join H p a _ _ z v e, ←evaluation_join H r a' _ _ i f e]
  refine e.exchange ?_ (FramedSubmanifold.ext_frame _ _
      (add_add_add_comm s.sheet.frame u.sheet.frame y.sheet.frame w.sheet.frame))
  rw [←u.h_degree, ←y.h_degree]
  change SignedPerm _ ((s.holes++u.holes)++(y.holes++w.holes))
    ((s.holes++y.holes)++(u.holes++w.holes)) _
  simpa only [List.append_assoc] using (((SignedPerm.block DiskReading.Slot.h u.holes
          y.holes).prefixWith s.holes).suffixWith w.holes)

include b j

lemma interchange_homogeneous (i k m n) (s : H.Label A i) (u : H.Label B k) (y : H.Label C m)
    (w : H.Label D n) :
    product H p a (product H r c (includeLabel H A i s) (includeLabel H B k u))
      (product H r d (includeLabel H C m y) (includeLabel H D n w)) =
    koszulSign k.1 m.1 •
     product H r a' (product H p c' (includeLabel H A i s) (includeLabel H C m y))
       (product H p d' (includeLabel H B k u) (includeLabel H D n w)) := by
  rcases eq_or_ne s 0 with f|f; · rw [f]; simp
  rcases eq_or_ne u 0 with h|h; · rw [h]; simp
  rcases eq_or_ne y 0 with l|l; · rw [l]; simp
  rcases eq_or_ne w 0 with t'|t'; · rw [t']; simp
  obtain ⟨s', x₁, x₂, i', vs, es⟩ := exists_quadrant_representative c' c e b j _ s f
  obtain ⟨u', y₁, y₂, k', vu, eu⟩ := exists_quadrant_representative d' c.swap e b j _ u h
  obtain ⟨v, z₁, z₂, m', vy, ey⟩ := exists_quadrant_representative c'.swap d e b j _ y l
  obtain ⟨w', w₁, w₂, n', vw, ew⟩ := exists_quadrant_representative d'.swap d.swap e b j _ w t'
  rw [es, eu, ey, ew, ← k', ← m']
  simp only [_root_.map_smul, LinearMap.smul_apply]
  rw [interchange_evaluation p r e a c d a' c' d' _ _ _ _ x₁ y₁ z₁ w₁ x₂ z₂ y₂ w₂]
  repeat rw [smul_smul]
  congr 1; ring

lemma interchange (x : Fiber H A) {y : Fiber H B} {z : Fiber H C} (w : Fiber H D)
    {m n : Bidegree} (h : GradedSpaces.HasDegree H.group m y)
      (k : GradedSpaces.HasDegree H.group n z) :
    product H p a (product H r c x y) (product H r d z w) =
      koszulSign m.1 n.1 • product H r a' (product H p c' x z) (product H p d' y w) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ l r => simp [l,r,smul_add]
  | of i x =>
    induction w using DirectSum.induction_on with
    | zero => simp
    | add _ _ l r => simp [l,r,smul_add]
    | of p' w =>
      obtain ⟨y, rfl⟩ := h; obtain ⟨z, rfl⟩ := k
      exact interchange_homogeneous p r e b j a c d a' c' d' i m n p' x y z w

end

end OAI.Geometry.Skein.BallOperations.Packing.Grid

namespace OAI.Geometry.Skein.BallOperations.Packing.Kunneth

open scoped ContDiff _root_.Topology _root_.Manifold DirectSum Function TensorProduct
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein DiskReading Axioms SplitMap
open OAI.Geometry.Skein.ArityExtension (Normal DiskIsotopy AvoidsEquator negativeLink avoidsEquator_neg)
open EulerShift

variable {H : BallOperations} {L K A B : FramedLink} {q t : Axioms.Normal}

abbrev rimSplit (p : q ≠ 0) (s : AvoidsEquator q L) :
    RimSplit q L (negativeLink q L) (negativeLink (-q) L) :=
  ⟨p, s, rfl, rfl⟩

open Classical in
def product (H : BallOperations) (q : Axioms.Normal) (L : FramedLink) :
    Fiber H (negativeLink q L) →ₗ[ℂ] Fiber H (negativeLink (-q) L) →ₗ[ℂ] Fiber H L :=
  if h : q ≠ 0 ∧ AvoidsEquator q L then SplitMap.product H (opposedMotions h.1)
    (rimSplit h.1 h.2) else 0

variable (c : EvaluationLaws H) (b : HasEulerShift H)
include c b
lemma product_eq (v : OpposedMotions q) (s : AvoidsEquator q L) (h : q ≠ 0) :
    Kunneth.product H q L=SplitMap.product H v (rimSplit h s) := by rw [Kunneth.product,dite_eq_left ⟨h,s⟩]; exact independent_of_motion c b

lemma reindex_product (v : OpposedMotions q) (s : RimSplit q L A B) (x y) :
    Kunneth.product H q L (GradedSpaces.cast H.group s.left.symm x)
      (GradedSpaces.cast H.group s.right.symm y) = SplitMap.product H v s x y := by
  obtain rfl := s.left
  obtain rfl := s.right
  rw [product_eq c b v s.separated s.normal_ne_zero]; rfl

lemma hasDegree_product {i j x y} (s : AvoidsEquator q L) (h : q ≠ 0)
    (a : GradedSpaces.HasDegree H.group i x) (p : GradedSpaces.HasDegree H.group j y) :
    GradedSpaces.HasDegree H.group (i+j) (Kunneth.product H q L x y) := by rw [product_eq c b (opposedMotions h) s h]; exact SplitMap.hasDegree_product b a p

lemma graded_swap {i j x y} (s : AvoidsEquator q L) (h : q ≠ 0)
    (a : GradedSpaces.HasDegree H.group i x) (p : GradedSpaces.HasDegree H.group j y) :
    Kunneth.product H q L x y = SeparatingCut.koszulSign i.1 j.1 • Kunneth.product H (-q) L y
      (GradedSpaces.cast H.group (by rw [neg_neg]) x) := by
  rw [product_eq c b (opposedMotions h) s h]
  exact (SplitMap.graded_swap (d := opposedMotions (neg_ne_zero.mpr h)) c b a p).trans
    (congrArg (SeparatingCut.koszulSign i.1 j.1 • ·)
       (reindex_product c b (opposedMotions (neg_ne_zero.mpr h)) (rimSplit h s).swap y x).symm)

variable (e : H.VacuumAxioms)

include e in
lemma interchange (s : AvoidsEquator q L) (u : AvoidsEquator t L) (h : q ≠ 0) (g : t ≠ 0)
    (x : Fiber H (negativeLink t (negativeLink q L)))
    {y : Fiber H (negativeLink (-t) (negativeLink q L))}
      {z : Fiber H (negativeLink t (negativeLink (-q) L))}
    (w : Fiber H (negativeLink (-t) (negativeLink (-q) L))) {i j}
      (a : GradedSpaces.HasDegree H.group i y) (d : GradedSpaces.HasDegree H.group j z) :
    Kunneth.product H q L (Kunneth.product H t _ x y) (Kunneth.product H t _ z w) =
      SeparatingCut.koszulSign i.1 j.1 • Kunneth.product H t L
      (Kunneth.product H q _ (GradedSpaces.cast H.group (ArityExtension.negativeLink_comm u s) x)
          (GradedSpaces.cast H.group (ArityExtension.negativeLink_comm u (avoidsEquator_neg s)) z))
      (Kunneth.product H q _ (GradedSpaces.cast H.group (ArityExtension.negativeLink_comm (avoidsEquator_neg u) s)
            y)
        (GradedSpaces.cast H.group (ArityExtension.negativeLink_comm (avoidsEquator_neg u) (avoidsEquator_neg s)) w)) := by
  let m := opposedMotions h
  let n := opposedMotions g
  rw [product_eq c b m s h, product_eq c b n u g,
    product_eq c b n (ArityExtension.avoidsEquator_negativeLink s u) g, product_eq c b n (ArityExtension.avoidsEquator_negativeLink (avoidsEquator_neg s) u) g]
  let c' :
      RimSplit q (negativeLink t L) (negativeLink t (negativeLink q L))
        (negativeLink t (negativeLink (-q) L)) :=
    ⟨h, ArityExtension.avoidsEquator_negativeLink u s, (ArityExtension.negativeLink_comm u s).symm, (ArityExtension.negativeLink_comm u (avoidsEquator_neg s)).symm⟩
  let d' :
      RimSplit q (negativeLink (-t) L) (negativeLink (-t) (negativeLink q L))
        (negativeLink (-t) (negativeLink (-q) L)) :=
    ⟨h, ArityExtension.avoidsEquator_negativeLink (avoidsEquator_neg u) s, (ArityExtension.negativeLink_comm (avoidsEquator_neg u) s).symm,
       (ArityExtension.negativeLink_comm (avoidsEquator_neg u) (avoidsEquator_neg s)).symm⟩
  rw [reindex_product c b m c' x z, reindex_product c b m d' y w]
  exact Grid.interchange m n c b e _ _ _ _ _ _ x w a d

variable (r : BallSplitting.SplitFillingsSpan H)
include r
lemma spans (s : AvoidsEquator q L) (h : q≠0) (x : Fiber H L) : x∈ Submodule.span ℂ {v|
    ∃ i j y z, v=Kunneth.product H q L (GradedSpaces.includeComponent H.group _ i y) (GradedSpaces.includeComponent H.group _ j z)} := by
  rw [product_eq c b (opposedMotions h) s h]
  exact SplitMap.spans c r (opposedMotions h) (rimSplit h s) x

omit b in
lemma tensor_surjective (s : RimSplit q L A B) (v : OpposedMotions q) :
    Surjective (TensorProduct.lift (SplitMap.product H v s)) := by
  intro x
  refine (show Submodule.span ℂ _ ≤ LinearMap.range (TensorProduct.lift
        (SplitMap.product H v s)) from Submodule.span_le.mpr ?_) (SplitMap.spans c r v s x)
  rintro _ ⟨i, j, y, z, rfl⟩
  exact ⟨_, TensorProduct.lift.tmul (f' := SplitMap.product H v s) (includeLabel _ _ i y)
      (includeLabel _ _ j z)⟩

open LinearMap
variable (l : ∀ L, FiniteDimensional ℂ (Fiber H L))
    (i : ∀ (q : Axioms.Normal) (L A B : FramedLink), RimSplit q L A B →
      Nonempty (Fiber H A ⊗[ℂ] Fiber H B ≃ₗ[ℂ] Fiber H L))
include l i
omit b in
lemma tensor_bijective (s : RimSplit q L A B) (v : OpposedMotions q) :
    Bijective (TensorProduct.lift (SplitMap.product H v s)) := by
  let := l L
  obtain ⟨d⟩ := i q L A B s
  have e := tensor_surjective c r s v
  let f := TensorProduct.lift (SplitMap.product H v s) ∘ₗ d.symm.toLinearMap
  have g : Injective f :=
    (Module.End.injective_of_surjective _ _ (f := f) (e.comp d.symm.surjective))
  exact ⟨fun x y a => by
    obtain ⟨x, rfl⟩ := d.symm.surjective x; obtain ⟨y, rfl⟩ := d.symm.surjective y
    exact congrArg d.symm (g a), e⟩

omit l i c b r in
lemma tmul_ne_zero {M N : Type*} [AddCommGroup M] [AddCommMonoid N] [Module ℂ M] [Module ℂ N]
   {x : M} {y : N} (h : x ≠ 0) (k : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := by
  let p := LinearMap.toSpanSingleton ℂ _ x
  have e : p.ker = ⊥ := le_bot_iff.mp <| by
    intro u hu; exact (smul_eq_zero.mp (show _ = _ from hu)).resolve_right h
  obtain ⟨g, z⟩ := LinearMap.exists_leftInverse_of_injective p e
  have s : g x = 1 := by simpa [p] using LinearMap.congr_fun z 1
  intro u
  exact k (by
    simpa [s] using congrArg
      (fun w => TensorProduct.lid ℂ N ((TensorProduct.map g LinearMap.id : _ →ₗ[ℂ] ℂ ⊗[ℂ] N) w)) u)

lemma product_ne_zero (s : AvoidsEquator q L) (h : q ≠ 0) {x : Fiber H (negativeLink q L)}
    {y : Fiber H (negativeLink (-q) L)}
    (x' : x ≠ 0) (y' : y ≠ 0) : Kunneth.product H q L x y ≠ 0 := by
  rw [product_eq c b (opposedMotions h) s h, ←TensorProduct.lift.tmul]
  exact mt (map_eq_zero_iff _ (tensor_bijective c r l i _ _).1).mp (tmul_ne_zero x' y')

def splitProduct : Axioms.SplitProduct H.group where
  product := Kunneth.product H
  graded := Kunneth.hasDegree_product c b
  graded_swap := Kunneth.graded_swap c b
  interchange {q} {t} {L} {i'} {j} s u h g x {y} {z} w a d := interchange c b e s u h g x w a d
  spans x s h := Kunneth.spans c b r s h x
  ne_zero s h _ _ := product_ne_zero c b r l i s h ‹_› ‹_›

end

end OAI.Geometry.Skein.BallOperations.Packing.Kunneth

namespace OAI.Geometry.Skein.BallOperations.Packing.Cuts

open scoped ContDiff _root_.Manifold Function _root_.Topology DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein DiskReading Axioms Substitution
open OAI.Geometry.Skein.ArityExtension (Normal DiskIsotopy negativeLink AvoidsEquator)
open EulerShift

variable (H : BallOperations) {q : Axioms.Normal} {K L R A B : FramedLink}

private lemma outside_all_input_interiors {u : UnaryDrawing A B} {x : AmbientSpace}
    (p : x ∉ (u.ball 0).inside) :
    ∀ i, x ∉ (u.ball i).inside := fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ p

lemma frame_eq_of_same_ball {u : UnaryDrawing A B} {d : UnaryDrawing A K} {x : AmbientSpace}
    (p : d.ball 0 = u.ball 0) (h : x ∈ (d.ball 0).body) : u.surface.frame x =
      d.surface.frame x := by
  obtain ⟨x, h, rfl⟩ := h
  rcases eq_or_ne x 0 with rfl|z
  · have g := d.center_not_mem 0
    have f := u.center_not_mem 0; rw [←p] at f
    exact (u.surface.frame_zero_off_support _ f).trans (d.surface.frame_zero_off_support _ g).symm
  have g := (d.collar 0 x h z).self_of_nhds
  have i := (u.collar 0 x h z).self_of_nhds
  rw [←p] at i
  ext v : 1
  obtain ⟨v, rfl⟩ := ((d.ball 0).chart.tangentIso ((d.ball 0).disk_subset_source h)).surjective v
  exact DFunLike.congr_fun (i.trans g.symm) v

lemma splits_left {d : UnaryDrawing L R} {a : UnaryDrawing L A} {u : NullaryDrawing B}
    (i : AvoidsPlane q d) (v : OnOneSide q (d.ball 0)) (h : SideRestriction q d a)
    (g : OppositeSide q d u) (p : d.ball 0 = a.ball 0) (j) (x : H.Label L j) :
    SplitsAs q (parentDrawing d j x).list (parentDrawing a j x).list
      (LowArityDrawing.labeledNullary u H).list where
  inputs := congrArg (fun y => [Slot.mk y L j x]) p
  left y r := by
    rw [List.mem_singleton.mp r]; exact (p ▸ v : OnOneSide q (a.ball 0))
  right y h := False.elim (List.not_mem_nil h)
  avoidsPlane x s y := by
    by_cases h : x ∈ (d.ball 0).inside
    exact (v x ((d.ball 0).inside_sub h)).ne
    exact i x s (outside_all_input_interiors h) y
  left_frame x y := by
    by_cases k : x ∈ (d.ball 0).inside
    · exact (frame_eq_of_same_ball p ((d.ball 0).inside_sub k)).trans
        (ite_eq_left (v x ((d.ball 0).inside_sub k))).symm
    exact h x y (outside_all_input_interiors k)
  right_frame x y := by
    by_cases k : x ∈ (d.ball 0).inside
    · exact (u.surface.frame_zero_off_support x (disjoint_left.mp g.avoid k)).trans
        (ite_eq_right (not_both_negative (v x ((d.ball 0).inside_sub k)))).symm
    exact g.side x y (outside_all_input_interiors k)

lemma splits_nullary {d : NullaryDrawing R} {a : NullaryDrawing A} {b : NullaryDrawing B}
    (h : AvoidsPlane q d) (v : SideRestriction q d a) (w : SideRestriction (-q) d b) :
    SplitsAs q (LowArityDrawing.labeledNullary d H).list (LowArityDrawing.labeledNullary a H).list
      (LowArityDrawing.labeledNullary b H).list where
  inputs := rfl
  left _ i := False.elim (List.not_mem_nil i)
  right _ i := False.elim (List.not_mem_nil i)
  avoidsPlane x p := h x p (fun i => i.elim0)
  left_frame x p := v x p (fun i => i.elim0)
  right_frame x p := w x p (fun i => i.elim0)

structure UnaryEvaluation (H : BallOperations) where
  unary {L R : FramedLink} : UnaryDrawing L R → (Fiber H L →ₗ[ℂ] Fiber H R)
  nullary {R : FramedLink} : NullaryDrawing R → Fiber H R
  unary_eq {L R : FramedLink} (d : UnaryDrawing L R) i (x : H.Label L i) :
    unary d (includeLabel H L i x) = (parentDrawing d i x).list.evaluation
  nullary_eq {R : FramedLink} (d : NullaryDrawing R) : nullary d = (LowArityDrawing.labeledNullary d H).list.evaluation

variable {H} (u : UnaryEvaluation H) (c : EvaluationLaws H)
include c

lemma evaluate_left {d : UnaryDrawing L R} {a : UnaryDrawing L A} {b : NullaryDrawing B}
    (y : OpposedMotions q) (k : RimSplit q R A B)
    (i : AvoidsPlane q d) (v : OnOneSide q (d.ball 0)) (h : SideRestriction q d a)
    (g : OppositeSide q d b) (p : d.ball 0 = a.ball 0) (x) :
    u.unary d x = SplitMap.product H y k (u.unary a x) (u.nullary b) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ v h => simp only [_root_.map_add, v,h,LinearMap.add_apply]
  | of m x =>
    change u.unary d (includeLabel _ _ m x) = SplitMap.product _ _ _
      (u.unary a (includeLabel _ _ m x)) _
    rw [u.unary_eq, u.unary_eq, u.nullary_eq]; exact SplitMap.evaluation_split y k (splits_left H i v h g p m x) c

lemma evaluate_right {d : UnaryDrawing L R} {b : NullaryDrawing A} {a : UnaryDrawing L B}
    (e : HasEulerShift H)
    (y : OpposedMotions q) (k : RimSplit q R A B)
    (i : AvoidsPlane (-q) d) (v : OnOneSide (-q) (d.ball 0)) (h : SideRestriction (-q) d a)
    (g : OppositeSide (-q) d b) (p : d.ball 0 = a.ball 0) (x) :
    u.unary d x = SplitMap.product H y k (u.nullary b) (u.unary a x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ v h => simp only [_root_.map_add, v,h]
  | of m x =>
    let z := opposedMotions k.swap.normal_ne_zero
    rw [evaluate_left u c z k.swap i v h g p]
    symm
    have j {L} (s : DiskReading.Filling H L) :
        GradedSpaces.HasDegree H.group s.degree s.evaluation :=
      LinearMap.mem_range_self _ _
    let s := (LowArityDrawing.labeledNullary b H).list; let t := (parentDrawing a m x).list
    change SplitMap.product H y k (u.nullary b) (u.unary a (includeLabel _ _ m x)) =
      SplitMap.product H z k.swap (u.unary a (includeLabel _ _ m x)) (u.nullary b)
    rw [u.nullary_eq, u.unary_eq]
    refine (SplitMap.graded_swap (d := z) c e (j s) (j t)).trans ?_
    rw [←s.h_degree, show s.holes=[] from rfl]; simp [t, s]

lemma evaluate_nullary {d : NullaryDrawing R} {a : NullaryDrawing A} {b : NullaryDrawing B}
    (y : OpposedMotions q) (k : RimSplit q R A B)
    (h : AvoidsPlane q d) (v : SideRestriction q d a) (w : SideRestriction (-q) d b) :
    u.nullary d = SplitMap.product H y k (u.nullary a) (u.nullary b) := by
  rw [u.nullary_eq, u.nullary_eq, u.nullary_eq]; exact SplitMap.evaluation_split y k (splits_nullary H h v w) c

end

end OAI.Geometry.Skein.BallOperations.Packing.Cuts
