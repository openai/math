import OAI.Geometry.Skein.TangleMovie.Displacement
import OAI.Geometry.Skein.TangleMovie.Substitution

/-!
The product for a split link is independent of the chosen half-ball motions. Interchanging two cuts
contributes the Koszul sign of the two middle labels.
-/

/-! Make an off-axis slot out of an axial one without changing the filled picture. -/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open _root_.OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

open _root_.OAI.Geometry.Skein.ArityExtension (DiskIsotopy)
open Displacement

variable {L K A : FramedLink} {q : Axioms.Normal}
    {a : DiskReading.Filling H L} {b : DiskReading.Filling H K}
    {f : UnaryDrawing L K}
    (u : DiskIsotopy)

def occupiedRegion (b : DiskReading.Filling H K) : Set AmbientSpace :=
  b.body ∪ ⋃ t ∈ b.holes, t.port.body

lemma isCompact_occupiedRegion (b : DiskReading.Filling H K) : IsCompact (occupiedRegion b) :=
  b.body_compact.union (b.holes.finite_toSet.isCompact_biUnion (fun t _ => t.port.body_compact))

lemma occupiedRegion_negative (r : LiesOnSide q b) : ∀ x ∈ occupiedRegion b, q x < 0 :=
  fun _ p => p.elim (fun h => r.sheet _ h.1.1) (fun h => by
    obtain ⟨t, j, i⟩ := mem_iUnion₂.mp h
    exact r.inputs t j _ i)

lemma inputBall_subset_occupiedRegion {t : DiskReading.Slot H} (h : t ∈ b.holes) :
    t.port.body ⊆ occupiedRegion b :=
  fun _ i => Or.inr (mem_iUnion₂.mpr ⟨t, h, i⟩)

variable (r : FixesNear u (occupiedRegion b))
include r

private lemma fixes_near_support {x : AmbientSpace} (p : x ∈ b.sheet.support) :
    u.diffeo =ᶠ[𝓝 x] id := by
  by_cases i : x ∈ disk 4
  swap
  · exact u.eventuallyEq_id i
  apply r
  by_cases h : x ∈ slotInteriors b.holes
  · obtain ⟨t, e, m⟩ := slotInteriors_mem.mp h
    exact inputBall_subset_occupiedRegion e (t.port.inside_sub m)
  exact .inl ⟨⟨p, h⟩, Metric.ball_subset_closedBall i⟩

lemma moved_sheet_eq : b.sheet.pushforward u.diffeo.toPartialDiffeomorph = b.sheet := by
  symm
  apply FramedSubmanifold.ext
  · refine Eq.symm ((FramedSubmanifold.pushforward_diff_support b.sheet u.diffeo).trans ?_)
    exact (EqOn.image_eq
      (show EqOn u.diffeo id b.sheet.support from
       fun _ i => (fixes_near_support u r i).self_of_nhds)).trans (image_id _)
  intro x i; ext v : 1
  let e := u.diffeo.toPartialDiffeomorph
  have h := b.sheet.pushforward_frame_apply e (x := x) trivial v
  have t := tangent_congr e (refl AmbientSpace AmbientSpace) (fixes_near_support u r i)
  rw [t, tangent_refl, show e x = x from (fixes_near_support u r i).self_of_nhds] at h
  exact h.symm

omit r in
theorem forall₂_mono_on {α β : Type} {l : List α} {t : List β}
    {f g : α → β → Prop} (h : List.Forall₂ f l t)
    (p : ∀ x y, x ∈ l → y ∈ t → f x y → g x y) :
    List.Forall₂ g l t := by
  induction h with
  | nil => constructor
  | cons h _ i =>
    exact .cons (p _ _ List.mem_cons_self List.mem_cons_self h)
      (i fun _ _ m n => p _ _ (List.mem_cons_of_mem _ m) (List.mem_cons_of_mem _ n))

lemma postcompose_move (p : IsPostcomposition f a b) :
    IsPostcomposition (Movement.pushDrawing u f) a b := by
  let e := u.diffeo.toPartialDiffeomorph
  let t := (Movement.pushDrawing u f).ball 0
  have i : t.inside = u.diffeo '' (f.ball 0).inside :=
    EmbeddedBall.place_inside _ e u.oriented (fun _ _ => trivial)
  refine ⟨?_, ?_, ?_⟩
  · have z := p.inputs_match
    let ix : List (Fin a.toIndexed.n) := List.ofFn id
    have z := List.forall₂_map_left_iff.mp
      (show List.Forall₂ Slot.Same (ix.map (a.toIndexed.child (f.ball 0))) b.holes
          from by unfold ix; rw [List.map_ofFn]; exact z)
    rw [show a.toIndexed.children t = ix.map (a.toIndexed.child t) from by
      unfold ix; rw [List.map_ofFn];rfl]
    refine List.forall₂_map_left_iff.mpr
      (forall₂_mono_on z fun j y _ w h => ⟨h.1, fun m n => ?_⟩)
    have e1 := (y.port.chart.continuousAt (y.port.disk_subset_source n)).eventually
      (r _ (inputBall_subset_occupiedRegion w (mem_image_of_mem _ n)))
    filter_upwards [h.2 m n, e1] with _ s k
    exact (congrArg u.diffeo s).trans k
  · change EqOn (f.surface.pushforward e).frame b.sheet.frame t.insideᶜ
    rw [i]
    intro y k
    rw [← moved_sheet_eq u r]
    let y' := u.diffeo.symm y
    have j : y' ∈ (f.ball 0).insideᶜ := fun h => k ⟨_, h, u.diffeo.apply_symm_apply y⟩
    rw [FramedSubmanifold.pushforward_frame _ e trivial, FramedSubmanifold.pushforward_frame _ e
        trivial]
    exact congrArg (ContinuousLinearMap.comp · _) (p.frame_outside j)
  change EqOn (a.sheet.pushforward ((f.ball 0).chart.trans e)).frame b.sheet.frame t.inside
  rw [i, ←FramedSubmanifold.pushforward_pushforward]
  intro y k
  let y' := u.diffeo.symm y
  have j : y' ∈ (f.ball 0).inside := by
    obtain ⟨x, h, _⟩ := k
    subst y
    simpa [y'] using h
  rw [← moved_sheet_eq u r, FramedSubmanifold.pushforward_frame _ e trivial,
      FramedSubmanifold.pushforward_frame b.sheet e trivial]
  exact congrArg (ContinuousLinearMap.comp · _) (p.frame_inside j)

end Locality

end

end OAI.Geometry.Skein.TangleMovie

/-! A collar is geometrically a very particular kind of unary drawing. -/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open _root_.OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

open Displacement

variable {K A B L R : FramedLink} {q : Axioms.Normal}
    (s : EvaluationLaws H) (e : RimSplit q K A B)
    {a : DiskReading.Filling H A} {b : DiskReading.Filling H B} {d : DiskReading.Filling H K}

def productWithMotions (w : HalfBallMotion q) (u : HalfBallMotion (-q)) :=
  binary s (e.binaryDrawing w u)

section
variable {a' : DiskReading.Filling H A} {b' : DiskReading.Filling H B}
  {d' : DiskReading.Filling H K}

private abbrev shrinkDrawing {t : ℝ} (h : t < 0) {K : FramedLink} (d : DiskReading.Filling H K) :=
  postcompose d (cylinder K t h)

lemma exists_common_motions (m : SplitsAs q d a b) (m' : SplitsAs q d' a' b') :
    ∃ w u, d.evaluation = productWithMotions s e w u a.evaluation b.evaluation ∧
      d'.evaluation = productWithMotions s e w u a'.evaluation b'.evaluation := by
  obtain ⟨t, h, i, j⟩ :=
    ((eventually_lt_atBot 0).and
      ((exists_halfSpace_displacement e.normal_ne_zero).and (exists_halfSpace_displacement e.swap.normal_ne_zero))).exists
  have c := (splits_cylinder h e).divides_postcompose m
  have c' := (splits_cylinder h e).divides_postcompose m'
  obtain ⟨l, g, p, v⟩ := i
      (occupiedRegion (shrinkDrawing h a) ∪ occupiedRegion (shrinkDrawing h a'))
      ((isCompact_occupiedRegion _).union (isCompact_occupiedRegion _))
      fun x k => k.elim (occupiedRegion_negative (liesOnSide c e) x)
                          (occupiedRegion_negative (liesOnSide c' e) x)
  obtain ⟨r, k, y, z⟩ := j
      (occupiedRegion (shrinkDrawing h b) ∪ occupiedRegion (shrinkDrawing h b'))
      ((isCompact_occupiedRegion _).union (isCompact_occupiedRegion _))
      fun x k => k.elim (occupiedRegion_negative (liesOnSide c.swap e.swap) x)
                          (occupiedRegion_negative (liesOnSide c'.swap e.swap) x)
  refine ⟨⟨l, g, t, h, v⟩, ⟨r, k, t, h, z⟩,
    (evaluate_cylinder s h d).symm.trans
      (binary_substitution s (e.binaryDrawing ..)
        (postcompose_move l (fun _ w => p _ (.inl w)) (isPostcomposition_postcompose ..))
        (postcompose_move r (fun _ w => y _ (.inl w)) (isPostcomposition_postcompose ..))
        c),
    (evaluate_cylinder s h d').symm.trans
      (binary_substitution s (e.binaryDrawing ..)
        (postcompose_move l (fun _ w => p _ (.inr w)) (isPostcomposition_postcompose ..))
        (postcompose_move r (fun _ w => y _ (.inr w)) (isPostcomposition_postcompose ..))
        c')⟩

theorem evaluate_division_with_motions (m : SplitsAs q d a b) (w : HalfBallMotion q)
    (u : HalfBallMotion (-q)) :
    d.evaluation = productWithMotions s e w u a.evaluation b.evaluation := by
  obtain ⟨w', u', j, f⟩ := exists_common_motions s e m
    (divides_binaryDrawing (e.binaryDrawing w u) a.degree b.degree a.label b.label)
  -- In the *second* pair, both sides are (geometric) identities.
  have y :
      (unaryDrawing (e.binaryDrawing w u).left a.degree a.label).evaluation = a.evaluation :=
    evaluate_halfBallMotion s w _ _
  have z :
      (unaryDrawing (e.binaryDrawing w u).right b.degree b.label).evaluation = b.evaluation :=
    evaluate_halfBallMotion s u _ _
  exact j.trans
    (((binary_incl s (e.binaryDrawing w u) a.degree b.degree a.label b.label).trans
      (f.trans (congrArg₂ (fun i j => productWithMotions s e w' u' i j) y z))).symm)

end

def splitProduct :=
  productWithMotions s e (exists_halfBallMotion e.normal_ne_zero).some
    (exists_halfBallMotion e.swap.normal_ne_zero).some

theorem evaluate_division (m : SplitsAs q d a b) :
    d.evaluation = splitProduct s e a.evaluation b.evaluation :=
  evaluate_division_with_motions s e m _ _

theorem splitProduct_eq (w u) :
    splitProduct s e = productWithMotions s e w u := by
  refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun x =>
    DirectSum.linearMap_ext ℂ fun j => LinearMap.ext fun y => Eq.symm ?_
  exact (binary_incl ..).trans
    ((evaluate_division s e (divides_binaryDrawing (e.binaryDrawing w u) i j x y)).trans
      (congrArg₂ (fun i j => splitProduct s e i j)
        (evaluate_halfBallMotion s w i x) (evaluate_halfBallMotion s u j y)))

lemma splitProduct_incl (i j : Bidegree) (x : H.Label A i) (y : H.Label B j) (w u) :
    splitProduct s e (includeLabel H _ i x) (includeLabel H _ j y) =
      (binaryDrawing (e.binaryDrawing w u) i j x y).evaluation := by
  rw [splitProduct_eq s e w u]
  exact binary_incl ..

abbrev labels (H : BallOperations) : GradedSpaces := H.group

theorem homogeneous_splitProduct (g : HasEulerShift H)
    {i j x y} (hx : (labels H).HasDegree i x) (hy : (labels H).HasDegree j y) :
    (labels H).HasDegree (i+j) (splitProduct s e x y) := by
  obtain ⟨w⟩ := exists_halfBallMotion e.normal_ne_zero
  obtain ⟨u⟩ := exists_halfBallMotion e.swap.normal_ne_zero
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  let d := binaryDrawing (e.binaryDrawing w u) i j x y
  have c : d.degree = i+j := by
    have c := (divides_binaryDrawing (e.binaryDrawing w u) i j x y).degree_add g
    rw [unaryDrawing_degree g, unaryDrawing_degree g] at c
    simpa [d, RimSplit.binaryDrawing, HalfBallMotion.shift_zero, show ((0, 0) : Bidegree) =
        0 from rfl] using c
  have t := (labels H).hasDegree_include K d.degree d.label
  change (labels H).HasDegree _ d.evaluation at t
  exact ((splitProduct_incl s e i j x y w u).symm ▸ (c ▸ t))

theorem splitProduct_swap
    {i j x y} (hx : (labels H).HasDegree i x) (hy : (labels H).HasDegree j y) :
    splitProduct s e x y =
      koszulSign i.1 j.1 • splitProduct s e.swap y x := by
  obtain ⟨w⟩ := exists_halfBallMotion e.normal_ne_zero
  obtain ⟨u⟩ := exists_halfBallMotion e.swap.normal_ne_zero
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  refine (splitProduct_incl s e i j x y w u).trans ?_
  have p := divides_binaryDrawing (e.binaryDrawing w u) i j x y
  have v := s.exchange (f := _) (g := Filling.perm _ _ p.swapPerm.perm) p.swapPerm rfl
  rw [evaluate_division s e.swap p.swap, ← Filling.h_degree, ← Filling.h_degree] at v
  change
    (binaryDrawing (e.binaryDrawing w u) i j x y).evaluation =
      koszulSign (i.1 + 0) (j.1 + 0) • splitProduct s e.swap
        (unaryDrawing (u.cylinder _) j y).evaluation (unaryDrawing (w.cylinder _) i x).evaluation at v
  rw [evaluate_halfBallMotion s, evaluate_halfBallMotion s, add_zero, add_zero] at v
  exact v

abbrev CanonicalSplit (q : Axioms.Normal) (K : FramedLink) :=
    RimSplit q K (negativeLink q K) (negativeLink (-q) K)

open Classical in
def cutProduct (q : Axioms.Normal) (K : FramedLink) :
    Fiber H (negativeLink q K) →ₗ[ℂ] Fiber H (negativeLink (-q) K) →ₗ[ℂ] Fiber H K :=
  if h : CanonicalSplit q K then splitProduct s h else 0

lemma cutProduct_eq_splitProduct (h : CanonicalSplit q K) :
    cutProduct s q K = splitProduct s h := dite_eq_left h

lemma splitProduct_congr {L R : FramedLink} (p : RimSplit q K A B)
    (l : A = L) (r : B = R)
    (t : RimSplit q K L R)
    (x : Fiber H A) (y : Fiber H B) :
    splitProduct s t ((labels H).cast l x) ((labels H).cast r y) =
      splitProduct s p x y := by cases l; cases r; rfl

theorem homogeneous_cutProduct (g : HasEulerShift H)
    {i j x y} (h : AvoidsEquator q K) (n : q ≠ 0)
    (hx : (labels H).HasDegree i x) (hy : (labels H).HasDegree j y) :
    (labels H).HasDegree (i+j) (cutProduct s q K x y) := by
  rw [cutProduct_eq_splitProduct s ⟨n, h, rfl, rfl⟩]
  exact homogeneous_splitProduct s _ g hx hy

theorem cutProduct_swap
    {i j x y} (h : AvoidsEquator q K) (n : q ≠ 0)
    (hx : (labels H).HasDegree i x) (hy : (labels H).HasDegree j y) :
    cutProduct s q K x y =
      koszulSign i.1 j.1 • cutProduct s (-q) K y ((labels H).cast (by rw [neg_neg]) x) := by
  have e : CanonicalSplit q K := ⟨n, h, rfl, rfl⟩
  have v : CanonicalSplit (-q) K := ⟨e.swap.normal_ne_zero, e.swap.separated, rfl, rfl⟩
  rw [cutProduct_eq_splitProduct s e, cutProduct_eq_splitProduct s v, splitProduct_swap s e hx hy]
  exact congrArg (_ • ·) (splitProduct_congr s e.swap rfl e.swap.right.symm v y x).symm

end Locality

end

end OAI.Geometry.Skein.TangleMovie

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open _root_.OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

variable {K A B L R : FramedLink} {q : Axioms.Normal}

abbrev nullaryDrawing (H : BallOperations) (f : NullaryDrawing K) : DiskReading.Filling H K :=
  (LowArityDrawing.labeledNullary f H).list

structure LowArityEvaluation (H : BallOperations) where
  unaryMap {L K : FramedLink} : UnaryDrawing L K → (Fiber H L →ₗ[ℂ] Fiber H K)
  nullaryValue {K : FramedLink} : NullaryDrawing K → Fiber H K
  unaryMap_incl {L K : FramedLink} (f : UnaryDrawing L K) (i) (x : H.Label L i) :
    unaryMap f (includeLabel H _ i x) = (unaryDrawing f i x).evaluation
  nullaryValue_eq {K : FramedLink} (f : NullaryDrawing K) :
    nullaryValue f = (nullaryDrawing H f).evaluation

variable (F : LowArityEvaluation H)
    (s : EvaluationLaws H)

include s in
lemma evaluate_postcompose (f : UnaryDrawing L K) (a : DiskReading.Filling H L) :
    (postcompose a f).evaluation = F.unaryMap f a.evaluation :=
  (evaluate_of_postcomposition s (isPostcomposition_postcompose a f)).trans
    (F.unaryMap_incl ..).symm

theorem nullary_split (q) (d : NullaryDrawing K) (a : NullaryDrawing (negativeLink q K))
    (b : NullaryDrawing (negativeLink (-q) K))
    (n : q ≠ 0) (h : AvoidsEquator q K) (j : AvoidsPlane q d)
    (y : SideRestriction q d a) (z : SideRestriction (-q) d b) :
    F.nullaryValue d = cutProduct s q K (F.nullaryValue a) (F.nullaryValue b) := by
  rw [F.nullaryValue_eq d, F.nullaryValue_eq a, F.nullaryValue_eq b, cutProduct_eq_splitProduct s
      ⟨n, h, rfl, rfl⟩]
  apply evaluate_division
  exact
    { inputs := rfl
      left := fun _ i => (List.not_mem_nil i).elim
      right := fun _ i => (List.not_mem_nil i).elim
      avoidsPlane := fun x v => j x v (fun r => r.elim0)
      left_frame := fun x v => y x v fun r => r.elim0
      right_frame := fun x v => z x v fun r => r.elim0 }

lemma inputs_eq_of_port_eq
    {d : UnaryDrawing L K} {a : UnaryDrawing L A} (p : d.ball 0 = a.ball 0) :
    EqOn d.surface.frame a.surface.frame (d.ball 0).body := by
  rintro _ ⟨y, h, rfl⟩
  rcases eq_or_ne y 0 with rfl|w
  · exact (d.surface.frame_zero_off_support _ (d.center_not_mem 0)).trans
      (a.surface.frame_zero_off_support _ (p.symm ▸ a.center_not_mem 0)).symm
  ext v : 1
  obtain ⟨u, rfl⟩ := ((d.ball 0).chart.tangentIso ((d.ball 0).disk_subset_source h)).surjective v
  have m := (a.collar 0 y h w).self_of_nhds
  rw [← p] at m
  exact DFunLike.congr_fun (((d.collar 0 y h w).self_of_nhds).trans m.symm) u

lemma unary_left_atDegree (d : UnaryDrawing L K)
    (a : UnaryDrawing L A) (b : NullaryDrawing B)
    (j : AvoidsPlane q d) (z : Axioms.OnOneSide q (d.ball 0))
    (y : SideRestriction q d a) (w : Axioms.OppositeSide q d b)
    (p : d.ball 0 = a.ball 0) (i x) :
    SplitsAs q (unaryDrawing d i (x : H.Label L i)) (unaryDrawing a i x) (nullaryDrawing H b) where
  inputs := by
    change [Slot.mk (d.ball 0) L i x] = [Slot.mk (a.ball 0) L i x] ++ []
    rw [p, List.append_nil]
  left _ i := List.mem_singleton.mp i ▸
    (show Axioms.OnOneSide q (a.ball 0) from p ▸ z)
  right _ i := (List.not_mem_nil i).elim
  avoidsPlane t i := by
    by_cases h : t ∈ (d.ball 0).inside
    · exact fun _ => (z _ ((d.ball 0).inside_sub h)).ne
    exact j t i fun r => Subsingleton.elim (0 : Fin 1) r ▸ h
  left_frame t i := by
    by_cases h : t ∈ (d.ball 0).inside
    · rw [ite_eq_left (z _ ((d.ball 0).inside_sub h))]
      exact (inputs_eq_of_port_eq p ((d.ball 0).inside_sub h)).symm
    exact y t i fun r => Subsingleton.elim (0 : Fin 1) r ▸ h
  right_frame t i := by
    by_cases h : t ∈ (d.ball 0).inside
    · rw [ite_eq_right (fun e => not_both_negative (z _ ((d.ball 0).inside_sub h)) e)]
      exact b.surface.frame_zero_off_support _ (fun r => disjoint_left.mp w.avoid h r)
    exact w.side t i fun r => Subsingleton.elim (0 : Fin 1) r ▸ h

lemma unary_right_atDegree (d : UnaryDrawing L K)
    (a : NullaryDrawing A) (b : UnaryDrawing L B)
    (j : AvoidsPlane (-q) d) (z : Axioms.OnOneSide (-q) (d.ball 0))
    (y : Axioms.OppositeSide (-q) d a) (w : SideRestriction (-q) d b)
    (p : d.ball 0 = b.ball 0) (i x) :
    SplitsAs q (unaryDrawing d i (x : H.Label L i)) (nullaryDrawing H a) (unaryDrawing b i x) := by
  have g := unary_left_atDegree d b a j z w y p i x
  have t := g.swap
  have h :
      (Filling.perm _ _ g.swapPerm.perm : DiskReading.Filling H K) = unaryDrawing d i x :=
    Filling.ext g.inputs.symm rfl
  rw [neg_neg, h] at t
  exact t

lemma ext_on_pieces {M : Type} [AddCommMonoid M] [Module ℂ M]
    {l r : Fiber H L →ₗ[ℂ] M}
    (g : ∀ i x, l (includeLabel H _ i x) = r (includeLabel H _ i x)) :
    ∀ t, l t = r t :=
  DFunLike.congr_fun
    (DirectSum.linearMap_ext ℂ fun i => LinearMap.ext (g i))

theorem unary_split_left (q) (d : UnaryDrawing L R) (a : UnaryDrawing L (negativeLink q R))
    (b : NullaryDrawing (negativeLink (-q) R))
    (n : q ≠ 0) (h : AvoidsEquator q R) (j : AvoidsPlane q d)
    (z : Axioms.OnOneSide q (d.ball 0))
    (y : SideRestriction q d a) (w : Axioms.OppositeSide q d b)
    (p : d.ball 0 = a.ball 0) (x : Fiber H L) :
    F.unaryMap d x = cutProduct s q R (F.unaryMap a x) (F.nullaryValue b) := by
  refine ext_on_pieces (l := F.unaryMap d)
    (r := ((cutProduct s q R).flip (F.nullaryValue b)).comp (F.unaryMap a))
    (fun i t => ?_) x
  rw [LinearMap.comp_apply, LinearMap.flip_apply, F.unaryMap_incl, F.unaryMap_incl,
      F.nullaryValue_eq,
    cutProduct_eq_splitProduct s ⟨n, h, rfl, rfl⟩]
  exact evaluate_division s _ (unary_left_atDegree d a b j z y w p i t)

theorem unary_split_right (q) (d : UnaryDrawing L R) (a : NullaryDrawing (negativeLink q R))
    (b : UnaryDrawing L (negativeLink (-q) R))
    (n : q ≠ 0) (h : AvoidsEquator q R) (j : AvoidsPlane (-q) d)
    (z : Axioms.OnOneSide (-q) (d.ball 0))
    (y : Axioms.OppositeSide (-q) d a) (w : SideRestriction (-q) d b)
    (p : d.ball 0 = b.ball 0) (x : Fiber H L) :
    F.unaryMap d x = cutProduct s q R (F.nullaryValue a) (F.unaryMap b x) := by
  refine ext_on_pieces (l := F.unaryMap d) (r := (cutProduct s q R (F.nullaryValue a)).comp
      (F.unaryMap b))
    (fun i t => ?_) x
  rw [LinearMap.comp_apply, F.unaryMap_incl, F.unaryMap_incl, F.nullaryValue_eq,
      cutProduct_eq_splitProduct s ⟨n, h, rfl, rfl⟩]
  exact evaluate_division s _ (unary_right_atDegree d a b j z y w p i t)

theorem unary_product {t : Axioms.Normal} {A B C D L R : FramedLink}
    (e : RimSplit t L A B) (f : RimSplit q R C D)
    (d : UnaryDrawing L R) (a : UnaryDrawing A C) (b : UnaryDrawing B D)
    (g : SplitsUnaryDrawing t q d a b) (x y) :
    F.unaryMap d (splitProduct s e x y) = splitProduct s f (F.unaryMap a x) (F.unaryMap b y) := by
  refine ext_on_pieces
    (l := (F.unaryMap d).comp ((splitProduct s e).flip y))
    (r := ((splitProduct s f).flip (F.unaryMap b y)).comp (F.unaryMap a)) (fun i x => ?_) x
  refine ext_on_pieces
    (l := (F.unaryMap d).comp ((splitProduct s e) (includeLabel H _ i x)))
    (r := ((splitProduct s f) (F.unaryMap a (includeLabel H _ i x))).comp (F.unaryMap b)) (fun l y => ?_) y
  obtain ⟨u⟩ := exists_halfBallMotion e.normal_ne_zero
  obtain ⟨v⟩ := exists_halfBallMotion e.swap.normal_ne_zero
  rw [LinearMap.comp_apply, LinearMap.comp_apply, splitProduct_incl s e i l x y u v,
      ← evaluate_postcompose F s]
  refine (evaluate_division s f (g.divides_postcompose (divides_binaryDrawing
          (e.binaryDrawing u v) i l x y))).trans ?_
  exact congrArg₂ (fun x y => splitProduct s f x y)
    ((evaluate_postcompose F s a _).trans (congrArg (F.unaryMap a) (evaluate_halfBallMotion s u i x)))
    ((evaluate_postcompose F s b _).trans (congrArg (F.unaryMap b) (evaluate_halfBallMotion s v l y)))

theorem unary_cut (q) (d : UnaryDrawing L R) (a : UnaryDrawing (negativeLink q L)
      (negativeLink q R))
    (b : UnaryDrawing (negativeLink (-q) L) (negativeLink (-q) R))
    (n : q ≠ 0) (h : AvoidsEquator q R) (k : AvoidsEquator q L)
    (j : AvoidsPlane q d) (z : OnBothSides q (d.ball 0))
    (m : SideRestriction q d a) (w : SideRestriction (-q) d b)
    (p : d.ball 0 = a.ball 0) (r : d.ball 0 = b.ball 0)
    (x y) :
    F.unaryMap d (cutProduct s q L x y) = cutProduct s q R (F.unaryMap a x) (F.unaryMap b y) := by
  let e : CanonicalSplit q L := ⟨n, k, rfl, rfl⟩
  let f : CanonicalSplit q R := ⟨n, h, rfl, rfl⟩
  rw [cutProduct_eq_splitProduct s e, cutProduct_eq_splitProduct s f]
  exact unary_product F s e f d a b ⟨p, r, z, j, m, w⟩ x y

end Locality

end

end OAI.Geometry.Skein.TangleMovie

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open _root_.OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

variable {K A B L R : FramedLink} {q t : Axioms.Normal}
    (s : EvaluationLaws H)

/-- Actual vacuum spans. -/
def VacuumSpans (H : BallOperations) :=
    ∀ x : Fiber H FramedLink.empty, ∃ c : ℂ,
      x = c • (nullaryDrawing H BallOperations.emptyDiagram).evaluation

/-- Width zero, unit, *no* slots. -/
lemma vacuum_in_halfSpace (q) :
    LiesOnSide q (nullaryDrawing H BallOperations.emptyDiagram) :=
  ⟨fun _ m => (List.not_mem_nil m).elim, fun _ h => h.elim⟩

lemma exists_sector_representative {i : Bidegree} (x : Fiber H L) (hx : (labels H).HasDegree i x)
    (s : EvaluationLaws H) (m : VacuumSpans H)
    (e : RimSplit q K L B) (j : RimSplit t A L R) :
    ∃ c : ℂ, ∃ a : DiskReading.Filling H L,
      LiesOnSide q a ∧ LiesOnSide t a ∧ x = c • a.evaluation := by
  by_cases h : ∃ x, q x < 0 ∧ t x < 0
  · obtain ⟨a, u, v⟩ := h
    obtain ⟨d, u, v, b⟩ := Displacement.exists_sector_displacement u v
    obtain ⟨r, n, b⟩ := ((eventually_lt_atBot 0).and b).exists
    let y : HalfBallMotion q := ⟨d, u, r, n, fun x i => (b x i).1⟩
    let z : HalfBallMotion t := ⟨d, v, r, n, fun x i => (b x i).2⟩
    obtain ⟨x, rfl⟩ := hx
    exact ⟨1, unaryDrawing (y.cylinder L) i x,
      unaryDrawing_in_halfSpace _ (y.supportedOnSide e) i x,
      unaryDrawing_in_halfSpace (z.cylinder L) (z.supportedOnSide j) i x,
      (evaluate_halfBallMotion s y i x).symm.trans (one_smul _ _).symm⟩
  have emp : L = FramedLink.empty := by
    apply FramedLink.ext
    apply FramedSubmanifold.ext_frame
    funext x
    have o (z : L.sheet.frame x ≠ 0) : False := h
      ⟨x.val, by
        rw [← e.left, ArityExtension.frame_negativeLink e.separated] at z
        exact not_not.mp (fun y => z (ite_eq_right y)),
        by
        rw [← j.left, ArityExtension.frame_negativeLink j.separated] at z
        exact not_not.mp (fun y => z (ite_eq_right y))⟩
    exact not_not.mp o
  obtain rfl := emp
  obtain ⟨c, k⟩ := m x
  exact ⟨c, _, vacuum_in_halfSpace _, vacuum_in_halfSpace _, k⟩

lemma homologicalDegree_eq {x : Fiber H L} {i} (hx : (labels H).HasDegree i x)
    {a : DiskReading.Filling H L} {c : ℂ} (e : x = c • a.evaluation) (v : x ≠ 0) :
    weight DiskReading.Slot.h a.holes = i.1 := by
  rcases eq_or_ne a.degree i with h|h
  · exact a.h_degree.trans (congrArg Prod.fst h)
  refine (v ((GradedSpaces.include_project hx).symm.trans ?_)).elim
  have y : (labels H).project L i a.evaluation = 0 :=
    (DirectSum.component.of ℂ (M := H.Label L) i a.degree a.label).trans (dite_eq_right h)
  rw [e, map_smul, y, smul_zero, map_zero]

end Locality

end

end OAI.Geometry.Skein.TangleMovie

/-!
## Exact grid interchange

The ambiguous piece between two plane partitions.
-/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

open scoped DirectSum
open DiskReading
open BallOperations BallOperations.Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (negativeLink AvoidsEquator)
open _root_.OAI.Geometry.Skein.EulerShift (HasEulerShift ballShift)

namespace Locality

variable {H : BallOperations}

variable {K A B C D P Q R T : FramedLink} {q t : Axioms.Normal}

lemma pair_in_halfSpace {a : DiskReading.Filling H A} {b : DiskReading.Filling H B}
    (p : LiesOnSide t a) (p' : LiesOnSide (-t) b)
    (e : RimSplit t P A B) (u : LiesOnSide q a) (v : LiesOnSide q b) :
    LiesOnSide q (p.pair p' e) where
  inputs x i :=
    (List.mem_append.mp i).elim (u.inputs x) (v.inputs x)
  sheet x i :=
    ((p.sheet.support p'.sheet _ rfl).subset i).elim (u.sheet x) (v.sheet x)

variable (s : EvaluationLaws H)
    (g : RimSplit q K P Q) (h : RimSplit t K R T)
    (ab : RimSplit t P A B)
    (cd : RimSplit t Q C D)
    (ac : RimSplit q R A C)
    (bd : RimSplit q T B D)

theorem pair_interchange
    {a : DiskReading.Filling H A} (u1 : LiesOnSide q a) (v1 : LiesOnSide t a)
    {b : DiskReading.Filling H B} (u2 : LiesOnSide q b) (v2 : LiesOnSide (-t) b)
    {c : DiskReading.Filling H C} (u3 : LiesOnSide (-q) c) (v3 : LiesOnSide t c)
    {d : DiskReading.Filling H D} (u4 : LiesOnSide (-q) d) (v4 : LiesOnSide (-t) d) :
    splitProduct s g (splitProduct s ab a.evaluation b.evaluation)
      (splitProduct s cd c.evaluation d.evaluation) =
      koszulSign (weight DiskReading.Slot.h b.holes) (weight DiskReading.Slot.h c.holes) •
        splitProduct s h (splitProduct s ac a.evaluation c.evaluation)
          (splitProduct s bd b.evaluation d.evaluation) := by
  have x := pair_in_halfSpace v1 v2 ab u1 u2
  have y := pair_in_halfSpace v3 v4 cd u3 u4
  have z := pair_in_halfSpace u1 u3 ac v1 v3
  have w := pair_in_halfSpace u2 u4 bd v2 v4
  have first := evaluate_division s g (x.splitsAs_pair y g)
  have last := evaluate_division s h (z.splitsAs_pair w h)
  rw [evaluate_division s ab (v1.splitsAs_pair v2 ab),evaluate_division s cd (v3.splitsAs_pair v4 cd)] at first
  rw [evaluate_division s ac (u1.splitsAs_pair u3 ac), evaluate_division s bd
      (u2.splitsAs_pair u4 bd)] at last
  rw [← first,← last]
  refine s.exchange ?_ (FramedSubmanifold.ext_frame _ _ ?_)
  · simp only [LiesOnSide.pair]
    simpa only [List.append_assoc] using
      (((SignedPerm.block DiskReading.Slot.h b.holes c.holes).prefixWith a.holes).suffixWith d.holes)
  change a.sheet.frame + b.sheet.frame + (c.sheet.frame + d.sheet.frame) =
    a.sheet.frame + c.sheet.frame + (b.sheet.frame + d.sheet.frame)
  abel

include s in
theorem product_interchange_homogeneous (m : VacuumSpans H)
    {a b c d x y z w}
    (hx : (labels H).HasDegree a x) (hy : (labels H).HasDegree b y)
    (hz : (labels H).HasDegree c z) (hw : (labels H).HasDegree d w) :
    splitProduct s g (splitProduct s ab x y) (splitProduct s cd z w) =
      koszulSign b.1 c.1 • splitProduct s h (splitProduct s ac x z) (splitProduct s bd y w) := by
  rcases eq_or_ne y 0 with e|ey
  · subst y; simp
  rcases eq_or_ne z 0 with e|ez
  · subst z; simp
  obtain ⟨α, u, r, i, ec⟩ := exists_sector_representative x hx s m ac ab
  obtain ⟨β, v, z', j, ef⟩ := exists_sector_representative y hy s m bd ab.swap
  obtain ⟨γ, q', l, t', ej⟩ := exists_sector_representative z hz s m ac.swap cd
  obtain ⟨δ, k, v1, v2, em⟩ := exists_sector_representative w hw s m bd.swap cd.swap
  rw [ec, ef, ej, em, ← homologicalDegree_eq hy ef ey, ← homologicalDegree_eq hz ej ez]
  simp only [_root_.map_smul, LinearMap.smul_apply,
    pair_interchange s g h ab cd ac bd r i z' j l t' v1 v2, smul_smul]
  ring_nf

theorem product_interchange (m : VacuumSpans H)
    {i j} (x) {y z} (w)
    (hy : (labels H).HasDegree i y) (hz : (labels H).HasDegree j z) :
    splitProduct s g (splitProduct s ab x y) (splitProduct s cd z w) =
      koszulSign i.1 j.1 • splitProduct s h (splitProduct s ac x z) (splitProduct s bd y w) := by
  refine ext_on_pieces
    (l := ((splitProduct s g).flip (splitProduct s cd z w)).comp ((splitProduct s ab).flip y))
    (r := koszulSign i.1 j.1 •
      ((splitProduct s h).flip (splitProduct s bd y w)).comp ((splitProduct s ac).flip z))
    (fun l x => ?_) x
  let u := includeLabel H _ l x
  refine ext_on_pieces
    (l := (splitProduct s g (splitProduct s ab u y)).comp (splitProduct s cd z))
    (r := koszulSign i.1 j.1 • (splitProduct s h (splitProduct s ac u z)).comp (splitProduct s bd y))
    (fun k w => ?_) w
  exact product_interchange_homogeneous s g h ab cd ac bd m
    ((labels H).hasDegree_include _ l x) hy hz ((labels H).hasDegree_include _ k w)

open _root_.OAI.Geometry.Skein.ArityExtension (avoidsEquator_negativeLink avoidsEquator_neg negativeLink_comm)

theorem cut_interchange (m : VacuumSpans H)
    {i j} (g : AvoidsEquator q K) (f : AvoidsEquator t K)
    (n : q ≠ 0) (r : t ≠ 0)
    (x) {y z} (w)
    (hy : (labels H).HasDegree i y) (hz : (labels H).HasDegree j z) :
    cutProduct s q K (cutProduct s t _ x y) (cutProduct s t _ z w) =
      koszulSign i.1 j.1 • cutProduct s t K
        (cutProduct s q _ ((labels H).cast (negativeLink_comm f g) x)
                      ((labels H).cast (negativeLink_comm f (avoidsEquator_neg g)) z))
        (cutProduct s q _ ((labels H).cast (negativeLink_comm (avoidsEquator_neg f) g) y)
                      ((labels H).cast (negativeLink_comm (avoidsEquator_neg f) (avoidsEquator_neg g)) w)) := by
  let e : CanonicalSplit q K := ⟨n, g, rfl, rfl⟩
  let e' : CanonicalSplit t K := ⟨r, f, rfl, rfl⟩
  let ab : CanonicalSplit t (negativeLink q K) := ⟨r, avoidsEquator_negativeLink g f, rfl, rfl⟩
  let cd : CanonicalSplit t (negativeLink (-q) K) :=
    ⟨r, avoidsEquator_negativeLink (avoidsEquator_neg g) f, rfl, rfl⟩
  let ac : CanonicalSplit q (negativeLink t K) := ⟨n, avoidsEquator_negativeLink f g, rfl, rfl⟩
  let bd : CanonicalSplit q (negativeLink (-t) K) :=
    ⟨n, avoidsEquator_negativeLink (avoidsEquator_neg f) g, rfl, rfl⟩
  let a' := RimSplit.mk n (avoidsEquator_negativeLink f g)
    (negativeLink_comm g f) (negativeLink_comm (avoidsEquator_neg g) f)
  let b' := RimSplit.mk n (avoidsEquator_negativeLink (avoidsEquator_neg f) g)
    (negativeLink_comm g (avoidsEquator_neg f)) (negativeLink_comm (avoidsEquator_neg g) (avoidsEquator_neg f))
  rw [cutProduct_eq_splitProduct s e, cutProduct_eq_splitProduct s e',
      cutProduct_eq_splitProduct s ab, cutProduct_eq_splitProduct s cd,
      cutProduct_eq_splitProduct s ac, cutProduct_eq_splitProduct s bd,
    splitProduct_congr s a' (negativeLink_comm f g) (negativeLink_comm f (avoidsEquator_neg g)),
    splitProduct_congr s b' (negativeLink_comm (avoidsEquator_neg f) g) (negativeLink_comm (avoidsEquator_neg f) (avoidsEquator_neg g))]
  exact product_interchange s e e' ab cd a' b' m x w hy hz

end Locality

end

end OAI.Geometry.Skein.TangleMovie
