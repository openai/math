import OAI.Geometry.Skein.BallOperations.LowArity

/-!
Composition and splitting of drawings with at most one input induce the corresponding rules on link
labels.
-/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

variable {V : GradedSpaces} {L R : FramedLink} {H : BallOperations}

namespace Axioms.LowArityOperations
variable (m : LowArityOperations V) {f g : DiskReading.Filling m.unaryData R}
    (u : IndexedFilling m.unaryData L) (t : BallChart)

lemma substitution
    (first : f.holes=[u.parent t])
    (second : List.Forall₂ Slot.Same (u.children t) g.holes)
    (within : EqOn (u.list.sheet.pushforward t.chart).frame g.sheet.frame t.inside)
    (keep : EqOn f.sheet.frame g.sheet.frame t.insideᶜ)
    (n : g.holes.length ≤ 1) :
    f.evaluation = g.evaluation := by
  have start : f.evaluation =
      m.unaryMap (LowArityDrawing.unary f _ first) u.list.evaluation := by
    rw [m.evaluation_singleton _ first, Filling.evaluation_list]
    rfl
  rw [start]
  have count : u.list.holes.length = g.holes.length := by
    simpa [IndexedFilling.list, IndexedFilling.children] using second.length_eq
  rcases nil_or_singleton (count.le.trans n) with e | ⟨v,e⟩
  · have h : g.holes=[] := by simpa [e] using count.symm
    rw [m.evaluation_nil _ e, m.evaluation_nil _ h]
    exact (m.unary_nullary_comp (LowArityDrawing.unary f _ first) (LowArityDrawing.nullary u.list e) (LowArityDrawing.nullary g h)
      ⟨fun i => i.elim0, keep, within⟩).symm

  let b := BallChart.pushInputBall t (LowArityDrawing.unary u.list v e) 0
  have s : u.children t=[v.rechart b] := by
    calc
      _ = (LowArityDrawing.labeledUnary (LowArityDrawing.unary u.list v e) m.unaryData v.deg v.label).children t :=
        congrArg (fun a => IndexedFilling.children a t) (IndexedFilling.list_inj (LowArityDrawing.reconstruct_unary _ e))
      _ = _ := rfl
  rw [s] at second
  obtain ⟨w, h⟩ : ∃ w, g.holes=[w] :=
    (nil_or_singleton n).resolve_left (fun r => by simp [e, r] at count)
  rw [h] at second
  have a := (List.forall₂_cons.mp second).1
  have r : g.holes = [v.rechart w.port] := h.trans (congrArg (List.cons · []) a.1)
  rw [m.evaluation_singleton _ e, m.evaluation_singleton _ r]
  let j := LowArityDrawing.unary f _ first
  let i := LowArityDrawing.unary u.list v e
  let g' := LowArityDrawing.unary g _ r
  exact DFunLike.congr_fun
    (m.unary_comp j i g' ⟨fun _ => a.2, keep, within⟩).symm _

lemma unary_substitution (q : f.Substitution g)
    (l : q.l=[]) (n : f.holes.length ≤ 1) (h : g.holes.length ≤ 1) :
    f.evaluation = g.evaluation := by
  rw [q.first,l] at n
  have r : q.r=[] := by simpa using n
  exact m.substitution q.u q.t (by simp [q.first,l,r])
    (by simpa only [l, r, List.nil_append, List.append_nil] using q.second)
    q.within q.unchange h

theorem bounded : ArityExtension.BallLawsUpTo m.unaryData 1 where
  eval_swap {_ f _} l s t r first _ _ n := by simp [first] at n; omega
  eval_reparam i n := ((DFunLike.congr_fun (m.reparam_id _) _).symm.trans
                      (m.reparam_unary (BallChart.transports_of_switch i) n))
  eval_insertion q := m.unary_substitution q
  eval_isotopy q n := ((DFunLike.congr_fun (m.reparam_id _) _).symm.trans
                      (m.reparam_unary (BallChart.transports_of_motion q m.unary_reparam_id) n))
  eval_identity t s j x a h e := m.evaluation_cylinder t a j x h e

end Axioms.LowArityOperations

end

end OAI.Geometry.Skein.BallOperations

/-! ## `BallFilling` split and `UnaryDrawing` representation -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
open SeparatingCut ArityExtension
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling
open ArityExtension.BallPullback BallIsotopy.EnclosingCut

namespace LowArity
variable {S : Ambient} {f a : AmbientBall S} {q : ArityExtension.Normal} {L A : FramedLink}
  {r l : List (SeparatingCut.Slot S)}

theorem signedHeight_apply {x : AmbientSpace} (i : x ∈ closedDisk 4) :
    height f q (f.chart x) = q x := congrArg q (f.chart.symm_apply_apply (f.disk_subset_source i))

variable (F : BallFilling f L)

/-- The canonical nullary. -/
def nullary (h : F.slots=[]) : NullaryDrawing L :=
  LowArityDrawing.nullary (BallPullback.filling F) (by rw[holes_filling, h]; rfl)

/-- Precisely the drawing pulled to the unit disk. -/
def unary (j) (x : S.ballData.Label A j) (h : F.slots=[⟨a, A, j, x⟩]) : UnaryDrawing A L :=
  LowArityDrawing.unary (BallPullback.filling F) (BallIsotopy.EnclosingCut.pullSlot f ⟨a, A, j, x⟩) (by rw[holes_filling, h]; rfl)

lemma input_correspondence {j} {x : S.ballData.Label A j} (h : F.slots=[⟨a, A, j, x⟩]) :
    CorrespondingSlot f ⟨pullBall f a, A, j, x⟩ ⟨a, A, j, x⟩ :=
  (List.forall₂_cons.mp
    (show List.Forall₂ (CorrespondingSlot f) (BallIsotopy.EnclosingCut.pullSlot f ⟨a, A, j, x⟩::[])
        [⟨a, A, j, x⟩] from by
      convert (corresponds_filling F).slots_match <;> simp [holes_filling, h])).1

lemma avoidsPlane {x : AmbientSpace} (d : HalfSplit F q r l) (i : x ∈ closedDisk 4)
    (s : x ∈ (BallPullback.filling F).sheet.support) : q x ≠ 0 :=
  fun e => disjoint_left.mp d.wall_disjoint
    (show f.chart x ∈ wall f q from ⟨⟨_, i, rfl⟩, (signedHeight_apply i).trans e⟩)
    (((corresponds_filling F).mem_support_iff i).mp s)

lemma left_frame_eq {s : DiskReading.Filling S.ballData L}
    {t : DiskReading.Filling S.ballData (negativeLink q L)}
    (d : HalfSplit F q r l) (p : CorrespondingFilling F s)
      (u : CorrespondingFilling d.negativeFilling t)
    (x) (i : x ∈ closedDisk 4) :
    t.sheet.frame x = if q x < 0 then s.sheet.frame x else 0 := by
  have w : f.chart x ∈ f.chart.target := f.chart.mem_target (f.disk_subset_source i)
  rw [p.pullback_frame x i, u.pullback_frame x i]
  change ((negativeSheet F.sheet f q).frame _).comp _ = _
  rw [frame_negativeSheet _ w, signedHeight_apply i]
  split_ifs <;> rfl

lemma left_frame_extracted {x : AmbientSpace} (d : HalfSplit F q r l) (i : x ∈ closedDisk 4) :
    (BallPullback.filling d.negativeFilling).sheet.frame x = if q x <
      0 then (BallPullback.filling F).sheet.frame x else 0 :=
  left_frame_eq F d (corresponds_filling _) (corresponds_filling _) x i

lemma not_mem_support {x : AmbientSpace} (d : HalfSplit F q r l) (i : x ∈ closedDisk 4)
    (a : 0 ≤ q x) :
    x ∉ (BallPullback.filling d.negativeFilling).sheet.support := by
  rw[← FramedSubmanifold.frame_ne, left_frame_extracted _ d i, ite_eq_right a.not_gt]
  exact not_not_intro rfl

lemma unary_oneSide {j} {x : S.ballData.Label A j} (h : F.slots=[⟨a, A, j, x⟩])
    (d : HalfSplit F q [⟨a, A, j, x⟩] []) :
    Axioms.OnOneSide q ((unary F j x h).ball 0) := by
  have m : a.body ⊆ negativeHalf f q := by simpa using d.negative_subset
  have k := input_correspondence F h
  intro u e
  change u ∈ (pullBall f a).body at e
  have i : u ∈ closedDisk 4 := Metric.ball_subset_closedBall (k.insideDisk e)
  exact signedHeight_apply i (q := q) (f := f) ▸ (m (k.image_body ▸ mem_image_of_mem _ e)).2

lemma oppositeSide {j} {x : S.ballData.Label A j} (h : F.slots=[⟨a, A, j, x⟩])
    (d : HalfSplit F q [⟨a, A, j, x⟩] []) :
    OppositeSide q (unary F j x h) (nullary d.neg.negativeFilling rfl) := by
  refine ⟨fun _ i _ => left_frame_extracted _ d.neg i, disjoint_left.mpr (fun {u} e => ?_)⟩
  let s := unary F j x h
  let i := (s.ball 0).inside_sub e
  exact not_mem_support F d.neg (Metric.ball_subset_closedBall (s.interior 0 i))
    (by rw [neg_apply]; exact neg_nonneg.mpr (unary_oneSide F h d u i).le)

variable {F}

/-- Shape for sweep formula, at zero label to avoid choice. -/
def unaryOfCut (v : SubballCut F r [] a A) :=
  unary (v.collapse ..) (0 : Bidegree) 0 rfl

lemma unaryOfCut_eq (v : SubballCut F r [] a A) (j) (x) :
    unary (v.collapse j x) j x rfl = unaryOfCut v (a := a) := by
  have aux : ∀ {n : ℕ} {l : Fin n → FramedLink} {d e : BallDiagram l L},
      d.ball = e.ball → d.surface = e.surface → d = e := by
        rintro _ _ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h e
        cases h
        cases e
        rfl
  apply aux
  · rfl
  exact BallLawsUpTo.pullback_sheet_congr (v.sheet_collapse_congr _ _ rfl)

lemma unaryOfCut_frame (v : SubballCut F r [] a A)
    {x : AmbientSpace} (i : x ∈ closedDisk 4) (e : x ∉ (pullBall f a).inside) :
    (unaryOfCut v).surface.frame x = (BallPullback.filling F).sheet.frame x := by
  let P := v.collapse (0 : Bidegree) 0
  have p : f.chart x ∉ a.inside := mt ((input_correspondence P rfl).mem_inside_iff i).mpr e
  change (BallPullback.filling P).sheet.frame x = _
  rw [(corresponds_filling P).pullback_frame x i, (corresponds_filling F).pullback_frame x i]
  exact congrArg (fun v => v.comp (f.chart.tangent x)) (v.frame_collapse_outside _ _ p).self_of_nhds

lemma unaryOfCut_bothSides (v : SubballCut F r [] a A)
    (u : Aligned q a f) : OnBothSides q ((unaryOfCut v).ball 0) := by
  let k := input_correspondence (v.collapse 0 0) rfl
  intro x i
  have z := u (a.chart x) ⟨x, i, rfl⟩
  rw [signedHeight_apply i, signedHeight_apply i] at z
  change (_ ↔ q ((pullBall f a).chart x) < 0) ∧ (_ ↔ 0 < q ((pullBall f a).chart x))
  rw [← (k.chart_germ x i).self_of_nhds, Function.comp_apply] at z
  have e : (pullBall f a).chart x ∈ closedDisk 4 :=
    Metric.ball_subset_closedBall (k.insideDisk ⟨_, i, rfl⟩)
  simpa only [signedHeight_apply e, neg_apply, neg_lt_zero] using z

lemma splits_input (d : HalfSplit F q r l) (v : SubballCut F (r++l) [] a A) (u : Aligned q a f) :
    AvoidsEquator q A :=
  avoidsEquator_of_disjoint F.sheet a v.matches_link (d.wall_disjoint.mono_left
      (u.wall_subset (v.ball_subset.trans f.inside_sub)))

variable {l' : List (SeparatingCut.Slot S)}

lemma unaryOfCut_side (d : HalfSplit F q r l) (v : SubballCut F l' [] a A)
    (w : SubballCut d.negativeFilling r [] a (negativeLink q A)) :
    SideRestriction q (unaryOfCut v) (unaryOfCut w) := by
  intro x i h
  rw [unaryOfCut_frame w i (h 0), unaryOfCut_frame v i (h 0)]
  exact left_frame_extracted F d i

lemma unaryOfCut_avoidsPlane (d : HalfSplit F q r l) (v : SubballCut F l' [] a A) :
    AvoidsPlane q (unaryOfCut v) := by
  intro x i p t
  apply avoidsPlane F d i
  rwa [← FramedSubmanifold.frame_ne, ← unaryOfCut_frame v i (p 0), FramedSubmanifold.frame_ne]

end LowArity

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open SeparatingCut ArityExtension

namespace Axioms.LowArityOperations
variable {V : GradedSpaces} (m : LowArityOperations V)

def onCut (w : Ambient) : Ambient := {w with ballData := m.unaryData, reparam_id := m.unary_reparam_id}

def splitProduct (w) : KunnethProduct (m.onCut w) where
  product := m.product
  graded h n := m.graded h n
  graded_comm h n := fun hx hy => m.graded_swap h n (j := (_, hy.choose)) (i := (_, hx.choose))
    hx.choose_spec hy.choose_spec
  interchange h s a b := fun x _ _ w hx hy =>
    m.interchange h s a b (i := (_, hx.choose)) (j := (_, hy.choose)) x w
      hx.choose_spec hy.choose_spec

theorem bounded_onCut (w) : BallLawsUpTo (m.onCut w).ballData 1 := m.bounded

variable {m} {w : Ambient}

open LowArity ArityExtension.BallPullback BallIsotopy.EnclosingCut
variable {f a : AmbientBall (m.onCut w)} {R L : FramedLink}
  {r l : List (SeparatingCut.Slot (m.onCut w))}
         {F : BallFilling f R}

lemma nullary_onCut (h : F.slots=[]) :
    (m.bounded_onCut w).truncatedEvaluation.eval F = m.nullaryValue (nullary F h) := by
  rw [show (m.bounded_onCut w).truncatedEvaluation.eval F = (BallPullback.filling F).evaluation from
    (m.bounded_onCut w).eval_eq _ (corresponds_filling F) (by rw [(corresponds_filling F).slots_match.length_eq,h]; simp)]
  exact m.evaluation_nil (BallPullback.filling F) _

lemma unary_onCut (j) (x : (m.onCut w).ballData.Label L j) (h : F.slots=[⟨a, L, j, x⟩]) :
    (m.bounded_onCut w).truncatedEvaluation.eval F = m.unaryMap (unary F j x h)
      (includeLabel (m.onCut w).ballData _ _ x) := by
  rw [show (m.bounded_onCut w).truncatedEvaluation.eval F = (BallPullback.filling F).evaluation from
    (m.bounded_onCut w).eval_eq _ (corresponds_filling F) (by rw [(corresponds_filling F).slots_match.length_eq,h]; rfl)]
  exact m.evaluation_singleton (BallPullback.filling F) (t := BallIsotopy.EnclosingCut.pullSlot f
      ⟨a, L, j, x⟩) _

lemma sweep_onCut (v : SubballCut F r [] a L) :
    (m.bounded_onCut w).truncatedEvaluation.cutMap v = m.unaryMap (unaryOfCut v) := by
  apply fiber_linearMap_ext
  intro i x
  rw [LinearEvaluation.cutMap_inclusion, unary_onCut i x rfl, unaryOfCut_eq]
  rfl

theorem splitCompatible (m : LowArityOperations V) (w : Ambient) :
    ProductCompatibility (m.bounded_onCut w) (m.splitProduct w) where
  cutMap_product n d v h w s := by
    rw [sweep_onCut v, sweep_onCut w, sweep_onCut s]
    exact m.split_unary _ _ _ _ n d.avoidsEquator (splits_input d v h) (unaryOfCut_avoidsPlane d v)
      (unaryOfCut_bothSides v h)
      (unaryOfCut_side d v w) (unaryOfCut_side d.neg v s) rfl rfl
  unary_product {f R F q r l} p d i := by
    have len : r.length+l.length ≤1 := by simpa [d.slots_perm.length_eq] using i
    rcases nil_or_singleton (show r.length ≤1 by omega) with h | ⟨⟨a,L,j,x⟩,e⟩
    · subst r
      rcases nil_or_singleton (show l.length ≤1 by omega) with h | ⟨⟨a,L,j,x⟩,e⟩
      · subst l
        have h : F.slots=[] := List.perm_nil.mp d.slots_perm
        rw [nullary_onCut h, nullary_onCut (F := d.negativeFilling) rfl,
            nullary_onCut (F := d.neg.negativeFilling) rfl]
        exact m.split_nullary q _ _ _ p d.avoidsEquator
          (fun _ i _ t => avoidsPlane F d i t)
          (fun _ i _ => left_frame_extracted F d i)
          (fun _ i _ => left_frame_extracted F d.neg i)

      subst l
      have h : F.slots=[⟨a, L, j, x⟩] := List.perm_singleton.mp d.slots_perm
      rw [unary_onCut j x h, nullary_onCut (F := d.negativeFilling) rfl,
          unary_onCut (F := d.neg.negativeFilling) j x rfl]
      apply m.split_right q _ _ _ p d.avoidsEquator
        (fun _ i _ t => avoidsPlane F d.neg i t)
        (unary_oneSide _ h d.neg) _
        (fun _ i _ => left_frame_extracted _ d.neg i)
        rfl
      refine ⟨fun _ i _ => Eq.symm (neg_neg q) ▸ left_frame_extracted _ d i, ?_⟩
      apply disjoint_left.mpr
      intro y i
      let s := unary F j x h
      let r := (s.ball 0).inside_sub i
      exact not_mem_support F d (Metric.ball_subset_closedBall (s.interior 0 r))
        (by simpa only [neg_apply, neg_nonpos] using (unary_oneSide F h d.neg y r).le)
    · subst r
      obtain rfl : l = [] := by simpa using len
      have h : F.slots=[⟨a, L, j, x⟩] := List.perm_singleton.mp d.slots_perm
      rw [unary_onCut j x h, unary_onCut (F := d.negativeFilling) j x rfl,
          nullary_onCut (F := d.neg.negativeFilling) rfl]
      exact m.split_left q _ _ _ p d.avoidsEquator
        (fun _ i _ t => avoidsPlane F d i t)
        (unary_oneSide F h d)
        (fun _ i _ => left_frame_extracted F d i)
        (oppositeSide F h d) rfl _

end Axioms.LowArityOperations

end

end OAI.Geometry.Skein.BallOperations
