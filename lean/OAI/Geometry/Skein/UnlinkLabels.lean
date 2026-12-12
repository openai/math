import OAI.Geometry.Skein.UnlinkDisks

/-!
A split product of two disk labels gives the two-component unlink. The two dot operators act on
their respective factors.
-/

namespace OAI.Geometry.Skein.Unlink.PairedDisks
open HalfBall

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut RadialCoordinates
open Sector Sector.Meridian
noncomputable section

open Sector.Meridian.Arc Sector.Meridian.Transport DiskLabels.SphereCharts DiskLabels.Puncture
  DiskLabels.Restriction DiskLabels.Substitution DiskLabels.Compression DiskLabels.UnknotLabels
variable {A : AxisChart.OrthogonalMap} {R : ℝ} {e : OppositeFramings.outRadius < R}
  {V : DiskCharts A e}
variable {u : InnerBalls V} {H : BallOperations} {t : DiskReading.Filling H (rimLink A e)}
  {i j : ℤ × ℤ} {x : H.Label DiskLabels.unknot i} {y : H.Label DiskLabels.unknot j}

structure Separated (u : InnerBalls V) (t : DiskReading.Filling H (rimLink A e)) : Prop where
  holes_covered : holeBodies t.holes ⊆ (u true).port.inside ∪ (u false).port.inside
  agrees_outside x (p : x ∉ (u true).port.inside) (s : x ∉ (u false).port.inside) : t.sheet.frame =ᶠ[𝓝 x] (surface V).frame

namespace Separated
variable (g : Separated u t)
include g
lemma hole_in_one_ball {p : DiskReading.Slot H} (s : p ∈ t.holes) :
    p.port.body ⊆ (u true).port.inside ∨ p.port.body ⊆ (u false).port.inside := by
 have i : p.port.body ⊆ _ := (subset_holeBodies s).trans g.holes_covered
 have j : IsPreconnected p.port.body :=
   ((convex_closedBall (0 : AmbientSpace) 1).isPreconnected.image p.port.chart
       (p.port.chart.continuousOn.mono p.port.disk_subset_source))
 by_contra r; push Not at r; obtain ⟨a, b⟩ := r
 obtain ⟨x, m, t⟩ := not_subset.mp a; obtain ⟨y, h, k⟩ := not_subset.mp b
 obtain ⟨z, v, l, r⟩ :=
   j _ _ (u true).port.inside_open (u false).port.inside_open i ⟨_, h, (i h).resolve_right k⟩
     ⟨_, m, (i m).resolve_left t⟩
 exact disjoint_left.mp (disjoint_balls u true) ((u true).port.inside_sub l)
   ((u false).port.inside_sub r)

private lemma exists_partition :
    ∃ l r : List (DiskReading.Slot H), t.holes.Perm (l++r) ∧ holeBodies l ⊆ (u true).port.inside ∧
      holeBodies r ⊆ (u false).port.inside := by
 classical
 have w :
     ∀ (w : List (DiskReading.Slot H)), (∀ x ∈ w, x ∈ t.holes) → ∃ l r : List (DiskReading.Slot H),
       w.Perm (l++r) ∧ holeBodies l ⊆ (u true).port.inside ∧ holeBodies r ⊆
       (u false).port.inside := by
   intro w; induction w with
   | nil => intro v; exact ⟨[],[],.nil,by simp [holeBodies],by simp [holeBodies]⟩
   | cons x w ih =>
     intro v; obtain ⟨l,r,k,a,b⟩:= ih (fun _ p=> v _ (List.mem_cons_of_mem _ p)); obtain s|s:= g.hole_in_one_ball (v x List.mem_cons_self)
     · exact ⟨x::l, r, List.Perm.cons x k, show holeBodies ([x]++l) ⊆ _ from (by rw [holeBodies_append, holeBodies_singleton]; exact union_subset s a), b⟩
     exact ⟨l, x::r, (List.Perm.cons x k).trans List.perm_middle.symm, a, show holeBodies ([x]++r) ⊆ _ from (by rw [holeBodies_append, holeBodies_singleton]; exact union_subset s b)⟩
 exact w t.holes fun _ i => i

private lemma agrees_on_rim (b : Bool) :
    ∀ x ∈ (u b).port.boundary, t.sheet.frame=ᶠ[𝓝 x] (DiskLabels.unknot.cone.pushforward
        (u b).port.chart).frame := by
 intro x i
 have k := ((u b).framedBall).frame_eq_cone x i
 have a : x ∉ (u b).port.inside := disjoint_right.mp (u b).port.inside_disj_boundary i
 have d : x ∉ (u (!b)).port.inside :=
   mt (fun p => (u (!b)).port.inside_sub p) (disjoint_left.mp (disjoint_balls u b)
       ((u b).port.boundary_sub i))
 refine EventuallyEq.trans ?_ k; cases b
 · exact g.agrees_outside x d a
 exact g.agrees_outside x a d

lemma exists_doubleInsertion (s : EvaluationLaws H) :
    ∃ c : ℂ, ∃ i j : Skein.Bidegree, ∃ x : H.Label DiskLabels.unknot i, ∃ y :
      H.Label DiskLabels.unknot j, t.evaluation = c • (doubleInsertion u x y).evaluation := by
 obtain ⟨l, r, k, v, b⟩ := g.exists_partition
 let P : DiskReading.Filling H (rimLink A e) := t.perm _ k
 let B := (u true).port; let C := (u false).port
 have d0 : Disjoint B.body C.body := disjoint_balls u true
 have d : Within B DiskLabels.unknot l r P :=
   ⟨(u true).framedBall.body_subset, .refl _, v, d0.mono_right (b.trans C.inside_sub),
       g.agrees_on_rim true⟩
 have j : Within C DiskLabels.unknot r l P :=
   ⟨(u false).framedBall.body_subset, List.perm_append_comm, b
  , d0.symm.mono_right (v.trans B.inside_sub), g.agrees_on_rim false⟩
 let F := doubleInsertion u d.restrictedDiagram.label j.restrictedDiagram.label
 let i := d.restrictedDiagram.toIndexed.children B
 obtain ⟨G, h⟩ :=
   exists_expansion B F d.restrictedDiagram [] [j.restrictedDiagram.toIndexed.parent C] rfl
 have p : Filling.Substitution G P := {
   L := DiskLabels.unknot
   u := j.restrictedDiagram.toIndexed
   t := C
   l := i
   r := []
   first:=h.child_holes
   second:=by rw [List.append_nil]; exact List.rel_append d.children_match j.children_match
   unchange := fun x k => by
      by_cases p : x ∈ B.inside
      · exact ((h.frame_inside _ (B.inside_sub p)).trans (d.frame_eq_near _
              (B.inside_sub p))).self_of_nhds
      have w := g.agrees_outside x p k
      exact ( (h.frame_outside x p).trans ((frame_doubleInsertion u k p d.restrictedDiagram.label
              j.restrictedDiagram.label).trans w.symm)).self_of_nhds
   within := fun x k => (j.frame_eq_near _ (C.inside_sub k)).self_of_nhds }
 obtain ⟨c, a⟩ := SignedPerm.of_perm DiskReading.Slot.h k
 exact ⟨c, _, _, _, _, (show t.evaluation = c • P.evaluation from s.exchange a rfl)|>.trans
     (congrArg (c • ·) ((s.substitute p).symm.trans (h.evaluation_eq s).symm))⟩

end Separated

open BallSplitting

lemma pierces (A : AxisChart.OrthogonalMap) (e : OppositeFramings.outRadius < R) :
    LinkAvoidsHyperplane (L := rimLink A e) (signedHeight A) := by
 constructor
 · intro h; have v := signedHeight_pos A true (1 : Circle); rw [h, zero_apply, mul_zero] at v; exact lt_irrefl _ v
 rw [Set.disjoint_left]; intro x p v
 rw [rimLink, (tiltedAxis A).support_corePair] at p
 have a (b : Bool) (z:Circle) : (tiltedAxis A).corePoint b z ≠ x := fun t=> by have h:=signedHeight_pos A b z; rw [t,show signedHeight A x=0 from v,mul_zero] at h; exact lt_irrefl _ h
 rcases p with ⟨z,m⟩|⟨z,m⟩; exacts [a _ z m,a _ z m]

private def occupied (t : DiskReading.Filling H (rimLink A e)) := t.body∪ holeBodies t.holes

private lemma occupied_subset {t : DiskReading.IndexedFilling H (rimLink A e)}
    (p : FillingAvoidsHyperplane H (signedHeight A) t) :
    occupied t.list ⊆ halfSpace A true ∪ halfSpace A false := by
 have i :
     ∀ x ∈ (t.ball.surface.support∪ t.ball.ballUnion), x ∈ DiskLabels.unitBall→ x ∈
       halfSpace A true∪ halfSpace A false :=
   fun x i h => by
   have j : signedHeight A x ≠ 0 := fun g => Set.disjoint_left.mp p ⟨h, g⟩ i
   rcases lt_or_gt_of_ne j with a|a
   · exact Or.inr (by rw [mem_halfSpace]; simp [side]; linarith)
   exact Or.inl (by rw [mem_halfSpace]; simp [side]; exact a)
 rintro x (h|k)
 · exact i x (Or.inl h.1.1) h.2
 have z : x ∈ t.ball.ballUnion := by
    obtain ⟨b, w, m⟩ := mem_iUnion₂.mp k
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp w; exact mem_iUnion.mpr ⟨_, m⟩
 exact i x (Or.inr z) (Metric.ball_subset_closedBall (bodies_subset_disk t.list k))

private lemma isCompact_occupied (t : DiskReading.Filling H (rimLink A e)) :
    IsCompact (occupied t) := by
 refine t.body_compact.union ?_; have i : holeBodies t.holes ⊆ (closedDisk 4) := (bodies_subset_disk t).trans Metric.ball_subset_closedBall
 exact (isCompact_closedBall (0 : AmbientSpace) 1).of_isClosed_subset (isClosed_holeBodies _) i

lemma mem_occupied (x : AmbientSpace) (p : x ∈ DiskLabels.unitBall) (s : x ∈ t.sheet.support) :
    x ∈ occupied t := by
 by_cases h : x ∈ slotInteriors t.holes; exacts [Or.inr (interiors_subset_bodies _ h), Or.inl ⟨⟨s, h⟩, p⟩]

private lemma agrees_near_rim (t : DiskReading.Filling H (rimLink A e)) (V : DiskCharts A e) :
    ∃ w < 1, ∀ x, w < ‖x‖→ t.sheet.frame=ᶠ[𝓝 x] (surface V).frame := by

 let W := _root_.interior {x | t.sheet.frame x=(surface V).frame x}
 have k : Wᶜ ⊆ disk 4 := by
   intro x v; by_contra m
   exact v (mem_interior_iff_mem_nhds.mpr ((t.valid.outerCollar x m).trans
         ((emptyDiagram V H).valid.outerCollar _ m).symm))
 have i :=
   (isCompact_closedBall (0 : AmbientSpace) 1).of_isClosed_subset
     (show IsClosed (Wᶜ : Set AmbientSpace) from isOpen_interior.isClosed_compl)
     (k.trans Metric.ball_subset_closedBall)
 suffices s : ∃ w < 1, Wᶜ ⊆ Metric.closedBall 0 w by
   obtain ⟨w, j, b⟩ := s; refine ⟨w, j, fun x p => ?_⟩
   by_contra r; have m : x ∉ W := mt mem_interior_iff_mem_nhds.mp r
   exact ne_of_gt p (le_antisymm (mem_closedBall_zero_iff.mp (b m)) p.le)
 rcases (Wᶜ:Set AmbientSpace).eq_empty_or_nonempty with h|u
 · use 0, zero_lt_one; rw [h]; exact empty_subset _
 obtain ⟨x, p, r⟩ := i.exists_isMaxOn u continuous_norm.continuousOn
 exact ⟨_, mem_ball_zero_iff.mp (k p), fun _ v => mem_closedBall_zero_iff.mpr (r v)⟩

private lemma compact_in_halfSpace (A : AxisChart.OrthogonalMap) (P : Set AmbientSpace)
    (p : IsCompact P) (u : P ⊆ halfSpace A true ∪ halfSpace A false) (b : Bool) :
    IsCompact (P∩halfSpace A b) := by
 rw [show P∩ halfSpace A b = P\ halfSpace A (!b) from ?_]; exact p.inter_right (isOpen_halfSpace A (!b)).isClosed_compl
 ext x; apply and_congr_right; intro h
 have a : x ∈ halfSpace A b ∪ halfSpace A (!b) := by
   cases b; rw [union_comm]; exact u h
   exact u h
 exact ⟨fun i => Set.disjoint_left.mp (opposite A b) i, a.resolve_right⟩

private lemma exists_compact_cover (V : DiskCharts A e) {t : DiskReading.IndexedFilling H
      (rimLink A e)} (p : FillingAvoidsHyperplane H (signedHeight A) t) :
    ∃ K : Bool→Set AmbientSpace, (∀ b, IsCompact (K b) ∧ K b ⊆ halfBall A b) ∧ ∀ (u : InnerBalls V),
      (∀ b, K b ⊆ (u b).port.inside)→ Separated u t.list := by
 obtain ⟨w, k, r⟩ := agrees_near_rim t.list V
 have a := occupied_subset p
 let F := occupied t.list; let B := (surface V).support∩ DiskLabels.unitBall; let C := Metric.closedBall (0 : AmbientSpace) w
 let W := holeBodies t.list.holes∪ (F∪B) ∩ C
 have t0 : B ⊆ halfSpace A true∪ halfSpace A false := inter_subset_left.trans (support_subset V)
 have j : W ⊆ halfSpace A true∪ halfSpace A false :=
   union_subset ((show _ ⊆ F from subset_union_right).trans a) (inter_subset_left.trans
       (union_subset a t0))
 have d : W ⊆ disk 4 :=
   union_subset (bodies_subset_disk t.list) (inter_subset_right.trans
       (Metric.closedBall_subset_ball k))
 have v : IsCompact W :=
   ((isCompact_occupied t.list).of_isClosed_subset (isClosed_holeBodies _) subset_union_right).union
     (((isCompact_occupied t.list).union (compact_surface V)).inter_right
       Metric.isClosed_closedBall)
 let K := fun b : Bool => W ∩ halfSpace A b
 refine ⟨K, fun b => ⟨compact_in_halfSpace A W v j b, inter_subset_inter_left (halfSpace A b) d⟩,
     fun u s => ?_⟩
 let O := (u true).port.inside ∪(u false).port.inside
 have o : W ⊆ O := fun x h => (j h).imp (fun p => s true ⟨h, p⟩) (fun p => s false ⟨h, p⟩)
 constructor
 · exact subset_union_left.trans o
 intro x p h
 have m : x ∉ W := fun v => (o v).elim p h
 -- Off W, frames may agree even if support nonzero. split around C.
 filter_upwards [v.isClosed.isOpen_compl.mem_nhds m] with y v
 by_cases q : y ∈ C; swap
 · exact (r _ (lt_of_not_ge (mt (fun g => mem_closedBall_zero_iff.mpr g) q))).self_of_nhds
 have i : y ∈ disk 4 := Metric.closedBall_subset_ball k q
 rw [t.list.sheet.frame_zero_off_support y (fun h => v
       (Or.inr ⟨Or.inl (mem_occupied y (Metric.ball_subset_closedBall i) h), q⟩)),
     (surface V).frame_zero_off_support y (fun h => v
       (Or.inr ⟨Or.inr ⟨h, Metric.ball_subset_closedBall i⟩, q⟩))]

lemma exists_separating_balls (V : DiskCharts A e)
    (T : Finset (DiskReading.IndexedFilling H (rimLink A e)))
    (s : ∀ t ∈ T, FillingAvoidsHyperplane H (signedHeight A) t) :
    ∃ u : InnerBalls V, ∀ t ∈ T, Separated u t.list := by
 choose K j w using fun (t : T) => exists_compact_cover V (s t t.prop)
 let G := fun b : Bool => ⋃ t : T, K t b
 choose u d using fun b => InnerBall.exists_covering V b (G b) (isCompact_iUnion (fun t : T => (j t b).1)) (iUnion_subset fun t : T => (j t b).2)
 exact ⟨u, fun t i => w ⟨t, i⟩ u fun b => (subset_iUnion (fun t : T => K t b) ⟨t, i⟩).trans (d b)⟩

end

end OAI.Geometry.Skein.Unlink.PairedDisks

/-! ## Compute the physical `SlideLaws` of these two test circles together -/

namespace OAI.Geometry.Skein.Unlink

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix DirectSum
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading Khovanov SeparatingCut RadialCoordinates
open Sector Sector.Meridian
noncomputable section

open Sector.Meridian.Arc Sector.Meridian.Transport DiskLabels.SphereCharts
  Sector.Meridian.Transport.CorePair DiskLabels.Puncture DiskLabels.Compression
  DiskLabels.UnknotLabels HalfBall PairedDisks
open BallSplitting
namespace MatrixBasis
variable {A : AxisChart.OrthogonalMap} {R : ℝ} {e : OppositeFramings.outRadius < R}
  {V : DiskCharts A e}
section span
variable (V) {H : BallOperations} [FiniteDimensional ℂ (Fiber H (rimLink A e))]
  (s : SplitFillingsSpan H)
include s
lemma exists_finite_spanning_set :
    ∃ L : Finset (DiskReading.IndexedFilling H (rimLink A e)), ∃ u : InnerBalls V,
      (∀ x ∈ L, Separated u x.list) ∧
    Submodule.span ℂ ( ( Filling.evaluation ∘ IndexedFilling.list) ''
        (↑L : Set (DiskReading.IndexedFilling H (rimLink A e))))=⊤ := by
 classical
 let F := (rimLink A e)
 let S:= {x| ∃ D: DiskReading.IndexedFilling H (rimLink A e), BallSplitting.FillingAvoidsHyperplane H (signedHeight A) D ∧ x=D.list.evaluation}
 have k : Submodule.span ℂ S=⊤:= eq_top_iff.mpr (fun x _ => s _ F (pierces A e) x)
 obtain ⟨w, p, h⟩ :=
   (Submodule.fg_span_iff_fg_span_finset_subset S).1 (show (Submodule.span ℂ S).FG from k.symm ▸
       Module.Finite.fg_top)
 choose f a b using fun t : w => (p t.prop)
 let L := Finset.univ.image f
 have m {x} (i:x∈L) : FillingAvoidsHyperplane H (signedHeight A) x:= by obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp i; exact a x
 obtain ⟨u, v⟩ := exists_separating_balls V L (fun _ i => m i)
 exact ⟨L, u, v, eq_top_iff.mpr (le_trans (k.symm.trans h).le
       (Submodule.span_mono fun x i => ⟨f ⟨x, i⟩, Finset.mem_image.mpr
         ⟨_, Finset.mem_univ (⟨x, i⟩ : w), rfl⟩, (b ⟨x, i⟩).symm⟩))⟩

end span
variable (u : InnerBalls V) (F : DiagramChoice) (G : F.BallOperations)

local notation "T" => MatTwo
variable (p : EvaluationLaws (labelSystem F G))
local notation "Δ" => dotLabel F G
local notation "Λ" => unitLabel F G
abbrev UnlinkFiber (F : DiagramChoice) (G : F.BallOperations) (A : AxisChart.OrthogonalMap)
    (e : OppositeFramings.outRadius < R) :=
  Fiber (labelSystem F G) (rimLink A e)

include p
private lemma evaluation_smul_left {i j} (c : ℂ) (x : (labelSystem F G).Label DiskLabels.unknot i)
    (y : (labelSystem F G).Label DiskLabels.unknot j) :
    (doubleInsertion u (c • x) y).evaluation = c • (doubleInsertion u x y).evaluation := by
 have t :
     (doubleInsertion u (c • x + (0 : ℂ) • x) y).evaluation =
       c • (doubleInsertion u x y).evaluation + (0 : ℂ) • (doubleInsertion u x y).evaluation :=
   p.linear (c := c) (d := 0) (f := doubleInsertion u (c • x+(0 : ℂ) • x) y)
     (g := doubleInsertion u x y) (t := doubleInsertion u x y) {
    l := []
    r := (singleInsertion u y).holes
    port := (u true).port
    L := DiskLabels.unknot
    j := i
    x := x
    y := x
    fg := rfl
    fk := rfl
    first:=rfl
    second := rfl
    third := rfl }
 simpa only [zero_smul, add_zero] using t

private lemma evaluation_smul_right {i j} (c : ℂ) (x : (labelSystem F G).Label DiskLabels.unknot i)
    (y : (labelSystem F G).Label DiskLabels.unknot j) :
    (doubleInsertion u x (c • y)).evaluation = c • (doubleInsertion u x y).evaluation := by
 have t :
     (doubleInsertion u x (c • y + (0 : ℂ) • y)).evaluation =
       c • (doubleInsertion u x y).evaluation + (0 : ℂ) • (doubleInsertion u x y).evaluation :=
   p.linear (c := c) (d := 0) (f := doubleInsertion u x (c • y+(0 : ℂ) • y))
     (g := doubleInsertion u x y) (t := doubleInsertion u x y) {
    l := [⟨(u true).port, DiskLabels.unknot, _, x⟩]
    r := []
    port := (u false).port
    L := DiskLabels.unknot
    j := j
    x := y
    y := y
    fg := rfl
    fk := rfl
    first:=rfl
    second := rfl
    third := rfl }
 simpa using t

lemma evaluation_zero_left i {j} (y : (labelSystem F G).Label DiskLabels.unknot j) :
    (doubleInsertion u (0 : (labelSystem F G).Label DiskLabels.unknot i) y).evaluation = 0 := by
 simpa using evaluation_smul_left u F G p 0 (0 : (labelSystem F G).Label DiskLabels.unknot i) y

lemma evaluation_zero_right {i} j (x : (labelSystem F G).Label DiskLabels.unknot i) :
    (doubleInsertion u x (0 : (labelSystem F G).Label DiskLabels.unknot j)).evaluation = 0 := by
 simpa using evaluation_smul_right u F G p 0 x (0 : (labelSystem F G).Label DiskLabels.unknot j)
omit p
private abbrev matrixBasis : Module.Basis (Fin 2 × Fin 2) ℂ T := Matrix.stdBasis ..

lemma matrixBasis_apply (x : Fin 2 × Fin 2) : matrixBasis x = Matrix.single x.1 x.2 1 :=
  Matrix.stdBasis_eq_single ..

def basisLabels (x y : Fin 2) : UnlinkFiber F G A e :=
  !![(doubleInsertion u Λ Δ).evaluation, (doubleInsertion u Λ Λ).evaluation; (doubleInsertion u Δ
        Δ).evaluation, (doubleInsertion u Δ Λ).evaluation] x y

def matrixMap : T→ₗ[ℂ] UnlinkFiber F G A e := matrixBasis.constr ℂ (uncurry (basisLabels u F G))

lemma matrixMap_basis (v : Fin 2 × Fin 2) :
    matrixMap u F G (matrixBasis v) = basisLabels u F G v.1 v.2 :=
  Module.Basis.constr_basis ..
include p
lemma evaluation_mem_range {i j} (x : (labelSystem F G).Label DiskLabels.unknot i)
    (y : (labelSystem F G).Label DiskLabels.unknot j) :
    (doubleInsertion u x y).evaluation ∈ LinearMap.range (matrixMap u F G) := by
 let r := LinearMap.range (matrixMap u F G)
 have s (x y : Fin 2) : basisLabels u F G x y ∈ r :=
   ⟨matrixBasis (x, y), matrixMap_basis u F G (x, y)⟩
 have v (i) (x : (labelSystem F G).Label DiskLabels.unknot i)
     (p0 : (doubleInsertion u x (unitLabel F G)).evaluation ∈ r)
     (p1 : (doubleInsertion u x (dotLabel F G)).evaluation ∈ r) :
     (doubleInsertion u x y).evaluation ∈ r := by
   by_cases g : j = (0, 1)
   · subst j; obtain ⟨c, l⟩ := exists_dotLabel_multiple F G y; rw [l, evaluation_smul_right _ _ _ p]; exact r.smul_mem _ p1
   by_cases k : j = (0, -1)
   · subst j; obtain ⟨c, l⟩ := exists_unitLabel_multiple F G p y; rw [l, evaluation_smul_right _ _ _ p]; exact r.smul_mem _ p0
   have := subsingleton_of_grade_ne F G g k; rw [Subsingleton.elim y 0, evaluation_zero_right u F G p]; exact r.zero_mem
 by_cases g : i = (0, 1)
 · subst i; obtain ⟨c, rfl⟩ := exists_dotLabel_multiple F G x; rw [evaluation_smul_left u F G p]; exact r.smul_mem _ (v _ _ (s 1 1) (s 1 0))
 by_cases k : i = (0, -1)
 · subst i; obtain ⟨c, rfl⟩ := exists_unitLabel_multiple F G p x; rw [evaluation_smul_left u F G p]; exact r.smul_mem _ (v _ _ (s 0 1) (s 0 0))
 have := subsingleton_of_grade_ne F G g k; rw [Subsingleton.elim x 0, evaluation_zero_left u F G p]; exact r.zero_mem
omit p

private def slotRanks (A : AxisChart.OrthogonalMap) (e : OppositeFramings.outRadius < R) :=
  Khovanov.ParallelLink.slots e (tiltedAxis A) (tilted_planar A) F G (fun _ _ => true)

lemma finiteDimensional_fiber (A : AxisChart.OrthogonalMap) (e : OppositeFramings.outRadius < R) :
    FiniteDimensional ℂ (UnlinkFiber F G A e) :=
  Module.Finite.equiv ((slotRanks F G A e).coordinates.symm)

include p
lemma exists_bijective_matrixMap (W : DiskCharts A e) (v : SplitFillingsSpan (labelSystem F G)) :
    ∃ u : InnerBalls W, Bijective (matrixMap u F G) := by
 let := finiteDimensional_fiber F G A e
 obtain ⟨N, u, j, g⟩ := exists_finite_spanning_set W (H := labelSystem F G) v
 let I := matrixMap u F G
 have h : Surjective I := LinearMap.range_eq_top.mp (le_antisymm le_top (by
    rw [← g, Submodule.span_le]; rintro _ ⟨x, k, rfl⟩; obtain ⟨c, r, s, w, l, p'⟩ := (j x k).exists_doubleInsertion p; change x.list.evaluation ∈ _; rw [p']; exact I.range.smul_mem _ (evaluation_mem_range u F G p w l)))
 exact ⟨u, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       ((slotRanks F G A e).coordinates.symm.finrank_eq)).mpr h, h⟩

omit p
variable (h : Bijective (matrixMap u F G))

private lemma evaluation_homogeneous (t : DiskReading.Filling (labelSystem F G) (rimLink A e))
    (j : Skein.Bidegree) (p : t.degree = j) :
    t.evaluation ∈ LinearMap.range (includeLabel (labelSystem F G) (rimLink A e) j) :=
  p ▸ LinearMap.mem_range_self (includeLabel _ _ _) t.label

private def baseGrade  := (doubleInsertion u Λ Λ).degree

private def degreeShift (r s : Fin 2) : Bidegree := (0, quantumWeight r - quantumWeight s)

private lemma degree_offset {i j v w : Skein.Bidegree}
    (x' : (labelSystem F G).Label DiskLabels.unknot w)
    (y' : (labelSystem F G).Label DiskLabels.unknot v)
    (x : (labelSystem F G).Label DiskLabels.unknot i)
    (y : (labelSystem F G).Label DiskLabels.unknot j) :
    (doubleInsertion u x y).degree + (w+v) = (doubleInsertion u x' y').degree + (i+j) := by
 have a {i j} (x : (labelSystem F G).Label DiskLabels.unknot i)
     (y : (labelSystem F G).Label DiskLabels.unknot j) :
     (doubleInsertion u x y).degree = i + (j + (emptyDiagram V (labelSystem F G)).degree + (0, 1))+
       (0, 1) :=
   (degree_insertLabel (singleInsertion u y) (framedBall_after_insert u y) (F.euler G) x).trans
     (by rw [(show (singleInsertion u y).degree = j+(emptyDiagram V (labelSystem F G)).degree+(0, 1) from (degree_insertLabel (emptyDiagram V (labelSystem F G)) (framedBall_empty u false) (F.euler G) y))])
 rw [a, a]; abel

private lemma basisLabels_homogeneous (i j : Fin 2) :
    basisLabels u F G i j ∈ LinearMap.range (includeLabel (labelSystem F G) _ (baseGrade u F G +
          degreeShift i j + ((0, 2) : Skein.Bidegree))) := by
 let H' := (doubleInsertion u Λ Λ).degree
 have p (x y) (v : (labelSystem F G).Label DiskLabels.unknot x)
     (w : (labelSystem F G).Label DiskLabels.unknot y) :
     (doubleInsertion u v w).evaluation ∈ LinearMap.range (includeLabel (labelSystem F G)
         (rimLink A e) (H' + (x+y)- ((0, -1)+(0, -1)))) := by
   apply evaluation_homogeneous F G
   exact eq_sub_of_add_eq (degree_offset u F G Λ Λ v w)
 have a (x y : Skein.Bidegree) (g : x = y) (z : UnlinkFiber F G A e)
     (h : z ∈ LinearMap.range (includeLabel (labelSystem F G) (rimLink A e) y)) :
     z ∈ LinearMap.range (includeLabel _ _ x) := g.symm ▸ h
 fin_cases i<;> fin_cases j
 · refine a _ _ ?_ _ (p _ _ Λ Δ)
   ext <;> simp [baseGrade, H', degreeShift, quantumWeight]

 · refine a _ _ ?_ _ (p _ _ Λ Λ)
   ext <;> simp [baseGrade, H', degreeShift, quantumWeight]

 · refine a _ _ ?_ _ (p _ _ Δ Δ)
   ext <;> simp [baseGrade, H', degreeShift, quantumWeight]

 refine a _ _ ?_ _ (p _ _ Δ Λ)
 ext <;> simp [baseGrade, H', degreeShift, quantumWeight]

lemma component_eq_zero {k l : Skein.Bidegree} {x : UnlinkFiber F G A e} (v : k ≠ l)
    (u : x ∈ LinearMap.range (includeLabel (labelSystem F G) _ k)) :
    DirectSum.component ℂ Skein.Bidegree ((labelSystem F G).Label _) l x = 0 := by
 obtain ⟨x, rfl⟩ := u; rw [includeLabel, DirectSum.component.of, dite_eq_right v]

private def labelBasis := matrixBasis.map (LinearEquiv.ofBijective (matrixMap u F G) h)

private lemma labelBasis_apply (i j : Fin 2) : labelBasis u F G h (i, j) = basisLabels u F G i j :=
  (matrixBasis.map_apply ..).trans (matrixMap_basis u F G _)

private lemma nonzero_grade (i j : Fin 2) :
    LinearMap.range (includeLabel (labelSystem F G) (rimLink A e) (degreeShift i j)) ≠ ⊥ := by
 intro q
 let z := slotRanks F G A e
 let b' := matrixBasis.map z.coordinates.symm
 have a : b' (i,j)∈LinearMap.range (includeLabel (labelSystem F G) _ (degreeShift i j)) := by unfold b'; rw [Module.Basis.map_apply, matrixBasis_apply]; exact z.homogeneous_units i j
 rw [q] at a
 exact b'.ne_zero (i, j) a
include h
private lemma nonzero_grade_iff (j : Skein.Bidegree) :
    LinearMap.range (includeLabel (labelSystem F G) (rimLink A e) j)≠⊥ ↔ ∃ i k : Fin 2,
      j = baseGrade u F G + degreeShift i k + (0, 2) := by
 let g := includeLabel (labelSystem F G) (rimLink A e) j
 constructor
 · intro l; by_contra n; push Not at n
   let d : UnlinkFiber F G A e→ₗ[ℂ] _ :=
     DirectSum.component ℂ Skein.Bidegree ((labelSystem F G).Label _) j
   have i : d = 0 := by
     apply (labelBasis u F G h).ext; rintro ⟨i, k⟩
     rw [labelBasis_apply]; exact component_eq_zero _ _ (n i k).symm (basisLabels_homogeneous u F G i k)
   refine l (le_antisymm (fun x ⟨y, m⟩ => ?_) bot_le)
   have a : d (g y) = y := DirectSum.component.lof_self ..
   rw [i] at a; exact (show x = 0 from m ▸ (congrArg g a).symm.trans (map_zero g))
 rintro ⟨i, k, rfl⟩ t
 have l := basisLabels_homogeneous u F G i k; rw [t, ← labelBasis_apply u F G h] at l; exact (labelBasis u F G h).ne_zero _ l
-- Use two inequalities.
private lemma baseGrade_eq : baseGrade u F G = ((0, -2) : Skein.Bidegree) := by
 obtain ⟨i, j, k⟩ := (nonzero_grade_iff u F G h (degreeShift 1 0)).1 (nonzero_grade F G _ _)
 obtain ⟨p, r, s⟩ := (nonzero_grade_iff u F G h (degreeShift 0 1)).1 (nonzero_grade F G _ _)
 have a := congrArg Prod.fst k; have b := congrArg Prod.snd k; have c := congrArg Prod.snd s
 have t (i j: Fin 2) : (-2:ℤ) ≤ (degreeShift i j).2 ∧ (degreeShift i j).2≤2:= by fin_cases i<;> fin_cases j<;> decide
 have m: (degreeShift 1 0).2=(2:ℤ):=by decide
 have f:(degreeShift 0 1).2=(-2:ℤ):=by decide
 refine Prod.ext ?_ ?_
 · simpa [degreeShift] using a.symm
 rw [m] at b; rw [f] at c
 simp only [Prod.snd_add] at b c
 change (baseGrade u F G).2 = -2; linarith [(t i j).2, (t p r).1]

lemma matrixMap_single_homogeneous (i j : Fin 2) :
    (matrixMap u F G) (Matrix.single i j 1) ∈ LinearMap.range (includeLabel (labelSystem F G)
        (rimLink A e) (degreeShift i j)) := by
 have t := basisLabels_homogeneous u F G i j; rw [baseGrade_eq u F G h, show (0, -2) + degreeShift i j + (0, 2) = degreeShift i j from ?_] at t
 · rw [show (Matrix.single i j 1 : MatTwo) = matrixBasis (i, j) from (matrixBasis_apply (i, j)).symm, matrixMap_basis]; exact t
 ext <;> simp [degreeShift]

omit h
include p
open DiskLabels.UnknotLabels

private lemma dot_compatible : (mark F G p).SlideLaws := DiskLabels.DotNaturality.dot_compatible ..

private lemma first_dot_dot {j} (x : (labelSystem F G).Label DiskLabels.unknot j) :
    (mark F G p).onTotal _ ((tiltedAxis A).corePoint true 1) (doubleInsertion u Λ x).evaluation =
      (doubleInsertion u Δ x).evaluation := by
  rw [dot_first u Λ x _ (dot_compatible F G p), dot_unit F G p basePoint_mem]

private lemma first_dot_unit {j} (x : (labelSystem F G).Label DiskLabels.unknot j) :
    (mark F G p).onTotal _ ((tiltedAxis A).corePoint true 1) (doubleInsertion u Δ x).evaluation =
      0 := by
  rw [dot_first u Δ x _ (dot_compatible F G p), dot_dot, evaluation_zero_left u F G p]

private lemma second_dot_dot {j} (x : (labelSystem F G).Label DiskLabels.unknot j) :
    (mark F G p).onTotal _ ((tiltedAxis A).corePoint false 1) (doubleInsertion u x Λ).evaluation =
      (doubleInsertion u x Δ).evaluation := by
  rw [dot_second u x Λ _ (dot_compatible F G p), dot_unit F G p basePoint_mem]

private lemma second_dot_unit {j} (x : (labelSystem F G).Label DiskLabels.unknot j) :
    (mark F G p).onTotal _ ((tiltedAxis A).corePoint false 1) (doubleInsertion u x Δ).evaluation =
      0 := by
  rw [dot_second u x Δ _ (dot_compatible F G p), dot_dot, evaluation_zero_right u F G p]

lemma first_dot_mulLeft :
    (mark F G p|>.onTotal _ ((tiltedAxis A).corePoint true 1)).comp (matrixMap u F G) =
      (matrixMap u F G).comp (LinearMap.mulLeft ℂ loweringMatrix) := by
 have d (i : Fin 2) : loweringMatrix * matrixBasis (0, i) = matrixBasis (1, i) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matrixBasis_apply, Matrix.single_apply, Matrix.mul_apply, loweringMatrix, Fin.sum_univ_two]
 have g (i : Fin 2) : loweringMatrix * matrixBasis (1, i) = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matrixBasis_apply, Matrix.single_apply, Matrix.mul_apply, loweringMatrix, Fin.sum_univ_two]
 apply matrixBasis.ext; rintro ⟨i, j⟩; simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, matrixMap_basis]
 fin_cases i
 · change _ = matrixMap u F G (_ * matrixBasis (0, _)); rw [d j, matrixMap_basis]; fin_cases j; exacts [first_dot_dot u F G p Δ, first_dot_dot u F G p Λ]
 change _ = matrixMap u F G (_ * matrixBasis (1, _)); rw [g j, map_zero]; fin_cases j; exacts [first_dot_unit u F G p Δ, first_dot_unit u F G p Λ]

lemma second_dot_mulRight :
    (mark F G p|>.onTotal _ ((tiltedAxis A).corePoint false 1)).comp (matrixMap u F G) =
      (matrixMap u F G).comp (LinearMap.mulRight ℂ loweringMatrix) := by
 have d (i : Fin 2) : matrixBasis (i, 1) * loweringMatrix = matrixBasis (i, 0) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matrixBasis_apply, Matrix.single_apply, Matrix.mul_apply, loweringMatrix, Fin.sum_univ_two]
 have g (i : Fin 2) : matrixBasis (i, 0)* loweringMatrix = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matrixBasis_apply, Matrix.single_apply, Matrix.mul_apply, loweringMatrix, Fin.sum_univ_two]
 apply matrixBasis.ext; rintro ⟨i, j⟩; simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, matrixMap_basis]; fin_cases j
 · change _ = matrixMap u F G (matrixBasis (_, 0) * _); rw [g i, map_zero]; fin_cases i; exacts [second_dot_unit u F G p Λ, second_dot_unit u F G p Δ]
 change _ = matrixMap u F G (matrixBasis (_, 1) * _); rw [d i, matrixMap_basis]; fin_cases i; exacts [second_dot_dot u F G p Λ, second_dot_dot u F G p Δ]

include h
lemma nonempty_twoComponentData :
    Nonempty (MatrixModel R e (labelSystem F G) (mark F G p) (tiltedAxis A)) := by
 let v := LinearEquiv.ofBijective (matrixMap u F G) h
 refine ⟨{ coordinates := v.symm, homogeneous_units := matrixMap_single_homogeneous u F G h, left_dot := fun x => ?_, right_dot := fun x => ?_ }⟩
 · obtain ⟨x, rfl⟩ := v.surjective x; apply v.injective; rw [v.apply_symm_apply, v.symm_apply_apply]; exact DFunLike.congr_fun (first_dot_mulLeft u F G p) x
 obtain ⟨x, rfl⟩ := v.surjective x; apply v.injective; rw [v.apply_symm_apply, v.symm_apply_apply]; exact DFunLike.congr_fun (second_dot_mulRight u F G p) x
omit h
lemma nonempty_rankData (W : SplitFillingsSpan (labelSystem F G)) (A : AxisChart.OrthogonalMap)
    (e : OppositeFramings.outRadius < R) :
    Nonempty (CorePair.MatrixModel R e (labelSystem F G) (mark F G p) (tiltedAxis A)) := by
 let V : DiskCharts A e := fun b => Classical.choice (HalfBall.nonempty_diskChart A b e)
 obtain ⟨u, j⟩ := exists_bijective_matrixMap F G p V W; exact nonempty_twoComponentData u F G p j

end MatrixBasis

end

end OAI.Geometry.Skein.Unlink
