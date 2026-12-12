import OAI.Geometry.Skein.SignedDisk.MovieMap.Endpoints

/-!
Movies with fixed ends admit stacking and disjoint placement inside the disk.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

variable {p q r : Boundary} {X Y Z : BasedTangle p q}

lemma Mate.projects {s t : ConormalField (ℝ × E)} (h : Mate s t) (a : AdjacentIntervals) {x u}
    (m : (x, u) ∈ support (a.join s t)) :
    (a.left.read x, u) ∈ support s ∨ (a.right.read x, u) ∈ support t := by
  rw [mem_support] at m
  rcases h.either a x with k | k
  · rw [k] at m; exact .inl ((a.left.support_send (p := (x, u))).mp m)
  · rw [k] at m; exact .inr ((a.right.support_send (p := (x, u))).mp m)

def Boundary.strand (p : Boundary) : BasedTangle p p :=
  ⟨p.ends.strand, rfl, rfl, fun {u} m => without_expected_type p.inDisk
      ((productRegion_holds _ u.1).mem.mp m)⟩

namespace BasedTangle

lemma meets (X : BasedTangle p q) (U : BasedTangle q r) : X.rightEnd = U.leftEnd :=
  X.rhs.trans U.lhs.symm

def fit (X : BasedTangle p q) (a : Subinterval) : BasedTangle p q :=
  ⟨X.toTangle.fit a, (Tangle.fit_w ..).trans X.lhs, (Tangle.fit_e ..).trans X.rhs,
    fun _ m => without_expected_type X.inDisk (a.support_send.mp m)⟩

def stack (X : BasedTangle p q) (U : BasedTangle q r) (a : AdjacentIntervals) : BasedTangle p r :=
  ⟨X.toTangle.stack U.toTangle (X.meets U) a,
    (Tangle.stack_w ..).trans X.lhs, (Tangle.stack_e ..).trans U.rhs,
    fun _ m => (Mate.projects (tangle_mate _ _ (X.meets U)) a m).elim (fun k => without_expected_type X.inDisk k) (fun k => without_expected_type U.inDisk k)⟩

def tangle (X : BasedTangle p q) (a : p.boundary = A) (b : q.boundary = B) : Tangle A B :=
  ⟨X.field, X.tangleFamily, a ▸ X.west, b ▸ X.east⟩

def retype (X : BasedTangle p q) {p' q' : Boundary} (a : p = p') (b : q = q') : BasedTangle p' q' :=
  ⟨X.tangle (congrArg _ a) (congrArg _ b), X.lhs.trans (congrArg Boundary.s a),
    X.rhs.trans (congrArg Boundary.s b), X.inDisk⟩

lemma identityMapL {p' q' : Boundary} {U : BasedTangle p' q'} (e : X.field = U.field) : p = p' :=
  Boundary.ext (X.lhs.symm.trans ((congrArg (restrict · (-1)) e).trans U.lhs))

lemma identityMapR {p' q' : Boundary} {U : BasedTangle p' q'} (e : X.field = U.field) : q = q' :=
  Boundary.ext (X.rhs.symm.trans ((congrArg (restrict · 1) e).trans U.rhs))

def still (X : BasedTangle p q) : BasedMovie X X :=
  ⟨X.toTangle.still, congrArg productRegion X.lhs, congrArg productRegion X.rhs,
   fun {u} m => without_expected_type X.inDisk ((productRegion_holds _ u.1).mem.mp m)⟩

def curve {p q : J → Boundary} (U : ∀ i, BasedTangle (p i) (q i)) :=
  TangleFamily (fun i => (U i).field)

lemma curve_const (X : BasedTangle p q) : curve (fun _ : J => X) :=
  X.plot_const

end BasedTangle

namespace BasedMovie

variable {U W : BasedTangle q r} (m : BasedMovie X Y)

lemma meets (n : BasedMovie U W) : m.rightEdge = n.leftEdge := m.rhs.trans n.lhs.symm

def fit (a : Subinterval) : BasedMovie (X.fit a) (Y.fit a) :=
  ⟨m.toMovie.fit a, (Movie.fit_w ..).trans m.lhs, (Movie.fit_e ..).trans m.rhs,
    fun _ h => without_expected_type m.inDisk (support_transpose.mp (a.support_send.mp (support_transpose.mp h)))⟩

def stack (n : BasedMovie U W) (a : AdjacentIntervals) : BasedMovie (X.stack U a) (Y.stack W a) :=
  ⟨m.toMovie.stack n.toMovie (m.meets n) a,
    (Movie.stack_w ..).trans m.lhs, (Movie.stack_e ..).trans n.rhs, by
      intro u h
      rcases (Movie.side_mate _ _ (m.meets n)).projects a (support_transpose.mp h) with k | k
      · exact without_expected_type m.inDisk (support_transpose.mp k)
      · exact without_expected_type n.inDisk (support_transpose.mp k)⟩

def cat (n : BasedMovie Y Z) (a : AdjacentIntervals) : BasedMovie X Z :=
  ⟨m.toMovie.cat n.toMovie a,
    (congrArg₂ a.join m.lhs n.lhs).trans (a.join_productRegion_l ..),
    (congrArg₂ a.join m.rhs n.rhs).trans (a.join_productRegion_l ..),
    fun _ h => ((m.mate n.toMovie).projects a h).elim (fun k => without_expected_type m.inDisk k) (fun k => without_expected_type n.inDisk k)⟩

def retype {X' Y' : BasedTangle p q} (x : X = X') (y : Y = Y') : BasedMovie X' Y' :=
  ⟨m.toMovie.retype (congrArg _ x) (congrArg _ y), m.lhs, m.rhs, m.inDisk⟩

end BasedMovie

namespace BasedIsotopy

def const (X : BasedTangle p q) : BasedIsotopy X X := ⟨X.still, (Isotopy.const _).transverseSlices⟩

variable (m : BasedIsotopy X Y)

def retype {X' Y' : BasedTangle p q} (x : X = X') (y : Y = Y') : BasedIsotopy X' Y' :=
  ⟨m.toBasedMovie.retype x y, m.transverseSlices⟩

def stack {U W : BasedTangle q r} (n : BasedIsotopy U W) (a : AdjacentIntervals) :
    BasedIsotopy (X.stack U a) (Y.stack W a) :=
  ⟨m.toBasedMovie.stack n.toBasedMovie a, (m.isotopy.stack n.isotopy (m.meets n.toBasedMovie)
        a).transverseSlices⟩

def cat (n : BasedIsotopy Y Z) (a : AdjacentIntervals) : BasedIsotopy X Z :=
  ⟨m.toBasedMovie.cat n.toBasedMovie a, (m.isotopy.cat n.isotopy a).transverseSlices⟩

def step (t : ℝ) : BasedTangle p q :=
  ⟨m.isotopy.step t, congrArg (restrict · t) m.lhs, congrArg (restrict · t) m.rhs,
   fun _ h => without_expected_type m.inDisk (support_restrict h)⟩

lemma start : m.step (-1) = X := BasedTangle.ext m.bottom

lemma finish : m.step 1 = Y := BasedTangle.ext m.top_eq

lemma steps : BasedTangle.plot m.step := m.isotopy.steps

end BasedIsotopy

lemma Ends.lift_const (x : Ends A) :
    liftField (fun _ => x.field) = productRegion x.field := by
  funext z
  exact liftField.holds x.plot_const.regularFamily (x := z.1) (.of_forall fun _ => rfl) z.2

def BasedIsotopy.ofIsotopy (m : Isotopy X.toTangle Y.toTangle) (u : ℝ → BasedTangle p q)
    (h : ∀ t, m.step t = (u t).toTangle) : BasedIsotopy X Y :=
  ⟨⟨m.toMovie,
    m.side_w.trans ((congrArg liftField (funext fun t =>
      (congrArg Tangle.leftEnd (h t)).trans (u t).lhs)).trans p.ends.lift_const),
    m.side_e.trans ((congrArg liftField (funext fun t =>
      (congrArg Tangle.rightEnd (h t)).trans (u t).rhs)).trans q.ends.lift_const),
    by
      rintro ⟨t, z⟩ M
      have k : z ∈ support (m.step t).field := m.transverseSlices.mem.mp M
      rw [h] at k
      exact (u t).inDisk k⟩, m.transverseSlices⟩

def BasedTangle.plot.basedIsotopy {u : J → BasedTangle p q} (h : BasedTangle.plot u) (x y : J) :
    BasedIsotopy (u x) (u y) :=
  BasedIsotopy.ofIsotopy (Tangle.IsFamily.segmentIsotopy h x y) _ (Tangle.IsFamily.step_segmentIsotopy h x y)

def BasedIsotopy.rev (m : BasedIsotopy X Y) : BasedIsotopy Y X :=
  (m.steps.basedIsotopy 1 (-1)).retype m.finish m.start

section

variable {p q r : J → Boundary} {X Y : ∀ i, BasedTangle (p i) (q i)}
  {U W : ∀ i, BasedTangle (q i) (r i)} {m : ∀ i, BasedMovie (X i) (Y i)} {n : ∀ i,
      BasedMovie (U i) (W i)}
  {a : J → Subinterval} {b : J → AdjacentIntervals}

namespace BasedTangle

lemma curve.tangleFamily (h : curve X) : TangleFamily (fun i => (X i).field) := h

lemma curve.stack (h : curve X) (k : curve U) (d : AdjacentIntervals.plot b) :
    curve (fun i => (X i).stack (U i) (b i)) :=
  h.tangleFamily.join k.tangleFamily d fun i => (X i).meets (U i)

lemma curve.lhs (h : curve X) : Boundary.plot p := by
  unfold Boundary.plot
  rw [show (fun i => (p i).s) = _ from (funext fun i => (X i).lhs).symm]
  exact h.tangleFamily.edge false

lemma curve.rhs (h : curve X) : Boundary.plot q := by
  unfold Boundary.plot
  rw [show (fun i => (q i).s) = _ from (funext fun i => (X i).rhs).symm]
  exact h.tangleFamily.edge true

lemma curve.fit (h : curve X) (d : Subinterval.plot a) :
    curve (fun i => (X i).fit (a i)) :=
  h.tangleFamily.send d

end BasedTangle

end

namespace Isotopic

lemma refl (X : BasedTangle p q) : Isotopic X X := ⟨.const X⟩

lemma of_eq (e : X = Y) : Isotopic X Y := e ▸ refl X

lemma symm : Isotopic X Y → Isotopic Y X
  | ⟨m⟩ => ⟨m.rev⟩

lemma trans : Isotopic X Y → Isotopic Y Z → Isotopic X Z
  | ⟨m⟩,⟨n⟩ => ⟨m.cat n .mid⟩

lemma stack {U W : BasedTangle q r} (h : Isotopic X Y) (k : Isotopic U W) (a : AdjacentIntervals) :
    Isotopic (X.stack U a) (Y.stack W a) := by
  rcases h with ⟨m⟩; rcases k with ⟨n⟩; exact ⟨m.stack n a⟩

lemma curve {x : J → BasedTangle p q} (h : BasedTangle.curve x) (i j : J) : Isotopic (x i) (x j) :=
  ⟨BasedTangle.plot.basedIsotopy h i j⟩

end Isotopic

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

variable {p q r : Boundary} {X Y Z : BasedTangle p q}

lemma openDisk_y {u} (h : u ∈ openDisk) : -1 < u.1 ∧ u.1 < 1 := by
  change u.1^2 + u.2^2 < 1 at h
  constructor <;> nlinarith [sq_nonneg u.2]

lemma openDisk_ball : openDisk ⊆ Metric.closedBall 0 1 := by
  intro u h
  change u.1^2 + u.2^2 < 1 at h
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg u.2, sq_nonneg u.1]

lemma openDisk_rad {u v : TransversePlane} {a b : ℝ}
    (h : u ∈ openDisk) (k : v.1^2 + v.2^2 ≤ 1)
    (A : 0 < a) (B : 0 ≤ b) (e : a + b = 1) :
    a • u + b • v ∈ openDisk := by
  change u.1^2 + u.2^2 < 1 at h
  change (a*u.1+b*v.1)^2+(a*u.2+b*v.2)^2 < 1
  obtain rfl : b = 1 - a := by linarith
  nlinarith only [mul_lt_mul_of_pos_left h A, mul_le_mul_of_nonneg_left k B,
    mul_nonneg (mul_nonneg A.le B) (sq_nonneg (u.1-v.1)),
    mul_nonneg (mul_nonneg A.le B) (sq_nonneg (u.2-v.2))]

lemma openDisk_convex : Convex ℝ openDisk := by
  intro u hu v hv a b A B e
  rcases eq_or_lt_of_le A with rfl | A
  · obtain rfl : b = 1 := by linarith
    simpa
  exact openDisk_rad hu (le_of_lt hv) A B e

lemma mix_lt {x y x' y' : ℝ} (h : x < x') (k : y < y') (t) :
    mix x y t < mix x' y' t := by
  unfold mix
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le (weight_mem t).1 with e | e
  · simpa [← e]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr (weight_mem t).2))
    (mul_lt_mul_of_pos_left k e)

namespace DiskPlacement

def one : DiskPlacement :=
  ⟨.one, rfl, fun _ h => by rw [PlanarRescaling.one_at]; exact h⟩

def comp (a b : DiskPlacement) : DiskPlacement :=
  ⟨a.toPlanarRescaling.comp b.toPlanarRescaling, congrArg₂ (·*·) a.scales b.scales,
    fun _ h => PlanarRescaling.comp_at _ _ _ ▸ a.inDisk (b.inDisk h)⟩

def blend (a b : DiskPlacement) (t : ℝ) : DiskPlacement :=
  ⟨a.toPlanarRescaling.blend b.toPlanarRescaling t, congrArg₂ (mix · · t) a.scales b.scales,
   fun _ h => PlanarRescaling.blend_at _ _ _ _ ▸ openDisk_convex (a.inDisk h) (b.inDisk h)
     (sub_nonneg.mpr (weight_mem t).2) (weight_mem t).1 (sub_add_cancel _ _)⟩

lemma via {a b : DiskPlacement} (h : a.toPlanarRescaling = b.toPlanarRescaling) : a = b := by
  cases a; cases b; cases h; rfl

lemma blend_left (a b : DiskPlacement) : a.blend b (-1) = a := via (PlanarRescaling.blend_left ..)

lemma blend_right (a b : DiskPlacement) : a.blend b 1 = b := via (PlanarRescaling.blend_right ..)

abbrev plot (a : J → DiskPlacement) := PlanarRescaling.plot (fun i => (a i).toPlanarRescaling)

lemma blend_plot (a b : DiskPlacement) : plot (a.blend b) := PlanarRescaling.blend_plot ..

end DiskPlacement

private lemma rescale_mem_disk (c r : ℝ) (h : |c|+r ≤ 1) (p : 0 < r) (u : TransversePlane) (m : u ∈ openDisk) :
    (c + r*u.1, 0+r*u.2) ∈ openDisk := by
  have e : c*u.1 ≤ |c| :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨(openDisk_y m).1.le, (openDisk_y m).2.le⟩))
  change u.1^2 + u.2^2 < 1 at m
  change (c+r*u.1)^2+(0+r*u.2)^2 < 1
  nlinarith only [mul_le_mul_of_nonneg_left e p.le, sq_abs c,
    mul_lt_mul_of_pos_left m (sq_pos_of_pos p),
    pow_le_pow_left₀ (add_nonneg (abs_nonneg _) p.le) h 2]

def Subinterval.look (a : Subinterval) : DiskPlacement :=
  ⟨⟨a.toScale, ⟨a.radius, 0, a.pos⟩⟩, rfl, fun _ =>
    rescale_mem_disk a.center a.radius (by
      have l : -1 ≤ a.center+a.radius * -1 := a.floor
      have r : a.center+a.radius * 1 ≤ 1 := a.ceil
      rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith) a.pos _⟩

lemma Subinterval.look_comp (a b : Subinterval) : (a.comp b).look = a.look.comp b.look :=
  DiskPlacement.via (PlanarRescaling.ext rfl (Scale.ext rfl (by
    change 0 = 0 + a.radius*0; simp)))

def AdjacentIntervals.orderedPlacements (a : AdjacentIntervals) : OrderedPlacements :=
  ⟨a.left.look, a.right.look, fun _ h _ k => lt_of_lt_of_le (a.left.mono (openDisk_y h).2)
    (a.gap.trans (a.right.mono.monotone (openDisk_y k).1.le))⟩

namespace OrderedPlacements

def mid := AdjacentIntervals.mid.orderedPlacements

structure Aligned (a b c d : OrderedPlacements) : Prop where
  first : b.low.comp a.low = c.low
  middle : b.low.comp a.high = c.high.comp d.low
  last : b.high = c.high.comp d.high

lemma thirds :
    Aligned mid AdjacentIntervals.later.orderedPlacements
      AdjacentIntervals.earlier.orderedPlacements mid := by
  constructor <;> simp only [AdjacentIntervals.orderedPlacements, mid, ← Subinterval.look_comp]
  · rw [AdjacentIntervals.thirds.first]
  · rw [AdjacentIntervals.thirds.middle]
  · rw [AdjacentIntervals.thirds.last]

def blend (a b : OrderedPlacements) (t : ℝ) : OrderedPlacements :=
  ⟨a.low.blend b.low t, a.high.blend b.high t, fun _ h _ k => by
    simp only [DiskPlacement.blend, PlanarRescaling.blend_at]
    exact mix_lt (a.apart _ h _ k) (b.apart _ h _ k) t⟩

lemma blend_left (a b : OrderedPlacements) : a.blend b (-1) = a :=
  OrderedPlacements.ext (DiskPlacement.blend_left ..) (DiskPlacement.blend_left ..)

lemma blend_right (a b : OrderedPlacements) : a.blend b 1 = b :=
  OrderedPlacements.ext (DiskPlacement.blend_right ..) (DiskPlacement.blend_right ..)

structure plot (a : J → OrderedPlacements) : Prop where
  low : DiskPlacement.plot (fun i => (a i).low)
  high : DiskPlacement.plot (fun i => (a i).high)

lemma blend_plot (a b : OrderedPlacements) : plot (a.blend b) :=
  ⟨DiskPlacement.blend_plot .., DiskPlacement.blend_plot ..⟩

end OrderedPlacements

lemma Blackboard.comp {f : TransversePlane →L[ℝ] TransversePlane} (h : Blackboard f)
    (a : PlanarRescaling) :
    Blackboard (f ∘L a.D) := by
  have e : a.D (0, 1) = a.z.radius • ((0, 1) : TransversePlane) := by
    change (a.y.radius * 0, a.z.radius * 1) = _
    ext <;> simp
  unfold Blackboard
  rw [ContinuousLinearMap.comp_apply, e, map_smul]
  exact ⟨mul_pos a.z.pos h.1, by rw [Prod.smul_snd, h.2, smul_zero]⟩

lemma DiskPlacement.inverse_mem_disk (a : DiskPlacement) {v} (m : a.read v ∈ openDisk) :
    v ∈ openDisk :=
  a.at_read v ▸ a.inDisk m

lemma OrderedPlacements.order (a : OrderedPlacements) {u v} (h : a.low.read u ∈ openDisk)
    (k : a.high.read v ∈ openDisk) :
    u.1 < v.1 := by
  simpa only [PlanarRescaling.at_read] using a.apart _ h _ k

namespace Boundary

def place (p : Boundary) (a : DiskPlacement) : Boundary :=
  ⟨p.boundary, ⟨_, a.boundaryOfType_dot p.ends.edge⟩,
   fun _ m => (p.hasBlackboardEnds _ (a.support_dot.mp m)).comp _,
   fun _ m => a.inverse_mem_disk (p.inDisk (a.support_dot.mp m))⟩

abbrev lower (p q : Boundary) := Below y₀ p.s q.s

lemma separates (p q : Boundary) (a : OrderedPlacements) : (p.place a.low).lower (q.place a.high) :=
  fun _ h _ k => a.order (p.inDisk (a.low.support_dot.mp h)) (q.inDisk (a.high.support_dot.mp k))

def pair (p q : Boundary) (h : p.lower q) : Boundary :=
  ⟨_, ⟨_, p.ends.edge.add q.ends.edge h⟩,
   by
     intro v m
     change Blackboard ((p.s + q.s) v)
     rcases Apart.add_sub m with l|r
     · rw [h.apart.fst l]; exact p.hasBlackboardEnds _ l
     · rw [h.apart.snd r]; exact q.hasBlackboardEnds _ r,
   fun _ m => (Apart.add_sub m).elim (fun l => p.inDisk l) (fun r => q.inDisk r)⟩

def join (p q : Boundary) (a : OrderedPlacements) :=
  pair _ _ (p.separates q a)

lemma row_join (p q : Boundary) (a : OrderedPlacements) : (p.join q a).row = p.row ++ q.row :=
  List.ofFn_fin_append ..

end Boundary

variable {s : Boundary} {U W : BasedTangle r s}

namespace BasedTangle

def place (X : BasedTangle p q) (a : DiskPlacement) : BasedTangle (p.place a) (q.place a) :=
  ⟨X.toTangle.place a.toPlanarRescaling, congrArg a.dot X.lhs, congrArg a.dot X.rhs,
    fun _ m => a.inverse_mem_disk (without_expected_type X.inDisk (a.support_strand.mp m))⟩

abbrev lower (X : BasedTangle p q) (U : BasedTangle r s) := X.toTangle.lower U.toTangle

lemma separates (X : BasedTangle p q) (U : BasedTangle r s) (a : OrderedPlacements) :
    (X.place a.low).lower (U.place a.high) :=
  fun _ h _ k => a.order (without_expected_type X.inDisk (a.low.support_strand.mp h))
    (without_expected_type U.inDisk (a.high.support_strand.mp k))

lemma lower.lhs (h : X.lower U) : p.lower r := by
  change Below _ p.ends.field r.ends.field
  rw [← X.lhs, ← U.lhs]
  exact h.edge _

lemma lower.rhs (h : X.lower U) : q.lower s := by
  change Below _ q.ends.field s.ends.field
  rw [← X.rhs, ← U.rhs]
  exact h.edge _

def pair (X : BasedTangle p q) (U : BasedTangle r s) (h : X.lower U) :
    BasedTangle (p.pair r h.lhs) (q.pair s h.rhs) :=
  ⟨X.toTangle.pair U.toTangle h, congrArg₂ (·+·) X.lhs U.lhs, congrArg₂ (·+·) X.rhs U.rhs,
    fun _ m => (Apart.add_sub m).elim (fun k => X.inDisk k) (fun k => U.inDisk k)⟩

def join (X : BasedTangle p q) (U : BasedTangle r s) (a : OrderedPlacements) :
    BasedTangle (p.join r a) (q.join s a) :=
  pair _ _ (X.separates U a)

end BasedTangle

namespace BasedMovie

variable (m : BasedMovie X Y) (n : BasedMovie U W)

def place (m : BasedMovie X Y) (a : DiskPlacement) : BasedMovie (X.place a) (Y.place a) :=
  ⟨m.toMovie.place a.toPlanarRescaling, congrArg a.strand m.lhs, congrArg a.strand m.rhs,
    fun _ h => a.inverse_mem_disk (without_expected_type m.inDisk (a.support_movieField.mp h))⟩

abbrev lower := m.toMovie.lower n.toMovie

lemma separates (a : OrderedPlacements) : (m.place a.low).lower (n.place a.high) :=
  fun _ h _ k => a.order (without_expected_type m.inDisk (a.low.support_movieField.mp h))
    (without_expected_type n.inDisk (a.high.support_movieField.mp k))

def pair (h : m.lower n) : BasedMovie (X.pair U h.bot) (Y.pair W h.top) :=
  ⟨m.toMovie.pair n.toMovie h, congrArg₂ (·+·) m.lhs n.lhs, congrArg₂ (·+·) m.rhs n.rhs,

    fun _ h => (Apart.add_sub h).elim (fun k => m.inDisk k) (fun k => n.inDisk k)⟩

def join (m : BasedMovie X Y) (n : BasedMovie U W) (a : OrderedPlacements) :
    BasedMovie (X.join U a) (Y.join W a) :=
  pair _ _ (m.separates n a)

end BasedMovie

namespace BasedIsotopy

def place (m : BasedIsotopy X Y) (a : DiskPlacement) : BasedIsotopy (X.place a) (Y.place a) :=
  ⟨m.toBasedMovie.place a, (m.isotopy.place a.toPlanarRescaling).transverseSlices⟩

def pair (m : BasedIsotopy X Y) (n : BasedIsotopy U W) (h : m.lower n.toBasedMovie) :
    BasedIsotopy (X.pair U h.bot) (Y.pair W h.top) :=
  ⟨m.toBasedMovie.pair n.toBasedMovie h, (m.isotopy.pair n.isotopy h).transverseSlices⟩

def join (m : BasedIsotopy X Y) (n : BasedIsotopy U W) (a : OrderedPlacements) :
    BasedIsotopy (X.join U a) (Y.join W a) :=
  (m.place a.low).pair (n.place a.high) (m.separates n.toBasedMovie a)

end BasedIsotopy

lemma Isotopic.join (h : Isotopic X Y) (k : Isotopic U W) (a : OrderedPlacements) :
    Isotopic (X.join U a) (Y.join W a) := by
  obtain ⟨m⟩ := h; obtain ⟨n⟩ := k; exact ⟨m.join n a⟩

variable {p q r s : J → Boundary} {X Y : ∀ i, BasedTangle (p i) (q i)}
  {U W : ∀ i, BasedTangle (r i) (s i)} {a : J → DiskPlacement} {b : J → OrderedPlacements}

namespace BasedTangle

lemma curve.place (h : curve X) (d : DiskPlacement.plot a) : curve (fun i => (X i).place (a i)) :=
  h.tangleFamily.read d.rescalingMap

lemma curve.pair (h : curve X) (k : curve U) (e : ∀ i, (X i).lower (U i)) :
    curve (fun i => (X i).pair (U i) (e i)) :=
  h.tangleFamily.add k.tangleFamily fun i => (e i).apart

lemma curve.join (h : curve X) (k : curve U) (d : OrderedPlacements.plot b) :
    curve (fun i => (X i).join (U i) (b i)) :=
  (h.place d.low).pair (k.place d.high) (fun i => (X i).separates ..)

end BasedTangle

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
