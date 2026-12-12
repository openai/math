import OAI.Geometry.Skein.SignedDisk.MovieMap.FieldLift
import OAI.Geometry.Skein.SignedDisk.MovieMap.Gluing

/-!
Transverse isotopies compose, reverse and restrict to subintervals by smooth changes of time.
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

def TransverseSlices (s : ConormalField (ℝ × E)) : Prop :=
  ∀ t, TransverseSlice s t

@[ext] structure Isotopy (X Y : Tangle A B) extends Movie X Y where
  transverseSlices : TransverseSlices field

variable {X Y Z : Tangle A B}

def Isotopy.step (m : Isotopy X Y) (t : ℝ) : Tangle A B :=
  m.cut t (m.transverseSlices t)

lemma Isotopy.start (m : Isotopy X Y) : m.step (-1) = X := Tangle.ext m.bottom

lemma Isotopy.finish (m : Isotopy X Y) : m.step 1 = Y := Tangle.ext m.top_eq

lemma TransverseSlices.mem {s : ConormalField (ℝ × E)} (h : TransverseSlices s) {t p} :
    (t, p) ∈ support s ↔ p ∈ support (restrict s t) := (h t).mem

lemma TransverseSlices.unique {s w : ConormalField (ℝ × E)} (h : TransverseSlices s)
    (g : TransverseSlices w)
    (r : RegularField s) (l : RegularField w) (e : ∀ t, restrict s t = restrict w t) : s = w := by
  have M : support s = support w := by
    ext ⟨t, p⟩; rw [h.mem, g.mem, e]
  funext ⟨t, p⟩
  by_cases a : (t, p) ∈ support s
  · have b := l.normal (M ▸ a : (t, p) ∈ support w)
    rw [← M] at b
    exact (r.normal a).unique b a (L := .inr ℝ ℝ E) (h t p a) rfl (congrFun (e t).symm p)
  rw [off_support.mp a]; rw [M] at a; exact (off_support.mp a).symm

namespace Isotopy

lemma unique {m n : Isotopy X Y} (h : ∀ t, m.step t = n.step t) : m = n :=
  Isotopy.ext (m.transverseSlices.unique n.transverseSlices m.regularFamily n.regularFamily
      (fun t => congrArg Tangle.field (h t)))

abbrev plot {X Y : J → Tangle A B} (m : ∀ i, Isotopy (X i) (Y i)) :=
  Movie.IsFamily (fun i => (m i).toMovie)

lemma step_plot {X Y : J → Tangle A B} {m : ∀ i, Isotopy (X i) (Y i)} (h : plot m)
    {t : J → ℝ} (d : ContDiff ℝ ∞ t) : Tangle.IsFamily (fun i => (m i).step (t i)) :=
  (Movie.IsFamily.movieFamily h).cut d (fun i => (m i).transverseSlices _)

lemma steps (m : Isotopy X Y) : Tangle.IsFamily m.step :=
  step_plot (m := fun _ => m) (m.toMovie.plot_const) contDiff_id

lemma pause (m : Isotopy X Y) : Still m.step :=
  fun b => (m.movieFamily.productEnds.rays b).mono fun _ a => Tangle.ext (a 0).eq

def trace {p : ℝ → Tangle A B} (h : Tangle.IsFamily p) (k : Still p)
    (x : p (-1) = X) (y : p 1 = Y) : Isotopy X Y where
  field := liftField (fun t => (p t).field)
  movieFamily := (h.tangleFamily.comp (f := @Prod.snd ℝ ℝ) contDiff_snd).lift
    fun b => (k b).mono fun _ a _ => congrArg Tangle.field a
  west := by
    unfold left; change PreservesOrder (restrict _ (endpt false)) A; rw [h.tangleFamily.side_of_lift]
    exact liftField.via (h.tangleFamily.edge false).regularFamily (fun t => (p t).west)
  east := by
    unfold right; change PreservesOrder (restrict _ (endpt true)) B; rw [h.tangleFamily.side_of_lift]
    exact liftField.via (h.tangleFamily.edge true).regularFamily (fun t => (p t).east)
  bottom := (liftField.slice h.tangleFamily.regularFamily _).trans (congrArg _ x)
  top_eq := (liftField.slice h.tangleFamily.regularFamily _).trans (congrArg _ y)
  transverseSlices := liftField.transverseSlice h.tangleFamily.regularFamily

lemma step_trace {p : ℝ → Tangle A B} (h : Tangle.IsFamily p) (k : Still p)
    (x : p (-1) = X) (y : p 1 = Y) (t) :
    (trace h k x y).step t = p t := Tangle.ext (liftField.slice h.tangleFamily.regularFamily t)

lemma via_steps {X Y : J → Tangle A B} {m : ∀ i, Isotopy (X i) (Y i)}
    {p : J × ℝ → Tangle A B} (h : Tangle.IsFamily p) (k : Pause p)
    (e : ∀ i t, (m i).step t = p (i, t)) : plot m := by
  have q : (fun i => (m i).field) = (fun i => liftField (fun t => (p (i, t)).field)) := by
    funext i
    have r := h.tangleFamily.regularFamily.line i
    refine (m i).transverseSlices.unique (liftField.transverseSlice r)
      (m i).regularFamily r.lift_one ?_
    intro t; rw [liftField.slice r]; exact congrArg Tangle.field (e i t)
  unfold plot Movie.IsFamily; rw [q]
  exact h.tangleFamily.lift fun b => (k b).mono fun _ a i => congrArg Tangle.field (a i)

lemma side_w (m : Isotopy X Y) : m.leftEdge = liftField (fun t => (m.step t).leftEnd) :=
  TransverseSlices.unique m.west.transverseSlice (liftField.transverseSlice
      (m.steps.tangleFamily.edge false).regularFamily)
    ((m.movieFamily.transpose.edge false).regularFamily.point 0)
    (m.steps.tangleFamily.edge false).regularFamily.lift_one
    (fun t => (liftField.slice (m.steps.tangleFamily.edge false).regularFamily t).symm)

lemma side_e (m : Isotopy X Y) : m.rightEdge = liftField (fun t => (m.step t).rightEnd) :=
  TransverseSlices.unique m.east.transverseSlice (liftField.transverseSlice
      (m.steps.tangleFamily.edge true).regularFamily)
    ((m.movieFamily.transpose.edge true).regularFamily.point 0)
    (m.steps.tangleFamily.edge true).regularFamily.lift_one
    (fun t => (liftField.slice (m.steps.tangleFamily.edge true).regularFamily t).symm)

lemma match_side {U W : Tangle B C} {m : Isotopy X Y} {n : Isotopy U W}
    (e : ∀ t, (m.step t).rightEnd = (n.step t).leftEnd) : m.rightEdge = n.leftEdge := by
  rw [m.side_e, n.side_w, funext e]

def retype (m : Isotopy X Y) {U W : Tangle A B} (x : X = U) (y : Y = W) :
    Isotopy U W := ⟨m.toMovie.retype x y, m.transverseSlices⟩

def const (X : Tangle A B) : Isotopy X X :=
  ⟨X.still, fun t => (productRegion_holds X.field t).transverseSlice X.still.regularFamily⟩

lemma step_const (X : Tangle A B) (t) : (const X).step t = X := Tangle.ext rfl

end Isotopy

lemma TransverseSlices.send {s : ConormalField (ℝ × E)} (h : TransverseSlices s) (a : Scale) :
    TransverseSlices (a.send s) := by
  intro t p m; rw [a.restrict_send]
  exact h _ p (a.support_send.mp m)

lemma TransverseSlices.join {s t : ConormalField (ℝ × E)} (h : TransverseSlices s)
    (g : TransverseSlices t)
    (k : Mate s t) (a : AdjacentIntervals) : TransverseSlices (a.join s t) := by
  intro x p m
  rcases k.either a x with d|d <;>
    rw [mem_support, d] at m <;> unfold restrict <;> rw [d]
  · exact h.send _ x p m
  · exact g.send _ x p m

lemma TransverseSlices.add {s t : ConormalField (ℝ × E)} (h : TransverseSlices s)
    (g : TransverseSlices t)
    (d : Apart s t) : TransverseSlices (s+t) := by
  intro x p m
  rcases Apart.add_sub m with l|r
  · unfold restrict; rw [d.fst l]; exact h x p l
  · unfold restrict; rw [d.snd r]; exact g x p r

lemma TransverseSlices.fit {s : ConormalField SpaceTime} (h : TransverseSlices s) (a : Scale) :
    TransverseSlices (transpose (a.send (transpose s))) := by
  intro t p m
  have k := support_transpose.mp (a.support_send.mp (support_transpose.mp m))
  rw [a.sweep_send, transpose_transpose]
  exact (h t (a.arg p) k).comp a.inverseDerivative_onto

lemma transverseSlices_at_of {s u : ConormalField (ℝ × E)} (h : TransverseSlices s) {t p}
    (e : u (t, p) = s (t, p)) (m : (t, p) ∈ support u) : Surjective (restrict u t p) := by
  unfold restrict; rw [e]; exact h t p (by rw [mem_support, ← e]; exact m)

lemma TransverseSlices.stack {s t : ConormalField SpaceTime} (h : TransverseSlices s)
    (g : TransverseSlices t)
    (k : Mate (transpose s) (transpose t)) (a : AdjacentIntervals) :
    TransverseSlices (transpose (a.join (transpose s) (transpose t))) := by
  rintro x ⟨y, p⟩ m
  rcases k.either a y with e|e
  · exact transverseSlices_at_of (h.fit a.left.toScale) (congrArg (· ∘L swapTimeSpace) (e (x, p))) m
  · exact transverseSlices_at_of (g.fit a.right.toScale) (congrArg (· ∘L swapTimeSpace) (e (x, p)))
      m

namespace Isotopy

def cat (m : Isotopy X Y) (n : Isotopy Y Z) (a : AdjacentIntervals) : Isotopy X Z :=
  ⟨m.toMovie.cat n.toMovie a, m.transverseSlices.join n.transverseSlices (m.mate n.toMovie) _⟩

def stack {U W : Tangle B C} (m : Isotopy X Y) (n : Isotopy U W)
    (k : m.rightEdge = n.leftEdge) (a : AdjacentIntervals) :
    Isotopy (X.stack U (m.match_bot n.toMovie k) a) (Y.stack W (m.match_top n.toMovie k) a) :=
  ⟨m.toMovie.stack n.toMovie k a, m.transverseSlices.stack n.transverseSlices
      (m.side_mate n.toMovie k) _⟩

def fit (m : Isotopy X Y) (a : Subinterval) : Isotopy (X.fit a) (Y.fit a) :=
  ⟨m.toMovie.fit a, m.transverseSlices.fit _⟩

def pair {A' B' : OrientedBoundary} {U W : Tangle A' B'} (m : Isotopy X Y) (n : Isotopy U W)
    (d : m.lower n.toMovie) : Isotopy (X.pair U d.bot) (Y.pair W d.top) :=
  ⟨m.toMovie.pair n.toMovie d, m.transverseSlices.add n.transverseSlices d.apart⟩

end Isotopy

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Linear interpolation sitting through ends. -/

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

def weight (t : ℝ) := Real.smoothTransition (t + 1/2)

lemma weight_smooth : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma weight_mem (t) : weight t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma weight_ends (b : Bool) : ∀ᶠ t in endFilter b, weight t = if b then 1 else 0 := by
  refine eventually_orderedSlices.mpr ⟨1/2, by norm_num, fun t h => ?_⟩
  cases b
  · change 1/2 < -1*t at h; exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · change 1/2 < 1*t at h; exact Real.smoothTransition.one_of_one_le (by linarith)

def mix (x y : E) (t : ℝ) : E := (1 - weight t) • x + weight t • y

lemma mix_left (x y : E) : mix x y (-1) = x := by
  have k : weight (-1) = 0 := orderedSlices_here (weight_ends false)
  simp [mix, k]

lemma mix_right (x y : E) : mix x y 1 = y := by
  have k : weight 1 = 1 := orderedSlices_here (weight_ends true)
  simp [mix, k]

lemma mix_self (x : E) (t) : mix x x t = x := by
  rw [mix, ← add_smul, sub_add_cancel, one_smul]

lemma smooth_mix {x y : J → E} {t : J → ℝ}
    (h : ContDiff ℝ ∞ x) (g : ContDiff ℝ ∞ y) (d : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun i => mix (x i) (y i) (t i)) :=
  ((contDiff_const.sub (weight_smooth.comp d)).smul h).add ((weight_smooth.comp d).smul g)

lemma mix_smooth (x y : E) : ContDiff ℝ ∞ (mix x y) :=
  smooth_mix contDiff_const contDiff_const contDiff_id

lemma mix_orderedSlices (b) : ∀ᶠ t in endFilter b, ∀ x y : E, mix x y t = mix x y (endpt b) := by
  filter_upwards [weight_ends b] with t h x y
  simp only [mix, h, orderedSlices_here (weight_ends b)]

lemma mix_mono {x x' y y' : ℝ} (h : x ≤ x') (k : y ≤ y') (t) :
    mix x y t ≤ mix x' y' t :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (weight_mem t).2))
    (mul_le_mul_of_nonneg_left k (weight_mem t).1)

lemma mix_min (x y t : ℝ) : min x y ≤ mix x y t :=
  (mix_self _ t).ge.trans (mix_mono (min_le_left x y) (min_le_right x y) t)

namespace Scale

def blend (a b : Scale) (t : ℝ) : Scale :=
  ⟨mix a.radius b.radius t, mix a.center b.center t, (lt_min a.pos b.pos).trans_le (mix_min ..)⟩

lemma blend_left (a b : Scale) : a.blend b (-1) = a := Scale.ext (mix_left ..) (mix_left ..)

lemma blend_right (a b : Scale) : a.blend b 1 = b := Scale.ext (mix_right ..) (mix_right ..)

lemma blend_at (a b : Scale) (t x) :
    (a.blend b t).atX x = mix (a.atX x) (b.atX x) t := by
  simp only [blend, atX, mix, smul_eq_mul]
  ring

lemma blend_smooth (a b : Scale) : smooth (a.blend b) :=
  ⟨mix_smooth .., mix_smooth ..⟩

end Scale

namespace Subinterval

def blend (a b : Subinterval) (t : ℝ) : Subinterval :=
  ⟨a.toScale.blend b.toScale t,
   by
    rw [Scale.lo, Scale.blend_at]
    exact (mix_self _ t).ge.trans (mix_mono a.floor b.floor t),
   by
    rw [Scale.hi, Scale.blend_at]
    exact (mix_mono a.ceil b.ceil t).trans (mix_self _ t).le⟩

lemma via {a b : Subinterval} (e : a.toScale = b.toScale) : a = b := by
  cases a; cases b; cases e; rfl

lemma blend_left (a b : Subinterval) : a.blend b (-1) = a := via (Scale.blend_left ..)

lemma blend_right (a b : Subinterval) : a.blend b 1 = b := via (Scale.blend_right ..)

lemma blend_plot (a b : Subinterval) : plot (a.blend b) :=
  ⟨Scale.blend_smooth .., _, lt_min a.pos b.pos, fun t => mix_min _ _ t⟩

end Subinterval

namespace AdjacentIntervals

def blend (a b : AdjacentIntervals) (t : ℝ) : AdjacentIntervals :=
  ⟨a.left.blend b.left t, a.right.blend b.right t,
    by
      dsimp only [Subinterval.blend]
      rw [Scale.hi, Scale.lo, Scale.blend_at, Scale.blend_at]
      exact mix_mono a.gap b.gap t⟩

lemma blend_left (a b : AdjacentIntervals) : a.blend b (-1) = a :=
  AdjacentIntervals.ext (Subinterval.blend_left ..) (Subinterval.blend_left ..)

lemma blend_right (a b : AdjacentIntervals) : a.blend b 1 = b :=
  AdjacentIntervals.ext (Subinterval.blend_right ..) (Subinterval.blend_right ..)

lemma blend_plot (a b : AdjacentIntervals) : plot (a.blend b) :=
  ⟨Subinterval.blend_plot .., Subinterval.blend_plot ..⟩

end AdjacentIntervals

namespace Tangle.IsFamily

variable {U : J → Tangle A B}

def segmentIsotopy (h : Tangle.IsFamily U) (x y : J) : Isotopy (U x) (U y) :=
  Isotopy.trace (h.comp (mix_smooth x y))
    (fun b => (mix_orderedSlices b).mono fun _ e => congrArg U (e x y))
    (congrArg U (mix_left ..)) (congrArg U (mix_right ..))

lemma step_segmentIsotopy (h : Tangle.IsFamily U) (x y : J) (t) :
    (h.segmentIsotopy x y).step t = U (mix x y t) := Isotopy.step_trace ..

lemma segmentIsotopy_self (h : Tangle.IsFamily U) (x : J) : h.segmentIsotopy x x = Isotopy.const _ :=
  Isotopy.unique fun t => by rw [step_segmentIsotopy,mix_self,Isotopy.step_const]

lemma plot_segmentIsotopy (h : Tangle.IsFamily U) {x y : K → J}
    (u : ContDiff ℝ ∞ x) (v : ContDiff ℝ ∞ y) :
    Isotopy.plot (fun i => h.segmentIsotopy (x i) (y i)) :=
  Isotopy.via_steps (h.comp (smooth_mix (u.comp contDiff_fst) (v.comp contDiff_fst)
    contDiff_snd)) (fun b => (mix_orderedSlices b).mono fun _ e i => congrArg U (e (x i) (y i)))
    (fun _ _ => h.step_segmentIsotopy ..)

end Tangle.IsFamily

namespace Isotopy

variable {X Y : Tangle A B}

def part (m : Isotopy X Y) (a b : ℝ) : Isotopy (m.step a) (m.step b) :=
  m.steps.segmentIsotopy a b

def rev (m : Isotopy X Y) : Isotopy Y X :=
  (m.part 1 (-1)).retype m.finish m.start

end Isotopy

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Composition up to picture isotopy rel t ends. -/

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

namespace AdjacentIntervals

structure Aligned (inner outer outer' inner' : AdjacentIntervals) : Prop where
  first : outer.left.comp inner.left = outer'.left
  middle : outer.left.comp inner.right = outer'.right.comp inner'.left
  last : outer.right = outer'.right.comp inner'.right

theorem Aligned.eq {a b c d : AdjacentIntervals} (e : Aligned a b c d)
    {s t : ConormalField (ℝ × E)} (m : Mate s t) (u) :
    b.join (a.join s t) u = c.join s (d.join t u) := by
  rw [join, m.top]; unfold join
  simp only [Scale.send_add, Scale.send_sub, Scale.send_productRegion, Scale.send_send]
  rcases e with ⟨f, g, h⟩
  have F := congrArg Subinterval.toScale f
  have G := congrArg Subinterval.toScale g
  have H := congrArg Subinterval.toScale h
  dsimp only [Subinterval.comp] at F G H
  rw [F, G, H]
  abel

def earlier : AdjacentIntervals := juxtaposed (-1/3) (by norm_num) (by norm_num)

def later : AdjacentIntervals := juxtaposed (1/3) (by norm_num) (by norm_num)

theorem thirds : Aligned mid later earlier mid := by
  constructor <;> ext <;>
    norm_num [mid, later, earlier, juxtaposed, Subinterval.span, Scale.span, Subinterval.comp, Scale.comp, Scale.atX]

end AdjacentIntervals

variable {X Y Z W : Tangle A B}

/-- Isotopy rel t ends. -/
inductive Deform : Movie X Y → Movie X Y → Prop
  | path {p : ℝ → Movie X Y} (h : Movie.IsFamily p) (u v : ℝ) : Deform (p u) (p v)
  | trans {m n o} : Deform m n → Deform n o → Deform m o

namespace Deform

lemma refl (m : Movie X Y) : Deform m m := .path m.plot_const 0 0

lemma of_eq {m n : Movie X Y} (e : m = n) : Deform m n := e ▸ refl m

lemma symm {m n : Movie X Y} (h : Deform m n) : Deform n m := by
  induction h with
  | path k u v => exact .path k v u
  | trans _ _ p q => exact .trans q p

lemma plot {p : J → Movie X Y} (h : Movie.IsFamily p) (u v : J) : Deform (p u) (p v) := by
  have d := path (h.comp (mix_smooth u v)) (-1) 1
  rwa [mix_left, mix_right] at d

lemma cat_const_right {m m' : Movie X Y} (h : Deform m m') (n : Movie Y Z) (a : AdjacentIntervals) :
    Deform (m.cat n a) (m'.cat n a) := by
  induction h with
  | path k u v => exact .path (k.cat n.plot_const a.plot_const) u v
  | trans _ _ p q => exact .trans p q

lemma cat_const_left (m : Movie X Y) {n n' : Movie Y Z} (h : Deform n n') (a : AdjacentIntervals) :
    Deform (m.cat n a) (m.cat n' a) := by
  induction h with
  | path k u v => exact .path (m.plot_const.cat k a.plot_const) u v
  | trans _ _ p q => exact .trans p q

lemma adjacentIntervals (m : Movie X Y) (n : Movie Y Z) (a b : AdjacentIntervals) :
    Deform (m.cat n a) (m.cat n b) := by
  have d := path (m.plot_const.cat n.plot_const (a.blend_plot b)) (-1) 1
  rwa [AdjacentIntervals.blend_left, AdjacentIntervals.blend_right] at d

lemma cat {m m' : Movie X Y} {n n' : Movie Y Z} (h : Deform m m') (k : Deform n n')
    (a b : AdjacentIntervals) : Deform (m.cat n a) (m'.cat n' b) :=
  .trans (h.cat_const_right n a) (.trans (k.cat_const_left m' a) (.adjacentIntervals ..))

lemma assoc (m : Movie X Y) (n : Movie Y Z) (o : Movie Z W) (a b c d : AdjacentIntervals) :
    Deform ((m.cat n a).cat o b) (m.cat (n.cat o d) c) :=
  .trans (.cat (.adjacentIntervals _ _ _ .mid) (.refl _) _ .later)
    (.trans (.of_eq (show _ = m.cat (n.cat o .mid) .earlier from
      Movie.ext (AdjacentIntervals.thirds.eq (m.mate n) o.field))) (.cat (.refl _) (.adjacentIntervals ..) _ _))

lemma time (m : Movie X Y) (a : Subinterval) : Deform (m.time a) m := by
  have d := path (m.plot_const.time (a.blend_plot .one)) (-1) 1
  rwa [Subinterval.blend_left, Subinterval.blend_right, m.time_one] at d

lemma unit_l (m : Movie X Y) (a : AdjacentIntervals) : Deform (X.still.cat m a) m :=
  .trans (.of_eq (n := m.time a.right) (Movie.ext (a.join_productRegion_l X.field m.field)))
    (.time m a.right)

lemma unit_r (m : Movie X Y) (a : AdjacentIntervals) : Deform (m.cat Y.still a) m := by
  refine .trans (.of_eq (Movie.ext ?_)) (.time m a.left)
  change a.join m.field (productRegion Y.field) = _
  rw [← m.top_eq]
  exact a.join_productRegion_r m.field

lemma square {U V : J → Tangle A B} {m : ∀ i, Movie (U i) (V i)}
    (h : Movie.IsFamily m) (u v : J) (a b : AdjacentIntervals) :
    Deform ((h.bot.segmentIsotopy u v).toMovie.cat (m v) a)
      ((m u).cat (h.top.segmentIsotopy u v).toMovie b) := by
  let p (i : J) := (h.bot.segmentIsotopy u i).toMovie.cat ((m i).cat (h.top.segmentIsotopy i v).toMovie b) a
  have d : Movie.IsFamily p :=
    Movie.IsFamily.cat (h.bot.plot_segmentIsotopy contDiff_const contDiff_id)
      (h.cat (h.top.plot_segmentIsotopy contDiff_id contDiff_const) b.plot_const)
      a.plot_const
  refine .trans ?_ (.trans (plot d v u) ?_)
  · dsimp only [p]; rw [h.top.segmentIsotopy_self]; exact .symm
      ((unit_r (m v) b).cat_const_left _ _)
  · dsimp only [p]; rw [h.bot.segmentIsotopy_self]; exact unit_l _ _

lemma deform_cat_segmentIsotopy {U : J → Tangle A B} (h : Tangle.IsFamily U) (x y z : J) (a : AdjacentIntervals) :
    Deform ((h.segmentIsotopy x y).toMovie.cat (h.segmentIsotopy y z).toMovie a) (h.segmentIsotopy x z).toMovie := by
  let p (i : J) := (h.segmentIsotopy x i).toMovie.cat (h.segmentIsotopy i z).toMovie a
  have d : Movie.IsFamily p :=
    Movie.IsFamily.cat (h.plot_segmentIsotopy contDiff_const contDiff_id)
      (h.plot_segmentIsotopy contDiff_id contDiff_const) a.plot_const
  refine .trans (plot d y z) ?_
  dsimp only [p]; rw [h.segmentIsotopy_self]; exact unit_r _ _

lemma retype {m n : Movie X Y} (h : Deform m n)
    (x : X = Z) (y : Y = W) : Deform (m.retype x y) (n.retype x y) := by
  subst Z; subst W; exact h

lemma via_trace (m n : Isotopy X Y) {q : J × ℝ → Tangle A B}
    (h : Tangle.IsFamily q) (k : Pause q) (x : ∀ i, q (i, -1) = X) (y : ∀ i, q (i, 1) = Y)
    (u v : J) (s : ∀ t, m.step t = q (u, t)) (e : ∀ t, n.step t = q (v, t)) :
    Deform m.toMovie n.toMovie := by
  let p (i : J) : Isotopy X Y :=
    Isotopy.trace (h.comp (contDiff_const.prodMk contDiff_id))
      (fun b => (k b).mono fun _ a => a i) (x i) (y i)
  have r (i t) : (p i).step t = q (i, t) := Isotopy.step_trace ..
  rw [show m = p u from Isotopy.unique fun t => (s t).trans (r u t).symm,
    show n = p v from Isotopy.unique fun t => (e t).trans (r v t).symm]
  exact plot (Isotopy.via_steps h k r) u v

lemma full (m : Isotopy X Y) :
    Deform m.toMovie ((m.part (-1) 1).retype m.start m.finish).toMovie := by
  let r (z : ℝ × ℝ) := mix z.2 (mix (-1 : ℝ) 1 z.2) z.1
  have d : ContDiff ℝ ∞ r := smooth_mix contDiff_snd
    ((mix_smooth ..).comp contDiff_snd) contDiff_fst
  have fixed (b i) : r (i, endpt b) = endpt b := by
    cases b <;> simp only [r, endpt, Bool.false_eq_true, ite_false, ite_true]
    · rw [mix_left, mix_self]
    · rw [mix_right, mix_self]
  refine via_trace m _ (m.steps.comp d) ?_ (fun i =>
    (congrArg m.step (fixed false i)).trans m.start)
    (fun i => (congrArg m.step (fixed true i)).trans m.finish)
    (-1) 1 (fun _ => (congrArg m.step (mix_left ..)).symm)
    (fun t => (m.steps.step_segmentIsotopy (-1) 1 t).trans
      (congrArg m.step (mix_right ..)).symm)
  intro b
  obtain ⟨c, w, k⟩ := eventually_orderedSlices.mp (m.pause b)
  have s : ∀ᶠ t in endFilter b, mix (-1 : ℝ) 1 t = endpt b := by
    filter_upwards [mix_orderedSlices b (E := ℝ)] with t e
    rw [e]
    cases b
    · exact mix_left ..
    · exact mix_right ..
  have l : ∀ᶠ t in endFilter b, c < endpt b * t :=
    eventually_orderedSlices.mpr ⟨c, w, fun _ h => h⟩
  filter_upwards [s, l] with t e g i
  rw [fixed]
  apply k
  simp only [r, e]
  cases b
  · change c < -1 * t at g
    have a := (mix_mono (le_max_left t (-1)) (le_max_right t (-1)) i).trans (mix_self _ _).le
    change c < -1 * mix t (-1) i
    linarith [max_lt (show t < -c by linarith) (show (-1 : ℝ) < -c by linarith)]
  · change c < 1 * t at g
    simpa [endpt] using (lt_min (show c < t by linarith) w).trans_le (mix_min t 1 i)

lemma cancel_r (m : Isotopy X Y) (a : AdjacentIntervals) :
    Deform (m.toMovie.cat m.rev.toMovie a) X.still := by
  have d := deform_cat_segmentIsotopy m.steps (-1) 1 (-1) a
  rw [m.steps.segmentIsotopy_self] at d
  refine .trans ((full m).cat_const_right _ _) (.trans (d.retype m.start m.start) ?_)
  apply of_eq; apply Movie.ext
  exact congrArg (fun z => productRegion z.field) m.start

lemma cancel_l (m : Isotopy X Y) (a : AdjacentIntervals) :
    Deform (m.rev.toMovie.cat m.toMovie a) Y.still := by
  have d := deform_cat_segmentIsotopy m.steps 1 (-1) 1 a
  rw [m.steps.segmentIsotopy_self] at d
  refine .trans ((full m).cat_const_left _ _) (.trans (d.retype m.finish m.finish) ?_)
  apply of_eq; apply Movie.ext
  exact congrArg (fun z => productRegion z.field) m.finish

end Deform

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
