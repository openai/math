module

public import OAI.NumberTheory.BirchSwinnertonDyer.Bus
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology

/-! # Euclidean splitting directions

`Splitter X`: a parallel family of parametrized lines (speed zero allowed).
`Splitter.ofInverse` constructs one from two mutually inverse ray flows.
In a CAT(0) space the squared distance formula `dist_shift_sq` expresses
the Euclidean splitting directly without forming an orthogonal factor.
-/

structure Splitter (X : Type*) [MetricSpace X] where
  shift (t : ℝ) (x : X) : X
  speed : ℝ
  shift_zero (x : X) : shift 0 x = x
  line (x : X) (s t : ℝ) : dist (shift s x) (shift t x) = |s-t| * speed
  short (x y : X) (t : ℝ) : dist (shift t x) (shift t y) ≤ dist x y

attribute [simp] Splitter.shift_zero

namespace Splitter

variable {X : Type*} [MetricSpace X] (S : Splitter X)

def rev : Splitter X where
  shift t := S.shift (-t)
  speed := S.speed
  shift_zero x := by simp
  line x s t := by rw [line, neg_sub_neg, abs_sub_comm]
  short x y t := S.short x y (-t)

@[simp] theorem rev_shift (t : ℝ) : S.rev.shift t = S.shift (-t) := rfl
@[simp] theorem rev_speed : S.rev.speed = S.speed := rfl

theorem dist_shift (x : X) (t : ℝ) : dist x (S.shift t x) = |t| * S.speed := by
  simpa using S.line x 0 t

@[simp] theorem dist_shift_one (x : X) : dist x (S.shift 1 x) = S.speed := by
  simpa using S.dist_shift x 1

def dir : Direction X where
  flow x t := S.shift (max t 0) x
  speed := S.speed
  ray x s t hs ht := by simp only [max_eq_left hs, max_eq_left ht, line]
  start x t ht := by rw [max_eq_right ht, shift_zero]
  short x y t := S.short ..

@[simp] theorem dir_speed : S.dir.speed = S.speed := rfl

theorem dir_flow (x : X) {t : ℝ} (ht : 0 ≤ t) : S.dir.flow x t = S.shift t x :=
  congrArg (fun t => S.shift t x) (max_eq_left ht)

theorem speed_nonneg [Nonempty X] : 0 ≤ S.speed := S.dir.speed_nonneg

def coord (o x : X) : ℝ := -S.dir.bus o x

@[simp] theorem coord_self (x : X) : S.coord x x = 0 := by simp [coord]

theorem ray (x : X) (s : ℝ) : Ray (fun t => S.shift (t+s) x) S.speed := by
  intro t u _ _
  rw [line, add_sub_add_right_eq_sub]

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.splitShift {ι : Type*} {l : Filter ι}
    {f : ι → X} {r : ι → ℝ} {x : X} {t : ℝ}
    (hr : Tendsto r l (𝓝 t)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => S.shift (r i) (f i)) l (𝓝 (S.shift t x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := (hf.dist (tendsto_const_nhds (x:=x))).add ((hr.sub_const t).abs.mul_const S.speed)
  simp only [dist_self, sub_self, abs_zero, zero_mul, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => dist_nonneg) (fun _ =>
      (dist_triangle ..).trans (add_le_add (S.short ..) (S.line ..).le))

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.splitShift {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {r : ι → ℝ} (hr : Continuous r) (hf : Continuous f) :
    Continuous (fun i => S.shift (r i) (f i)) :=
  continuous_iff_continuousAt.mpr fun i => (hr.tendsto i).splitShift S (hf.tendsto i)

section
variable [Busemann X]

private theorem shift_add_pos (s t : ℝ) (hs : 0 ≤ s) (x : X) :
    S.shift (s+t) x = S.shift s (S.shift t x) := by
  rw [← S.dir_flow _ hs]
  refine (S.ray x t).unique (S.dir.ray _) (by simp)
    (C:= |t| * S.speed + dist x (S.shift t x)) ?_ hs
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  rw [S.dir_flow _ hu]
  refine (dist_triangle ..).trans (add_le_add ?_ (S.short ..))
  rw [line, add_sub_cancel_left]

theorem shift_add (s t : ℝ) (x : X) : S.shift (s+t) x = S.shift s (S.shift t x) := by
  rcases le_total 0 s with h|h
  · exact S.shift_add_pos s t h x
  simpa only [rev_shift, ← neg_add, neg_neg] using
    S.rev.shift_add_pos (-s) (-t) (neg_nonneg.mpr h) x

@[simp] theorem shift_neg_shift (t : ℝ) (x : X) : S.shift (-t) (S.shift t x) = x := by
  rw [← shift_add, neg_add_cancel, shift_zero]

@[simp] theorem shift_shift_neg (t : ℝ) (x : X) : S.shift t (S.shift (-t) x) = x := by
  rw [← shift_add, add_neg_cancel, shift_zero]

@[simp] theorem dist_shift_shift (x y : X) (t : ℝ) :
    dist (S.shift t x) (S.shift t y) = dist x y :=
  (S.short ..).antisymm (by simpa using S.short (S.shift t x) (S.shift t y) (-t))

theorem dist_shift_swap (x y : X) (t : ℝ) :
    dist (S.shift t x) y = dist x (S.shift (-t) y) := by
  rw [← S.dist_shift_shift _ y (-t), shift_neg_shift]

theorem shift_flow (D : Direction X) (x : X) (s t : ℝ) :
    S.shift s (D.flow x t) = D.flow (S.shift s x) t := by
  rcases le_total t 0 with h|h
  · rw [D.start _ h, D.start _ h]
  have hr : Ray (fun t => S.shift s (D.flow x t)) D.speed := by
    intro t u ht hu
    rw [dist_shift_shift, D.ray x ht hu]
  refine hr.unique (D.ray _) (by simp)
    (C:= |s| * S.speed + dist x (S.shift s x)) ?_ h
  filter_upwards with u
  exact (dist_triangle ..).trans (add_le_add ((dist_comm ..).trans (S.dist_shift ..)).le
    (D.short ..))

theorem shift_comm (T : Splitter X) (x : X) (s t : ℝ) :
    S.shift s (T.shift t x) = T.shift t (S.shift s x) := by
  rcases le_total 0 t with h|h
  · simpa [T.dir_flow _ h] using S.shift_flow T.dir x s t
  simpa [T.rev.dir_flow _ (neg_nonneg.mpr h)] using S.shift_flow T.rev.dir x s (-t)


/-- A one-sided inverse criterion for splitting. -/
def ofInverse (D E : Direction X)
    (h : ∀ x t, 0 ≤ t → D.flow (E.flow x t) t = x) : Splitter X where
  shift t x := if 0 ≤ t then D.flow x t else E.flow x (-t)
  speed := D.speed
  shift_zero x := by simp
  line x s t := by
    have he : E.speed = D.speed := by
      rw [← D.dist_flow_one (E.flow x 1), h x 1 zero_le_one, dist_comm,
        E.dist_flow_one]
    have cross (s t : ℝ) (hs : 0 ≤ s) (ht : t < 0) :
        dist (D.flow x s) (E.flow x (-t)) = |s-t| * D.speed := by
      have h' := neg_nonneg.mpr ht.le
      have g := D.dist_flow (E.flow x (-t)) (add_nonneg h' hs)
      rw [D.flow_add _ h' hs, h x _ h'] at g
      rwa [dist_comm, abs_of_nonneg (by linarith), sub_eq_neg_add]
    split_ifs with hs ht ht
    · exact D.ray x hs ht
    · exact cross _ _ hs (lt_of_not_ge ht)
    · rw [dist_comm, cross _ _ ht (lt_of_not_ge hs), abs_sub_comm]
    · rw [E.ray x (by linarith) (by linarith), neg_sub_neg, abs_sub_comm, he]
  short x y t := by
    split_ifs
    · exact D.short ..
    · exact E.short ..


variable (D E : Direction X) (h : ∀ x t, 0 ≤ t → D.flow (E.flow x t) t = x)

theorem ofInverse_shift (x : X) {t : ℝ} (ht : 0 ≤ t) :
    (ofInverse D E h).shift t x = D.flow x t := _root_.ite_eq_left ht

theorem ofInverse_shift_neg (x : X) {t : ℝ} (ht : 0 ≤ t) :
    (ofInverse D E h).shift (-t) x = E.flow x t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  simp [ofInverse, not_le.mpr ht]

@[simp] theorem ofInverse_speed : (ofInverse D E h).speed = D.speed := rfl

@[simp] theorem ofInverse_dir [Nonempty X] : (ofInverse D E h).dir = D := by
  refine Direction.ext _ _ Classical.ofNonempty fun t ht => ?_
  rw [dir_flow _ _ ht, ofInverse_shift _ _ _ _ ht]

@[simp] theorem ofInverse_rev_dir [Nonempty X] : (ofInverse D E h).rev.dir = E := by
  refine Direction.ext _ _ Classical.ofNonempty fun t ht => ?_
  rw [dir_flow _ _ ht, rev_shift, ofInverse_shift_neg _ _ _ _ ht]

end

variable [CAT0 X]

@[simp] theorem rev_coord (x y : X) : S.rev.coord x y = -S.coord x y := by
  rw [coord, coord, S.dir.bus_swap, neg_neg]
  congr 1
  apply tendsto_nhds_unique (S.rev.dir.q_lim x y)
  apply (S.dir.q_lim y x).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  unfold Direction.q
  rw [dir_flow _ _ ht, dir_flow _ _ ht, rev_shift, ← dist_shift_swap, dist_comm x]
  rfl

theorem coord_abs (x y : X) : |S.coord x y| ≤ S.speed * dist x y := by
  rw [coord, abs_neg]
  apply S.dir.bus_abs

theorem coord_add (o x y : X) : S.coord o x + S.coord x y = S.coord o y := by
  unfold coord
  rw [← neg_add, S.dir.bus_add]

theorem coord_sub (o x y : X) : S.coord o x - S.coord o y = S.coord y x := by
  rw [← S.coord_add o y x]
  ring

theorem coord_swap (x y : X) : S.coord x y = -S.coord y x := by
  unfold coord
  rw [S.dir.bus_swap]

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.splitCoord {ι : Type*} [TopologicalSpace ι]
    {f g : ι → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => S.coord (f i) (g i)) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  have : Nonempty X := ⟨f i⟩
  exact ((continuous_const (y:=S.dir)).directionBus hf hg).neg.continuousAt

theorem coord_mix {t : ℝ} (ht : t ∈ Icc 0 1) (o x y : X) :
    S.coord o (mix t x y) = (1-t) * S.coord o x + t * S.coord o y := by
  have h (S : Splitter X) :
      (1-t) * S.coord o x + t * S.coord o y ≤ S.coord o (mix t x y) := by
    unfold coord
    linarith only [S.dir.bus_mix o x y ht]
  refine le_antisymm ?_ (h S)
  have h' := h S.rev
  simp only [rev_coord] at h'
  linarith only [h']

theorem coord_shift (o x : X) (t : ℝ) :
    S.coord o (S.shift t x) = S.coord o x + t * S.speed^2 := by
  have h (S : Splitter X) (s : ℝ) (hs : 0 ≤ s) :
      S.coord o (S.shift s x) = S.coord o x + s * S.speed^2 := by
    unfold coord
    rw [← S.dir_flow _ hs, S.dir.bus_flow _ _ hs, dir_speed]
    ring
  rcases le_total 0 t with ht|ht
  · exact h S t ht
  have h' := h S.rev (-t) (neg_nonneg.mpr ht)
  simp only [rev_coord, rev_shift, neg_neg, rev_speed] at h'
  linarith only [h']

private theorem dist_upper_pos (x y : X) {t : ℝ} (ht : 0 ≤ t) :
    dist x (S.shift t y)^2 ≤ dist x y^2 + 2*t*S.coord x y + t^2*S.speed^2 := by
  rw [← S.dir_flow _ ht, coord, S.dir.bus_swap, neg_neg]
  apply S.dir.prox _ _ ht

private theorem dist_upper (x y : X) (t : ℝ) :
    dist x (S.shift t y)^2 ≤ dist x y^2 + 2*t*S.coord x y + t^2*S.speed^2 := by
  rcases le_total 0 t with h|h
  · exact S.dist_upper_pos _ _ h
  simpa using S.rev.dist_upper_pos x y (neg_nonneg.mpr h)

theorem dist_shift_sq (x y : X) (t : ℝ) :
    dist x (S.shift t y)^2 = dist x y^2 + 2*t*S.coord x y + t^2*S.speed^2 := by
  refine (S.dist_upper ..).antisymm ?_
  have h := S.dist_upper x (S.shift t y) (-t)
  rw [shift_neg_shift, coord_shift] at h
  linarith only [h]

theorem dist_shift_shift_sq (x y : X) (s t : ℝ) :
    dist (S.shift s x) (S.shift t y)^2 =
      dist x y^2 + 2*(t-s)*S.coord x y + (t-s)^2*S.speed^2 := by
  rw [dist_shift_swap, ← shift_add, dist_shift_sq, sub_eq_neg_add]

theorem mix_shift {t : ℝ} (ht : t ∈ Icc 0 1) (x y : X) (a b : ℝ) :
    mix t (S.shift a x) (S.shift b y) = S.shift ((1-t)*a + t*b) (mix t x y) := by
  symm
  refine IsMix.eq_mix ⟨?_,?_⟩ ht
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg ht.1 dist_nonneg)).mp
    rw [mul_pow, dist_shift_shift_sq, dist_shift_shift_sq,
      dist_mix_left ht, coord_mix _ ht, coord_self]
    exact le_of_eq (by ring)
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (in_flip ht).1 dist_nonneg)).mp
    rw [mul_pow, dist_shift_shift_sq, dist_shift_shift_sq,
      dist_mix_right ht, ← S.coord_sub x y (mix ..), coord_mix _ ht, coord_self]
    exact le_of_eq (by ring)

/-- Inner product of splitting direction with any direction. -/
def dot [Nonempty X] (D : Direction X) : ℝ :=
  (S.speed^2 + D.speed^2 - dist S.dir D^2) / 2

variable [Nonempty X]

theorem coord_flow_self (D : Direction X) (x : X) {s : ℝ} (hs : 0 ≤ s) :
    S.coord x (D.flow x s) = s * S.dot D := by
  symm
  unfold dot
  apply tendsto_nhds_unique
    ((((Direction.dist_lim S.dir D x x).pow 2).const_sub _).div_const 2 |>.const_mul s)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop s] with t h
  have ht := hs.trans_lt h
  rw [(D.flow_radial_div x hs h.le).eq_mix (in_div hs h.le), S.coord_mix (in_div hs h.le),
    coord_self, dir_flow _ _ ht.le, div_pow, dist_comm, dist_shift_sq,
    dist_comm _ x, D.dist_flow _ ht.le, S.coord_swap (D.flow ..)]
  field_simp
  ring


theorem coord_flow (D : Direction X) (o x : X) {s : ℝ} (hs : 0 ≤ s) :
    S.coord o (D.flow x s) = S.coord o x + s * S.dot D := by
  rw [← S.coord_add o x, coord_flow_self _ _ _ hs]

theorem bus_shift_self (D : Direction X) (x : X) (s : ℝ) :
    D.bus x (S.shift s x) = -(s * S.dot D) := by
  apply tendsto_nhds_unique (D.q_lim ..)
  have h : Tendsto (fun t => (s^2 * S.speed^2 / 2) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := h.const_add (-(s * S.dot D))
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Direction.q, dist_comm, dist_shift_sq, dist_comm _ x,
    D.dist_flow x ht.le, coord_swap, S.coord_flow_self D x ht.le]
  field_simp
  ring

theorem bus_shift (D : Direction X) (o x : X) (s : ℝ) :
    D.bus o (S.shift s x) = D.bus o x - s * S.dot D := by
  rw [← D.bus_add o x, bus_shift_self, sub_eq_add_neg]

end Splitter

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
