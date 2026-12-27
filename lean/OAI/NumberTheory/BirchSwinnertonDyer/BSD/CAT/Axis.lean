module
public import OAI.NumberTheory.BirchSwinnertonDyer.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Splitter
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology Set

namespace BSD.CAT

/-!
# Parallel sets to lines

`Axis` allows arbitrary nonnegative speed; `A.par` is its parallel set,
`A.split` is the splitter on this closed convex subset. The coordinate is not
normalized: time t moves coordinate by speed² × t.

First some functoriality of directions for isometries, and a comparison lemma
for nonexpanding maps.
-/

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

namespace Direction

section
variable (D : Direction X) (E : Direction Y)

/-- Compare Busemann values if a radius bound holds eventually. -/
lemma bus_le {o x : X} {p y : Y} (hs : E.speed = D.speed)
    (h : ∀ᶠ t in atTop, dist y (E.flow p t) ≤ dist x (D.flow o t)) :
    E.bus p y ≤ D.bus o x := by
  apply le_of_tendsto_of_tendsto (E.q_lim p y) (D.q_lim o x)
  filter_upwards [h, eventually_ge_atTop 0] with t ht ht0
  dsimp only [q]
  rw [hs]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (pow_le_pow_left₀ dist_nonneg ht 2) _) (by positivity)

variable {f : X → Y}

lemma bus_le_of_short (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hs : E.speed = D.speed) (o : X)
    (h : ∀ t ≥ 0, f (D.flow o t) = E.flow (f o) t) (x : X) :
    E.bus (f o) (f x) ≤ D.bus o x := by
  apply bus_le _ _ hs
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← h t ht]
  exact hf _ _

lemma map_flow_of_short [CAT0 X] [CAT0 Y] (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hs : E.speed = D.speed) (o : X)
    (h : ∀ t ≥ 0, f (D.flow o t) = E.flow (f o) t) {x : X}
    (he : E.bus (f o) (f x) = D.bus o x) (t : ℝ) :
    f (D.flow x t) = E.flow (f x) t := by
  rcases le_total t 0 with ht|ht
  · rw [D.start _ ht, E.start _ ht]
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply (E.prox (f x) _ ht).trans
  have a := bus_le_of_short D E hf hs o h (D.flow x t)
  rw [D.bus_flow o x ht, ← he, ← E.bus_add (f o) (f x)] at a
  rw [hs, dist_comm]
  have b := pow_le_pow_left₀ dist_nonneg (hf x (D.flow x t)) 2
  rw [D.dist_flow x ht] at b
  linarith only [b,mul_le_mul_of_nonneg_left a ht]

lemma bus_map (hf : Isometry f) (he : ∀ x t, f (D.flow x t) = E.flow (f x) t) (x y : X) :
    E.bus (f x) (f y) = D.bus x y := by
  have hs : E.speed = D.speed := by
    rw [← E.dist_flow_one (f x), ← he, hf.dist_eq, D.dist_flow_one]
  unfold bus q
  simp only [← he, hf.dist_eq, hs]

end

section
variable (D : Direction X) (s : Set X) (h : ∀ t {x}, x ∈ s → D.flow x t ∈ s)

def restrict : Direction s where
  flow x t := ⟨D.flow x t, h t x.property⟩
  speed := D.speed
  ray x := D.ray x
  start x _ ht := Subtype.ext (D.start x ht)
  short x y t := D.short x y t

@[simp] lemma restrict_speed : (D.restrict s h).speed = D.speed := rfl
@[simp] lemma coe_restrict_flow (x : s) (t : ℝ) :
    ((D.restrict s h).flow x t : X) = D.flow x t := rfl
@[simp] lemma restrict_bus (x y : s) :
    (D.restrict s h).bus x y = D.bus x y := rfl
end

end Direction

lemma Ray.map {v : ℝ → X} {p : ℝ} (hv : Ray v p) {f : X → Y} (hf : Isometry f) :
    Ray (fun t ↦ f (v t)) p := fun _ _ hs ht ↦ (hf.dist_eq ..).trans (hv hs ht)

namespace Direction
variable [Nonempty X] [Busemann Y] [CompleteSpace Y] (D : Direction X) {f : X → Y}

def push (hf : Isometry f) : Direction Y :=
  ((D.ray (Classical.arbitrary X)).map hf).dir

@[simp] lemma push_speed (hf : Isometry f) : (D.push hf).speed = D.speed := Ray.dir_speed _

variable [Busemann X]

lemma push_flow (hf : Isometry f) (x : X) (t : ℝ) :
    (D.push hf).flow (f x) t = f (D.flow x t) := by
  symm
  apply D.map_flow _ f hf.continuous hf.catMix (Classical.arbitrary X) _ x t
  intro t ht
  exact Eq.symm (by simpa only [push, flow_zero] using
    ((D.ray (Classical.arbitrary X)).map hf).dir_flow ht)

lemma push_bus (hf : Isometry f) (x y : X) :
    (D.push hf).bus (f x) (f y) = D.bus x y :=
  D.bus_map (D.push hf) hf (fun _ _ ↦ (D.push_flow hf ..).symm) x y

lemma isometry_push [Nonempty Y] (hf : Isometry f) :
    Isometry (fun D : Direction X ↦ D.push hf) := by
  apply Isometry.of_dist_eq
  intro D E
  let x := Classical.arbitrary X
  apply tendsto_nhds_unique ((D.push hf).dist_lim (E.push hf) (f x) (f x))
  simpa only [push_flow, hf.dist_eq] using D.dist_lim E x x

end Direction

/-- Parametrized geodesic line. -/
structure Axis (X : Type*) [MetricSpace X] where
  atTime : ℝ → X
  speed : ℝ
  dist_eq (s t : ℝ) : dist (atTime s) (atTime t) = |s-t| * speed

namespace Axis

instance : CoeFun (Axis X) (fun _ ↦ ℝ → X) := ⟨atTime⟩

variable (A : Axis X)

lemma ray : Ray A A.speed := fun _ _ _ _ ↦ A.dist_eq ..

lemma speed_nonneg : 0 ≤ A.speed := A.ray.nonneg

@[ext] lemma ext {A B : Axis X} (h : ∀ t, A t = B t) : A = B := by
  have hs : A.speed = B.speed := by
    rw [← A.ray.dist_one, h, h, B.ray.dist_one]
  have hf := funext h
  rcases A with ⟨_,_,_⟩; rcases B with ⟨_,_,_⟩
  cases hf; cases hs; rfl

lemma lipschitz : LipschitzWith ⟨A.speed,A.speed_nonneg⟩ A := by
  refine .of_dist_le_mul fun s t ↦ ?_
  rw [dist_eq, Real.dist_eq, mul_comm]
  exact le_rfl

@[fun_prop] lemma continuous : Continuous A := A.lipschitz.continuous

lemma mix_eq [Busemann X] {t : ℝ} (ht : t ∈ Icc 0 1) (a b : ℝ) :
    mix t (A a) (A b) = A ((1-t)*a+t*b) := by
  symm
  refine IsMix.eq_mix ⟨?_,?_⟩ ht
  · rw [dist_eq, dist_eq, show a - ((1-t)*a+t*b) = t*(a-b) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [dist_eq, dist_eq, show (1-t)*a+t*b-b = (1-t)*(a-b) by ring,
      abs_mul, abs_of_nonneg (in_flip ht).1, mul_assoc]

def rev : Axis X where
  atTime t := A (-t)
  speed := A.speed
  dist_eq s t := by rw [dist_eq, show -s - -t = -(s-t) by ring, abs_neg]

@[simp] lemma rev_apply (t : ℝ) : A.rev t = A (-t) := rfl
@[simp] lemma rev_speed : A.rev.speed = A.speed := rfl
@[simp] lemma rev_rev : A.rev.rev = A := by ext; simp

def map {f : X → Y} (hf : Isometry f) : Axis Y where
  atTime t := f (A t)
  speed := A.speed
  dist_eq s t := by rw [hf.dist_eq, dist_eq]

@[simp] lemma map_apply {f : X → Y} (hf : Isometry f) (t : ℝ) :
    A.map hf t = f (A t) := rfl
@[simp] lemma map_speed {f : X → Y} (hf : Isometry f) :
    (A.map hf).speed = A.speed := rfl

variable [CAT0 X] [CompleteSpace X] {t : ℝ}

def pos : Direction X := A.ray.dir
def neg : Direction X := A.rev.pos

@[simp] lemma rev_pos : A.rev.pos = A.neg := rfl
@[simp] lemma rev_neg : A.rev.neg = A.pos := by rw [neg, rev_rev]
@[simp] lemma pos_speed : A.pos.speed = A.speed := A.ray.dir_speed
@[simp] lemma neg_speed : A.neg.speed = A.speed := A.rev.pos_speed

lemma pos_flow (ht : 0 ≤ t) : A.pos.flow (A 0) t = A t := A.ray.dir_flow ht

lemma neg_flow (ht : 0 ≤ t) : A.neg.flow (A 0) t = A (-t) := by
  simpa using A.rev.pos_flow ht

def cost (x : X) : ℝ := A.pos.bus (A 0) x + A.neg.bus (A 0) x

def par : Set X := {x | A.cost x = 0}

@[simp] lemma rev_cost (x : X) : A.rev.cost x = A.cost x := by simp [cost, add_comm]

@[simp] lemma rev_par : A.rev.par = A.par := by simp [par]

lemma cost_nonneg (x : X) : 0 ≤ A.cost x := by
  apply ge_of_tendsto ((A.pos.q_lim (A 0) x).add (A.neg.q_lim (A 0) x))
  filter_upwards [eventually_ge_atTop 0] with t ht
  dsimp only [Direction.q]
  rw [pos_speed, neg_speed, A.pos_flow ht, A.neg_flow ht, ← add_div]
  refine div_nonneg ?_ (by positivity)
  have h := dist_mix_sq_le in_half x (A t) (A (-t))
  rw [dist_eq, show t - -t = 2*t by ring, abs_of_nonneg (by positivity)] at h
  linarith only [h,sq_nonneg (dist x (mix (1/2) (A t) (A (-t))))]

lemma par_of_nonpos {x : X} (h : A.cost x ≤ 0) : x ∈ A.par :=
  le_antisymm h (A.cost_nonneg x)

lemma pos_mem {x : X} (hx : x ∈ A.par) (t : ℝ) : A.pos.flow x t ∈ A.par := by
  rcases le_total t 0 with ht|ht
  · rwa [A.pos.start x ht]
  apply A.par_of_nonpos
  unfold cost
  rw [A.pos.bus_flow (A 0) x ht, pos_speed, ← A.neg.bus_add (A 0) x]
  have h := (le_abs_self _).trans (A.neg.bus_abs x (A.pos.flow x t))
  rw [A.pos.dist_flow x ht, pos_speed, neg_speed] at h
  change A.pos.bus (A 0) x + A.neg.bus (A 0) x = 0 at hx
  linarith only [h,hx]

lemma neg_mem {x : X} (hx : x ∈ A.par) (t : ℝ) : A.neg.flow x t ∈ A.par := by
  simpa using A.rev.pos_mem (x := x) (by simpa) t

lemma zero_mem : A 0 ∈ A.par := by simp [par, cost]

@[simp] lemma mem (t : ℝ) : A t ∈ A.par := by
  rcases le_total t 0 with ht|ht
  · simpa [A.neg_flow (neg_nonneg.mpr ht)] using A.neg_mem A.zero_mem (-t)
  · rw [← A.pos_flow ht]; exact A.pos_mem A.zero_mem t

lemma bus_opp {x y : X} (hx : x ∈ A.par) (hy : y ∈ A.par) :
    A.neg.bus x y = - A.pos.bus x y := by
  rw [← A.pos.bus_sub (A 0), ← A.neg.bus_sub (A 0)]
  simp only [par, cost, _root_.Set.mem_ofPred_eq] at hx hy
  linarith

@[fun_prop] lemma continuous_cost : Continuous A.cost := by
  have : Nonempty X := ⟨A 0⟩
  unfold cost
  fun_prop

instance : Nonempty A.par := ⟨⟨A 0, A.zero_mem⟩⟩

instance : IsClosed A.par := isClosed_eq A.continuous_cost continuous_const

instance : MixClosed A.par := by
  constructor
  intro t ht x y hx hy
  apply A.par_of_nonpos
  rw [← show (1-t)*A.cost x + t*A.cost y = 0 by
    rw [show A.cost x = 0 from hx, show A.cost y = 0 from hy]
    ring]
  unfold cost
  linarith only [A.pos.bus_mix (A 0) x y ht,A.neg.bus_mix (A 0) x y ht]

lemma region : Region A.par := ⟨inferInstance, inferInstance, ⟨A 0,A.zero_mem⟩⟩

lemma pos_neg {x : X} (hx : x ∈ A.par) (ht : 0 ≤ t) :
    A.pos.flow (A.neg.flow x t) t = x := by
  have b := A.bus_opp hx (A.neg_mem hx t)
  rw [A.neg.bus_flow_self x ht, neg_speed] at b
  symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply (A.pos.prox (A.neg.flow x t) x ht).trans
  rw [A.neg.dist_flow x ht, neg_speed, pos_speed,
      A.pos.bus_swap, ← b]
  exact le_of_eq (by ring)

def split : Splitter A.par :=
  .ofInverse (A.pos.restrict A.par fun t _ hx ↦ A.pos_mem hx t)
    (A.neg.restrict A.par fun t _ hx ↦ A.neg_mem hx t)
    fun x _ ht ↦ Subtype.ext (A.pos_neg x.property ht)

@[simp] lemma split_speed : A.split.speed = A.speed := by simp [split]

lemma split_coord (x y : A.par) : A.split.coord x y = -A.pos.bus x y := by
  simp [split, Splitter.coord]

lemma split_coord_neg (x y : A.par) : A.split.coord x y = A.neg.bus x y := by
  rw [split_coord,A.bus_opp x.property y.property]

/-- Ambient (total) shift. On the parallel set this is a real action. -/
def shift (t : ℝ) (x : X) : X := A.pos.flow (A.neg.flow x (-t)) t

lemma shift_pos (ht : 0 ≤ t) (x : X) : A.shift t x = A.pos.flow x t := by
  rw [shift,A.neg.start x (neg_nonpos.mpr ht)]

lemma shift_neg (ht : 0 ≤ t) (x : X) : A.shift (-t) x = A.neg.flow x t := by
  rw [shift,A.pos.start _ (neg_nonpos.mpr ht),neg_neg]

lemma shift_mem {x : X} (hx : x ∈ A.par) (t : ℝ) : A.shift t x ∈ A.par :=
  A.pos_mem (A.neg_mem hx _) _

lemma short (x y : X) (t : ℝ) : dist (A.shift t x) (A.shift t y) ≤ dist x y :=
  (A.pos.short _ _ _).trans (A.neg.short _ _ _)

@[simp] lemma shift_zero (x : X) : A.shift 0 x = x := by simp [shift]

@[simp] lemma coe_split_shift (x : A.par) (t : ℝ) :
    (A.split.shift t x : X) = A.shift t x := by
  rcases le_total 0 t with ht|ht
  · rw [split, Splitter.ofInverse_shift _ _ _ _ ht, A.shift_pos ht]
    rfl
  · have ht' := neg_nonneg.mpr ht
    rw [← neg_neg t, split, Splitter.ofInverse_shift_neg _ _ _ _ ht', A.shift_neg ht']
    rfl

lemma shift_add (s t : ℝ) {x : X} (hx : x ∈ A.par) :
    A.shift (s+t) x = A.shift s (A.shift t x) := by
  simpa using congrArg Subtype.val (A.split.shift_add s t ⟨x,hx⟩)

lemma dist_shift_shift {x y : X} (hx : x ∈ A.par) (hy : y ∈ A.par) (t : ℝ) :
    dist (A.shift t x) (A.shift t y) = dist x y := by
  simpa only [Subtype.dist_eq,coe_split_shift] using A.split.dist_shift_shift ⟨x,hx⟩ ⟨y,hy⟩ t

lemma shift_base (t : ℝ) : A.shift t (A 0) = A t := by
  rcases le_total 0 t with ht|ht
  · rw [A.shift_pos ht, A.pos_flow ht]
  · have h := neg_nonneg.mpr ht
    rw [← neg_neg t, A.shift_neg h, A.neg_flow h]

@[simp] lemma shift_apply (s t : ℝ) : A.shift s (A t) = A (s+t) := by
  rw [← A.shift_base t, ← A.shift_add s t A.zero_mem, A.shift_base]

lemma dist_apply_sq (x : A.par) (t : ℝ) :
    dist (A t) (x : X) ^ 2 = dist (A 0) (x : X) ^ 2 +
      2*t*A.pos.bus (A 0) x + t^2*A.speed^2 := by
  simpa [Subtype.dist_eq, split_coord] using
    A.split.dist_shift_shift_sq ⟨A 0,A.zero_mem⟩ x t 0

def point (t : ℝ) : A.par := ⟨A t,A.mem _⟩

@[simp] lemma coe_point (t : ℝ) : (A.point t : X) = A t := rfl

@[simp] lemma split_shift_point (s t : ℝ) : A.split.shift s (A.point t) = A.point (s+t) := by
  ext; simp

section Transport

variable [CAT0 Y] [CompleteSpace Y] (B : Axis Y) {f : X → Y}

/-- A contraction matching axes of equal speed. -/
structure Sends (f : X → Y) : Prop where
  short : ∀ x y, dist (f x) (f y) ≤ dist x y
  apply : ∀ t, f (A t) = B t
  speed : A.speed = B.speed

omit [CAT0 X] [CompleteSpace X] [CAT0 Y] [CompleteSpace Y] in
lemma sends_isometry (hf : Isometry f) (h : ∀ t, f (A t) = B t) :
    A.Sends B f :=
  ⟨fun _ _ ↦ (hf.dist_eq ..).le, h, by
    rw [← A.ray.dist_one, ← hf.dist_eq, h, h, B.ray.dist_one]⟩

namespace Sends
variable {A B} (h : A.Sends B f)
include h

omit [CAT0 X] [CompleteSpace X] [CAT0 Y] [CompleteSpace Y] in
lemma rev : A.rev.Sends B.rev f :=
  ⟨h.short, fun t ↦ h.apply (-t), h.speed⟩

private lemma pos_base (t : ℝ) (ht : 0 ≤ t) :
    f (A.pos.flow (A 0) t) = B.pos.flow (f (A 0)) t := by
  rw [A.pos_flow ht, h.apply, h.apply, B.pos_flow ht]

lemma pos_le (x : X) :
    B.pos.bus (B 0) (f x) ≤ A.pos.bus (A 0) x := by
  simpa only [h.apply] using
    A.pos.bus_le_of_short B.pos h.short (by simp [h.speed]) (A 0) h.pos_base x

lemma neg_le (x : X) :
    B.neg.bus (B 0) (f x) ≤ A.neg.bus (A 0) x := by
  simpa using h.rev.pos_le x

lemma par : MapsTo f A.par B.par :=
  fun x hx ↦ B.par_of_nonpos ((add_le_add (h.pos_le x) (h.neg_le x)).trans
    (show A.cost x = 0 from hx).le)

lemma pos_eq {x : X} (hx : x ∈ A.par) :
    B.pos.bus (B 0) (f x) = A.pos.bus (A 0) x := by
  apply le_antisymm (h.pos_le x)
  have a := h.neg_le x
  rw [A.bus_opp A.zero_mem hx, B.bus_opp B.zero_mem (h.par hx)] at a
  exact neg_le_neg_iff.mp a

lemma pos_flow {x : X} (hx : x ∈ A.par) (t : ℝ) :
    f (A.pos.flow x t) = B.pos.flow (f x) t :=
  A.pos.map_flow_of_short B.pos h.short (by simp [h.speed]) (A 0) h.pos_base
    (by rw [h.apply, h.pos_eq hx]) t

lemma neg_flow {x : X} (hx : x ∈ A.par) (t : ℝ) :
    f (A.neg.flow x t) = B.neg.flow (f x) t :=
  h.rev.pos_flow (by rwa [rev_par]) t

lemma shift {x : X} (hx : x ∈ A.par) (t : ℝ) :
    f (A.shift t x) = B.shift t (f x) := by
  rw [Axis.shift, Axis.shift, h.pos_flow (A.neg_mem hx _), h.neg_flow hx]

lemma coord (x y : A.par) :
    B.split.coord ⟨f x,h.par x.property⟩ ⟨f y,h.par y.property⟩ = A.split.coord x y := by
  simp only [split_coord]
  rw [← B.pos.bus_sub (B 0), h.pos_eq x.property, h.pos_eq y.property,
    A.pos.bus_sub]

end Sends

lemma isometry_pos_flow (hf : Isometry f) (h : ∀ t, f (A t) = B t) (x : X) (t : ℝ) :
    f (A.pos.flow x t) = B.pos.flow (f x) t :=
  A.pos.map_flow B.pos f hf.continuous hf.catMix (A 0)
    (A.sends_isometry B hf h).pos_base x t

lemma isometry_cost (hf : Isometry f) (h : ∀ t, f (A t) = B t) (x : X) :
    B.cost (f x) = A.cost x := by
  have hm (x : X) (t : ℝ) : f (A.neg.flow x t) = B.neg.flow (f x) t :=
    A.rev.isometry_pos_flow B.rev hf (fun t ↦ h (-t)) x t
  rw [cost, cost, ← h 0, A.pos.bus_map B.pos hf (A.isometry_pos_flow B hf h),
      A.neg.bus_map B.neg hf hm]

lemma isometry_par (hf : Isometry f) (h : ∀ t, f (A t) = B t) (x : X) :
    f x ∈ B.par ↔ x ∈ A.par := by
  simp only [par, _root_.Set.mem_ofPred_eq, A.isometry_cost B hf h]

end Transport

section Parallel

/-- Oriented parallelism at equal speeds. -/
def Parallel (B : Axis X) : Prop := A.pos = B.pos ∧ A.neg = B.neg

lemma pos_of_bounded (B : Axis X) {C : ℝ} (h : ∀ᶠ t in atTop, dist (A t) (B t) ≤ C) :
    A.pos = B.pos := by
  apply A.pos.ext B.pos (A 0)
  intro t ht
  rw [A.pos_flow ht]
  refine A.ray.unique (C := C + dist (B 0) (A 0)) (B.pos.ray (A 0)) (by simp) ?_ ht
  filter_upwards [h,eventually_ge_atTop 0] with t h ht
  apply (dist_triangle (A t) (B t) _).trans
  exact add_le_add h (by rw [← B.pos_flow ht]; exact B.pos.short ..)

lemma parallel_of_bounded (B : Axis X) {C : ℝ} (h : ∀ t, dist (A t) (B t) ≤ C) :
    A.Parallel B :=
  ⟨A.pos_of_bounded B (Eventually.of_forall h),
    A.rev.pos_of_bounded B.rev (Eventually.of_forall fun t ↦ h (-t))⟩

namespace Parallel
variable {A B : Axis X} (h : A.Parallel B)
include h

lemma cost (x : X) : A.cost x = B.cost x := by
  have H (x : X) : A.cost x - A.cost (B 0) = B.cost x := by
    unfold Axis.cost
    rw [h.1,h.2, ← B.pos.bus_sub (A 0) x (B 0), ← B.neg.bus_sub (A 0) x (B 0)]
    ring
  linarith only [H x, H (A 0), A.cost_nonneg (B 0), B.cost_nonneg (A 0),
    show A.cost (A 0) = 0 from A.zero_mem]

lemma par : A.par = B.par := by simp [Axis.par,h.cost]

lemma shift (t : ℝ) (x : X) : A.shift t x = B.shift t x := by
  rw [Axis.shift, Axis.shift,h.1,h.2]

lemma dist_eq (t : ℝ) : dist (A t) (B t) = dist (A 0) (B 0) := by
  rw [← A.shift_base t, ← B.shift_base t, ← h.shift,
    A.dist_shift_shift A.zero_mem (h.par.symm ▸ B.zero_mem)]

end Parallel

def through (x : A.par) : Axis X where
  atTime t := A.shift t x
  speed := A.speed
  dist_eq s t := by simpa [Subtype.dist_eq] using A.split.line x s t

@[simp] lemma through_apply (x : A.par) (t : ℝ) : A.through x t = A.shift t x := rfl

lemma parallel_through (x : A.par) : A.Parallel (A.through x) :=
  A.parallel_of_bounded _ (C := dist (A 0) (x : X)) fun t ↦ by
    rw [through_apply, ← A.shift_base t]
    exact A.short ..

lemma mem_iff_parallel (x : X) :
    x ∈ A.par ↔ ∃ B, A.Parallel B ∧ B 0 = x :=
  ⟨fun hx ↦ ⟨_, A.parallel_through ⟨x,hx⟩, by simp⟩, by
    rintro ⟨B,h,rfl⟩; exact h.par.symm ▸ B.zero_mem⟩

end Parallel

end Axis

end BSD.CAT

end OAI.NumberTheory.BirchSwinnertonDyer
