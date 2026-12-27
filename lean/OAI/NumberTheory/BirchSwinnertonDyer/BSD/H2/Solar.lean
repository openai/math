module
public import Mathlib.Topology.MetricSpace.Lipschitz
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.ShiftBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.Cone


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.CAT Set _root_.Filter Filter Topology

/-- A specialization map: preserving origin distances, order, shifts.
Also record nonexpansiveness. -/
structure Solar (X Y : Type*) [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
    [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] where
  toFun : X → Y
  monotone' : Monotone toFun
  shift' (t : ℝ) (x : X) : toFun (shift t x) = shift t (toFun x)
  norm' (x : X) : dist 0 (toFun x) = dist 0 x
  dist_le' (x y : X) : dist (toFun x) (toFun y) ≤ dist x y

namespace Solar

variable {X Y : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
    [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] (R : Solar X Y)

instance : CoeFun (Solar X Y) (fun _ => X → Y) := ⟨Solar.toFun⟩

@[ext] theorem ext {R R' : Solar X Y} (h : ∀ x, R x = R' x) : R = R' := by
  cases R; cases R'; cases funext h; rfl

@[gcongr] theorem monotone : Monotone R := R.monotone'

@[simp] theorem map_shift (t : ℝ) (x : X) : R (shift t x) = shift t (R x) := R.shift' t x

@[simp] theorem norm (x : X) : dist 0 (R x) = dist 0 x := R.norm' x
@[simp] theorem dist_zero (x : X) : dist (R x) 0 = dist x 0 := by rw [dist_comm,norm,dist_comm]
@[simp] theorem map_zero : R 0 = 0 := dist_eq_zero.mp <| by simp

theorem dist_le (x y : X) : dist (R x) (R y) ≤ dist x y := R.dist_le' x y

theorem lipschitz : LipschitzWith 1 R :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using R.dist_le x y

@[fun_prop] theorem continuous : Continuous R := R.lipschitz.continuous

theorem mass_eq [Loose X] [Loose Y] (R : Solar X Y) : mass Y = mass X := by
  have h := congrArg (· ^ 2) (R.dist_zero (shift 1 0))
  simpa [dist_sq_shift] using h

@[simp] theorem vol_map [Loose X] [Loose Y] [Based X] [Based Y] (x : X) :
    vol (R x) = vol x := by
  have h := congrArg (· ^ 2) (R.dist_zero (shift 1 x))
  simp only [map_shift, dist_sq_shift, vol_zero, dist_zero, R.mass_eq] at h
  linarith

theorem gap_le [Loose X] [Loose Y] [Based X] [Based Y] (x y : X) :
    gap (R x) (R y) ≤ gap x y := by
  unfold gap
  rw [vol_map, ←R.vol_map (x ⊔ y)]
  exact sub_le_sub_right (vol_mono (sup_le (R.monotone le_sup_left)
    (R.monotone le_sup_right))) _

theorem bound {x y : X} (h : Bound x y) : Bound (R x) (R y) := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  exact ⟨t, ht, by simpa using R.monotone h₁, by simpa using R.monotone h₂⟩

theorem map_near {x y : X} (h : Near x y) : Near (R x) (R y) :=
  (show MapsTo R {z | Bound x z} {z | Bound (R x) z} from fun _ h => R.bound h).closure R.continuous h

/-- Identity specialization. -/
@[expose] def id (X : Type*) [Lattice X] [Shifted X] [MetricSpace X] [Zero X] : Solar X X where
  toFun x := x
  monotone' := fun _ _ h => h
  shift' _ _ := rfl
  norm' _ := rfl
  dist_le' _ _ := le_rfl

@[simp] theorem id_apply (x : X) : id X x = x := rfl

/-! ## Specialization direction -/

variable [CAT0 X] [IsCone X]

theorem ray (x : X) : Ray (fun t => R (scale t x)) (dist 0 x) := by
  intro s t hs ht
  refine (le_trans (R.dist_le ..) (ray_scale x hs ht).le).antisymm ?_
  have h := abs_dist_sub_le (R (scale s x)) (R (scale t x)) 0
  rwa [dist_zero, dist_zero, dist_comm _ 0, dist_comm _ 0,
    dist_zero_scale hs, dist_zero_scale ht, ←sub_mul, abs_mul, abs_of_nonneg dist_nonneg] at h

variable [CAT0 Y] [CompleteSpace Y]

def dir (x : X) : Direction Y := (R.ray x).dir

@[simp] theorem dir_speed (x : X) : (R.dir x).speed = dist 0 x := (R.ray x).dir_speed

@[simp] theorem dir_flow (x : X) (t : ℝ) : (R.dir x).flow 0 t = R (scale t x) := by
  simpa [dir] using (R.ray x).dir_flow (le_max_right t 0)

theorem dir_dist_le (x y : X) : dist (R.dir x) (R.dir y) ≤ dist x y := by
  apply Direction.dist_le _ _ 0
  intro t ht
  rw [dir_flow, dir_flow, ←dist_scale_scale ht.le]
  exact R.dist_le _ _

theorem dir_lipschitz : LipschitzWith 1 R.dir :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using R.dir_dist_le x y

@[simp] theorem dir_zero : R.dir 0 = 0 :=
  Direction.speed_eq_zero _ |>.mp (by simp)

@[simp] theorem id_dir [CompleteSpace X] (x : X) : (id X).dir x = asDir x :=
  Direction.ext _ _ 0 fun _ _ => by simp

/-! ## Local charges -/

/-- Local charge: negative speed-normalized Busemann function of the specialization ray. -/
def J (x : X) (z : Y) : ℝ := -(R.dir x).bus 0 z

theorem J_def (x : X) (z : Y) : R.J x z = -(R.dir x).bus 0 z := by unfold J; rfl

@[simp] theorem J_zero (x : X) : R.J x 0 = 0 := by simp [J]
@[simp] theorem zero_J (z : Y) : R.J 0 z = 0 := by simp [J]
@[simp] theorem id_J [CompleteSpace X] (x y : X) : (id X).J x y = pair x y := by
  simp [J, CAT.pair_comm]

theorem J_le_pair {t : ℝ} (ht : 0 ≤ t) (x : X) (z : Y) :
    t * R.J x z ≤ pair (R (scale t x)) z := by
  have h := (R.dir x).prox 0 z ht
  rw [dir_flow, dir_speed, dist_comm z 0, dist_comm z] at h
  rw [pair, norm, dist_zero_scale ht, J_def]
  linarith only [h]

theorem pair_le_J {t : ℝ} (ht : 0 ≤ t) (x : X) (z : Y) :
    pair (R (scale t x)) z ≤ t * R.J x z + dist 0 z ^ 2 / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp; positivity
  have h := (R.dir x).bus_le_q 0 z ht
  rw [Direction.q, dir_flow, dir_speed, le_div_iff₀ (by positivity), dist_comm] at h
  rw [pair, norm, dist_zero_scale ht.le, J_def]
  linarith only [h]

private theorem lin {a b C : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t*a ≤ t*b+C) : a ≤ b := by
  by_contra! hh
  have h₀ : 0 ≤ C := by simpa using h 0 le_rfl
  have hp : 0 < a-b := by linarith
  have := h ((C+1)/(a-b)) (by positivity)
  linarith [div_mul_cancel₀ (C+1) hp.ne']

theorem J_le (x : X) (z : Y) {a : ℝ} (C : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → pair (R (scale t x)) z ≤ t*a+C) : R.J x z ≤ a :=
  lin fun t ht => (R.J_le_pair ht ..).trans (h t ht)

theorem le_J (x : X) (z : Y) {a : ℝ} (C : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t*a ≤ pair (R (scale t x)) z + C) : a ≤ R.J x z := by
  apply lin (C := C + dist 0 z ^ 2 / 2)
  intro t ht
  linarith only [h t ht, R.pair_le_J ht x z]

theorem J_scale {s : ℝ} (hs : 0 ≤ s) (x : X) (z : Y) :
    R.J (scale s x) z = s * R.J x z := by
  apply le_antisymm
  · apply R.J_le _ _ (dist 0 z ^ 2 / 2)
    intro t ht
    rw [scale_scale ht hs, ←mul_assoc]
    exact R.pair_le_J (mul_nonneg ht hs) ..
  · apply R.le_J _ _ 0
    intro t ht
    rw [scale_scale ht hs, ←mul_assoc, add_zero]
    exact R.J_le_pair (mul_nonneg ht hs) ..

theorem pair_le_map (x y : X) : pair x y ≤ R.J x (R y) := by
  apply R.le_J _ _ 0
  intro t ht
  rw [←pair_scale_left ht, add_zero, pair, pair, norm, norm]
  gcongr
  exact R.dist_le _ _

@[simp] theorem J_self (x : X) : R.J x (R x) = dist 0 x ^ 2 := by
  apply le_antisymm
  · simpa using R.J_le_pair zero_le_one x (R x)
  · simpa using R.pair_le_map x x

theorem J_mix {t : ℝ} (ht : t ∈ Icc 0 1) (x : X) (z w : Y) :
    (1-t)*R.J x z + t*R.J x w ≤ R.J x (mix t z w) := by
  unfold J
  linarith only [(R.dir x).bus_mix 0 z w ht]

theorem J_mixed (x y : X) (z w : Y) :
    |(R.J x z - R.J x w) - (R.J y z - R.J y w)| ≤ dist x y * dist z w := by
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.dir_dist_le x y) dist_nonneg)
  have := (R.dir x).bus_mixed (R.dir y) 0 0 w z
  rw [dist_comm z]
  simpa [J,sub_eq_add_neg,add_comm] using this

theorem J_sub_left (x y : X) (z : Y) :
    |R.J x z - R.J y z| ≤ dist x y * dist 0 z := by
  simpa [dist_comm z] using R.J_mixed x y z 0

theorem J_sub_right (x : X) (z w : Y) :
    |R.J x z - R.J x w| ≤ dist 0 x * dist z w := by
  simpa [dist_comm x] using R.J_mixed x 0 z w

theorem abs_J (x : X) (z : Y) : |R.J x z| ≤ dist 0 x * dist 0 z := by
  simpa [dist_comm x] using R.J_sub_left x 0 z

@[fun_prop] theorem J_continuous {α : Type*} [TopologicalSpace α] {f : α → X} {g : α → Y}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => R.J (f a) (g a) :=
  ((R.dir_lipschitz.continuous.comp hf).directionBus continuous_const hg).neg

/-! ## Defect -/

@[expose] def defect (x y : X) := R.J x (R y) - pair x y

theorem defect_nonneg (x y : X) : 0 ≤ R.defect x y :=
  sub_nonneg.mpr (R.pair_le_map x y)

@[simp] theorem defect_zero_left (x : X) : R.defect 0 x = 0 := by simp [defect]
@[simp] theorem defect_zero_right (x : X) : R.defect x 0 = 0 := by simp [defect]
@[simp] theorem defect_self (x : X) : R.defect x x = 0 := by simp [defect]

theorem defect_scale {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    R.defect (scale t x) y = t * R.defect x y := by
  simp [defect,J_scale _ ht,pair_scale_left ht,mul_sub]

theorem flow_error {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    dist ((R.dir x).flow (R y) t) (R (plus y (scale t x))) ^ 2 ≤ 2*t*R.defect x y := by
  let z := plus y (scale t x)
  rw [dist_comm]
  refine ((R.dir x).prox (R y) (R z) ht).trans ?_
  have hd : dist (R z) (R y) ≤ t * dist 0 x := by
    refine (R.dist_le ..).trans ?_
    rw [dist_comm]
    exact le_of_eq (by simp [z,dist_zero_scale ht])
  have hs := R.pair_le_map (scale t x) z
  rw [J_scale _ ht, show z = plus (scale t x) y from plus_comm .., pair_plus_same,
      dist_zero_scale ht, pair_scale_left ht, plus_comm] at hs
  change _ ≤ t * R.J x (R z) at hs
  rw [dir_speed, ← (R.dir x).bus_sub 0 (R z) (R y), defect, J_def]
  rw [J_def] at hs
  linarith only [hs, pow_le_pow_left₀ dist_nonneg hd 2]

end Solar

/-! ## Shifts -/

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Zero X] [Based X]

private theorem pair_shift_left_aux (s : ℝ) (x y : X) :
    pair (shift s x) y = pair x y + s * vol y := by
  rw [pair, dist_comm 0 (shift s x), dist_sq_shift, dist_sq_shift, pair, vol_zero,
    dist_comm x 0]
  ring

private theorem pair_shift_right_aux (s : ℝ) (x y : X) :
    pair x (shift s y) = pair x y + s * vol x := by
  rw [CAT.pair_comm, pair_shift_left_aux, CAT.pair_comm]

variable [CAT0 X] [IsCone X]

private theorem vol_scale_aux {t : ℝ} (ht : 0 ≤ t) (x : X) :
    vol (scale t x) = t * vol x := by
  simpa [pair_shift_right_aux] using pair_scale_left ht x (shift 1 0)

private theorem scale_shift_aux {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (x : X) :
    scale t (shift s x) = shift (t*s) (scale t x) := by
  have H (a b : X) (h : ∀ z, pair a z = pair b z) : a = b := by
    have e := h a
    have e' := h b
    rw [pair_self,CAT.pair_comm] at e
    rw [pair_self] at e'
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [dist_sq_pair]
    linarith only [e,e']
  apply H
  intro z
  rw [pair_scale_left ht, pair_shift_left_aux, pair_shift_left_aux, pair_scale_left ht]
  ring

variable {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y]
    [CAT0 Y] [CompleteSpace Y] (R : Solar X Y)

omit [Loose X] [Based X] in
theorem Solar.J_of_pair_add {x x' : X} {z z' : Y} {c : ℝ}
    (h : ∀ t, 0 ≤ t → pair (R (scale t x)) z = pair (R (scale t x')) z' + t*c) :
    R.J x z = R.J x' z' + c := by
  apply le_antisymm
  · apply R.J_le _ _ (dist 0 z' ^ 2 / 2)
    intro t ht
    rw [h t ht]
    linarith only [R.pair_le_J ht x' z']
  · apply R.le_J _ _ 0
    intro t ht
    rw [h t ht]
    linarith only [R.J_le_pair ht x' z']

variable [Loose Y] [Based Y]

theorem Solar.J_shift_left (s : ℝ) (x : X) (z : Y) :
    R.J (shift s x) z = R.J x z + s * vol z :=
  R.J_of_pair_add fun t ht => by rw [scale_shift_aux ht, R.map_shift, pair_shift_left_aux, mul_assoc]

theorem Solar.J_shift_right (s : ℝ) (x : X) (z : Y) :
    R.J x (shift s z) = R.J x z + s * vol x :=
  R.J_of_pair_add fun t ht => by rw [pair_shift_right_aux, R.vol_map, vol_scale_aux ht]; ring

@[simp] theorem Solar.defect_shift_left (s : ℝ) (x y : X) :
    R.defect (shift s x) y = R.defect x y := by
  rw [Solar.defect,Solar.defect,R.J_shift_left,pair_shift_left_aux,R.vol_map]
  ring

@[simp] theorem Solar.defect_shift_right (s : ℝ) (x y : X) :
    R.defect x (shift s y) = R.defect x y := by
  rw [Solar.defect,Solar.defect,R.map_shift,R.J_shift_right,pair_shift_right_aux]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
