module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Axis
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology Set

namespace BSD.CAT

/-!
# Euclidean products and axes

Binary product as `WithLp 2 (X × Y)`; finite products `PiLp 2 X`.
-/

open WithLp

scoped instance (priority := low) {p : ENNReal} {V : Type*} [Nonempty V] :
    Nonempty (WithLp p V) := ⟨toLp p (Classical.arbitrary V)⟩

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

lemma prod_dist_sq (x y : WithLp 2 (X × Y)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [prod_dist_eq_add (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

private lemma mix_of_cn [CAT0 X] {x y z : X} {t : ℝ} (ht : t ∈ Icc 0 1)
    (h : ∀ a, dist a z ^ 2 ≤
      (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2) :
    mix t x y = z := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply (h _).trans
  rw [dist_mix_right ht, dist_comm, dist_mix_left ht]
  exact le_of_eq (by ring)

section
variable [CAT0 X] [CAT0 Y]

private lemma prod_cn {t : ℝ} (ht : t ∈ Icc 0 1) (x y a : WithLp 2 (X × Y)) :
    dist a (toLp 2 (mix t x.fst y.fst, mix t x.snd y.snd)) ^ 2 ≤
      (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  simp only [prod_dist_sq, toLp_fst, toLp_snd]
  exact (add_le_add (dist_mix_sq_le ht ..) (dist_mix_sq_le ht ..)).trans (le_of_eq (by ring))

instance : CAT0 (WithLp 2 (X × Y)) where
  exists_strong ht x y := ⟨_, prod_cn ht x y⟩

lemma prod_mix (t : ℝ) (x y : WithLp 2 (X × Y)) :
    mix t x y = toLp 2 (mix t x.fst y.fst, mix t x.snd y.snd) := by
  simpa only [mix_clip] using mix_of_cn (clip_mem t) (prod_cn (clip_mem t) x y)

@[simp] lemma fst_mix (t : ℝ) (x y : WithLp 2 (X × Y)) :
    (mix t x y).fst = mix t x.fst y.fst := by rw [prod_mix]; rfl

@[simp] lemma snd_mix (t : ℝ) (x y : WithLp 2 (X × Y)) :
    (mix t x y).snd = mix t x.snd y.snd := by rw [prod_mix]; rfl

end

lemma isometry_of_dist_sq {f : X → Y}
    (hf : ∀ x y, dist (f x) (f y) ^ 2 = dist x y ^ 2) : Isometry f :=
  .of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hf x y)

lemma isometry_fst_fixed (x : X) : Isometry (fun y : Y ↦ toLp 2 (x,y)) :=
  isometry_of_dist_sq fun _ _ ↦ by simp [prod_dist_sq]

lemma isometry_snd_fixed (y : Y) : Isometry (fun x : X ↦ toLp 2 (x,y)) :=
  isometry_of_dist_sq fun _ _ ↦ by simp [prod_dist_sq]

section

variable {ι : Type*} [Fintype ι] {Z : ι → Type*} [∀ i, MetricSpace (Z i)]

lemma pi_dist_sq (x y : PiLp 2 Z) : dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

variable [∀ i, CAT0 (Z i)]

private lemma pi_cn {t : ℝ} (ht : t ∈ Icc 0 1) (x y a : PiLp 2 Z) :
    dist a (toLp 2 fun i ↦ mix t (x i) (y i)) ^ 2 ≤
      (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  simp only [pi_dist_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ dist_mix_sq_le ht ..

instance : CAT0 (PiLp 2 Z) where
  exists_strong ht x y := ⟨_, pi_cn ht x y⟩

lemma pi_mix (t : ℝ) (x y : PiLp 2 Z) :
    mix t x y = toLp 2 fun i ↦ mix t (x i) (y i) := by
  simpa only [mix_clip] using mix_of_cn (clip_mem t) (pi_cn (clip_mem t) x y)

@[simp] lemma pi_mix_apply (t : ℝ) (x y : PiLp 2 Z) (i : ι) :
    (mix t x y) i = mix t (x i) (y i) := by rw [pi_mix]

end

namespace Direction

variable (D : Direction X) (E : Direction Y)

def prod : Direction (WithLp 2 (X × Y)) where
  flow x t := toLp 2 (D.flow x.fst t, E.flow x.snd t)
  speed := √(D.speed^2 + E.speed^2)
  ray x s t hs ht := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [prod_dist_sq]
    simp only [toLp_fst, toLp_snd, D.ray _ hs ht, E.ray _ hs ht, mul_pow,
      Real.sq_sqrt (show 0 ≤ D.speed^2+E.speed^2 by positivity), mul_add]
  start x _ ht := by rw [D.start _ ht, E.start _ ht]; rfl
  short x y t := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [prod_dist_sq, prod_dist_sq]
    exact add_le_add
      (pow_le_pow_left₀ dist_nonneg (D.short _ _ _) 2)
      (pow_le_pow_left₀ dist_nonneg (E.short _ _ _) 2)

lemma prod_flow (x : WithLp 2 (X × Y)) (t : ℝ) :
    (D.prod E).flow x t = toLp 2 (D.flow x.fst t, E.flow x.snd t) := rfl

@[simp] lemma prod_speed_sq : (D.prod E).speed^2 = D.speed^2 + E.speed^2 :=
  Real.sq_sqrt (by positivity)

@[simp] lemma prod_bus (x y : WithLp 2 (X × Y)) :
    (D.prod E).bus x y = D.bus x.fst y.fst + E.bus x.snd y.snd := by
  apply tendsto_nhds_unique ((D.prod E).q_lim x y)
  apply ((D.q_lim _ _).add (E.q_lim _ _)).congr
  intro t
  simp only [q, prod_flow, prod_dist_sq, toLp_fst, toLp_snd, prod_speed_sq]
  ring

lemma prod_dist_sq_dir [CAT0 X] [CAT0 Y] [Nonempty X] [Nonempty Y]
    (D' : Direction X) (E' : Direction Y) :
    dist (D.prod E) (D'.prod E') ^ 2 = dist D D' ^ 2 + dist E E' ^ 2 := by
  let x := Classical.arbitrary (WithLp 2 (X × Y))
  apply tendsto_nhds_unique (((D.prod E).dist_lim (D'.prod E') x x).pow 2)
  apply (((D.dist_lim D' x.fst x.fst).pow 2).add ((E.dist_lim E' x.snd x.snd).pow 2)).congr
  intro t
  simp only [div_pow, prod_flow, prod_dist_sq, toLp_fst, toLp_snd, add_div]

end Direction

namespace Axis
variable (A : Axis X) (B : Axis Y)

def prod : Axis (WithLp 2 (X × Y)) where
  atTime t := toLp 2 (A t,B t)
  speed := √(A.speed^2+B.speed^2)
  dist_eq s t := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [prod_dist_sq]
    simp only [toLp_fst,toLp_snd,dist_eq,mul_pow,
      Real.sq_sqrt (show 0 ≤ A.speed^2+B.speed^2 by positivity), mul_add]

@[simp] lemma prod_apply (t : ℝ) : A.prod B t = toLp 2 (A t,B t) := rfl

@[simp] lemma prod_speed_sq : (A.prod B).speed^2 = A.speed^2+B.speed^2 :=
  Real.sq_sqrt (by positivity)

variable [CAT0 X] [CompleteSpace X] [CAT0 Y] [CompleteSpace Y]

@[simp] lemma prod_pos : (A.prod B).pos = A.pos.prod B.pos := by
  apply Direction.ext _ _ ((A.prod B) 0)
  intro t ht
  simp only [pos_flow _ ht, Direction.prod_flow] -- do not simp prod_apply too early
  simp [pos_flow _ ht]

@[simp] lemma prod_neg : (A.prod B).neg = A.neg.prod B.neg :=
  A.rev.prod_pos B.rev

@[simp] lemma prod_cost (x : WithLp 2 (X × Y)) :
    (A.prod B).cost x = A.cost x.fst + B.cost x.snd := by
  simp [cost]
  ring

@[simp] lemma prod_par (x : WithLp 2 (X × Y)) :
    x ∈ (A.prod B).par ↔ x.fst ∈ A.par ∧ x.snd ∈ B.par := by
  simp [par, add_eq_zero_iff_of_nonneg (A.cost_nonneg x.fst) (B.cost_nonneg x.snd)]

lemma prod_shift (t : ℝ) (x : WithLp 2 (X × Y)) :
    (A.prod B).shift t x = toLp 2 (A.shift t x.fst,B.shift t x.snd) := by
  simp [shift,Direction.prod_flow]

end Axis

section Tensor
variable {Z : Type*} [MetricSpace Z]

/-- Convenience predicate to use products without mentioning `WithLp`. -/
structure IsTensor (f : X → Y → Z) : Prop where
  dist_sq : ∀ x y x' y', dist (f x y) (f x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2

namespace IsTensor

variable {f : X → Y → Z} (hf : IsTensor f)
include hf

lemma isometry : Isometry (fun p : WithLp 2 (X × Y) ↦ f p.fst p.snd) :=
  isometry_of_dist_sq fun _ _ ↦ by rw [hf.dist_sq,prod_dist_sq]

lemma isometry_left (y : Y) : Isometry (fun x ↦ f x y) :=
  isometry_of_dist_sq fun _ _ ↦ by simp [hf.dist_sq]

lemma isometry_right (x : X) : Isometry (f x) :=
  isometry_of_dist_sq fun _ _ ↦ by simp [hf.dist_sq]

lemma dist_le (x : X) (y : Y) (x' : X) (y' : Y) :
    dist (f x y) (f x' y') ≤ dist x x' + dist y y' := by
  simpa only [(hf.isometry_left y).dist_eq x x', (hf.isometry_right x').dist_eq y y']
    using dist_triangle (f x y) (f x' y) (f x' y')

lemma continuous : Continuous (fun p : X × Y ↦ f p.1 p.2) :=
  hf.isometry.continuous.comp (prod_continuous_toLp ..)

lemma tendsto {ι : Type*} {l : Filter ι} {x : ι → X} {y : ι → Y} {x₀ : X} {y₀ : Y}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i ↦ f (x i) (y i)) l (𝓝 (f x₀ y₀)) :=
  (hf.continuous.tendsto (x₀,y₀)).comp (hx.prodMk_nhds hy)

lemma injective {x x' : X} {y y' : Y} (h : f x y = f x' y') : x = x' ∧ y = y' := by
  have he : toLp 2 (x,y) = toLp 2 (x',y') := hf.isometry.injective h
  exact ⟨congrArg WithLp.fst he, congrArg WithLp.snd he⟩

variable [CAT0 X] [CAT0 Y] [CAT0 Z]

lemma map_mix (t : ℝ) (x : X) (y : Y) (x' : X) (y' : Y) :
    f (mix t x x') (mix t y y') = mix t (f x y) (f x' y') := by
  simpa using hf.isometry.catMix t (toLp 2 (x,y)) (toLp 2 (x',y'))

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] {A : Axis X} {B : Axis Y} {C : Axis Z}
    (h : ∀ t, f (A t) (B t) = C t)
include h

lemma par_iff (x : X) (y : Y) : f x y ∈ C.par ↔ x ∈ A.par ∧ y ∈ B.par := by
  simpa using (A.prod B).isometry_par C hf.isometry h (toLp 2 (x,y))

lemma map_pos_flow (x : X) (y : Y) (t : ℝ) :
    f (A.pos.flow x t) (B.pos.flow y t) = C.pos.flow (f x y) t := by
  simpa [Direction.prod_flow] using
    (A.prod B).isometry_pos_flow C hf.isometry h (toLp 2 (x,y)) t

lemma map_neg_flow (x : X) (y : Y) (t : ℝ) :
    f (A.neg.flow x t) (B.neg.flow y t) = C.neg.flow (f x y) t :=
  hf.map_pos_flow (A := A.rev) (B := B.rev) (C := C.rev) (fun _ ↦ h _) x y t

lemma map_shift (x : X) (y : Y) (t : ℝ) :
    f (A.shift t x) (B.shift t y) = C.shift t (f x y) := by
  rw [Axis.shift, Axis.shift, hf.map_pos_flow h, hf.map_neg_flow h]
  rfl

lemma pos_bus (x : X) (y : Y) (x' : X) (y' : Y) :
    C.pos.bus (f x y) (f x' y') = A.pos.bus x x' + B.pos.bus y y' := by
  simpa using (A.prod B).pos.bus_map C.pos hf.isometry
    ((A.prod B).isometry_pos_flow C hf.isometry h)
    (toLp 2 (x,y)) (toLp 2 (x',y'))

lemma neg_bus (x : X) (y : Y) (x' : X) (y' : Y) :
    C.neg.bus (f x y) (f x' y') = A.neg.bus x x' + B.neg.bus y y' :=
  hf.pos_bus (A := A.rev) (B := B.rev) (C := C.rev) (fun _ ↦ h _) x y x' y'

end IsTensor

end Tensor

end BSD.CAT

end OAI.NumberTheory.BirchSwinnertonDyer
