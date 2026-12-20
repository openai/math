module

public import OAI.NumberTheory.HeckeWeil.AR.Shift
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.HeckeWeil.AR.Cone
public import Mathlib.Analysis.Real.Sqrt

/-!
# Splitting off an axis

The Euclidean axis formulas for `Axial`, including the affine laws `len_chord`
and `chord_shift`. Also covers zero-speed axes (all formulas work; then shifts are
trivial). And their interactions with cone arithmetic for `AxialCone`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {X : Type*} [Axial X]

lemma size_sq_shift (x : X) (s : ℝ) :
    size (shift x s) ^ 2 = size x ^ 2 + 2 * s * len x + rate X * s ^ 2 := by
  rw [size, dist_sq_shift, len_zero, sub_zero, dist_origin]

lemma size_sq_anchor (t : ℝ) :
    size (anchor t : X) ^ 2 = rate X * t ^ 2 := by
  rw [anchor, size_sq_shift, size_zero, len_zero]
  ring

lemma pair_shift_left (x y : X) (s : ℝ) :
    pair (shift x s) y = pair x y + s * len y := by
  rw [pair, size_sq_shift, dist_sq_shift, pair]
  ring

lemma pair_shift_right (x y : X) (s : ℝ) :
    pair x (shift y s) = pair x y + s * len x := by
  rw [pair_comm, pair_shift_left, pair_comm]

@[simp] lemma pair_anchor (x : X) (s : ℝ) :
    pair x (anchor s) = s * len x := by
  rw [anchor, pair_shift_right, pair_zero_right, zero_add]

@[simp] lemma pair_anchor_left (s : ℝ) (x : X) :
    pair (anchor s) x = s * len x := by rw [pair_comm, pair_anchor]

lemma size_anchor (t : ℝ) :
    size (anchor t : X) = Real.sqrt (rate X) * |t| := by
  apply (sq_eq_sq₀ (size_nonneg _) (by positivity)).mp
  rw [size_sq_anchor, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]

lemma abs_len_sub (x y : X) :
    |len x - len y| ≤ Real.sqrt (rate X) * dist x y := by
  simpa [size_anchor] using abs_pair_sub_right (anchor 1) x y

lemma abs_len_le (x : X) :
    |len x| ≤ Real.sqrt (rate X) * size x := by
  simpa [dist_origin] using abs_len_sub x 0

lemma axialLen_lipschitz :
    LipschitzWith ⟨_, Real.sqrt_nonneg (rate X)⟩ (len : X → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    exact abs_len_sub x y

instance : ContinuousLen X := ⟨axialLen_lipschitz.continuous⟩

lemma dist_sq_shift_right (x y : X) (s : ℝ) :
    dist x (shift y s) ^ 2 = dist x y ^ 2 + 2 * s * (len y - len x) + rate X * s ^ 2 := by
  rw [dist_comm, dist_sq_shift, dist_comm]

lemma dist_sq_shift_both (x y : X) (s t : ℝ) :
    dist (shift x s) (shift y t) ^ 2 =
      dist x y ^ 2 + 2 * (s - t) * (len x - len y) + rate X * (s - t) ^ 2 := by
  rw [dist_sq_shift, dist_sq_shift_right, len_shift]
  ring

@[simp] lemma dist_shift (x y : X) (s : ℝ) :
    dist (shift x s) (shift y s) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_sq_shift_both]

lemma shift_isometry (s : ℝ) : Isometry (fun x : X => shift x s) :=
  Isometry.of_dist_eq fun x y => dist_shift x y s

lemma dist_shift_left (x y : X) (s : ℝ) : dist (shift x s) y = dist x (shift y (-s)) := by
  rw [← dist_shift _ _ (-s), shift_shift_neg]

lemma dist_shift_self (x : X) (s t : ℝ) :
    dist (shift x s) (shift x t) = Real.sqrt (rate X) * |s - t| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_sq_shift_both, dist_self, mul_pow, Real.sq_sqrt rate_nonneg, sq_abs]
  ring

lemma dist_to_shift (x : X) (s : ℝ) :
    dist (shift x s) x = Real.sqrt (rate X) * |s| := by
  simpa using dist_shift_self x s 0

lemma dist_anchor (s t : ℝ) :
    dist (anchor s : X) (anchor t) = Real.sqrt (rate X) * |s - t| :=
  dist_shift_self _ _ _

lemma lipschitz_shift :
    LipschitzWith (1 + ⟨_, Real.sqrt_nonneg (rate X)⟩)
      (fun p : X × ℝ => shift p.1 p.2) := by
  refine LipschitzWith.uncurry (f := shift) (fun s => (shift_isometry s).lipschitzWith) ?_
  exact fun x => .of_dist_le_mul fun s t => by rw [dist_shift_self, Real.dist_eq]; exact le_rfl

@[fun_prop] lemma continuous_shift :
    Continuous (fun p : X × ℝ => shift p.1 p.2) :=
  lipschitz_shift.continuous

lemma _root_.Filter.Tendsto.shift {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {a : X} {b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => shift (f i) (g i)) l (𝓝 (shift a b)) :=
  tendsto_op AR.shift continuous_shift hf hg

@[fun_prop] lemma _root_.Continuous.shift {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => shift (f i) (g i)) :=
  continuous_op AR.shift continuous_shift hf hg

@[fun_prop] lemma continuous_anchor : Continuous (anchor : ℝ → X) :=
  continuous_const.shift continuous_id

lemma slope_zero {m b : ℝ} (h : ∀ s : ℝ, s * m ≤ b) : m = 0 := by
  by_contra hm
  have := h ((b + 1) / m)
  rw [div_mul_cancel₀ _ hm] at this
  linarith

/-- Length is affine: test CN against every anchor to force a zero slope. -/
lemma len_chord (x y : X) (t : I) :
    len (chord x y t) = (1 - (t : ℝ)) * len x + t * len y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply slope_zero (b :=
    (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 - (1 - (t : ℝ)) * t * dist x y ^ 2 -
      size (chord x y t) ^ 2)
  intro s
  have h := cn x y t (shift 0 (s / 2))
  simp only [dist_sq_shift, dist_origin_left, len_zero] at h
  linarith

lemma chord_shift (x y : X) (s t : ℝ) (u : I) :
    chord (shift x s) (shift y t) u =
      shift (chord x y u) ((1 - (u : ℝ)) * s + u * t) := by
  symm
  have h₁ := unitInterval.nonneg u
  have h₂ := unitInterval.one_minus_nonneg u
  apply eq_chord <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [dist_sq_shift_both, len_chord, mul_pow, dist_sq_shift_both]
  · rw [dist_chord_left]; exact le_of_eq (by ring)
  · rw [dist_chord_right]; exact le_of_eq (by ring)

lemma shift_chord (x y : X) (t : I) (s : ℝ) :
    shift (chord x y t) s = chord (shift x s) (shift y s) t :=
  (shift_isometry s).map_chord x y t

lemma chord_anchor (s t : ℝ) (u : I) :
    chord (anchor s : X) (anchor t) u = anchor ((1 - (u : ℝ)) * s + u * t) := by
  simpa [anchor] using chord_shift (0 : X) 0 s t u

lemma len_halfChord (x y : X) :
    len (halfChord x y) = (len x + len y) / 2 := by
  rw [halfChord_eq, len_chord, coe_halfTime]
  ring

end

section
variable {X : Type*} [AxialCone X]

lemma len_dil {t : ℝ} (ht : 0 ≤ t) (x : X) : len (dil t x) = t * len x := by
  simpa using pair_dil_left ht x (anchor 1)

lemma dil_shift {t : ℝ} (ht : 0 ≤ t) (x : X) (s : ℝ) :
    dil t (shift x s) = shift (dil t x) (t * s) := by
  apply pair_ext
  intro z
  rw [pair_dil_left ht, pair_shift_left, pair_shift_left, pair_dil_left ht]
  ring

lemma dil_anchor {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    dil t (anchor s : X) = anchor (t * s) := by
  simp [anchor, dil_shift ht]

@[simp] lemma len_cadd (x y : X) : len (cadd x y) = len x + len y := by
  rw [cadd, len_dil (by norm_num), len_halfChord]
  ring

lemma cadd_shift (x y : X) (s t : ℝ) :
    cadd (shift x s) (shift y t) = shift (cadd x y) (s + t) := by
  rw [cadd_eq, chord_shift, dil_shift (by norm_num), cadd_eq, coe_halfTime]
  congr 1
  ring

lemma cadd_shift_left (x y : X) (s : ℝ) : cadd (shift x s) y = shift (cadd x y) s := by
  simpa using cadd_shift x y s 0

lemma cadd_shift_right (x y : X) (s : ℝ) : cadd x (shift y s) = shift (cadd x y) s := by
  simpa using cadd_shift x y 0 s

@[simp] lemma cadd_anchor (x : X) (s : ℝ) : cadd x (anchor s) = shift x s := by
  rw [anchor, cadd_shift_right, cadd_zero]

@[simp] lemma anchor_cadd (s : ℝ) (x : X) : cadd (anchor s) x = shift x s := by
  rw [cadd_comm, cadd_anchor]

end
end OAI.NumberTheory.HeckeWeil.AR
