module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Gaussian

/-! Cube geometry & Gaussian estimates in a Euclidean model. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
open BSD.H

variable {P Q K L M : Type}

open Set Filter Topology
open scoped RealInnerProductSpace Classical
variable {n : ℕ}

open MeasureTheory ProbabilityTheory Frequency

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev D (n : ℕ) := EuclideanSpace ℝ (Option (Fin n))
abbrev Corner (n : ℕ) := Fin n → Bool

def sign : Bool → ℝ
  | true => 1
  | false => -1

def vertex (i : Corner n) : E n := .toLp 2 (fun k => sign (i k) / Real.sqrt n)

theorem vertex_norm (hn : 0 < n) (i : Corner n) : ‖vertex i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h (b : Bool) : (sign b)^2 = 1 := by cases b <;> norm_num [sign]
  simp [vertex, sq_abs, div_pow, h, hn.ne']

theorem vertex_injective (hn : 0 < n) :
    Function.Injective (vertex (n:=n)) := by
  intro i j hij
  funext k
  have ha : Real.sqrt (n:ℝ) ≠ 0 := by positivity
  have h : sign (i k) / Real.sqrt n = sign (j k) / Real.sqrt n :=
    congrArg (fun x : E n => x k) hij
  have := (div_left_inj' ha).mp h
  revert this
  cases (i k) <;> cases (j k) <;> norm_num [sign]

def embed (n : ℕ) : E n →ₗᵢ[ℝ] D n where
  toFun x := .toLp 2 fun k => k.elim 0 x.ofLp
  map_add' x y := by ext k; cases k <;> simp
  map_smul' t x := by ext k; cases k <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fintype.sum_option]

@[simp] theorem embed_none (x : E n) : embed n x none = 0 := rfl
@[simp] theorem embed_some (x : E n) (k) : embed n x (some k) = x k := rfl

variable {ι : Type} [Fintype ι]

theorem int_abs (k : ι) :
    Integrable (fun q : EuclideanSpace ℝ ι => |q k|) (stdGaussian _) := by
  simpa [EuclideanSpace.inner_single_left] using (int_lin (EuclideanSpace.single k (1:ℝ))).abs

theorem mean_abs (k : ι) :
    (∫ q : EuclideanSpace ℝ ι, |q k| ∂stdGaussian _) = 2 / zed ℝ := by
  let a := EuclideanSpace.single k (1:ℝ)
  have h (q : EuclideanSpace ℝ ι) : |q k| = max ⟪a,q⟫ 0 + max ⟪-a,q⟫ 0 := by
    simp [a, inner_neg_left, EuclideanSpace.inner_single_left]
  simp_rw [h]
  rw [integral_add,
    pos_part, pos_part]
  · simp [a]
    ring
  all_goals exact (int_lin _).sup (integrable_zero ..)

theorem width_cube (hn : 0 < n) (z : E n) :
    gwidth (Finset.univ.image fun i => z + vertex i) = 2 * Real.sqrt n := by
  let s := Finset.univ.image fun i => z + vertex i
  have hs : s.Nonempty := Finset.univ_nonempty.image ..
  have h (q : E n) : s.sup' hs (⟪·,q⟫) =
      ⟪z,q⟫ + (∑ k, |q k|) / Real.sqrt n := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [inner_add_left, add_le_add_iff_left, PiLp.inner_apply, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      change q k * (sign (i k) / Real.sqrt n) ≤ _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      cases i k
      · simpa [sign] using neg_le_abs (q k)
      · simpa [sign] using le_abs_self (q k)
    · let i : Corner n := fun k => decide (0 ≤ q k)
      have hi : z + vertex i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      refine le_trans ?_ (Finset.le_sup' _ hi)
      rw [inner_add_left, add_le_add_iff_left, PiLp.inner_apply, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      change _ ≤ q k * (sign (i k) / Real.sqrt n)
      rw [← mul_div_assoc]
      rcases lt_or_ge (q k) 0 with h|h
      · simp [abs_of_neg h, i, h.not_ge, sign]
      · simp [abs_of_nonneg h, i, h, sign]
  change gwidth s = _
  rw [gwidth_eq, _root_.dite_eq_left hs, ← zed_real]
  simp_rw [h]
  rw [integral_add (int_lin _), lin_mean, zero_add, integral_div, integral_finsetSum]
  · simp [mean_abs]
    field_simp [zed_pos.ne']
    rw [Real.sq_sqrt (by positivity)]
  · exact fun k _ => int_abs k
  · exact (integrable_finsetSum _ fun k _ => int_abs k).div_const _

def patch (i : Corner n) (R : ℝ) : Finset (D n) :=
  Finset.univ.image fun j => embed n (R • (vertex j - vertex i))

theorem patch_ne (i : Corner n) (R) : (patch i R).Nonempty := Finset.univ_nonempty.image ..

def gain (i : Corner n) (v : D n) (R : ℝ) : ℝ :=
  gwidth (insert v (patch i R)) - gwidth (patch i R)

/-- Reflections aligning two corners. -/
def toggle (i j : Corner n) : Option (Fin n) → ℝ
  | none => 1
  | some k => if i k = j k then 1 else -1

theorem toggle_abs (i j : Corner n) (k) : |toggle i j k| = 1 := by
  cases k
  · simp [toggle]
  · rw [toggle]; split <;> norm_num

def spin (i j : Corner n) : D n →ₗᵢ[ℝ] D n where
  toFun x := .toLp 2 fun k => toggle i j k * x k
  map_add' x y := by ext; simp [mul_add]
  map_smul' t x := by ext; simp [mul_left_comm]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [toggle_abs, -sq_abs]

theorem abs_spin (i j : Corner n) (x : D n) (k) : |spin i j x k| = |x k| := by
  simp [spin, toggle_abs]

def turnCorner (i j x : Corner n) : Corner n :=
  fun k => if i k = j k then x k else !(x k)

theorem spin_vertex (i j x : Corner n) :
    spin i j (embed n (vertex x)) = embed n (vertex (turnCorner i j x)) := by
  ext (_ | k)
  · simp [spin]
  · simp [spin, toggle, vertex, turnCorner]
    split <;> cases x k <;> simp [sign, neg_div]

theorem spin_gain (i j : Corner n) (v : D n) (R : ℝ) :
    gain j (spin i j v) R = gain i v R := by
  have hi : turnCorner i j i = j := by
    funext k
    unfold turnCorner; cases i k <;> cases j k <;> rfl
  have ht (x) : turnCorner i j (turnCorner i j x) = x := by
    funext k; simp [turnCorner]; split <;> simp
  have hp : patch j R = (patch i R).image (spin i j) := by
    ext y
    simp only [patch, Finset.image_image, Function.comp_def, map_smul, map_sub,
      spin_vertex, hi, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨turnCorner i j x, by rw [ht]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
  unfold gain
  rw [hp, ← Finset.image_insert, gwidth_image_impl, gwidth_image_impl]

def capTerm (i : Corner n) (v : D n) (R : ℝ) (q : D n) : ℝ :=
  let c := (patch i R).sup' (patch_ne i R) (⟪·,q⟫)
  max ⟪v,q⟫ c - c

theorem gain_eq (i : Corner n) (v : D n) (R : ℝ) :
    gain i v R = zed ℝ * ∫ q, capTerm i v R q ∂stdGaussian (D n) := by
  rw [gain, gwidth_eq, gwidth_eq, _root_.dite_eq_left (by simp), _root_.dite_eq_left (patch_ne ..),
    ← mul_sub, ← zed_real, ← integral_sub (int_support _) (int_support _)]
  simp_rw [Finset.sup'_insert (patch_ne i R)]
  rfl

theorem iterm (i : Corner n) (v : D n) (R : ℝ) :
    Integrable (capTerm i v R) (stdGaussian _) :=
  ((int_lin _).sup (int_support _)).sub (int_support _)

def major (v q : D n) : ℝ := ∑ k, |v k| * |q k|

theorem major_nonneg (v q : D n) : 0 ≤ major v q := by unfold major; positivity

theorem term_le (i j : Corner n) (v : D n) (R : ℝ) (q : D n) :
    capTerm j (spin i j v) R q ≤ major v q := by
  have hp : 0 ∈ patch j R := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp⟩
  have h := Finset.le_sup' (⟪·,q⟫) hp
  rw [inner_zero_left] at h
  unfold capTerm
  refine sub_le_iff_le_add.mpr (max_le ?_ (le_add_of_nonneg_left (major_nonneg ..)))
  refine le_add_of_le_of_nonneg ?_ h
  rw [PiLp.inner_apply]
  apply Finset.sum_le_sum
  intro k _
  change q k * spin i j v k ≤ _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_spin, mul_comm]

theorem imajor (v : D n) : Integrable (major v) (stdGaussian _) :=
  integrable_finsetSum _ fun k _ => (int_abs k).const_mul _

theorem mean_major (v : D n) :
    zed ℝ * (∫ q, major v q ∂stdGaussian _) ≤ 2 * Real.sqrt (n+1) * ‖v‖ := by
  unfold major
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, mean_abs, ← Finset.sum_mul]
    have : (∑ k, |v k|) ≤ Real.sqrt (n+1) * ‖v‖ := by
      rw [EuclideanSpace.norm_eq]
      simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => 1) (fun k => |v k|)
    have hz : 0 < zed ℝ := zed_pos
    field_simp
    exact this
  · exact fun k _ => (int_abs k).const_mul _

def capSum (i : Corner n) (v : D n) (R : ℝ) (q : D n) : ℝ :=
  ∑ j, capTerm j (spin i j v) R q

theorem eventual_pointwise (hn : 0 < n) (i : Corner n) (v : D n) :
    ∀ᵐ q ∂stdGaussian (D n), ∀ᶠ R in atTop, capSum i v R q ≤ major v q := by
  have h : ∀ᵐ q ∂stdGaussian (D n), ∀ j k, j ≠ k →
      ⟪embed n (vertex j),q⟫ ≠ ⟪embed n (vertex k),q⟫ := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr fun hjk => ?_
    simpa [inner_sub_left, sub_eq_zero] using gauss_ae_ne (sub_ne_zero.mpr
        ((embed n).injective.ne ((vertex_injective hn).ne hjk)))
  filter_upwards [h] with q hq
  obtain ⟨k, hk, hmax⟩ := Finset.univ.exists_max_image
    (fun j => ⟪embed n (vertex j),q⟫) Finset.univ_nonempty
  have hz : ∀ᶠ R in atTop, ∀ j, j ≠ k → capTerm j (spin i j v) R q = 0 := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
    have hp := sub_pos.mpr ((hmax j (Finset.mem_univ _)).lt_of_ne (hq j k hj))
    filter_upwards [eventually_ge_atTop (⟪spin i j v,q⟫ / _)]
      with R hR
    refine sub_eq_zero.mpr (max_eq_right ?_)
    have hm : embed n (R • (vertex k - vertex j)) ∈ patch j R :=
      Finset.mem_image_of_mem _ hk
    refine le_trans ?_ (Finset.le_sup' _ hm)
    rw [map_smul, real_inner_smul_left, map_sub, inner_sub_left]
    exact (div_le_iff₀ hp).mp hR
  filter_upwards [hz] with R hR
  rw [capSum, Finset.sum_eq_single k (fun j _ hj => hR j hj) (by simp)]
  exact term_le ..

/-- The marginal width bound. Summing sign-reflected increments inside
the Gaussian integral lets us use the a.e. unique winning corner directly,
without a conditional Gaussian calculation. -/
theorem gain_limit (hn : 0 < n) (i : Corner n) (v : D n) :
    ∃ f : ℝ → ℝ, (∀ R, Fintype.card (Corner n) * gain i v R ≤ f R) ∧
      ∃ b, Tendsto f atTop (𝓝 b) ∧ b ≤ 2 * Real.sqrt (n+1) * ‖v‖ := by
  have ii (R) : Integrable (capSum i v R) (stdGaussian _) :=
    integrable_finsetSum _ fun _ _ => iterm ..
  refine ⟨fun R => zed ℝ * ∫ q, max (capSum i v R q) (major v q) ∂stdGaussian _,
    fun R => ?_, _, ?_, mean_major v⟩
  · have h : zed ℝ * (∫ q, capSum i v R q ∂stdGaussian _) =
        Fintype.card (Corner n) * gain i v R := by
      unfold capSum
      rw [integral_finsetSum _ (fun _ _ => iterm ..), Finset.mul_sum]
      simp_rw [← gain_eq, spin_gain]
      simp
    rw [← h]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (ii R) ((ii R).sup (imajor v)) (fun _ => le_max_left ..)) zed_pos.le
  · apply Tendsto.const_mul
    let N : ℝ := Fintype.card (Corner n)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => (N+1)*major v q)
      (Eventually.of_forall fun R => ((ii R).sup (imajor v)).1)
      (Eventually.of_forall fun R => Eventually.of_forall fun q => ?_)
      ((imajor v).const_mul _) ?_
    · rw [Real.norm_of_nonneg ((major_nonneg ..).trans (le_max_right ..)), add_mul, one_mul]
      refine max_le (le_add_of_le_of_nonneg ?_ (major_nonneg ..))
        (le_add_of_nonneg_left (mul_nonneg (by unfold N; positivity) (major_nonneg ..)))
      simpa [capSum, N] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => term_le i j v R q)
    · filter_upwards [eventual_pointwise hn i v] with q hq
      exact tendsto_const_nhds.congr' (hq.mono fun R hR => (max_eq_right hR).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
