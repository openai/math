module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.InvertP
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The gauge seminorm upon inverting p

The unit ball in `InvertP p R` is the **image** of `R`. No torsion-freeness,
Hausdorffness or topology on R required.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Filter Topology

variable (p : Nat.Primes)

@[expose] def rad (i : ℤ) : ℝ := ‖(p : ℚ_[p])‖ ^ i

lemma rad_pos (i : ℤ) : 0 < rad p i :=
  zpow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)) _

lemma rad_zero : rad p 0 = 1 := zpow_zero _

lemma rad_add (i j : ℤ) : rad p (i+j) = rad p i * rad p j :=
  zpow_add₀ (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)) _ _

lemma rad_natCast (n : ℕ) : rad p n = ‖(p : ℚ_[p])‖ ^ n := zpow_natCast _ _

lemma rad_anti : StrictAnti (rad p) :=
  zpow_right_strictAnti₀
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)) Padic.norm_p_lt_one

lemma tendsto_rad_natCast :
    Tendsto (fun n : ℕ => rad p n) atTop (𝓝 0) := by
  simp only [rad_natCast]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one

namespace InvertP

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Integer powers of p after inverting p. -/
@[expose] def pp (i : ℤ) : InvertP p R :=
  ↑((isUnit_p p R).unit ^ i)

lemma pp_add (i j : ℤ) :
    pp p (i+j) = pp p i * pp p j (R := R) := by simp [pp, zpow_add]

lemma pp_zero : pp p 0 (R := R) = 1 := by simp [pp]

lemma pp_natCast (n : ℕ) : pp p n = (p : InvertP p R)^n := by simp [pp]

lemma pp_one : pp p 1 = (p : InvertP p R) := by simp [pp]

lemma pp_unit (i : ℤ) : IsUnit (pp p i (R := R)) := Units.isUnit _

lemma pp_mul_neg (i : ℤ) : pp p i * pp p (-i) = (1 : InvertP p R) := by
  rw [← pp_add, add_neg_cancel, pp_zero]

lemma pp_mul_cancel (i : ℤ) (x : InvertP p R) :
    pp p i * (pp p (-i) * x) = x := by rw [← mul_assoc, pp_mul_neg, one_mul]

lemma pp_neg_mul_cancel (i : ℤ) (x : InvertP p R) :
    pp p (-i) * (pp p i * x) = x := by rw [mul_left_comm, pp_mul_cancel]

lemma map_pp {F : Type*} [FunLike F (InvertP p R) (InvertP p S)]
    [RingHomClass F (InvertP p R) (InvertP p S)] (f : F) (i : ℤ) :
    f (pp p i) = pp p i := by
  have h (n : ℕ) : f (pp p n) = pp p n := by rw [pp_natCast, pp_natCast, map_pow, map_natCast]
  cases i with
  | ofNat n => exact h n
  | negSucc n =>
    change f (pp p (-(↑(n+1) : ℤ))) = pp p (-(↑(n+1) : ℤ))
    apply (pp_unit p (↑(n+1) : ℤ)).mul_left_cancel
    rw [pp_mul_neg, ← h, ← map_mul, pp_mul_neg, map_one]

variable {p}

private def filt (x : InvertP p R) (i : ℤ) : Prop :=
  ∃ a : R, x = pp p i * algebraMap _ _ a

private def test (x : InvertP p R) : Set ℝ :=
  {r | ∃ i : ℤ, filt x i ∧ rad p i = r}

private lemma filt_exists (x : InvertP p R) : ∃ i : ℤ, filt x i := by
  obtain ⟨n,a,h⟩ := clear p x
  exact ⟨-n, a, by rw [← h, ← pp_natCast, pp_neg_mul_cancel]⟩

private lemma test_nonempty (x : InvertP p R) : (test x).Nonempty := by
  obtain ⟨i,h⟩ := filt_exists x
  exact ⟨_, i, h, rfl⟩

private lemma test_lower (x : InvertP p R) : 0 ∈ lowerBounds (test x) := by
  rintro _ ⟨i,_,rfl⟩
  exact (rad_pos p i).le

private lemma filt_mono {x : InvertP p R} {i j : ℤ} (h : filt x j) (hij : i ≤ j) :
    filt x i := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨(p : R)^(j-i).toNat * a, ?_⟩
  rw [map_mul, map_pow, map_natCast, ← pp_natCast, Int.toNat_of_nonneg (by omega),
    ← mul_assoc, ← pp_add, add_sub_cancel]

private def v (x : InvertP p R) : ℝ := sInf (test x)

private lemma v_nonneg (x : InvertP p R) : 0 ≤ v x :=
  le_csInf (test_nonempty x) (test_lower x)

private lemma v_le (x : InvertP p R) (i : ℤ) :
    v x ≤ rad p i ↔ filt x i := by
  refine ⟨fun h => ?_, fun h => csInf_le ⟨_, test_lower x⟩ ⟨i,h,rfl⟩⟩
  have hl := h.trans_lt (rad_anti p (sub_one_lt i))
  obtain ⟨_, ⟨j,hj,rfl⟩, hj'⟩ := exists_lt_of_csInf_lt (test_nonempty x) hl
  exact filt_mono hj (by
    by_contra! he
    exact hj'.not_ge ((rad_anti p).antitone (by omega : j ≤ i-1)))

private lemma v_induction (x : InvertP p R) {P : ℝ → Prop} (h : IsClosed {a | P a})
    (hf : ∀ i : ℤ, filt x i → P (rad p i)) : P (v x) :=
  closure_minimal (by rintro _ ⟨i,hi,rfl⟩; exact hf i hi) h
    (csInf_mem_closure (test_nonempty x) ⟨_, test_lower x⟩)

private lemma v_zero : v (0 : InvertP p R) = 0 := by
  refine le_antisymm (ge_of_tendsto' (tendsto_rad_natCast p)
    (fun n => (v_le _ _).mpr ⟨0, by rw [map_zero, mul_zero]⟩)) (v_nonneg _)

private lemma v_neg_le (x : InvertP p R) : v (-x) ≤ v x := by
  refine v_induction x (isClosed_le continuous_const continuous_id) ?_
  rintro i ⟨a,rfl⟩
  exact (v_le _ _).mpr ⟨-a, by rw [map_neg, mul_neg]⟩

private lemma v_add (x y : InvertP p R) : v (x+y) ≤ max (v x) (v y) := by
  wlog h : v x ≤ v y
  · rw [add_comm, max_comm]
    exact this y x (le_of_not_ge h)
  rw [max_eq_right h]
  refine v_induction y (isClosed_le continuous_const continuous_id) (fun i hy => ?_)
  obtain ⟨a,rfl⟩ := (v_le _ _).mp (h.trans ((v_le _ _).mpr hy))
  obtain ⟨b,rfl⟩ := hy
  exact (v_le _ _).mpr ⟨a+b, by rw [map_add,mul_add]⟩

private lemma v_mul (x y : InvertP p R) : v (x*y) ≤ v x * v y := by
  refine v_induction x (isClosed_le continuous_const (continuous_id.mul continuous_const))
    (fun i hx => ?_)
  refine v_induction y (isClosed_le continuous_const (continuous_const.mul continuous_id))
    (fun j hy => ?_)
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  change _ ≤ rad p i * rad p j
  rw [← rad_add, v_le]
  exact ⟨a*b, by rw [map_mul, pp_add]; ring⟩

/-- Gauge seminorm with unit ball image of R. -/
def gaugeSeminorm (p : Nat.Primes) (R : Type*) [CommRing R] :
    AddGroupSeminorm (InvertP p R) where
  toFun := v
  map_zero' := v_zero
  add_le' x y := (v_add x y).trans (max_le
    (le_add_of_nonneg_right (v_nonneg _)) (le_add_of_nonneg_left (v_nonneg _)))
  neg' x := le_antisymm (v_neg_le x) (by simpa using v_neg_le (-x))

lemma gaugeSeminorm_mul (x y : InvertP p R) :
    gaugeSeminorm p R (x*y) ≤ gaugeSeminorm p R x * gaugeSeminorm p R y := by
  exact v_mul x y

instance : SeminormedCommRing (InvertP p R) where
  __ := (gaugeSeminorm p R).toSeminormedAddCommGroup
  __ := (inferInstance : CommRing (InvertP p R))
  norm_mul_le := gaugeSeminorm_mul

instance : IsUltrametricDist (InvertP p R) where
  dist_triangle_max x y z := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel x y z]
    exact v_add _ _

lemma norm_le_rad (x : InvertP p R) (i : ℤ) :
    ‖x‖ ≤ rad p i ↔ ∃ a : R, x = pp p i * algebraMap _ _ a := by
  exact v_le x i

lemma norm_le_one (x : InvertP p R) :
    ‖x‖ ≤ 1 ↔ ∃ a : R, algebraMap _ _ a = x := by
  rw [← rad_zero p, norm_le_rad, pp_zero]
  exact exists_congr fun _ => by rw [one_mul, eq_comm]

lemma norm_algebraMap_le (p : Nat.Primes) (x : R) :
    ‖algebraMap R (InvertP p R) x‖ ≤ 1 :=
  (norm_le_one _).mpr ⟨x,rfl⟩

lemma norm_pp_le (i : ℤ) : ‖pp p i (R := R)‖ ≤ rad p i :=
  (norm_le_rad _ _).mpr ⟨1, by rw [map_one, mul_one]⟩

lemma norm_pp_mul (i : ℤ) (x : InvertP p R) :
    ‖pp p i * x‖ = rad p i * ‖x‖ := by
  have h j (y : InvertP p R) : ‖pp p j * y‖ ≤ rad p j * ‖y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pp_le _) (norm_nonneg _))
  apply le_antisymm (h i x)
  have h' := h (-i) (pp p i * x)
  rw [pp_neg_mul_cancel] at h'
  refine (mul_le_mul_of_nonneg_left h' (rad_pos p i).le).trans ?_
  rw [← mul_assoc, ← rad_add, add_neg_cancel, rad_zero, one_mul]

lemma norm_p_pow_mul (n : ℕ) (x : InvertP p R) :
    ‖(p : InvertP p R)^n * x‖ = rad p n * ‖x‖ := by
  rw [← pp_natCast, norm_pp_mul]

lemma norm_map_le (f : R →+* S) (x : InvertP p R) : ‖map p f x‖ ≤ ‖x‖ := by
  change _ ≤ v x
  refine v_induction x (isClosed_le continuous_const continuous_id) ?_
  rintro i ⟨a,rfl⟩
  exact (norm_le_rad _ _).mpr ⟨f a, by rw [map_mul, map_pp, map_algebraMap]⟩

lemma continuous_map (p : Nat.Primes) (f : R →+* S) : Continuous (map p f) :=
  (AddMonoidHomClass.lipschitz_of_bound _ 1 (fun x => by simpa using norm_map_le f x)).continuous

lemma norm_mem (x : InvertP p R) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖ := by
  rcases (norm_nonneg x).eq_or_lt with h0|h0
  · exact ⟨0, by rw [norm_zero, h0]⟩
  have hr (i : ℤ) : (p : ℝ)^i = rad p (-i) := by rw [rad, Padic.norm_p, inv_zpow, zpow_neg, inv_inv]
  obtain ⟨n,hn1,hn2⟩ := exists_mem_Ioc_zpow h0
    (show 1 < (p : ℝ) by exact_mod_cast p.2.one_lt)
  rw [hr] at hn1 hn2
  refine ⟨(p : ℚ_[p]) ^ (-(n+1)), ?_⟩
  rw [norm_zpow]
  apply le_antisymm hn2
  refine le_csInf (test_nonempty x) ?_
  rintro _ ⟨i,hi,rfl⟩
  have hlt := hn1.trans_le ((norm_le_rad x i).mpr hi)
  apply (rad_anti p).antitone
  by_contra! he
  exact hlt.not_ge ((rad_anti p).antitone (by omega : -n ≤ i))

section Scalars

variable [Algebra ℤ_[p] R]

lemma algebraMap_zpow (i : ℤ) :
    algebraMap ℚ_[p] (InvertP p R) ((p : ℚ_[p])^i) = pp p i := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have h (n : ℕ) : algebraMap ℚ_[p] (InvertP p R) ((p : ℚ_[p])^(n : ℤ)) = pp p n := by
    rw [zpow_natCast, map_pow, map_natCast, pp_natCast]
  cases i with
  | ofNat n => exact h n
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1) : ℤ) from rfl]
    apply (pp_unit p (↑(n+1) : ℤ)).mul_left_cancel
    rw [pp_mul_neg, ← h, ← map_mul, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, map_one]

lemma norm_qp_le (a : ℚ_[p]) : ‖algebraMap ℚ_[p] (InvertP p R) a‖ ≤ ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  let i := a.valuation
  have hv : ‖a‖ = rad p i := by
    rw [Padic.norm_eq_zpow_neg_valuation ha, rad, Padic.norm_p, inv_zpow, zpow_neg]
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  let b : ℤ_[p] := ⟨a / (p : ℚ_[p])^i, by
    rw [norm_div, norm_zpow, hv]
    exact (div_self (rad_pos p i).ne').le⟩
  have he : a = (p : ℚ_[p])^i * algebraMap _ _ b :=
    (mul_div_cancel₀ _ (zpow_ne_zero _ hp)).symm
  rw [hv, norm_le_rad]
  refine ⟨algebraMap _ R b, ?_⟩
  rw [he, map_mul, algebraMap_zpow, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

instance : NormedAlgebra ℚ_[p] (InvertP p R) where
  norm_smul_le a x := by
    rw [Algebra.smul_def]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_qp_le a) (norm_nonneg _))

end Scalars

variable (p)

lemma norm_algebraMap_le_rad {x : R} {n : ℕ} (h : (p : R)^n ∣ x) :
    ‖algebraMap _ (InvertP p R) x‖ ≤ rad p n := by
  obtain ⟨a,rfl⟩ := h
  exact (norm_le_rad _ _).mpr ⟨a, by rw [map_mul, map_pow, map_natCast, pp_natCast]⟩

lemma norm_algebraMap_le_rad_iff (hp : IsRegular (p : R)) (x : R) (n : ℕ) :
    ‖algebraMap _ (InvertP p R) x‖ ≤ rad p n ↔ (p : R)^n ∣ x := by
  rw [norm_le_rad, pp_natCast, dvd_def]
  exact exists_congr fun _ => (by rw [← map_natCast (algebraMap R _), ← map_pow,
    ← map_mul, (injective p hp).eq_iff])

instance [IsPrecomplete (Ideal.span {(p : R)}) R] : CompleteSpace (InvertP p R) := by
  apply Metric.complete_of_convergent_controlled_sequences (fun n => rad p n)
    (fun n => rad_pos p _)
  intro f hf
  have h (n : ℕ) := (norm_le_rad (f (n+1) - f n) (n : ℤ)).mp
    (by rw [← dist_eq_norm]; exact (hf _ _ _ n.le_succ le_rfl).le)
  choose a ha using h
  let g (n : ℕ) := ∑ m ∈ Finset.range n, (p : R)^m * a m
  obtain ⟨y,hy⟩ := adic_limit (p : R) g (fun n => by
    unfold g; rw [Finset.sum_range_succ, add_sub_cancel_left]; exact dvd_mul_right _ _)
  refine ⟨f 0 + algebraMap _ _ y, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_rad_natCast p)
  have he (i : ℕ) : f i = f 0 + algebraMap _ _ (g i) := by
    induction i with
    | zero => simp [g]
    | succ i ih =>
      rw [show g (i+1) = g i + _ from Finset.sum_range_succ _ _, map_add,
        map_mul, map_pow, map_natCast, ← pp_natCast, ← ha, ← add_assoc, ← ih]
      abel
  rw [dist_comm, he n, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
  exact norm_algebraMap_le_rad p (hy n)

lemma t2Space [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsRegular (p : R)) :
    T2Space (InvertP p R) := by
  let : MetricSpace (InvertP p R) :=
    { (inferInstance : PseudoMetricSpace (InvertP p R)) with
      eq_of_dist_eq_zero := by
        intro x y h
        rw [dist_eq_norm] at h
        obtain ⟨a,ha⟩ := (norm_le_one (x-y)).mp (by rw [h]; exact zero_le_one)
        have hz : a = 0 := adic_zero (p : R) (fun n =>
          (norm_algebraMap_le_rad_iff p hp a n).mp (by rw [ha,h]; exact (rad_pos ..).le))
        rw [← sub_eq_zero, ← ha, hz, map_zero] }
  infer_instance

/-- Upgrade to a normed ring when separated. -/
@[expose, instance_reducible]
def normedCommRing [T0Space (InvertP p R)] : NormedCommRing (InvertP p R) where
  __ := (inferInstance : SeminormedCommRing (InvertP p R))
  __ := MetricSpace.ofT0PseudoMetricSpace _

end InvertP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
