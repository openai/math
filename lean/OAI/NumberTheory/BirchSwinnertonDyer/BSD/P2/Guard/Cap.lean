module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OrbitMove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI

/-!
# Evaluating capped sums

Two pieces, both applied to the weight multiplied by the least radius:

* `base` sums over the orbit and normalizes by inertia;
* `shell` averages over one time and upper-group coset.
  This part is integrated over the common upper ramification segment.

Both pieces restrict exactly to lower levels by Herbrand and Frobenius
compatibility. The common ramification segment may be smaller upstairs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2

namespace Guard

open Level

variable {F K : Level}

section Parts

variable (w : FPlace F)

def base (b : F.Time) (f : F.Time → ℝ≥0∞) : ℝ≥0∞ :=
  (index w : ℝ≥0∞)⁻¹ * ∑' z : orbit w b, f z

def shell (b : F.Time) (u : ℝ) (f : F.Time → ℝ≥0∞) : ℝ≥0∞ :=
  density w u * ∑' σ : w.upper ℚ u, f ⟨b.t,b.g*σ⟩

lemma shell_const (b u) (c : ℝ≥0∞) : shell w b u (fun _ => c) = c := by
  simp [shell, density, ENat.card_eq_coe_natCard]
  exact ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by simp)

lemma base_mono {b f g} (h : ∀ z ∈ orbit w b, f z ≤ g z) :
    base w b f ≤ base w b g :=
  mul_le_mul_right (ENNReal.tsum_le_tsum fun (z : orbit w b) => h z z.prop) _

lemma base_add (b) (f g) :
    base w b (fun z => f z + g z) = base w b f + base w b g := by
  simp [base, ENNReal.tsum_add, mul_add]

lemma base_scale (b f) (c : ℝ≥0∞) :
    base w b (fun z => c * f z) = c * base w b f := by
  simp [base, ENNReal.tsum_mul_left, mul_left_comm]

lemma upper_orbit (b : F.Time) (u : ℝ) (σ : w.upper ℚ u) :
    (⟨b.t,b.g*σ⟩ : F.Time) ∈ orbit w b := by
  apply (sameOrbit_iff_of_eq ?_).mpr
  swap; · rfl
  simpa using w.upper_le ℚ u σ.prop

lemma shell_mono {b u f g} (h : ∀ z ∈ orbit w b, f z ≤ g z) :
    shell w b u f ≤ shell w b u g :=
  mul_le_mul_right (ENNReal.tsum_le_tsum fun σ => h _ (upper_orbit w b u σ)) _

lemma shell_le {b u f c} (h : ∀ z ∈ orbit w b, f z ≤ c) : shell w b u f ≤ c :=
  (shell_mono w (g := fun _ => c) h).trans_eq (shell_const ..)

private lemma shell_eq (b : F.Time) {u} (hu : 0 < u) (f) :
    shell w b u f =
      ∑' z : orbit w b, (indices w (some b) (some z)).indicator (density w) u * f z := by
  let φ (σ : w.upper ℚ u) : orbit w b := ⟨_, upper_orbit w b u σ⟩
  have inj : Function.Injective φ := by
    intro σ τ h
    apply Subtype.ext
    exact mul_left_cancel (congrArg (fun z : orbit w b => z.val.g) h)
  rw [← inj.tsum_eq, shell, ← ENNReal.tsum_mul_left]
  · apply tsum_congr
    intro σ
    rw [indicator_of_mem]
    simp [φ,hu]
  · intro z hz
    have : u ∈ indices w (some b) (some z) := by
      by_contra h
      exact hz (by simp [indicator_of_notMem h])
    exact ⟨⟨_,this.2.2⟩, Subtype.ext (TimeType.ext this.2.1 (mul_inv_cancel_left ..))⟩

private lemma integral_shell {b x} (hx : x ∈ points (orbit w b)) (y) (f) :
    (∫⁻ u in indices w x y, shell w (x.getD b) u f) =
      ∑' z : orbit w b, (∫⁻ u in indices w x y ∩ indices w x (some z), density w u) * f z := by
  rcases x with _ | x
  · simp
  rw [some_mem_points] at hx
  simp only [Option.getD_some]
  rw [← orbit_eq_of_mem hx]
  rw [setLIntegral_congr_fun (measurableSet_indices ..)
    (fun u hu => shell_eq w x (indices_subset w _ _ hu) f)]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro z
    have hm := measurableSet_indices w (some x) (some z)
    rw [lintegral_mul_const _ ((measurable_density w).indicator hm),
      lintegral_indicator hm, Measure.restrict_restrict hm, inter_comm]
  · exact fun z => (((measurable_density w).indicator (measurableSet_indices ..)).mul_const _).aemeasurable

/-- Kernel acting on nonnegative functions. -/
def cap (b : F.Time) (x y : Point F) (f : F.Time → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z : orbit w b, f z * min (M w x y) (M w x (some z))

lemma cap_eq {b x} (hx : x ∈ points (orbit w b)) (y f) :
    cap w b x y f =
      let g (z : F.Time) := min (min (radius x) (radius y)) (radius (some z)) * f z
      ENNReal.ofReal (period w) *
        (base w b g + ∫⁻ u in indices w x y, shell w (x.getD b) u g) := by
  dsimp only
  rw [integral_shell w hx, base, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  unfold cap
  apply tsum_congr
  intro z
  rw [min_M, ← min_assoc]
  ring

end Parts

section Restriction

open Common

/-- Nonnegative expectation. -/
private def avg {α : Type} [Finite α] (d : Law α) (f : α → ℝ≥0∞) :=
  ∑' a, ENNReal.ofReal (d a) * f a

private lemma avg_map {α β : Type} [Finite α] [Finite β] (d : Law α)
    (i : α → β) (f) : avg (d.map i) f = avg d (fun a => f (i a)) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have map_eq (b : β) : ENNReal.ofReal (d.map i b) =
      ∑ a, if i a = b then ENNReal.ofReal (d a) else 0 := by
    rw [Law.map_apply, Law.expect_eq, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro a _
      split <;> simp
    · exact fun a _ => mul_nonneg (d.nonneg _) (by split <;> simp)
  unfold avg
  simp only [tsum_fintype, map_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

private lemma base_avg (w : FPlace F) (b f) :
    base w b f = ∑' k : ℤ, avg (w.frobDist ℚ k) (fun σ => f (wind w b k σ)) := by
  classical
  rw [base, tsum_orbit, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [tsum_subtype _ (fun σ => f (wind w b k σ)), ← ENNReal.tsum_mul_left, avg]
  apply tsum_congr
  intro σ
  rw [FPlace.frobDist_apply, indicator_apply]
  split
  · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast]
    rfl
  · simp

private lemma shell_avg (w : FPlace F) (b u f) :
    shell w b u f = avg (w.ramDist ℚ u) (fun σ => f ⟨b.t,b.g*σ⟩) := by
  classical
  rw [shell]
  erw [tsum_subtype (w.upper ℚ u) (fun σ => f ⟨b.t,b.g*σ⟩),
    ← ENNReal.tsum_mul_left, avg]
  apply tsum_congr
  intro σ
  rw [FPlace.ramDist_apply, indicator_apply]
  simp only [SetLike.mem_coe]
  split
  · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast]
    rfl
  · simp

variable (h : F ≤ K) (w : FPlace K)

lemma base_restr (b) (f : F.Time → ℝ≥0∞) :
    base w b (fun z => f (restrTime h z)) =
      base (belowF h w) (restrTime h b) f := by
  rw [base_avg, base_avg]
  apply tsum_congr
  intro k
  have e : (w.frobDist ℚ k).map (restr h) = (belowF h w).frobDist ℚ k :=
    letI : Algebra F K := (incl h).toAlgebra
    FPlace.map_frobDist ..
  rw [← e, avg_map]
  simp only [restrTime_wind]

lemma shell_restr (b u) (f : F.Time → ℝ≥0∞) :
    shell w b u (fun z => f (restrTime h z)) =
      shell (belowF h w) (restrTime h b) u f := by
  have e : (w.ramDist ℚ u).map (restr h) = (belowF h w).ramDist ℚ u :=
    letI : Algebra F K := (incl h).toAlgebra
    FPlace.map_ramDist ..
  rw [shell_avg, shell_avg, ← e, avg_map]
  simp

lemma cap_restr_le {b x} (hx : x ∈ points (orbit w b)) (y) (f : F.Time → ℝ≥0∞) :
    cap w b x y (fun z => f (restrTime h z)) ≤
      cap (belowF h w) (restrTime h b) (restrPoint h x) (restrPoint h y) f := by
  have e : (restrPoint h x).getD (restrTime h b) = restrTime h (x.getD b) := by
    cases x <;> rfl
  rw [cap_eq w hx, cap_eq _ (restrPoint_mem_orbit h w hx)]
  simp only [period_below, radius_restrPoint, e, ← base_restr, ← shell_restr]
  exact mul_le_mul_right
    (add_le_add le_rfl (lintegral_mono_set (indices_subset_restr h w x y))) _

lemma cap_restr_eq {b x} (hx : x ∈ points (orbit w b)) {y}
    (hi : indices w x y = indices (belowF h w) (restrPoint h x) (restrPoint h y))
    (f : F.Time → ℝ≥0∞) :
    cap w b x y (fun z => f (restrTime h z)) =
      cap (belowF h w) (restrTime h b) (restrPoint h x) (restrPoint h y) f := by
  have e : (restrPoint h x).getD (restrTime h b) = restrTime h (x.getD b) := by
    cases x <;> rfl
  rw [cap_eq w hx, cap_eq _ (restrPoint_mem_orbit h w hx)]
  simp only [period_below, radius_restrPoint, e, ← base_restr, ← shell_restr, hi]
  rfl

/-- Pushforward identity for the uncapped kernel on the orbit.
Useful in particular away from the diagonal, with `f` vanishing
at the restricted basepoint. -/
lemma tsum_orbit_M_restr (x) (f : F.Time → ℝ≥0∞) :
    ∑' y : orbit w x, f (restrTime h y) * M w (some x) (some y) =
    ∑' y : orbit (belowF h w) (restrTime h x), f y *
      M (belowF h w) (some (restrTime h x)) (some y) := by
  simpa [cap] using cap_restr_eq h w
    (show some x ∈ points (orbit w x) by simp)
    (y := some x) (by simp) f

end Restriction

section Estimates

variable (w : FPlace F)

lemma cap_le_base {b x} (hx : x ∈ points (orbit w b)) {y}
    (hi : indices w x y = ∅) {f g}
    (hg : ∀ z ∈ orbit w b, min (min (radius x) (radius y)) (radius (some z)) * f z ≤ g z) :
    cap w b x y f ≤ ENNReal.ofReal (period w) * base w b g := by
  rw [cap_eq w hx]
  simp only [hi, setLIntegral_empty, add_zero]
  exact mul_le_mul_right (base_mono w hg) _

lemma cap_le {b x} (hx : x ∈ points (orbit w b)) {y U f} {C Y : ℝ≥0∞}
    (hi : indices w x y ⊆ Ioc 0 U)
    (hc : base w b (fun z => radius (some z) * f z) ≤ C)
    (hy : ∀ z, radius (some z) * f z ≤ Y) :
    cap w b x y f ≤ ENNReal.ofReal (period w) * (C + Y * ENNReal.ofReal U) := by
  rw [cap_eq w hx]
  apply mul_le_mul_right
  refine add_le_add ((base_mono w ?_).trans hc) ?_
  · exact fun _ _ => mul_le_mul_left (min_le_right ..) _
  · calc
      _ ≤ ∫⁻ _ in indices w x y, Y :=
        lintegral_mono (fun _ => shell_le w (fun z _ =>
          (mul_le_mul_left (min_le_right ..) _).trans (hy z)))
      _ ≤ ∫⁻ _ in Ioc 0 U, Y := lintegral_mono_set hi
      _ = _ := by simp

lemma base_le {b f} {Y : ℝ≥0∞} {m : ℕ}
    (hy : ∀ z ∈ orbit w b, f z ≤ Y)
    (hs : ∀ x y, f x ≠ 0 → f y ≠ 0 → y.t - x.t < m * period w) :
    base w b f ≤ m * Y := by
  let A := orbit w b ∩ Function.support f
  obtain ⟨hf,hc⟩ := orbit_ncard (A := A) inter_subset_left
    (fun x hx y hy => hs x y hx.2 hy.2)
  have := hf.to_subtype
  have h : (∑' z : orbit w b, f z) ≤ (index w) * ((m : ℝ≥0∞) * Y) := by
    calc
      _ ≤ ∑' z : A, Y := by
        rw [tsum_subtype, tsum_subtype _ (fun _ => Y)]
        apply ENNReal.tsum_le_tsum
        intro z
        by_cases hz : z ∈ orbit w b
        · by_cases h : f z = 0
          · simp [h,hz]
          · simpa [hz, show z ∈ A from ⟨hz,h⟩] using hy z hz
        · simp [hz]
      _ = (A.ncard : ℝ≥0∞) * Y := by
        rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENat.toENNReal_coe, Nat.card_coe_set_eq]
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm (index w : ℝ≥0∞)]
        exact mul_le_mul_left (by exact_mod_cast hc) _
  exact (mul_le_mul_right h _).trans_eq
    (ENNReal.inv_mul_cancel_left (index_pos' w).ne' (by simp))

lemma base_tsum {α : Type*} (b) (f : α → F.Time → ℝ≥0∞) :
    base w b (fun z => ∑' i, f i z) = ∑' i, base w b (f i) := by
  unfold base
  rw [ENNReal.tsum_comm, ENNReal.tsum_mul_left]

open Real in
lemma base_half_line {T : ℝ} {C : ℝ≥0∞} {f : F.Time → ℝ≥0∞}
    (ht : ∀ z, f z ≠ 0 → z.t ≤ T)
    (hc : ∀ z, f z ≤ ENNReal.ofReal (exp z.t) * C) (b) :
    base w b f ≤ ENNReal.ofReal (exp T) * C * 2 := by
  let L := log 2
  have hl : 0 < L := log_pos (by norm_num)
  let I (n : ℕ) := {z : F.Time | T - z.t ∈ Ico (n*L) ((n+1)*L)}
  let A (n : ℕ) := ENNReal.ofReal (exp T) * C * 2⁻¹^n
  let g (n : ℕ) := (I n).indicator (fun _ => A n)
  have hfg (z : F.Time) : f z ≤ ∑' n, g n z := by
    by_cases hz : f z = 0
    · simp [hz]
    let n := ⌊(T-z.t)/L⌋₊
    have hi : z ∈ I n :=
      ⟨(le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (ht z hz)) hl.le)),
       (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)⟩
    refine le_trans (hc z) (le_trans ?_ (ENNReal.le_tsum n))
    simp only [g, indicator_of_mem hi, A]
    rw [mul_right_comm _ C]
    apply mul_le_mul_left
    calc
      _ ≤ ENNReal.ofReal (exp (T + n * (-L))) :=
        ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hi.1]))
      _ = _ := by
        rw [exp_add, exp_nat_mul, exp_neg, exp_log (by norm_num : (0:ℝ)<2),
          ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
  calc
    _ ≤ base w b (fun z => ∑' n, g n z) := base_mono w (fun _ _ => hfg _)
    _ = ∑' n, base w b (g n) := base_tsum ..
    _ ≤ ∑' n, A n := ENNReal.tsum_le_tsum fun n => by
      rw [← one_mul (A n), ← Nat.cast_one]
      apply base_le
      · intro z _
        by_cases hz : z ∈ I n <;> simp [g,hz]
      · have hi {z} (hz : g n z ≠ 0) : z ∈ I n := by
          by_contra ho
          exact hz (indicator_of_notMem ho _)
        intro x y hx hy
        rw [Nat.cast_one, one_mul]
        refine lt_of_lt_of_le (b := L) ?_ (log_two_le_period w)
        linarith [(hi hx).2,(hi hy).1]
    _ = _ := by simp [A, ENNReal.tsum_mul_left]

end Estimates

end Guard
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
