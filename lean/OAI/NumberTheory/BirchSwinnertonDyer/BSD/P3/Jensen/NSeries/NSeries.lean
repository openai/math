module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear

/-!
# Nuclear series estimates

The nuclearity condition on Taylor coefficients is an ideal. It holds
after recentering and implies locally uniform polynomial cost bounds,
also with arbitrarily strong linear decay weight in the degree.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Det Real Filter
open scoped ENNReal Topology

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {X Y Z : Entire C} {f g : X ⟶ Y}

namespace NSeries

theorem zero : NSeries (0 : X ⟶ Y) := by
  refine ⟨0, fun n t ht ↦ ?_⟩
  simp

theorem neg (hf : NSeries f) : NSeries (-f) := by
  simpa [NSeries] using hf

theorem const {A B : C} {a : A ⟶ B} (ha : Tame a) (h : Nuclear a) :
    NSeries (Entire.const ha) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, fun n t ht ↦ ?_⟩
  rw [Entire.const_series, Formal.const_apply]
  split
  · subst n; simpa using hq t ht
  · simp

/-- Uniform polynomial costs at radii with any linear decay weight. -/
theorem soft_coeffs (hf : NSeries f) (c : ℝ) :
    Soft 0 (fun n : ℕ ↦ -(c*n)) f.series := by
  obtain ⟨R, hR, h⟩ := weight_uniform_one (f.isEntire.coeffs (c+1))
  obtain ⟨q, hq⟩ := hf
  let x := Growth.id + Growth.const R
  refine soft_of_bound (f.isEntire.coeffs c)
    ⟨1 + q.comp (x + Growth.const c * x + Growth.id), fun n t ht ↦ ?_⟩
  rw [Growth.add_apply, Growth.one_apply]
  by_cases hn : t+R ≤ n
  · refine (ocost_mono _ ?_).trans ((h n).trans ?_)
    · linarith
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Growth.nonneg ..))
  · have hc : c*n ≤ |c| * (t+R) :=
      mul_le_mul (le_abs_self _) (le_of_not_ge hn) (by positivity) (abs_nonneg _)
    refine (ocost_mono _ ?_).trans ((hq n (|c| * (t+R)+t) (by positivity)).trans ?_)
    · linarith
    · simp [x, ht, abs_of_nonneg hR]
      exact ENNReal.ofReal_le_ofReal ((q.mono (by linarith)).trans
        (le_add_of_nonneg_left zero_le_one))

theorem soft (hf : NSeries f) : Soft 0 0 f.series :=
  (hf.soft_coeffs 0).of_le fun _ ↦ by simp

theorem of_soft (h : Soft 0 0 f.series) : NSeries f := by
  obtain ⟨q, hq⟩ := soft_bound h
  refine ⟨q, fun n t ht ↦ ?_⟩
  simp only [Pi.zero_apply, zero_sub] at hq
  exact (hq n t ht).trans (ENNReal.ofReal_le_ofReal (q.mono (by simp)))

theorem nuclear_coeff (hf : NSeries f) (n : ℕ) : Nuclear (f.series n) := by
  obtain ⟨q, hq⟩ := soft_bound hf.soft
  exact ⟨q, by simpa using hq n⟩

theorem add (hf : NSeries f) (hg : NSeries g) : NSeries (f+g) :=
  of_soft (soft_add hf.soft hg.soft)

theorem sub (hf : NSeries f) (hg : NSeries g) : NSeries (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} {a : ι → (X ⟶ Y)} {s : Finset ι}
    (h : ∀ i ∈ s, NSeries (a i)) : NSeries (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : NSeries (0 : X ⟶ Y))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma of_comp {g : Y ⟶ Z} (h : Soft 0 (fun j : ℕ × ℕ ↦ -(2*j.2))
    (fun j ↦ f.series j.2 ≫ g.series (j.1-j.2))) : NSeries (f ≫ g) := by
  let a (n i : ℕ) := if i ≤ n then f.series i ≫ g.series (n-i) else 0
  have ha : Soft 0 0 (fun n ↦ ∑' i, a n i) := by
    apply soft_tsum
    refine (h.of_le (fun j ↦ (zero_sub _).ge)).of_ocost_le ?_
    intro j t
    dsimp only [a]
    split
    · exact le_rfl
    · simp
  apply of_soft
  apply ha.congr
  intro n
  rw [Entire.comp_series, Formal.comp_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k ↦ f.series i ≫ g.series k)]
  rw [tsum_eq_sum (s := Finset.range n.succ)]
  · refine Finset.sum_congr rfl fun i hi ↦ _root_.ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)
  · exact fun i hi ↦ _root_.ite_eq_right (by simpa [Nat.lt_succ_iff] using hi)

theorem comp (hf : NSeries f) (g : Y ⟶ Z) : NSeries (f ≫ g) := by
  apply of_comp
  refine (soft_comp ((hf.soft_coeffs 2).reindex (fun j : ℕ × ℕ ↦ j.2))
    ((g.isEntire.coeffs 0).reindex (fun j : ℕ × ℕ ↦ j.1 - j.2))).of_le ?_
  simp

theorem precomp (hf : NSeries f) (g : Z ⟶ X) : NSeries (g ≫ f) := by
  apply of_comp
  refine (soft_precomp (hf.soft.reindex (fun j : ℕ × ℕ ↦ j.1 - j.2))
    ((g.isEntire.coeffs 2).reindex (fun j : ℕ × ℕ ↦ j.2))).of_le ?_
  simp

theorem of_id_left (h : Nuclear (𝟙 X.base)) (f : X ⟶ Y) : NSeries f := by
  have : NSeries (𝟙 X) := const (Tame.id _) h
  simpa using this.comp f

theorem of_id_right (h : Nuclear (𝟙 Y.base)) (f : X ⟶ Y) : NSeries f := by
  have : NSeries (𝟙 Y) := const (Tame.id _) h
  simpa using this.precomp f

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

theorem smul (hf : NSeries f) (c : 𝕜) : NSeries (c • f) := by
  simpa using hf.comp (c • 𝟙 Y)

variable {ι : Type*}

/-- Uniform recentered coefficient estimate on bounded sets. -/
theorem soft_center (hf : NSeries f)
    {z r : ι → 𝕜} {A B : ℝ} (hz : ∀ i, ‖z i‖ ≤ A) (hr : ∀ i, ‖r i‖ ≤ B)
    (c : ℝ) (n : ι → ℕ) :
    Soft 0 (fun i ↦ -(c*n i))
      (fun i ↦ ((Entire.center (z i) (r i)).map f).series (n i)) := by
  let d := A + B * exp c
  change Soft _ _ (fun i ↦ ∑' m, Formal.bin (z i) (r i) m (n i) • f.series m)
  apply soft_tsum
  apply soft_smul ((hf.soft_coeffs (2+d)).reindex (fun j : ι × ℕ ↦ j.2))
  rintro ⟨i, m⟩
  dsimp only
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub, show -(c*n i) - 2*m - -((2+d)*m) =
    m*d - (n i)*c by ring, exp_sub, le_div_iff₀ (exp_pos _), exp_nat_mul, exp_nat_mul]
  refine (Formal.norm_bin_mul_le _ _ _ _ (exp_pos c).le).trans
    (pow_le_pow_left₀ (by positivity) ?_ _)
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp d))
  exact add_le_add (hz i) (mul_le_mul_of_nonneg_right (hr i) (exp_pos c).le)

theorem center (hf : NSeries f) (z r : 𝕜) :
    NSeries ((Entire.center z r).map f) :=
  of_soft ((hf.soft_center (z := fun _ ↦ z) (r := fun _ ↦ r)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) 0 id).of_le (by simp))

theorem soft_eval (hf : NSeries f) {z : ι → 𝕜} {A : ℝ} (hz : ∀ i, ‖z i‖ ≤ A) :
    Soft 0 0 (fun i ↦ (Entire.eval (z i)).map f) := by
  refine ((hf.soft_center (r := fun _ ↦ 0) hz (fun _ ↦ le_rfl)
    0 (fun _ ↦ 0)).of_le (w' := 0) (by simp)).congr ?_
  intro i
  exact Formal.center_apply_zero ..

theorem nuclear_eval (hf : NSeries f) (z : 𝕜) :
    Nuclear ((Entire.eval z).map f) := by
  rw [Entire.eval_map, ← Formal.center_apply_zero f.series z 0]
  exact (hf.center z 0).nuclear_coeff 0

theorem pivot_eval {f : X ⟶ X} (hf : NSeries (f - 𝟙 _)) (z : 𝕜) :
    Pivot ((Entire.eval z).map f) := by
  simpa [Pivot] using hf.nuclear_eval z

/-- Continuity in nuclear mass. -/
theorem tendsto_massCost_eval (hf : NSeries f) (z : 𝕜) (t : ℝ) :
    Tendsto (fun w ↦ massCost ((Entire.eval w).map f - (Entire.eval z).map f) t)
      (𝓝 z) (𝓝 0) := by
  let a (w : 𝕜) : X.base ⟶ Y.base := (Entire.eval w).map f
  change Tendsto (fun w ↦ massCost (a w - a z) t) _ _
  apply tendsto_massCost_of_zero
  apply tendsto_massCost_zero
  · let K := {w : 𝕜 | ‖w‖ ≤ ‖z‖ + 1}
    have hw : Soft 0 0 (fun w : K ↦ a w) := hf.soft_eval (fun w ↦ w.2)
    have hz : Soft 0 0 (fun _ : K ↦ a z) := hf.soft_eval (fun _ ↦ le_rfl)
    obtain ⟨q, hq⟩ := soft_bound (soft_add hw (soft_neg hz))
    refine ⟨q, ?_⟩
    have hK : K ∈ 𝓝 z := continuous_norm.continuousAt (ge_mem_nhds (lt_add_one _))
    filter_upwards [hK] with w hw s hs
    simpa [sub_eq_add_neg] using hq ⟨w,hw⟩ s hs
  · exact tendsto_iff_ocost.mp (f.isEntire.continuous_eval.tendsto z)

end NSeries

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
