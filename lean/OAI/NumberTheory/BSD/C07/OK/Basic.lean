module

public import OAI.NumberTheory.BSD.AG.Marks.Core
public import OAI.NumberTheory.BSD.C03.Lit.Budget
public import OAI.NumberTheory.RankCircuits.EC.Metric
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.Good

/-!
# Horizontal multiplier utilities

## Marker to literal level

`pluck` sends a raw marker value to a sequence of raw marker values indexed by
`D : ℕ+`. Algebraically this represents taking sections at literal widths,
via pullback by multiplication by D. Here we give basic lemmas for the raw values.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.Horiz

private def scale (D : ℕ+) (p : MarkPoint) : MarkPoint :=
  { p with coord := D.val • p.coord, rat := p.rat.nsmul _, cols := p.cols.smul _ }

public section

/-- Pull back a marker value by multiplication by D (the sequence, as D varies). -/
def pluck : MarkVal →ₐ[Kalg] (ℕ+ → MarkVal) where
  toFun s D p := s (scale D p)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma pluck_noBase {s t : MarkVal} (h : NoBase s t) (D : ℕ+) :
    NoBase (pluck s D) (pluck t D) :=
  fun p => h (scale D p)

lemma pluck_pullM {M : Width} (hm : RatBlock M) (s : MarkVal) (D : ℕ+) :
    pluck (pullM M s) D = pullM M (pluck s D) := by
  funext p
  change s ((scale D p).sub M) = s (scale D (p.sub M))
  refine congrArg s (MarkPoint.ext (by simp [scale]) (by simp [scale]) ?_)
  rw [MarkPoint.coord_sub hm]
  change M * (D.val • p.coord) = D.val • (p.sub M).coord
  rw [MarkPoint.coord_sub hm, mul_smul_comm]

lemma pullM_pluck {M : Width} (hm : RatBlock M) (s : MarkVal) (D : ℕ+) :
    pullM M (pluck s D) = pullM (D.val • M) s := by
  funext p
  change s (scale D (p.sub M)) = s (p.sub (D.val • M))
  refine congrArg s (MarkPoint.ext (by simp [scale]) (by simp [scale]) ?_)
  change D.val • (p.sub M).coord = _
  rw [MarkPoint.coord_sub hm, MarkPoint.coord_sub (hm.nsmul _), smul_mul_assoc]

/-! ## A standard bad-place budget -/

open Lit RankCircuits.EC Filter Real

variable {w : World}

private lemma onField_slack (E : Geo) {F} :
    OnField F (fun w => log (E.slack w)) := by
  intro w w' h
  have he := OnField.base h
  cases w <;> cases w' <;> cases he <;> rfl

/-- Static budget from the EC norm slack, supported at infinity and bad primes. -/
def logSlack (E : Geo) : Budget ⊤ :=
  Budget.of_av (F := ⊥) bot_le (fun w => log (E.slack w)) (onField_slack E) (by
    filter_upwards [goodPrimes_cofinite E] with p hp e
    rw [E.slack_good e hp, log_one])

lemma logSlack_apply (E : Geo) (w : World) : logSlack E w = log (E.slack w) := by rfl

lemma logSlack_nonneg (E : Geo) : 0 ≤ logSlack E :=
  Budget.le_def.mpr fun w => log_nonneg (E.one_le_slack w)

lemma onField_logSlack (E : Geo) {F} : OnField F (logSlack E) :=
  onField_slack E

@[simp] lemma exp_logSlack (E : Geo) (w : World) : exp (logSlack E w) = E.slack w :=
  exp_log (zero_lt_one.trans_le (E.one_le_slack w))

lemma logSlack_good {E : Geo} {p : Nat.Primes} (hp : E.Good p) (hw : w.base = some p) :
    logSlack E w = 0 := by
  cases w <;> cases hw
  rw [logSlack_apply, E.slack_good _ hp, log_one]

end

end OAI.NumberTheory.BSD.Horiz

@[expose] public section

/-! ## Scalar size bounds up to adelically vanishing error -/

namespace OAI.NumberTheory.BSD.Lit

open RankCircuits.EC Filter Real ShaFiniteness
open scoped Topology

/-- Scalar analogue of `Space.Mat.Bound`. `u D w` is the size, e.g. sup norm,
at place w; and `b` the normalized log allowance. -/
def Allow (u : ℕ+ → World → ℝ) (b : World → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ D in dlarge,
    ∃ g : World → ℝ, WFinite g ∧ (∀ w, 0 ≤ g w) ∧ asum g ≤ ε ∧
        ∀ w, u D w ≤ exp ((K D : ℝ) * (b w + g w))

namespace Allow

variable {u v : ℕ+ → World → ℝ} {b c : World → ℝ}

lemma bound (h : Allow u b) {X Y : Space} {A : X.Mat Y}
    (ha : ∀ᶠ D in dlarge, ∀ w : World, ∀ i j, w.v (A D i j) ≤ u D w) :
    A.Bound b := by
  intro ε hε
  filter_upwards [ha, h ε hε]
  rintro D ha ⟨g, hg, hg₀, he, h⟩
  exact ⟨g, hg, hg₀, he, fun w i j => (ha w i j).trans (h w)⟩

lemma of_le (hu : Allow u b) (hv : ∀ᶠ D in dlarge, ∀ w, v D w ≤ u D w) :
    Allow v b := by
  intro ε hε
  filter_upwards [hv, hu ε hε]
  rintro D h ⟨g, hg, h₀, e, H⟩
  exact ⟨g, hg, h₀, e, fun w => (h w).trans (H w)⟩

lemma mono (hu : Allow u b) (h : ∀ w, b w ≤ c w) : Allow u c := by
  intro ε hε
  filter_upwards [hu ε hε]
  rintro D ⟨g, hg, h₀, e, H⟩
  exact ⟨g, hg, h₀, e, fun w => (H w).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by gcongr; exact h w) (Nat.cast_nonneg _)))⟩

lemma of_exact (h : ∀ᶠ D in dlarge, ∀ w, u D w ≤ exp (K D * b w)) :
    Allow u b := by
  intro ε hε
  filter_upwards [h] with D hd
  refine ⟨0, .zero, fun _ => le_rfl, ?_, fun w => ?_⟩
  · exact asum_zero.le.trans hε.le
  · rw [Pi.zero_apply, add_zero]
    exact hd w

lemma of_budget_error {Ω : Amb} {g : ℕ+ → Budget Ω}
    (hg : ∀ᶠ D in dlarge, 0 ≤ g D)
    (he : Tendsto (fun D => (g D).degree) dlarge (𝓝 0))
    (h : ∀ᶠ D in dlarge, ∀ w, u D w ≤ exp (K D * (b w + g D w))) :
    Allow u b := by
  intro ε hε
  filter_upwards [hg, he.eventually (ge_mem_nhds hε), h] with D hg he h
  exact ⟨g D, (g D).wFinite, Budget.le_def.mp hg, he, h⟩

variable {Ω : Amb} {e : ℕ+ → ℝ}

lemma of_small_error (d : Budget Ω) (he : Tendsto e dlarge (𝓝 0))
    (h : ∀ᶠ D in dlarge, ∀ w, u D w ≤ exp (K D * (b w + e D * d w))) :
    Allow u b := by
  apply of_budget_error (g := fun D => |e D| • |d|)
  · exact Eventually.of_forall (fun _ => Budget.le_def.mpr fun _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · simpa using he.abs.mul_const |d|.degree
  · filter_upwards [h] with D hd w
    refine (hd w).trans (exp_le_exp.mpr ?_)
    rw [Budget.smul_apply, Budget.abs_apply, ← abs_mul]
    gcongr
    exact le_abs_self _

lemma of_small_log (d : Budget Ω)
    (he : Tendsto (fun D => e D / K D) dlarge (𝓝 0))
    (h : ∀ᶠ D in dlarge, ∀ w, u D w ≤ exp (K D * b w + e D * d w)) :
    Allow u b := by
  apply of_small_error d he
  filter_upwards [h] with D hd w
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (K_pos D).ne')]
  exact hd w

lemma static (d : Budget Ω) : Allow (fun _ w => exp (d w)) 0 := by
  apply of_small_log d (e := fun _ => 1)
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp K_tendsto)
  · simp

lemma max (hu : Allow u b) (hv : Allow v b) :
    Allow (fun D w => max (u D w) (v D w)) b := by
  intro ε hε
  filter_upwards [hu _ (half_pos hε), hv _ (half_pos hε)]
  rintro D ⟨g, hg, g₀, e, h⟩ ⟨g', hg', g₀', e', h'⟩
  refine ⟨fun w => g w + g' w, hg.add hg', fun w => add_nonneg (g₀ w) (g₀' w), ?_, fun w => ?_⟩
  · rw [asum_add]
    exact (add_le_add e e').trans_eq (add_halves _)
  · refine max_le ((h w).trans ?_) ((h' w).trans ?_)
    · gcongr
      exact le_add_of_nonneg_right (g₀' w)
    · gcongr
      exact le_add_of_nonneg_left (g₀ w)

lemma mul (hu : Allow u b) (hv : Allow v c)
    (hv₀ : ∀ᶠ D in dlarge, ∀ w, 0 ≤ v D w) :
    Allow (fun D w => u D w * v D w) (b+c) := by
  intro ε hε
  filter_upwards [hv₀, hu _ (half_pos hε), hv _ (half_pos hε)]
  rintro D hv₀ ⟨g, hg, g₀, e, h⟩ ⟨g', hg', g₀', e', h'⟩
  refine ⟨fun w => g w + g' w, hg.add hg', fun w => add_nonneg (g₀ w) (g₀' w), ?_, fun w => ?_⟩
  · rw [asum_add]
    exact (add_le_add e e').trans_eq (add_halves _)
  · rw [Pi.add_apply, add_add_add_comm, mul_add, exp_add]
    exact mul_le_mul (h w) (h' w) (hv₀ w) (exp_pos _).le

lemma mul_static (hu : Allow u b) (d : Budget Ω) :
    Allow (fun D w => u D w * exp (d w)) b := by
  simpa only [add_zero] using hu.mul (static d)
    (Eventually.of_forall fun _ _ => (exp_pos _).le)

end Allow

end OAI.NumberTheory.BSD.Lit
