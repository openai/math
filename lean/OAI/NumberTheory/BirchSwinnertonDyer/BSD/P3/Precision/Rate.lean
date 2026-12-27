module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cost
public import Mathlib.Order.Filter.Ultrafilter.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter BSD.P3.Vol
open scoped ENNReal Topology

namespace BSD.P3.Precision

/-- Precision ultrafilter. -/
structure Index where
  U : Ultrafilter ℕ
  free : (U : Filter ℕ) ≤ atTop

instance : Inhabited Index where
  default := ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩

/-- Cost o(n). -/
abbrev Negl (a : ℕ → ℝ≥0∞) : Prop :=
  Tendsto (fun n => a n / n) atTop (𝓝 0)

namespace Negl

variable {a b : ℕ → ℝ≥0∞}

theorem const {x : ℝ≥0∞} (h : x ≠ ∞) : Negl (fun _ => x) := by
  have l := ENNReal.Tendsto.div (a := x) tendsto_const_nhds (Or.inr ENNReal.top_ne_zero)
    ENNReal.tendsto_nat_nhds_top (Or.inr h)
  simpa [Negl] using l

theorem mono (hb : Negl b) (h : ∀ᶠ n in atTop, a n ≤ b n) : Negl a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) (h.mono fun _ h => ENNReal.div_le_div_right h _)

theorem add (ha : Negl a) (hb : Negl b) : Negl (fun n => a n + b n) := by
  simpa [Negl, ENNReal.add_div] using Tendsto.add ha hb

end Negl

theorem eventually_exp_gain {s t : ℝ} (h : s < t) (C : ℝ) :
    ∀ᶠ (n : ℕ) in atTop, C * Real.exp (s * n) ≤ Real.exp (t * n) := by
  have h' : Tendsto (fun n : ℕ => Real.exp ((t-s)*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h))
  filter_upwards [h' (eventually_ge_atTop C)] with n hn
  change C ≤ Real.exp ((t-s)*n) at hn
  rwa [sub_mul, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hn

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
variable {X Y Z : ℕ → C}

def HasRate (r : ℝ) (f : ∀ n : ℕ, X n ⟶ Y n) : Prop :=
  ∀ t > r, Negl (fun n => ocost (f n) (t * n))

abbrev IsGood (f : ∀ n : ℕ, X n ⟶ Y n) := HasRate 0 f

abbrev IsTiny (f : ∀ n : ℕ, X n ⟶ Y n) := HasRate (-1) f

namespace HasRate

variable {r s : ℝ} {f f' : ∀ n, X n ⟶ Y n}

theorem zero : HasRate r (fun n => (0 : X n ⟶ Y n)) := by
  intro t _
  simp [Negl]

theorem neg (h : HasRate r f) : HasRate r (fun n => -f n) := by
  intro t ht
  simp only [ocost_neg]
  exact h t ht

theorem mono (h : HasRate r f) (hrs : r ≤ s) : HasRate s f :=
  fun _ ht => h _ (hrs.trans_lt ht)

theorem congr (h : HasRate r f) (he : ∀ᶠ n in atTop, f n = f' n) :
    HasRate r f' := by
  intro t ht
  apply (h t ht).congr'
  filter_upwards [he] with n hn
  rw [hn]

theorem add (h : HasRate r f) (h' : HasRate r f') : HasRate r (fun n => f n + f' n) := by
  intro t ht
  obtain ⟨u, hu, hut⟩ := exists_between ht
  refine Negl.mono (Negl.add (h u hu) (h' u hu)) ?_
  filter_upwards [eventually_exp_gain hut 2] with n hn
  exact ocost_add _ _ (by rwa [← two_mul])

theorem sub (h : HasRate r f) (h' : HasRate r f') : HasRate r (fun n => f n - f' n) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem comp_add {g : ∀ n, Y n ⟶ Z n} (hf : HasRate r f) (hg : HasRate s g) :
    HasRate (r + s) (fun n => f n ≫ g n) := by
  intro t ht
  obtain ⟨u, hu, hus⟩ := exists_between (show r < t-s by linarith)
  refine Negl.mono (Negl.add (hf u hu) (hg (t-u) (by linarith))) (Eventually.of_forall fun n => ?_)
  convert ocost_comp (f n) (g n) (u * n) ((t-u) * n) using 2
  ring

theorem comp_right {g : ∀ n, Y n ⟶ Z n} (hf : HasRate r f) (hg : IsGood g) :
    HasRate r (fun n => f n ≫ g n) := by
  simpa using hf.comp_add hg

theorem comp_left {g : ∀ n, Y n ⟶ Z n} (hg : HasRate r g) (hf : IsGood f) :
    HasRate r (fun n => f n ≫ g n) := by
  simpa using comp_add hf hg

theorem of_bound (c : ℝ) (h : Negl (fun n => ocost (f n) (r*n+c))) :
    HasRate r f := by
  intro t ht
  refine Negl.mono h ?_
  filter_upwards [eventually_exp_gain ht (Real.exp c)] with n hn
  exact ocost_mono _ (by rwa [← Real.exp_le_exp, add_comm, Real.exp_add])

theorem id : IsGood (fun n => 𝟙 (X n)) := by
  intro t ht
  refine Negl.mono (Negl.const ENNReal.zero_ne_top) (Eventually.of_forall fun n => ?_)
  exact (ocost_id _ (mul_nonneg ht.le (Nat.cast_nonneg _))).le

theorem const {X Y : C} (f : X ⟶ Y) : IsGood (fun _ => f) := by
  obtain ⟨c, hc⟩ := ((ocost_tendsto f).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  refine of_bound c ?_
  simpa using Negl.const (show ocost f c ≠ ∞ from ne_of_lt hc)

end HasRate

theorem IsGood.comp {f : ∀ n, X n ⟶ Y n} {g : ∀ n, Y n ⟶ Z n}
    (hf : IsGood f) (hg : IsGood g) : IsGood (fun n => f n ≫ g n) :=
  hf.comp_right hg

theorem IsTiny.good {f : ∀ n, X n ⟶ Y n} (h : IsTiny f) : IsGood f :=
  h.mono (by norm_num)

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
