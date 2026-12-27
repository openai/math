module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.DirectSum
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Ultralimit weights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology
open scoped ENNReal

/-- Nonnegative weight of a cost at scale d (used at positive scale). -/
def fire (d : ℝ) (a : WithBot ℝ) : ℝ≥0∞ := wbExp (wbScale d⁻¹ a)

@[simp] theorem fire_bot (d) : fire d ⊥ = 0 := rfl

theorem fire_coe (d x : ℝ) : fire d (↑x) = ENNReal.ofReal (Real.exp (x/d)) := by
  rw [fire, wbScale_coe, div_eq_inv_mul, ← wbExp_coe]
  simp

@[simp] theorem fire_zero (d) : fire d 0 = 1 := by simp [fire]

@[simp] theorem fire_add (d x y) : fire d (x+y) = fire d x * fire d y := by
  simp [fire, wbScale_add]

theorem fire_mono {d} (hd : 0 ≤ d) : Monotone (fire d) :=
  fun _ _ h => ENNReal.coe_le_coe.mpr <| wbExp.monotone <| wbScale_mono (by positivity) h

theorem fire_rpow {d e} (hd : 0 < d) (he : 0 < e) (x) :
    (fire d x) ^ (d/e) = fire e x := by
  induction x with
  | bot => rw [fire_bot, fire_bot, ENNReal.zero_rpow_of_pos (by positivity)]
  | coe x =>
    rw [fire_coe, fire_coe, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hd.ne']


theorem tendsto_ennrpow {I : Type*} {l : Filter I} {x : I → ℝ≥0∞} {y : I → ℝ}
    {a b} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun i => x i ^ y i) l (𝓝 (a ^ b)) := by
  apply ENNReal.logHomeomorph.isEmbedding.tendsto_nhds_iff.mpr
  simp only [Function.comp_def, ENNReal.logHomeomorph_apply, ENNReal.log_rpow]
  apply EReal.Tendsto.mul (EReal.tendsto_coe.mpr hy)
    ((ENNReal.continuous_log.tendsto _).comp hx) <;> simp [hb]

theorem fire_lse {d} (hd : 0 < d) {I : Type*} [Fintype I] (f : I → WithBot ℝ) :
    fire d (lse d f) = ∑ i, fire d (f i) := by
  change (wbExpScaled d hd _ : ℝ≥0∞) = _
  rw [wbExpScaled_lse hd, finsum_eq_sum_of_fintype, ENNReal.ofNNReal_finsetSum]
  rfl

variable {J : Type} (u : Ultrafilter J)

/-- Family of costs, with a real-valued centering. -/
def weight (u : Ultrafilter J) (d : ℝ) (s : J → ℝ) (x : J → WithBot ℝ) : ℝ≥0∞ :=
  limUnder u (fun j => fire d (x j + ↑(-s j)))

theorem weight_lim (d s x) : Tendsto (fun j => fire d (x j + ↑(-s j))) u
    (𝓝 (weight u d s x)) :=
  (u.map _).le_nhds_lim


variable {u} {d e : ℝ} {s t : J → ℝ} {x y : J → WithBot ℝ}

theorem weight_rpow (hd : 0 < d) (he : 0 < e) :
    weight u d s x ^ (d/e) = weight u e s x := by
  apply tendsto_nhds_unique _ (weight_lim ..)
  simpa only [fire_rpow hd he] using
    (weight_lim u d s x).ennrpow_const (d/e)

/-- Also true if the scale varies. -/
theorem weight_lim' (hd : 0 < d) {w : J → ℝ} (hw : Tendsto w u (𝓝 d)) (s x) :
    Tendsto (fun j => fire (w j) (x j + ↑(-s j))) u (𝓝 (weight u d s x)) := by
  have h : Tendsto (fun j => d / w j) u (𝓝 1) := by
    simpa [hd.ne'] using! (tendsto_const_nhds (x:=d)).div hw hd.ne'
  have k := tendsto_ennrpow (weight_lim u d s x) h one_ne_zero
  rw [ENNReal.rpow_one] at k
  refine k.congr' ?_
  filter_upwards [hw.eventually (lt_mem_nhds hd)] with j hj
  exact fire_rpow hd hj _

theorem weight_mono' (hd : 0 ≤ d) (h : ∀ᶠ j in u, x j ≤ y j) :
    weight u d s x ≤ weight u d s y :=
  le_of_tendsto_of_tendsto (weight_lim ..) (weight_lim ..)
    (h.mono fun _ hj => fire_mono hd (by gcongr))

theorem weight_mono (hd : 0 ≤ d) (h : x ≤ y) : weight u d s x ≤ weight u d s y :=
  weight_mono' hd (Eventually.of_forall h)

attribute [local simp ←] WithBot.coe_add


theorem weight_add
    (hx : weight u d s x ≠ 0 ∨ weight u d t y ≠ ∞)
    (hy : weight u d t y ≠ 0 ∨ weight u d s x ≠ ∞) :
    weight u d (s+t) (x+y) = weight u d s x * weight u d t y := by
  refine tendsto_nhds_unique (weight_lim ..)
    ((ENNReal.Tendsto.mul (weight_lim ..) hx (weight_lim ..) hy).congr (fun j => ?_))
  rw [← fire_add, add_add_add_comm]
  simp only [Pi.add_apply, neg_add, ← WithBot.coe_add]

theorem weight_add_finite
    (hx : weight u d s x ≠ ∞) (hy : weight u d t y ≠ ∞) :
    weight u d (s+t) (x+y) = weight u d s x * weight u d t y :=
  weight_add (.inr hy) (.inr hx)

theorem weight_add_pos
    (hx : weight u d s x ≠ 0) (hx' : weight u d s x ≠ ∞) :
    weight u d (s+t) (x+y) = weight u d s x * weight u d t y :=
  weight_add (.inl hx) (.inr hx')

theorem weight_bot : weight u d s (fun _ => ⊥) = 0 := by simp [weight]; exact tendsto_const_nhds.limUnder_eq

theorem weight_const (a : WithBot ℝ) : weight u d 0 (fun _ => a) = fire d a := by
  simp [weight]; exact tendsto_const_nhds.limUnder_eq

@[simp] theorem weight_zero : weight u d 0 0 = 1 := by simp [weight]; exact tendsto_const_nhds.limUnder_eq

@[simp] theorem weight_self : weight u d s (fun j => ↑(s j)) = 1 := by simp [weight]; exact tendsto_const_nhds.limUnder_eq


theorem fire_coe_ne_zero (d c : ℝ) : fire d (↑c) ≠ 0 := by simp [fire_coe, Real.exp_pos]

theorem fire_ne_top (d c) : fire d c ≠ ∞ := ENNReal.coe_ne_top

theorem weight_add_const (c : ℝ) :
    weight u d s (fun j => ↑c + x j) = fire d (↑c) * weight u d s x := by
  simpa only [weight_const, zero_add] using!
    weight_add_pos (u:=u) (d:=d) (s:=0) (x:=fun _ => ↑c) (t:=s) (y:=x)
      (by rw [weight_const]; exact fire_coe_ne_zero _ _)
      (by rw [weight_const]; exact fire_ne_top _ _)

theorem weight_add_real (r : J → ℝ) :
    weight u d (r+s) (fun j => ↑(r j) + x j) = weight u d s x := by
  simpa only [weight_self, one_mul] using!
    weight_add_pos (u:=u) (d:=d) (s:=r) (x:=fun j => ↑(r j)) (t:=s) (y:=x)
      (by rw [weight_self]; exact one_ne_zero)
      (by rw [weight_self]; exact ENNReal.one_ne_top)

theorem weight_add_zero {r : J → ℝ} (hr : Tendsto r u (𝓝 0)) :
    weight u d s (fun j => x j + ↑(r j)) = weight u d s x := by
  have h : weight u d 0 (fun j => ↑(r j)) = 1 := by
    apply tendsto_nhds_unique (weight_lim ..)
    simp only [Pi.zero_apply, neg_zero, WithBot.coe_zero, add_zero, fire_coe]
    simpa using ENNReal.tendsto_ofReal ((hr.div_const d).rexp)

  simp_rw [add_comm (x _)]
  simpa [h] using! weight_add_pos (u:=u) (d:=d) (s:=0) (x:=fun j => ↑(r j)) (t:=s) (y:=x)
    (by simp [h]) (by simp [h])

theorem weight_max (hd : 0 ≤ d) :
    weight u d s (x ⊔ y) = max (weight u d s x) (weight u d s y) := by
  refine tendsto_nhds_unique (weight_lim ..) (((weight_lim ..).max
    (weight_lim ..)).congr (fun j => ?_))
  exact (((fire_mono hd).comp add_left_mono).map_sup _ _).symm

theorem weight_lse (hd : 0 < d) {w : J → ℝ} (hw : Tendsto w u (𝓝 d))
    {I : Type*} [Fintype I] (f : I → J → WithBot ℝ) :
    weight u d s (fun j => lse (w j) (fun i => f i j)) =
      ∑ i, weight u d s (f i) := by
  apply tendsto_nhds_unique (weight_lim' hd hw ..)
  refine (tendsto_finsetSum _ fun i _ => weight_lim' hd hw s (f i)).congr' ?_
  filter_upwards [hw.eventually (lt_mem_nhds hd)] with j hj
  rw [← lse_add, fire_lse hj]


theorem weight_lse_bool (hd : 0 < d) {w : J → ℝ} (hw : Tendsto w u (𝓝 d)) :
    weight u d s (fun j => lse (w j) (cond · (x j) (y j))) =
      weight u d s x + weight u d s y := by
  have e : ∀ j, (cond · (x j) (y j)) = fun b => cond b x y j := by
    intro j; funext b; cases b <;> rfl
  simp_rw [e]
  rw [weight_lse hd hw, Fintype.sum_bool]
  rfl

/-- A bound at most `o(1)` on the cost. -/
def Cheap (u : Ultrafilter J) (x : J → WithBot ℝ) : Prop :=
  weight u 1 0 x ≤ 1

namespace Cheap

theorem mono' (h : Cheap u y) (g : ∀ᶠ j in u, x j ≤ y j) : Cheap u x :=
  (weight_mono' zero_le_one g).trans h

theorem mono (h : Cheap u y) (g : x ≤ y) : Cheap u x :=
  (weight_mono zero_le_one g).trans h

theorem zero : Cheap u 0 := le_of_eq weight_zero

theorem weight_le (h : Cheap u x) (hd : 0 < d) :
    weight u d 0 x ≤ 1 := by
  rw [← weight_rpow one_pos hd]
  exact (ENNReal.rpow_le_rpow h (by positivity)).trans (by simp)


theorem add_left (h : Cheap u x) (hd : 0 < d) :
    weight u d s (x+y) ≤ weight u d s y := by
  rcases eq_or_ne (weight u d s y) ∞ with he|he
  · rw [he]
    exact le_top
  have h' := h.weight_le hd
  have e := weight_add_finite (ne_top_of_le_ne_top ENNReal.one_ne_top h') he
  rw [zero_add] at e
  rw [e]
  exact mul_le_of_le_one_left' h'

theorem add_right (h : Cheap u y) (hd : 0 < d) :
    weight u d s (x+y) ≤ weight u d s x := by
  rw [add_comm x]
  exact h.add_left hd

theorem add (hx : Cheap u x) (hy : Cheap u y) : Cheap u (x+y) :=
  (hx.add_left one_pos).trans hy

theorem sup (hx : Cheap u x) (hy : Cheap u y) : Cheap u (x ⊔ y) := by
  rw [Cheap, weight_max zero_le_one]
  exact max_le hx hy

theorem of_zero {r : J → ℝ} (hr : Tendsto r u (𝓝 0)) :
    Cheap u (fun j => ↑(r j)) := by
  have := weight_add_zero (d:=1) (s:=0) (x:=0) hr
  simpa [Cheap] using this.le

end Cheap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
