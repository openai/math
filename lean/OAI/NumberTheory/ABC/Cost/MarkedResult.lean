module

public import OAI.NumberTheory.ABC.Cost.MarkedSpec
import OAI.NumberTheory.ABC.Cost.MarkedTools
import OAI.NumberTheory.ABC.Cost.LogCard
import OAI.NumberTheory.ABC.ScaleBounds
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-!
# Paying for the distinguished position

Proof of the marked tensor bound of §11.3 of the ABC paper. See Spec for
the interface. In the estimates of absolute values we describe bounds
on log sizes as "costs" (distinct from tensor price). We bound absolute
values at each place directly since the transport entries are integral;
this simplifies the average-smallness bookkeeping relative to
`stack:old` in the paper. The steps:

* Marked tensor with a distinguished **difference**: one layout-local
  restriction gives the requisite upper bound on price.
* Marked tensor with a distinguished **probe**: bound its absolute values.
* The number of entries in marked tensor layouts: choosing the threshold.
* For the distinguished **first probe**, apply the placewise choice
  rule, with decomposition as difference + small probe at each place.
* Use the price increment assumption at the target label.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost
namespace MarkedBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Fintype (card)
open Data

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)

local notation "extendK" => algebraMap (𝓞 K) K

/-- A distinguished probe centered in the first-alternative block.
Specializes to (the image of) C with a = first. -/
def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  extendK ∘ d.stack (d.spike i (d.probe i a))

/-! ## Cost of differences -/

/--
Marked tensor with a probe *difference* at the distinguished position is no
dearer than the m-fold product at the next step.

Use a single restriction: change just the alternative tag at M, as a
function of the label tag, the alternative tag and whether the position
is distinguished (all available at M). At a nondistinguished position,
keep exactly the earlier labels. At the distinguished position, pick
the required difference into tag (i, first). "Zeroing" is a pull at
the first alternative, already zero in every stack of differences.
-/
lemma price_difference (i : Fin σ.N) (a : d.Alt)
    (H : ColdPrice K) (m : ℕ) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m (extendK ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
      ↑((m : ℝ) * H.real d.layout (extendK ∘ d.U (i.val + 1))) := by
  let tag (b : Bool) (j : Fin σ.N) (l : d.Alt) : d.Alt :=
    if b then
      if j = i ∧ l = d.first then a else d.first
    else if j.val < i.val then l else d.first
  have old_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag false j l) = d.old i.val j l := by
    simp only [old, tag, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val < i.val
    · rw [ite_eq_left (Nat.lt_succ_of_lt hj), ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, sub_self, ite_self]
  have new_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag true j l) =
        d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l := by
    by_cases h : j = i ∧ l = d.first
    · rcases h with ⟨rfl, rfl⟩
      simp [old, spike, tag]
    · simp [old, spike, tag, h]
  apply markedTensor_price_le (f := fun
    (b, ((α, x, (j, l, y, c), δ), r)) ↦ ((α, x, (j, tag b j l, y, c), δ), r))
  · -- Locality.
    rintro s ⟨b, ⟨_, _, m₁, _⟩, _⟩ ⟨b', ⟨_, _, m₂, _⟩, _⟩
      ⟨hb, ⟨hα, hx, hm, hδ⟩, hr⟩
    refine ⟨⟨hα, hx, fun e => ?_, hδ⟩, hr⟩
    obtain rfl : b = b' := hb e
    obtain rfl : m₁ = m₂ := hm e
    rfl
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [U, U, map_stack_apply, map_stack_apply, old_tag]
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [Pi.sub_apply, distinguished, distinguished, U,
      map_stack_apply, map_stack_apply, map_stack_apply, new_tag]
    split
    · rw [Matrix.sub_apply, map_sub, mul_sub]
    · exact sub_self _

/-! ## Absolute values -/

/-- A difference has the same common upper bound as the probes: at any row the
entry of one or the other is zero (unless the difference is zero). -/
lemma diff_abv (p : LooseProbeData K σ) (i : Fin σ.N) (a : p.Alt)
    (v : Place K) (r : p.Row) (c : p.Col) :
    v.abv ((p.probe i p.first r c : K) - p.probe i a r c) ≤
      exp (Gauge.arch v (3 * p.h i)) := by
  rcases eq_or_ne a p.first with rfl | hne
  · rw [sub_self, map_zero]
    exact (Real.exp_pos _).le
  rcases eq_or_ne (p.probe i p.first r c) 0 with he | he
  · simpa only [he, map_zero, zero_sub, v.abv.map_neg] using p.upper i a v r c
  rw [p.disjoint i a hne r c he c]
  simpa using p.upper i p.first v r c

/-- Integer transport entries cost only at infinity. -/
lemma abv_intCast_le {x : ℤ} {r : ℝ}
    (v : Place K) (hx : |(x : ℝ)| ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    change v x ≤ _
    rwa [v.map_intCast, Int.norm_eq_abs]
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact (Place.isNonarchimedean _ hv).apply_intCast_le_one (by simp) (by simp) (by simp)

/-- At label i, transport costs at most ζ hᵢ / 4, at infinity only. -/
lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_intCast_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp

/-- Multiplying the transport estimate by a block entry estimate;
the mask indicator is harmless. -/
lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv (extendK (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv ((extendK ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le

lemma distinguished_abv (v : Place K) (i : Fin σ.N) (a : d.Alt) (g : ℝ)
    (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g) :
    ∀ x, v.abv (distinguished d i a x) ≤ exp (g + Gauge.arch v (σ.zeta * d.h i / 4)) := by
  apply stack_abv d
  intro j l r c
  rw [spike]
  split
  · rename_i he
    obtain rfl := he.1
    rw [add_sub_cancel_right]
    exact h r c
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le

lemma U_abv (v : Place K) (n : ℕ) (b : ℝ)
    (budget : ∀ j : Fin σ.N, j.val < n → 4 * d.h j ≤ b) :
    ∀ x, v.abv ((extendK ∘ d.U n) x) ≤ exp (Gauge.arch v b) := by
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    have : σ.zeta * d.h j ≤ 1 * d.h j :=
      mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
    linarith only [budget j hj, this, d.h_pos j]
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le

/-- Earlier blocks cost little even when repeated m times. -/
lemma old_abv (v : Place K) (i : Fin σ.N) (win : d.Wins i) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    ∀ x, v.abv ((extendK ∘ d.U i.val) x) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply U_abv
  intro j hj
  rw [le_div_iff₀ hm0]
  have : 16 * (m : ℝ) ≤ σ.zeta * σ.separation := by
    rw [Scale.separation, mul_add, mul_one, mul_div_cancel₀ _ σ.zeta_pos.ne']
    linarith only [show (m : ℝ) ≤ σ.mstar by exact_mod_cast hm', hm0, σ.zeta_pos]
  linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le,
    mul_le_mul_of_nonneg_left (win.sep j hj) σ.zeta_pos.le]

/-- For a probe costing g at v, total marked tensor cost at v includes also
the transport and (at most) m preceding-stack factors. -/
lemma markedTensor_cost (v : Place K) (i : Fin σ.N) (win : d.Wins i) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar)
    (a : d.Alt) (g : ℝ) (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g)
    (x : Fin m × (Fin m → d.X)) :
    v.abv (markedTensor m (extendK ∘ d.U i.val) (distinguished d i a) x) ≤
      exp (g + Gauge.arch v (σ.zeta * d.h i / 2)) := by
  refine (markedTensor_abv m ?_ (old_abv d v i win m hm hm')
    (distinguished_abv d v i a g h) x).trans_eq ?_
  · exact Gauge.arch_nonneg v (by have := σ.zeta_pos; have := d.h_pos i; positivity)
  rw [add_assoc, ← Gauge.arch_const_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
    ← Gauge.arch_add]
  congr 3
  ring

/-! ## Layout sizes -/

lemma size_bound (ht : d.Tall (threshold σ)) (i : Fin σ.N)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i := by
  have : NeZero m := ⟨(show 0 < m from hm).ne'⟩
  have hn : (1 : ℝ) ≤ 2 * σ.n := by
    have : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
    linarith
  let R := log (card d.Row) + log (card d.Col) + log (card d.D)
  have hR : 0 ≤ R := add_nonneg
    (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    (Real.log_natCast_nonneg _)
  have hX : log (card d.X) ≤ intercept σ + 2 * σ.n * R := by
    unfold X Base MLeg MinusN PlusN DN
    simp only [log_card_prod, log_card_fun, Fintype.card_fin]
    have hmns := mul_le_mul_of_nonneg_left d.size_minus (Nat.cast_nonneg (α := ℝ) σ.n)
    have hpls := mul_le_mul_of_nonneg_left d.size_plus (Nat.cast_nonneg (α := ℝ) σ.n)
    have halt := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) d.halt
    have hdim := mul_le_mul_of_nonneg_right hn (add_nonneg
      (Real.log_natCast_nonneg (card d.Row)) (Real.log_natCast_nonneg (card d.Col)))
    unfold intercept R
    linear_combination hmns + hpls + halt + hdim
  rw [Nat.card_eq_fintype_card, log_card_prod, log_card_fun, Fintype.card_fin]
  have hint : 0 ≤ intercept σ := by
    have := σ.B_pos
    have := σ.cmask_pos
    have := Real.log_natCast_nonneg σ.N
    have := Real.log_nonneg σ.S_gt_one.le
    unfold intercept
    positivity
  calc
    _ ≤ 16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n * R)) := by
      gcongr
    _ ≤ (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) * (1 + R) := by
      have hac : 0 ≤ 16 + 8 * (log σ.mstar + σ.mstar * intercept σ) := by
        have := Real.log_natCast_nonneg σ.mstar
        positivity
      have hacR := mul_nonneg hac hR
      have hnn : 0 ≤ 8 * (σ.mstar : ℝ) * (2 * σ.n) := by positivity
      linear_combination hacR + hnn
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (ht i) σ.zeta_pos.le
      rw [← mul_assoc, threshold, mul_div_cancel₀ _ σ.zeta_pos.ne'] at h
      simpa only [R, add_assoc] using h

/-! ## Applying the rule -/

lemma price_first (i : Fin σ.N) (win : d.Wins i) (H : ColdPrice K) (ht : d.Tall (threshold σ))
    (menu : HeightPrice.Menu H) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m (extendK ∘ d.U i.val) (distinguished d i d.first)) ≤
      ↑((m : ℝ) * H.real d.layout (extendK ∘ d.U (i.val + 1)) +
        (Flat.width σ.scene.sites + 1) * 300 / σ.zeta) := by
  obtain ⟨f, light, mean, small⟩ := win.saving
  have size := size_bound d ht i m hm hm'
  refine menu (h := d.h i) σ.scene.sites_nonempty
    (wave_supp m d.layout_supp σ.scene.M_mem)
    σ.zeta_pos σ.zeta_le_one ?_ ?_
    (light.add (Gauge.light_arch (σ.zeta * d.h i / 2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) size
  · rw [Gauge.mean_add light (Gauge.light_arch _), Gauge.mean_arch]
    linarith only [mean]
  · intro v x
    refine (markedTensor_cost d v i win m hm hm' _ _ (d.upper i d.first v) x).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_add]
    apply Gauge.arch_mono
    linarith only [d.h_pos i, mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
  · intro v
    obtain ⟨a, ha⟩ := small v
    refine ⟨_, price_difference d i a H m, fun x => ?_⟩
    rw [markedTensor_sub, sub_sub_cancel]
    exact markedTensor_cost d v i win m hm hm' a (f v) ha x

end MarkedBound

open MarkedBound

/-- The price bound for a stack of tensors with a distinguished position. -/
public theorem markedBound : MarkedBound := by
  intro σ K _ _ d H i ht menu win low m hm hm'
  refine (price_first d i win H ht menu m hm hm').trans ?_
  rw [WithBot.coe_le_coe, markingCost, ← add_assoc]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, ← mul_div_assoc, mul_one]
  gcongr
  exact (div_le_one (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.cast_le.mpr hm')

open OAI.NumberTheory.Transcendence.Arith NumberField Real

/-- Bounds on the size and absolute values of stack entries through the target
used in the price transfer for effective abc. -/
public theorem Data.height_bound {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (ht : d.Tall (threshold σ)) (i : Fin σ.N) (win : d.Wins i) :
    16 + 8 * log (Nat.card d.X) ≤ d.h i ∧
      ∀ (v : Place K) x,
        v.abv ((algebraMap _ K ∘ d.U (i.val + 1)) x) ≤ exp (Gauge.arch v (4 * d.h i)) := by
  constructor
  · have sz := size_bound d ht i 1 le_rfl σ.mstar_pos
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, one_mul, pow_one] at sz
    exact sz.trans (mul_le_of_le_one_left (d.h_pos i).le σ.zeta_le_one)
  · intro v
    apply U_abv
    intro j hj
    have h : j ≤ i := Nat.le_of_lt_succ hj
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (le_mul_of_one_le_left (d.h_pos j).le σ.separation_gt_one.le).trans
        (win.sep j lt)

end OAI.NumberTheory.ABC.Cost
