module

public import OAI.Geometry.Langlands.EF.GlueAPI
public import OAI.NumberTheory.Langlands.Tensor.PoweringAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionAPI
import OAI.NumberTheory.Langlands.CAT0Kirszbraun
import OAI.Geometry.Langlands.EF.Cheap
import OAI.Geometry.Langlands.EF.Template.Cable
import OAI.Geometry.Langlands.EF.Frame
import OAI.NumberTheory.Langlands.Tensor.Format.Legs
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.Modular
import OAI.NumberTheory.Langlands.Tensor.Calc
import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic
import OAI.NumberTheory.Langlands.Tensor.BitLink
import OAI.NumberTheory.Langlands.Tensor.Modular.Bits
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-!
# Obstruction

Violations (`GlueAPI`) exclude modular flats. Use the modular powering
theorem for a comparison to an offer of wire options, contradicting flat prices.
-/

noncomputable section


/-! ## Bridge: Cheap bounds extend via curvature and Kirszbraun -/

namespace OAI.Geometry.Langlands.EF.External

open NumberTheory.Langlands

open Tensor

variable {k : ℕ}

theorem axis_inj : Function.Injective (axisVec (k := k)) := by
  intro i j e
  by_cases h : i.1 = j.1
  · rcases Axis.eq_or_opp h with h|rfl
    · exact h.symm
    · have := i.dist_opp
      rw [e, dist_self] at this
      norm_num at this
  · have := Axis.sq_dist h
    rw [e, dist_self] at this
    norm_num at this

variable [CurvatureAPI]

public theorem cat {X : Type} [MetricSpace X] (hs : HasSegments X)
    {p : Price X ℚ} (hp : p.MetricLaw .trivial) : CAT0 X where
  comparison x y t ht ht' := by
    obtain ⟨z, l, r⟩ := hs x y (sub_nonneg.mpr ht') ht (sub_add_cancel ..)
    refine ⟨z, ?_⟩
    intro w
    have c := hp.toLaw.gap_sq rfl (x := x) (y := y) (z := z) (sub_nonneg.mpr ht') ht
      (sub_add_cancel ..)
    simp only [hp.gap_eq] at c
    rw [mul_comm t (1-t)]
    exact c l r w

variable [ExtensionAPI]

theorem bridge [Nonempty (Axis k)] {A : Type} [Finite A] {t : (Axis k → A) → ℚ}
    {r : ℝ} (ht : Cheap r t) {p : Price (Axis k) ℚ} (hp : p.Law .trivial)
    {L : ℝ} (hL : 0 ≤ L)
    (lip : ∀ i j, p.gap .trivial i j ≤ L * dist (axisVec i) (axisVec j)) :
    p.eval (.legs id) t ≤ ↑(r * L * Real.log 2) := by
  obtain ⟨X, _, comp, seg, q, hq, f, rfl⟩ := hp.extension rfl
  let : CAT0 X := cat seg hq
  have : Nonempty X := ⟨f (Classical.arbitrary _)⟩
  let g := fun x => f (Function.invFun axisVec x)
  have fix (i) : g (axisVec i) = f i := congrArg f (Function.leftInverse_invFun axis_inj i)
  have on_range : LipschitzOnWith ⟨L, hL⟩ g (Set.range axisVec) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    specialize lip i j
    rwa [fix, fix, ← hq.gap_eq, ← Price.along_gap]
  obtain ⟨h, hh, agree⟩ := cat0_kirszbraun on_range
  have e : f ∘ id = h ∘ axisVec := funext fun i =>
    ((agree (Set.mem_range_self _)).trans (fix i)).symm
  rw [Price.along_eval, Format.map_legs, e]
  exact ht q hq.toLaw h L hL fun x y => by
    rw [hq.gap_eq]
    exact hh.dist_le_mul x y

end OAI.Geometry.Langlands.EF.External

/-! ## Supply: a comparison witness from modular flat prices -/

namespace OAI.Geometry.Langlands.EF.External

open NumberTheory.Langlands.Tensor Template

variable {k : ℕ}

def demand (k b : ℕ) : Test (Axis k) ℚ :=
  Test.mk (.legs id) (frameId (A := Fin b → Bool))

private def d (i j : Axis k) := dist (axisVec i) (axisVec j)

theorem demand_cost (b : ℕ) {q : Price (Axis k) ℚ} (hq : q.Law .trivial)
    (gap : q.gap .trivial = d) :
    q (demand k b) = ↑(2 * (k : ℝ) * b * Real.log 2) := by
  classical
  have e : demand k b = cable Prod.mk (fun _ => b) := by
    refine Test.mk_equiv (Equiv.curry ..) ?_ ?_
    · simp [pegsFormat, Format.legs]
    · simp [wireId, frameId]
  have opp (i : Fin k) : d (i,false) (i,true) = 2 := Axis.dist_opp _
  rw [e, price_cable hq, length, gap]
  simp only [finsum_eq_sum_of_fintype, opp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  ring

theorem d_bound (i j : Axis k) : d i j ≤ 2 := by
  calc
    _ ≤ dist (axisVec i) 0 + dist 0 (axisVec j) := dist_triangle ..
    _ = _ := by rw [dist_zero_right, dist_zero_left, norm_axisVec, norm_axisVec]; norm_num

theorem d_pos {i j : Axis k} (h : i ≠ j) : 0 < d i j :=
  dist_pos.mpr (axis_inj.ne h)

theorem log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

variable [Nonempty (Axis k)]

def supply (r : ℝ) : Test (Axis k) ℚ :=
  ∑ z : Axis k × Axis k, Test.bitLink z.1 z.2 ^ ⌈r / d z.1 z.2⌉₊

theorem supply_bound {r : ℝ} (hr : 0 < r) {q : Price (Axis k) ℚ} (hq : q.Law .trivial)
    (gap : q.gap .trivial = d) :
    q (supply r) ≤ ↑((r+2)*Real.log 2 +
      q.width .trivial Finset.univ * Real.log (Nat.card (Axis k × Axis k))) := by
  rw [supply, hq.sum_tests, Tariff.side_trivial, add_zero, WithBot.coe_add]
  refine soft_le (hq.width_nonneg _) ?_
  rintro ⟨i,j⟩
  rw [hq.bitLink_pow rfl, gap, WithBot.coe_le_coe]
  apply mul_le_mul_of_nonneg_right _ log_two.le
  change (⌈r / d i j⌉₊ : ℝ) * d i j ≤ r+2
  rcases eq_or_ne i j with rfl|h
  · rw [show d i i = 0 from dist_self _, mul_zero]
    positivity
  have hd := d_pos h
  calc
    _ ≤ (r / d i j + 1) * d i j :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hd.le
    _ ≤ _ := by
      rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul]
      gcongr
      exact d_bound i j

theorem supply_realize {r : ℝ} (hr : 0 < r) {p : Price (Axis k) ℚ} (hp : p.Law .trivial) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ i j, p.gap .trivial i j ≤ L * d i j) ∧
      p (supply r) = ↑(r * L * Real.log 2) := by
  have lower (i j) :
      ↑((⌈r / d i j⌉₊ : ℝ) * p.gap .trivial i j * Real.log 2) ≤ p (supply r) := by
    rw [supply, hp.sum_tests, ← hp.bitLink_pow rfl]
    exact le_soft _ (fun z => p (Test.bitLink z.1 z.2 ^ ⌈r / d z.1 z.2⌉₊)) (i,j)
  obtain ⟨i⟩ := ‹Nonempty (Axis k)›
  have nn := lower i i
  rw [hp.gap_self, mul_zero, zero_mul] at nn
  obtain ⟨c, cval⟩ := WithBot.ne_bot_iff_exists.mp (WithBot.bot_lt_coe _ |>.trans_le nn).ne'
  rw [← cval, WithBot.coe_le_coe] at nn
  have pos := log_two
  refine ⟨c / (r * Real.log 2), by positivity, ?_, ?_⟩
  · intro i j
    rcases eq_or_ne i j with rfl|h
    · rw [hp.gap_self, show d i i = 0 from dist_self _, mul_zero]
    have hd := d_pos h
    rw [← div_le_iff₀ hd, le_div_iff₀ (by positivity)]
    calc
      _ = (r / d i j) * p.gap .trivial i j * Real.log 2 := by ring
      _ ≤ _ := by
        have lo := lower i j
        rw [← cval, WithBot.coe_le_coe] at lo
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.le_ceil _) (hp.gap_nonneg i j)) pos.le).trans lo
  · rw [← cval, WithBot.coe_eq_coe]
    field_simp

theorem supply_witness {a : ℝ} (ha : 0 < a) (sa : a < 2 * k)
    {q : Price (Axis k) ℚ} (hq : q.Law .trivial) (rq : q.Respects Modular)
    (gap : ∀ i j, q.gap .trivial i j = dist (axisVec i) (axisVec j)) :
    ∃ b : ℕ, (∃ l : ℕ, b = 2^l) ∧ ∃ y : Test (Axis k) ℚ, y ≠ 0 ∧ ¬ Modular (demand k b) y ∧
      ∀ p : Price (Axis k) ℚ, p.Law .trivial →
        ∃ L : ℝ, 0 ≤ L ∧
          (∀ i j, p.gap .trivial i j ≤ L * dist (axisVec i) (axisVec j)) ∧
          p y = ↑(a * b * L * Real.log 2) := by
  let C := q.width .trivial Finset.univ * Real.log (Nat.card (Axis k × Axis k))
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt
    ((2 * Real.log 2 + C) / ((2 * k - a) * Real.log 2)) (by norm_num : (1 : ℝ) < 2)
  let b : ℕ := 2^l
  have r : 0 < a * b := by unfold b; positivity
  refine ⟨b, ⟨l, rfl⟩, supply (a * b), ?_, ?_, fun _ => supply_realize r⟩
  · obtain ⟨_, _, _, h⟩ := supply_realize r hq
    intro e
    rw [hq.bot.mpr e] at h
    exact WithBot.bot_ne_coe h
  · intro h
    have g : q.gap .trivial = d := funext₂ gap
    have le := (rq.le h).trans (supply_bound r hq g)
    rw [demand_cost b hq g, WithBot.coe_le_coe] at le
    rw [div_lt_iff₀ (mul_pos (sub_pos.mpr sa) log_two),
      ← show (b : ℝ) = 2^l by simp [b]] at hl
    unfold C at hl
    linarith only [le, hl]

end OAI.Geometry.Langlands.EF.External

/-! ## Obstruction via modular powering -/

namespace OAI.Geometry.Langlands.EF.External

open NumberTheory.Langlands.Tensor Filter

section Costs
open Modular
variable {p : ℤ} {x : ℚ}

theorem to_denom (h : Grain (-p) x) : Denom x p := by
  obtain ⟨z, rfl⟩ := h
  rw [denom_rat, Int.floor_intCast]
  refine ⟨z, ?_⟩
  rw [zpow_neg, mul_inv_cancel_left₀]
  positivity

theorem to_arch (h : |x| ≤ 2^p) : Arch x p := by
  rw [arch_rat, Real.rpow_intCast]
  simpa using (Rat.cast_le (K := ℝ)).mpr h

theorem to_error (h : Noise p x) : Error x ((-p : ℤ) : ℝ) := by
  obtain ⟨g, hg, a⟩ := h
  exact ⟨g, to_denom (by rwa [neg_neg]), to_arch a⟩

theorem to_bits (h : Tame p x) : Modular.Bits x p :=
  ⟨to_denom h.1, to_arch h.2⟩

end Costs

variable {k : ℕ}

section Pack
variable {A B : Type} {n : ℕ} (e : (Fin n → B) ≃ A)

def pack : (Fin n → Axis k → B) ≃ (Axis k → A) where
  toFun a i := e (fun j => a j i)
  invFun a j i := e.symm (a i) j
  left_inv _ := by simp
  right_inv _ := by simp

theorem pack_fmt [Finite A] [Finite B] (t : (Axis k → A) → ℚ) (p : Price (Axis k) ℚ) :
    p.eval ((Format.legs id).pow n) (t ∘ pack e) = p.eval (.legs id) t := by
  refine p.eval_equiv (pack e) ?_ (fun _ => rfl)
  simp [pack, Format.pow_eqAt, Format.legs, funext_iff]

set_option backward.isDefEq.respectTransparency.types false in
theorem pack_frame (a : Fin n → Axis k → B) :
    tpow frameId n a = frameId (pack e a) := by
  simp only [tpow, tpi, finprod_eq_prod_of_fintype, frameId, pack, Equiv.coe_fn_mk]
  split
  · rename_i h
    exact Finset.prod_eq_one fun j _ => ite_eq_left (fun i => congrFun (e.injective (h i)) j)
  · rename_i h
    have h : ¬ ∀ i j, a j (i,false) = a j (i,true) := fun g => h fun i => congrArg e (funext (g i))
    push Not at h
    obtain ⟨i, j, h⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right fun c => h (c i))

end Pack

theorem freq_width {b : ℕ} (hb : ∃ l : ℕ, b = 2^l) (P : ℕ → Prop)
    (h : ∃ᶠ e in atTop, (∃ l : ℕ, e = 2^l) ∧ P e) :
    ∃ᶠ n in atTop, P (b*n) := by
  obtain ⟨l, rfl⟩ := hb
  rw [frequently_atTop] at *
  intro m
  obtain ⟨e, ge, ⟨k, rfl⟩, pe⟩ := h (2^l * (m + 1))
  have le : l ≤ k := by
    rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans ge
  obtain ⟨n, eq⟩ := pow_dvd_pow 2 le
  rw [eq] at ge pe
  have := Nat.le_of_mul_le_mul_left ge (by positivity)
  exact ⟨n, by omega, pe⟩

variable [PoweringAPI] [CurvatureAPI] [ExtensionAPI]

set_option backward.isDefEq.respectTransparency.types false in
public theorem obstruction (hk : 0 < k) (hv : Violation k)
    {q : Price (Flat k) ℚ} (hq : q.MetricLaw .trivial) (rq : q.Respects Modular) :
    False := by
  have : Nonempty (Axis k) := ⟨(⟨0, hk⟩, false)⟩
  obtain ⟨d, δ, δpos, freq⟩ := hv
  let a := max (2 * (k : ℝ) - δ) k
  have kpos : (0 : ℝ) < k := by positivity
  have apos : 0 < a := kpos.trans_le (le_max_right ..)
  have alt : a < 2 * k := max_lt (by linarith) (by linarith)
  obtain ⟨b, hb, y, ny, bad, cheap⟩ := supply_witness apos alt
    (hq.toLaw.along axisVec) (rq.along _) (fun i j => by rw [Price.along_gap, hq.gap_eq])
  have bone : 1 ≤ b := by obtain ⟨_, rfl⟩ := hb; exact Nat.one_le_two_pow
  apply bad
  refine PoweringAPI.powering (Format.isFull_legs _) (fun i => ?_) ny ?_
  · unfold frameId
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  intro c hc ε he
  refine ⟨2*d, ?_⟩
  have fh := freq_width hb _ (freq ⌈c⌉₊)
  refine (fh.and_eventually (eventually_ge_atTop b)).mono ?_
  rintro n ⟨⟨A, _, card, t, ht, tame, noise⟩, nb⟩
  have : Nat.card (Fin n → Fin b → Bool) = Nat.card A := by
    rw [card, Nat.card_eq_fintype_card]
    simp [pow_mul]
  obtain ⟨e⟩ := Finite.card_eq.mp this
  refine ⟨t ∘ pack e, ?_, ?_, ?_⟩
  · intro i
    rw [pack_frame e]
    refine (to_error (noise _)).mono ?_
    push_cast
    rw [neg_mul, neg_le_neg_iff]
    apply mul_le_mul (Nat.le_ceil _) _ (by positivity) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast bone)
  · intro i
    refine (to_bits (tame _)).mono ?_
    push_cast
    rw [pow_mul, sq]
    gcongr
  · intro p hp
    obtain ⟨L, pos, lip, eq⟩ := cheap p hp.1
    rw [pack_fmt, hp.1.pow, eq, ← WithBot.coe_natCast, ← WithBot.coe_mul, ← WithBot.coe_add]
    refine (bridge ht hp.1 pos lip).trans (WithBot.coe_le_coe.mpr ?_)
    push_cast
    have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ a * (b * n) * L * Real.log 2 := by
        gcongr
        exact le_max_left ..
      _ = n * (a * b * L * Real.log 2) := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

end OAI.Geometry.Langlands.EF.External
