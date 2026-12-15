module

public import OAI.NumberTheory.Beal.Calibration.TreeDefinitions
import OAI.NumberTheory.Beal.Packet.Laws
import Mathlib.Tactic.LinearCombination

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

namespace Run

variable (r : Run s C D g ε)

lemma q_pos : 0 < r.fam.q := lt_of_lt_of_le (g.n_pos _) r.good.q_lo

lemma denom_pos (A : Type) [Fintype A] [Nonempty A] : 0 < r.denom A :=
  mul_pos (mul_pos r.fam.angle.omega_pos (Nat.cast_pos.mpr r.q_pos)) (by positivity)

lemma width_add (n k : ℕ) :
    (r.fam.leaf (n + k)).width = (r.fam.leaf n).width + k * log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring

lemma root_gap : -g.r (-10000) ≤ r.gap r.root := by
  rw [gap, le_sub_iff_add_le, price, le_div_iff₀ (r.denom_pos Unit)]
  have hx := r.good.launch (g.n 500000)
    (g.n_strictMono.monotone (by decide)) (g.r 11000) (g.r_pos _).le
    (g.r_strictMono.monotone (by decide))
  have hs : (r.data r.root).slots = 0 := by
    funext a
    simp [data, Frame.slots]
  rw [SweepData.test, hs, Packet.markers_zero, zero_add]
  refine Eq.trans_le ?_ hx
  simp only [root, Frame.pred_root, denom, Fintype.card_unit, Nat.cast_one]
  ring

variable [Fintype A] [DecidableEq A] [Fintype J]

/-! ### Across one width step -/

section Widen

variable (x : Node K A J)

-- Cost on width variants, with or without reserve, minus the
-- capacity budget in the former case.
private def basic (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h) / r.denom A

private def net (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h +
      P.taps x.f.mat (fun _ => g.r 500000) (D^2)) / r.denom A -
    (𝔼 a, (g.r 500000 - x.f.h a) * (finrank ℚ K * log (D^2 : ℕ)))

private lemma div_transfer {a b c d : ℝ} (hd : 0 < d) (h : a + d * c ≤ b) :
    a / d + c ≤ b / d := by
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

variable [Nonempty A]

private lemma step (w : A → ℕ) (hx : x.f.Sound)
    (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.basic x w + ((𝔼 i, x.f.h i) * finrank ℚ K * (2 * log D) - g.r (-10000)) ≤
      r.net x (fun i => w i + 1) := by
  have h := div_transfer (r.denom_pos A)
    (r.good.step w _ hx.unit x.f.slots (g.r 200000) (g.r_strictMono.monotone (by decide)) _ hh)
  rw [net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib,
    Fintype.expect_const]
  refine Eq.trans_le ?_ h
  rw [basic, Nat.cast_pow, log_pow]
  ring

private lemma div_transfer' {a b c d : ℝ} (hd : 0 < d) (h : a ≤ b + d * c) :
    a / d - c ≤ b / d := by
  rw [sub_le_iff_le_add]
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

private lemma net_le_basic (w : A → ℕ) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.net x w ≤ r.basic x w := by
  have hD : D ≠ 0 := (Nat.zero_lt_one.trans r.one).ne'
  rw [net, basic]
  apply div_transfer' (r.denom_pos A)
  rw [denom, mul_assoc (_ * _) (Fintype.card A : ℝ), Fintype.card_mul_expect]
  exact r.width.reserve _ _ _ _ _ hh _ (pow_ne_zero _ hD)

private lemma net_lower (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000)
    (i : Letter s.m) :
    r.price x + ((𝔼 a, x.f.h a) * finrank ℚ K * shift D i - 2 * g.r (-10000)) ≤
      r.net x (fun a => x.ix a + inc i) := by
  change r.basic x x.ix + _ ≤ _
  have h₁ := r.step x x.ix hx hh
  cases i with
  | inl _ =>
    refine le_trans ?_ (r.step x (fun a => x.ix a + 1) hx hh)
    simp only [shift, inc, Sum.elim_inl, Nat.cast_ofNat]
    linear_combination h₁.trans (r.net_le_basic x _ hh)
  | inr _ =>
    refine le_trans ?_ h₁
    simp only [shift, inc, Sum.elim_inr, Nat.cast_one]
    linear_combination g.r_pos (-10000)

lemma idle_lower (l : ℕ) (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.refPrice x - Fintype.card (Letter s.m) * (2 * g.r (-10000)) ≤
      (r.snap l x).resNet C .idle (D^2) (g.r 500000) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r.net_lower x hx hh i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [refPrice, add_sub_assoc]
  refine h.trans (le_of_eq ?_)
  rw [State.resNet, State.cost, State.taps, State.oldMarks, State.reserve, State.resCost,
    Act.idle]
  simp only [add_zero]
  unfold State.oldSlots
  rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm,
    ← Finset.sum_sub_distrib]
  rfl

end Widen

/-! ### Prediction along an edge -/

variable {r} {x : Node K A J}

omit [Fintype J] in
lemma Valid.band_of_label (hx : r.Valid l x) (j : J) :
    ∃ t < l, (x.f.reb j).slot.band = band s g t := by
  obtain ⟨_,h,_⟩ := hx.tags
  exact ⟨_, h j⟩

omit [Fintype J] in
lemma Valid.band_len (hx : r.Valid l x) (j : J) :
    (x.f.reb j).slot.band.len = s.band.len := by
  obtain ⟨t, _, h⟩ := hx.band_of_label j
  rw [h]
  exact Band.len_scale ..

variable [Nonempty A]

private lemma slope_b (hx : r.Valid l x) :
    (𝔼 i, x.f.slope i) = (r.snap l x).b - finrank ℚ K * (4 * log D) := by
  rw [x.f.mean_slope hx.sound _ hx.band_len, State.b, State.width, State.h]
  simp only [snap, Width.Family.packet_leaf, inc, Sum.elim_inl, r.width_add,
    Finset.expect_add_distrib, Fintype.expect_const, hx.scale, ← Finset.mul_expect,
    Nat.cast_ofNat]
  ring

variable (a : Move s D)

private theorem pred_bridge [IsGalois ℚ K] (hx : r.Valid l x) :
    Fintype.card (Letter s.m) *
      ((r.child l x a).f.pred (g.r 200000) + r.gap x) =
    r.refPrice x + a.charge (r.snap l x) := by
  rw [gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * ((x.f.tensor (a.frame (r.snap l x).band)).pred _ - x.f.pred _) + _ = _
  rw [Frame.pred_tensor, slope_b hx, a.sum_row, a.sum_slope]
  rw [refPrice, Move.charge, State.band, Band.len_scale]
  simp only [Move.frame, snap]
  split <;> ring

variable (r l x)

omit [Nonempty A] [DecidableEq A] in
private lemma price_scale_aux (z : ℝ) :
    z / r.denom A = Fintype.card (Letter s.m) * (z / r.denom (A × Letter s.m)) := by
  rw [denom, denom, Fintype.card_prod, Nat.cast_mul, ← mul_assoc,
    ← div_div _ _ (Fintype.card (Letter s.m) : ℝ), mul_div_cancel₀ _ (by positivity)]

omit [Nonempty A] in
private lemma price_child :
    (r.snap l x).cost C (a.test (r.snap l x)) =
      Fintype.card (Letter s.m) * r.price (r.child l x a) := by
  let S := r.snap l x
  have slots : (r.data (r.child l x a)).slots =
      if a.mark then S.oldSlots + S.newSlots else S.oldSlots := by
    funext i
    change (x.f.tensor (a.frame S.band)).slots i = _
    rw [Frame.slots_tensor, Move.slots]
    split
    · rfl
    · rw [add_zero]; rfl
  have test : (r.data (r.child l x a)).test = a.test S := by
    rw [SweepData.test, Move.test, slots]
    split
    · rw [Packet.markers_add]; rfl
    · rfl
  rw [State.cost, price, test]
  exact r.price_scale_aux _

omit [Nonempty A] in
private lemma price_child_erase :
    (r.snap l x).cost C ((r.snap l x).taps a.act) =
      Fintype.card (Letter s.m) * r.price (r.child l x a).erase := by
  have hs : (r.data (r.child l x a).erase).slots = 0 := by
    funext i; exact Frame.slots_erase (r.child l x a).f i
  rw [State.cost, price, SweepData.test, hs, Packet.markers_zero, zero_add]
  exact r.price_scale_aux _

private theorem child_count [IsGalois ℚ K] (hm : a.mark = true) :
    Fintype.card (Letter s.m) *
      (𝔼 i, (((r.child l x a).f.slots i).card : ℝ)) =
    Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [child, Frame.slots_tensor, Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib,
    ← Nat.cast_sum, a.count, hm, ite_true, Finset.expect_add_distrib, Fintype.expect_const]
  simp only [Nat.cast_mul, Nat.cast_id, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_expect]
  rfl

variable {r l x}
variable [IsGalois ℚ K]

theorem upper_exact (hx : r.Chosen l x)
    (hy : r.Valid (l+1) (r.child l x a)) :
    (r.snap l x).cost C (a.test (r.snap l x)) ≤
      r.refPrice x + a.charge (r.snap l x) +
        Fintype.card (Letter s.m) * g.r (-2000) := by
  rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy, rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  rw [add_assoc]
  exact h

theorem bare_exact (hx : r.Chosen l x) (hm : a.mark = true)
    (hy : r.Valid (l+1) (r.child l x a))
    (hy' : r.Valid (l+1) (r.child l x a).erase)
    (hreb : ∀ j i, ((r.child l x a).f.reb j).f i ≤ g.r 12000) :
    (r.snap l x).cost C ((r.snap l x).taps a.act) ≤
      r.refPrice x + a.charge (r.snap l x) - (r.snap l x).budget +
        (Fintype.card (Letter s.m) * g.r (-2000) +
         2 * s.band.len * g.r 12000 *
           (Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K)) := by
  let y := r.child l x a
  have h : r.gap y.erase ≤ _ :=
    hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, y.erase, hy', rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  have hp := y.f.pred_erase (g.r 200000) _ _ s.band.len_pos.le hy.band_len hreb
  rw [price_child_erase, ← pred_bridge a hx.toValid, State.budget, ← child_count l r x a hm]
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans (add_le_add hp le_rfl)) (by positivity)) ?_
  apply le_of_eq
  rw [show (r.snap l x).top = g.r 200000 from rfl]
  ring

end Run
end OAI.NumberTheory.Beal.Calibration.Tree
