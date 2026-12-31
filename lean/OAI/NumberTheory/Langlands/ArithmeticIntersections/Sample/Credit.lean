module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Route

/-!
# Consistent fee systems

A fee is said to have *credit* if its submodularity defect can
be paid from the wallet (at some depth). Then subtracting the fee
from d preserves supermodularity. Fees compose on disjoint prime
sets. This applies in particular when replacing some ordinary
penalties by specialization fees, or convex combinations of these
and the ordinary penalties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample

open Filter
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type*}
    (s : Sample P G) (A : R.Bundle)

structure Credit (W : Finset Nat.Primes) (F : A.Cut → ℝ) : Prop where
  bot : F ⊥ = 0
  mono : Monotone F
  continuous : Continuous F
  paid : ∃ d, ∀ X Y, F (X ⊔ Y) + F (X ⊓ Y) ≤
    F X + F Y + s.wallet W d A X Y

def rebate (b : ℝ) (Y : A.Cut) (F : A.Cut → ℝ) (X : A.Cut) :=
  b * gap X Y - F X

/-- One discounted penalty. -/
structure Billed (W : Finset Nat.Primes) (b : ℝ) (Y : A.Cut) (F : A.Cut → ℝ) : Prop
    extends s.Credit A W F where
  rate_nonneg : 0 ≤ b
  le (X) : F X ≤ b * gap X Y
  eq (X) : Y ≤ X → F X = b * gap X Y
  sub_le (X Z) : F X - F Z ≤ b * gap X Z

variable {s A} {W V : Finset Nat.Primes} {F F' : A.Cut → ℝ} {b : ℝ} {Y : A.Cut}

lemma Credit.nonneg (h : s.Credit A W F) (X : A.Cut) : 0 ≤ F X :=
  h.bot ▸ h.mono bot_le

namespace Billed
variable (h : s.Billed A W b Y F)
include h

lemma free (X : A.Cut) (hle : X ≤ Y) : F X = 0 := by
  have hu := h.le X
  rw [gap_eq_zero.mpr hle, mul_zero] at hu
  exact le_antisymm hu (h.nonneg X)

lemma rebate_nonneg (X) : 0 ≤ rebate A b Y F X := sub_nonneg.mpr (h.le X)

lemma rebate_sub_le (X Z) :
    rebate A b Y F X - rebate A b Y F Z ≤ b * dist X Z := by
  rw [rebate, rebate]
  change _ ≤ b * (gap X Z + gap Z X)
  linarith only [mul_le_mul_of_nonneg_left (gap_triangle X Z Y) h.rate_nonneg, h.sub_le Z X]

end Billed

private lemma bill (hb : 0 ≤ b) (hn : ∀ X, 0 ≤ F X) (hu : ∀ X, F X ≤ b * gap X Y)
    (he : ∀ X, Y ≤ X → F X = b * gap X Y)
    (hl : ∀ X Z, F X - F Z ≤ b * gap X Z)
    (hp : ∃ d, ∀ X Z, F (X ⊔ Z) + F (X ⊓ Z) ≤ F X + F Z + s.wallet W d A X Z) :
    s.Billed A W b Y F where
  rate_nonneg := hb
  le := hu
  eq := he
  sub_le := hl
  paid := hp
  bot := le_antisymm ((hu _).trans (by rw [gap_eq_zero.mpr bot_le, mul_zero])) (hn _)
  mono := fun _ _ h => sub_nonpos.mp ((hl ..).trans (by rw [gap_eq_zero.mpr h, mul_zero]))
  continuous := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨b,hb⟩) fun X Z => ?_).continuous
    rw [Real.dist_eq, abs_sub_le_iff]
    change _ ≤ b * (gap X Z + gap Z X) ∧ _ ≤ b * (gap X Z + gap Z X)
    exact ⟨(hl ..).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (gap_nonneg ..)) hb),
      (hl ..).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (gap_nonneg ..)) hb)⟩

variable [MeasurableSpace G] [Arith.EvalRank]

lemma Credit.add (h : s.Credit A W F) (h' : s.Credit A V F') (hs : s.Sound)
    (hd : Disjoint W V) :
    s.Credit A (W ∪ V) (fun X => F X + F' X) where
  bot := by rw [h.bot, h'.bot, zero_add]
  mono := h.mono.add h'.mono
  continuous := h.continuous.add h'.continuous
  paid := by
    obtain ⟨d,hd₁⟩ := h.paid
    obtain ⟨e,hd₂⟩ := h'.paid
    refine ⟨max d e, fun X Y => ?_⟩
    rw [add_add_add_comm, wallet, hs.walletMap_union _ _ _ _ _ _ _ hd,
      add_add_add_comm (F X), add_add_add_comm (F X + F Y)]
    exact add_le_add
      ((hd₁ X Y).trans (add_le_add le_rfl (hs.walletMap_mono _ _ _ _ _ _ _ (le_max_left ..))))
      ((hd₂ X Y).trans (add_le_add le_rfl (hs.walletMap_mono _ _ _ _ _ _ _ (le_max_right ..))))

lemma Billed.add {b' : ℝ} (h : s.Billed A W b Y F) (h' : s.Billed A V b' Y F') (hs : s.Sound)
    (hd : Disjoint W V) :
    s.Billed A (W ∪ V) (b+b') Y (fun X => F X + F' X) where
  toCredit := h.toCredit.add h'.toCredit hs hd
  rate_nonneg := add_nonneg h.rate_nonneg h'.rate_nonneg
  le X := by rw [add_mul]; exact add_le_add (h.le X) (h'.le X)
  eq X hx := by rw [h.eq X hx, h'.eq X hx, add_mul]
  sub_le X Z := by
    rw [add_mul, add_sub_add_comm]
    exact add_le_add (h.sub_le X Z) (h'.sub_le X Z)

lemma Billed.scale (h : s.Billed A W b Y F) (hs : s.Sound) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) : s.Billed A W (t*b) Y (fun X => t * F X) := by
  apply bill (mul_nonneg ht h.rate_nonneg) (fun _ => mul_nonneg ht (h.nonneg _))
  · intro X; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.le X) ht
  · intro X hx; rw [h.eq X hx, mul_assoc]
  · intro X Z
    rw [mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.sub_le X Z) ht
  · obtain ⟨d,hd⟩ := h.paid
    refine ⟨d, fun X Z => ?_⟩
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left (hd X Z) ht).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (hs.walletMap_nonneg ..) ht')

lemma Sound.billed (hs : s.Sound) (A : R.Bundle) (hb : 0 ≤ b) (Y : A.Cut) :
    s.Billed A ∅ b Y (fun X => b * gap X Y) := by
  apply bill hb (fun X => mul_nonneg hb (gap_nonneg ..)) (fun _ => le_rfl) (fun _ _ => rfl)
  · intro X Z
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (gap_triangle X Z Y)) hb
  · refine ⟨0, fun X Z => ?_⟩
    rw [wallet, hs.walletMap_empty, add_zero, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [sup_idem, inf_idem] using gap_sup_add_gap_inf X Z Y Y) hb

namespace Route

variable (r : s.Route) (A : R.Bundle)

lemma billed (hs : s.Sound) (Y : A.Cut) :
    s.Billed A r.W r.duration Y (fun X => r.fee A X Y) := by
  apply bill r.duration_nonneg (fun _ => r.fee_nonneg ..) (fun _ => r.fee_le A hs ..)
  · intro X hx; rw [← r.fee_add_saving A hs, r.saving_eq_zero A hs hx, add_zero]
  · intro X Z
    exact (sub_le_iff_le_add.mpr (r.fee_triangle A hs X Z Y)).trans (r.fee_le A hs X Z)
  · obtain ⟨d,hd⟩ := r.exists_bound
    exact ⟨d, fun X Z => (r.defect A hs X Z Y).trans (add_le_add le_rfl
      (r.saving_le_walletMap A hs hd X Z))⟩

def price (b t : ℝ) (Y X : A.Cut) : ℝ :=
  t * r.fee A X Y + (b - t * r.duration) * gap X Y

lemma billed_price (hs : s.Sound) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : t * r.duration ≤ b) (Y : A.Cut) :
    s.Billed A r.W b Y (r.price A b t Y) := by
  have h := ((r.billed A hs Y).scale hs ht ht').add (hs.billed A (sub_nonneg.mpr hb) Y) hs
    (Finset.disjoint_empty_right _)
  rw [Finset.union_empty, add_sub_cancel] at h
  exact h

lemma rebate_price (hs : s.Sound) (b t : ℝ) (Y X : A.Cut) :
    rebate A b Y (r.price A b t Y) X = t * r.saving A X Y := by
  unfold rebate price
  rw [sub_mul, mul_assoc, ← r.fee_add_saving A hs]
  ring

end Route

lemma Sound.eventually_rebate_price [Arith.Excess R] (hs : s.Sound)
    {K : Set ℝ} (hK : BddBelow K) (d : ℝ) (hb : 0 ≤ b)
    {X : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : s.Route, r.W = returnWindow n K → (∀ q, r.depth q ≤ d) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * r.duration ≤ b →
      rebate A b Y (r.price A b t Y) X ≤ ε := by
  obtain ⟨δ,hδ,hbδ⟩ : ∃ δ > (0 : ℝ), b * (δ+δ) ≤ ε/2 := by
    refine ⟨(ε/2/(b+1))/2, by positivity, ?_⟩
    rw [add_halves]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (mul_div_cancel₀ _ (by positivity)).le
  obtain ⟨U,hU,hu⟩ := Metric.mem_closure_iff.mp hx δ hδ
  obtain ⟨V,hV,hv⟩ := Metric.mem_closure_iff.mp hy δ hδ
  filter_upwards [(hs.tendsto_walletMap d A A (aid _) hU hV hK).eventually
    (ge_mem_nhds (half_pos hε))] with n hn r hr hd t ht ht' hb'
  rw [r.rebate_price A hs]
  rw [← hr] at hn
  have h₁ : t * r.saving A U V ≤ ε / 2 :=
    (mul_le_of_le_one_left (r.saving_nonneg A hs U V) ht').trans
      ((r.saving_le_walletMap A hs hd U V).trans hn)
  have h₂ : t * r.saving A X Y - t * r.saving A U V ≤ ε / 2 := by
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_left (r.saving_sub_le A hs X Y U V) ht).trans
    rw [← mul_assoc]
    exact (mul_le_mul hb' (add_le_add hu.le hv.le) (by positivity) hb).trans hbδ
  linarith only [h₁, h₂]

lemma Credit.supermod [Arith.Excess R] (h : s.Credit A W F) (hs : s.Sound) (X Y : A.Cut) :
    (A.d X + ↑(-F X)) + (A.d Y + ↑(-F Y)) ≤
      (A.d (X ⊔ Y) + ↑(-F (X ⊔ Y))) + (A.d (X ⊓ Y) + ↑(-F (X ⊓ Y))) := by
  obtain ⟨b, hb⟩ := h.paid
  rw [add_add_add_comm, add_add_add_comm (A.d (X ⊔ Y))]
  apply le_trans _ (add_le_add (hs.wallet_d W b A X Y) le_rfl)
  rw [add_assoc (A.d X + A.d Y)]
  apply add_le_add le_rfl
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [hb X Y]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample
