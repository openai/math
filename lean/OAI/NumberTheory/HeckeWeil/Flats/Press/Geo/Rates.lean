module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Energy

/-! # Convert price certificates to retention bounds -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype D'] [Fintype B] [Fintype Y] [AddCommGroup Y]
  {f : Fabric D B (Y × Vec k)} {p : Pattern g k D D' B Y}
  {r G : ℝ} (bill : Bill f p r G) (good : f.Good) (mix : f.Mixed)
  {fee : Box g B Y → Fee g} {A tax : ℕ}
  (fair : ∀ z, Fair A tax (p.layout z.1) (p.ask f z) (fee z))
  {f' : Fabric D' (CellBase g B) Y} (outcome : p.Outcome f fee f')

include bill

section
omit [Fintype D']

lemma r0 : 0 ≤ r := by rcases bill.casesR with h | h <;> simp [h]

lemma retention (m z) :
    ((((p.plan m).routes z.1).kept (p.ask f z) (fee z) : ℕ) : ℝ)
    ≤ r * ow f p z + ∑ a, (fee z).width a * routed ((p.plan m).routes z.1) a := by
  unfold Routes.kept
  push_cast
  apply add_le_add
  · rw [ow, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rcases bill.casesR with h | h
    · simp [bill.old h, h]
    · rw [h, one_mul]; split
      · exact le_rfl
      · positivity
  · refine sum_le_sum fun a _ => ?_
    unfold routed; split <;> simp

lemma quote_all z : Quote (p.layout z.1) (p.ask f z)
    (rate * ow f p z + G * (occ f p z * drift f p z) + occ f p z * (100 * r * xscale f)) := by
  unfold occ
  split
  · simpa using bill.quoted z ‹_›
  · rename_i hb
    simp only [zero_mul, mul_zero, add_zero]
    have nn := mul_nonneg rate0 (ow0 f p z)
    refine ⟨nn, fun _ _ => ?_⟩
    have h := wt_dead _ _ z hb
    unfold wt mass at h
    norm_cast at h
    simp at h
    simpa [sum_port, h] using nn

include fair in
/--
Average over modes: supply retention covered by market cost,
which in turn is covered by the quote plus fees.
-/
lemma retention_pair z :
    ((((p.plan false).routes z.1).kept (p.ask f z) (fee z) : ℝ) +
     (((p.plan true).routes z.1).kept (p.ask f z) (fee z) : ℝ)) ≤
    2 * ((rate + r) * ow f p z + G * (occ f p z * drift f p z) +
      occ f p z * (100 * r * xscale f) + eps * wt f p z + A * (fee z).counter + tax) := by
  have h := (fair z).cost _ (quote_all bill z)
  rw [bill.market] at h
  rw [← eps, ← wt] at h
  refine (add_le_add (retention bill false z) (retention bill true z)).trans ?_
  rw [add_add_add_comm, ← sum_add_distrib]
  have u :
      (∑ a, ((fee z).width a * routed ((p.plan false).routes z.1) a +
        (fee z).width a * routed ((p.plan true).routes z.1) a))
      ≤ 2 * ∑ a, (fee z).width a * (g.market.cost a : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_add, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (bill.cost _ _) (by positivity)
  linarith only [h, u]

end

include good mix fair outcome

lemma W' :
    (f'.W : ℝ) ≤
      (rate + r) * f.W + G * (delta k * f.V) + 100 * r * (8 * (2 * f.W + f.n)) +
      eps * (2 * f.W) + A * (∑ z, ((fee z).counter : ℝ)) +
      Fintype.card (Box g B Y) * (tax : ℝ) := by
  have start : 2 * (f'.W : ℝ) ≤ (p.kept f fee false : ℝ) + p.kept f fee true := by
    rw [two_mul]; exact_mod_cast add_le_add (outcome.W false) (outcome.W true)
  rw [Pattern.kept, Pattern.kept, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib] at start
  have h := start.trans (sum_le_sum fun z _ => retention_pair bill fair z)
  rw [← mul_sum] at h
  refine (le_of_mul_le_mul_left h (by norm_num)).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_wt _ _ bill.valid good,
    sum_ow _ _ bill.valid, sum_const, card_univ, nsmul_eq_mul]
  rw [← N, mul_left_comm (N f p)]
  have := r0 bill
  have := bill.g0
  gcongr 5
  -- Bound occupied drift sum and scale sum.
  · apply mul_le_mul_of_nonneg_left _ bill.g0
    refine le_of_sq_le_sq ?_ (mul_nonneg (delta0 _) (V0 _))
    refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
    simp_rw [occ_sq]
    exact deviation bill mix
  · exact total_scale bill good

omit bill good mix fair outcome

/-! ## New potential as function of old W, V and costs -/

def wRate (r amp : ℝ) (w : Weight) : ℝ :=
  w.a * (rate + r + 1600 * r + eps * 2) + w.b * amp * 32 * r

def vRate (r amp G δ : ℝ) (w : Weight) : ℝ :=
  w.a * G * δ + w.b * amp * (r * 2 * δ + (1 - r) * 3)

def nRate (r amp : ℝ) (w : Weight) : ℝ := w.a * 800 * r + w.b * amp * r * 16

lemma a0 (w : Weight) : 0 ≤ w.a := zero_le_one.trans w.a_ge

include bill good mix fair outcome in
lemma weighted (w : Weight) :
    f'.potential w ≤
      wRate r (amp g A) w * f.W + vRate r (amp g A) G (delta k) w * f.V +
      w.a * A * (∑ z, ((fee z).counter : ℝ)) +
      (nRate r (amp g A) w * f.n + w.a * Fintype.card (Box g B Y) * (tax : ℝ)) := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (W' bill good mix fair outcome) (a0 w))
    (mul_le_mul_of_nonneg_left (V' bill good mix fair outcome) w.b_nn)).trans ?_
  apply le_of_eq
  unfold wRate vRate nRate
  ring

structure Quality (cost : Market → ℕ) (r G ampBound : ℝ)
    (m : Move k D D') : Prop where
  amp : amp m.shape (cost m.shape.market) = ampBound
  bill {B Y : Type} [Fintype B] [Fintype Y] [AddCommGroup Y]
    (f : Fabric D B (Y × Vec k)) :
      f.Good → Bill f (m.stencil.pattern f) r G

lemma Quality.sound {cost : Market → ℕ} {before after : Weight} {fac C : ℝ}
    {m : Move k D D'} (h : Quality cost r G C m)
    (wok : wRate r C after ≤ fac * before.a)
    (vok : vRate r C G (delta k) after ≤ fac * before.b) :
    Sound cost before after fac m := by
  refine ⟨fun f good => (h.bill f good).valid, ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (max (after.a * cost m.shape.market)
    (max (nRate r C after) (after.a * Fintype.card m.shape.R.ty)))
  rw [max_le_iff, max_le_iff] at hK
  refine ⟨K, ?_⟩
  intro B Y _ _ _ f fee f' tax good mix _ fair outcome
  refine (weighted (h.bill f good) good mix fair outcome after).trans ?_
  rw [h.amp, Fabric.potential, mul_add, ← mul_assoc, ← mul_assoc]
  refine add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right wok (by positivity))
      (mul_le_mul_of_nonneg_right vok (V0 _)))
    (mul_le_mul_of_nonneg_right hK.1 (by positivity))) ?_
  rw [add_comm (tax : ℝ), mul_add, mul_one, add_mul]
  refine add_le_add
    (mul_le_mul hK.2.1 (by exact_mod_cast f.n_le) (by positivity) (by positivity)) ?_
  calc
    _ = (after.a * Fintype.card m.shape.R.ty) * tax * (Fintype.card B * (Fintype.card Y : ℝ)) := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      ring
    _ ≤ _ := by
      simp only [Fintype.card_prod, card_vec]
      push_cast
      gcongr
      · exact hK.2.2
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma delta_tends : Tendsto delta atTop (nhds 0) := by
  have h := fun k => tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)
  unfold delta
  simpa only [pow_zero, pow_one, zero_add, mul_zero, Real.sqrt_zero, ← add_div,
    ← mul_div_assoc] using
    ((((h 1).add (h 0)).const_mul 9).const_mul 8).sqrt

/-- Moves available as `k` grows with fixed surcharge and amplification. -/
structure Series (cost : Market → ℕ) (r : ℝ) (D D' : Type) [Fintype D] where
  G : ℝ
  amp : ℝ
  amp0 : 0 ≤ amp
  quality : ∀ᶠ k in atTop, ∃ m : Move k D D', Quality cost r G amp m

/-- Given rate bounds at δ = 0 (strict for V), moves are sound for large `k`. -/
lemma Series.eventually_sound {cost : Market → ℕ} {before after : Weight} {fac : ℝ}
    (s : Series cost r D D')
    (wok : wRate r s.amp after ≤ fac * before.a)
    (vok : after.b * s.amp * ((1 - r) * 3) < fac * before.b) :
    ∀ᶠ k in atTop, ∃ m : Move k D D', Sound cost before after fac m := by
  have hv : Tendsto (fun k => vRate r s.amp s.G (delta k) after)
      atTop (nhds (vRate r s.amp s.G 0 after)) :=
    (delta_tends.const_mul _).add
      (((delta_tends.const_mul _).add_const _).const_mul _)
  filter_upwards [s.quality, hv.eventually_le_const (by simpa [vRate] using vok)]
    with k hm ht
  obtain ⟨m, hm⟩ := hm
  exact ⟨m, hm.sound wok ht⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo
