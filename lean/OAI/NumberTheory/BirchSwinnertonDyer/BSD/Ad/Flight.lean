module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Tele.Shuttle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Amount

/-! First-order credit comparison with a left-right wire.
If cold resource prices have the expected upper bound,
opposite volume is bounded by forward volume for complementary rows,
to within error controlled by temperature, cloud width and resource slack. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row Filter Topology
open scoped Classical


open Long
open scoped _root_.Matrix Kronecker
namespace Tele

variable {A B C K : Type} {lam : ℝ} {p q : Base}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- Double tariff: horizontal length twice, thermal offset once. -/
def wide (lam h : ℝ) := tariff lam h + h

theorem wide_top (lam) : Tendsto (wide lam) atTop atTop :=
  (tariff_top lam).atTop_add_atTop tendsto_id

theorem fee_time (s t x) : fee s x + fee t x = fee (s+t) x := by
  unfold fee
  cases wbExp.symm x.toNNReal <;> simp [add_mul]

omit [DecidableEq A] [DecidableEq B] in
/-- Wide-tariff expansion of probe plus a cold wire price. -/
theorem expansion {P : Price Base lam} (hp : P.Sharp)
    (d) (R : Rack A) {X : Matrix B A ℂ} (hx : Full X) :
    Expansion (wide lam)
      (fun h => P (R.tensor X (hub d h 0)) + fee h (Nat.card B))
      (Nat.card B) (P.mass d R X) := by
  refine .of_price (wide_top _) (Nat.cast_nonneg _) (hp.tendsto_probe d 0 R hx) ?_
  filter_upwards with h
  rw [P.probe_eq d 0 R hx, add_right_comm,fee_time]
  rfl

/-- Scalar correction from the charged sector. -/
def debit (lam c d : ℝ) := lam/2 * (Real.log c - Real.log d)

theorem debit_lower {lam c d} (hl : 0 ≤ lam) (hc : 0 ≤ c) (hd : c ≤ d) :
    -(d * (lam/2)) ≤ c * debit lam c d := by
  rcases hc.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact neg_nonpos.mpr (mul_nonneg (hc.trans hd) (by positivity))
  have he := Real.log_le_sub_one_of_pos (div_pos (h.trans_le hd) h)
  rw [Real.log_div (h.trans_le hd).ne' h.ne',
    le_sub_iff_add_le,le_div_iff₀ h] at he
  unfold debit
  linarith [mul_le_mul_of_nonneg_left he hl,mul_nonneg hl hc]

theorem debit_fee {c d z : ℝ} (hc : 0 ≤ c) (hd : c ≤ d)
    (hz : 0 ≤ z) (hs : z ^ 2 = d⁻¹) (lam h) :
    fee lam z + fee (tariff lam h) c =
      fee h c + debit lam c d := by
  rcases hc.eq_or_lt with he|he
  · simp [← he]
  have hd' : 0 < d := he.trans_le hd
  have hz' : 0 < z := by
    nlinarith [inv_pos.mpr hd']
  rw [fee_of_pos _ hz',fee_of_pos _ he,fee_of_pos _ he,
    ← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_eq_coe]
  have hl := Real.log_pow z 2
  rw [hs,Real.log_inv] at hl
  norm_num at hl
  unfold debit tariff
  linear_combination -lam/2 * hl

variable {P : Price Base lam} {X : Matrix B A ℂ} {Y : Matrix C A ℂ}

theorem wire (hp : P.Sharp) (p q) :
    P ((Rack.leg p B).tensor (1 : Matrix B B ℂ) q) =
      fee (dist q p + lam/2) (Nat.card B) := by
  cases isEmpty_or_nonempty B
  · have : (1 : Matrix B B ℂ) = 0 := Matrix.ext fun i => isEmptyElim i
    simp [this]
  rw [Rack.wire,hp.wire,fee_of_pos _ (by exact_mod_cast Nat.card_pos)]

omit [DecidableEq A] [Fintype B] [Fintype C] in
theorem Linked.le (h : Linked X Y) :
    (Nat.card C : ℝ) ≤ Nat.card A := by
  rw [← h.size,Nat.cast_add]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem bottom (hp : P.Sharp) (hx : Linked X Y)
    {z : ℂ} (hz : ‖z‖ ^ 2 = (Nat.card A : ℝ)⁻¹)
    (R : Rack A) (d) {h} (hh : 0 ≤ h) :
    lseTwo (wide lam h)
        (fee (wide lam h) (Nat.card B))
        (P (R.tensor Y (hub (!d) h 0)) + fee h (Nat.card C) +
          debit lam (Nat.card C) (Nat.card A))
    ≤ P ((out C R (hub (!d) h 0)).tensor (start X * shuttle z) (hub d h 0)) := by
  let p := hub d h 0
  let q := hub (!d) h 0
  have w : dist q p + lam/2 = wide lam h := by
    unfold wide tariff q p
    rw [dist_comm,hub_not,hub_dist,abs_of_nonneg (by linarith)]
    ring
  have t : dist p 0 + lam/2 = tariff lam h := by
    rw [dist_comm,Width.hub_dist_zero,abs_of_nonneg hh]; rfl
  apply le_trans _ ((window_bound P hx R p q z).trans (spun_bound P hx R p q z))
  rw [window_eq, wire hp,w,wire hp,t, add_left_comm (fee lam _),
    debit_fee (Nat.cast_nonneg _) hx.le (norm_nonneg _) hz,
    ← add_assoc]
  refine lseTwo_mono ?_ le_rfl le_rfl
  rw [← w]
  exact (width_price hp).lower (by simp) (by simp)

variable [Field K] {H : TF Base K} {σ : K →+* ℂ}

theorem scale [IsAlgClosed K] (σ : K →+* ℂ) (n : ℕ) :
    ∃ z, ‖σ z‖ ^ 2 = (n : ℝ)⁻¹ ∧ n * ‖σ z‖ ^ 2 ≤ 1 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (n:K)⁻¹ (by decide : 0 < 2)
  have e : ‖σ z‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [← norm_pow,← map_pow,hz]
    simp
  refine ⟨z,e,?_⟩
  rw [e]
  by_cases hn : n = 0
  · simp [hn]
  rw [mul_inv_cancel₀ (by exact_mod_cast hn)]

/-- Ground resource upper bound for the indicated direction. -/
def Resource (H : TF Base K) (d : Bool) (R : Rack A) (ε : ℝ) : Prop :=
  ∀ᶠ h in atTop,
    H (R.tensor (1 : Matrix A A K) (hub d h 0)) ≤
      fee h (Nat.card A) + ε

theorem compare_start [IsAlgClosed K] (hp : P.Fits H σ) (ht : H.Triv)
    (hx : Linked X Y)
    {R : Rack A} {d : Bool} {ε} (hr : Resource H (!d) R ε) :
    P.mass (!d) R Y + Nat.card C * debit lam (Nat.card C) (Nat.card A)
    ≤ P.mass d (inlet C R) (start X) + Nat.card A * (ε + H.width (spots C R)) := by
  obtain ⟨z,hz,hb⟩ := scale σ (Nat.card A)
  have hstart : Full (start (C:=C) X) := hx.full.sum .one
  have he := expansion hp.sharp d (inlet C R) hstart
  rw [Nat.card_sum,hx.size] at he
  have hlo := (Expansion.tariff (wide_top lam) (Nat.cast_nonneg (Nat.card B))).stack
    ((expansion hp.sharp (!d) R hx.symm.full).add_const
      (debit lam (Nat.card C) (Nat.card A)))
  rw [← Nat.cast_add,hx.size,zero_add] at hlo
  apply hlo.slack he
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with h hres hh
  apply (bottom hp.sharp hx hz R d hh).trans
  apply (top_bound hp ht hb ..).trans
  rw [add_assoc,WithBot.coe_add, ← add_assoc (fee _ _)]
  exact add_le_add le_rfl (add_le_add hres le_rfl)

theorem compare [IsAlgClosed K] (hp : P.Fits H σ) (ht : H.Triv) (hw : H.Realizes)
    (hx : Linked X Y)
    {R : Rack A} {d : Bool} {ε} (hr : Resource H (!d) R ε)
    {ρ} (hrho : 0 ≤ ρ) (hv : Long.Thin ρ R.box.support) :
    P.mass (!d) R Y
    ≤ P.mass d R X + Nat.card A * (ε + 4*ρ + lam/2) := by
  have hs : Long.Thin ρ (spots C R) :=
    (hv.insert_zero hrho).subset
      (Rack.tags_sub (by simp)
        (R.on_support.mono (Finset.subset_insert ..)) (Rack.leg_on _ (by simp)))
  have h₁ := compare_start hp ht hx hr
  have hw' := (width_tf hw).vertical hrho hs
  have h₂ : P.mass d (inlet C R) (start X) ≤ P.mass d R X + Nat.card A * (2*ρ) := by
    have hleg := hp.sharp.mass_leg (A:=C) d 0
    rw [coord_zero] at hleg
    have := hp.sharp.mass_sum_upper d R (.leg 0 C) hx.full Full.one hrho hs
    rw [hleg,add_zero,Nat.card_sum,hx.size] at this
    exact this
  linarith [debit_lower P.pos.le (Nat.cast_nonneg _) hx.le,
    mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (Nat.card A))]

namespace Resource
variable {d : Bool} {R : Rack A} {S : Rack B} {ε δ : ℝ}

theorem leg (hw : H.Realizes) (he : 0 < ε) (y) :
    Resource H d (.leg (coord 0 y) A) ε := by
  have hs := (hub_buse d 0 y 0).mul_const (Real.log (Nat.card A))
  rw [neg_zero,zero_mul,hub_zero] at hs
  filter_upwards [((tendsto_order.mp hs).2 ε he)] with h hh
  cases isEmpty_or_nonempty A
  · have : (1 : Matrix A A K) = 0 := Matrix.ext fun i => isEmptyElim i
    simp [this]
  rw [fee_of_pos _ (by exact_mod_cast Nat.card_pos),Rack.wire,H.wire,hw,
    ← WithBot.coe_add,WithBot.coe_le_coe]
  linarith

theorem prod (h : Resource H d R ε) (g : Resource H d S δ) :
    Resource H d (R.prod S) (ε + δ) := by
  filter_upwards [h,g] with t h g
  rw [← Matrix.one_kronecker_one,H.tensor_kron,
    Nat.card_prod,Nat.cast_mul,fee_mul _ (Nat.cast_nonneg _),
    WithBot.coe_add, add_add_add_comm (fee _ _) (fee _ _)]
  exact add_le_add h g

theorem sum (hw : H.Realizes)
    (h : Resource H d R ε) (g : Resource H d S ε)
    {ρ} (hr : 0 ≤ ρ) (hv : Long.Thin ρ (R.tags S)) :
    Resource H d (R.sum S) (ε+2*ρ) := by
  filter_upwards [h,g,eventually_gt_atTop (0:ℝ)] with t h g ht
  rw [← Matrix.fromBlocks_one,H.tensor_sum,Nat.card_sum,Nat.cast_add]
  have high := (width_tf hw).hub_upper (R.zero_mem_tags S) hr hv d ht.le
  rw [add_zero] at high
  apply (lseTwo_mono le_rfl h g).trans
  apply (lseTwo_slack ht (by positivity) high ..).trans
  rw [lseTwo_add,lseTwo_fee ht (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    WithBot.coe_add, add_assoc]

end Resource
end Tele

namespace Ambient

theorem resource (a : Ambient) (d) {A : Slot} {R : a.toPlace.Sheet A}
    (h : R.Hall) {ε} (he : 0 < ε) :
    ∀ᶠ i in a.u, Tele.Resource a.H d (R.rack i) ε := by
  induction h generalizing ε with
  | leg A t ht => exact Eventually.of_forall fun i => .leg a.realizes he (t i)
  | @prod A B R S _ _ heR heS =>
      filter_upwards [heR (half_pos he),heS (half_pos he)] with i hR hS
      rw [← add_halves ε]
      convert hR.prod hS using 1
      rfl
  | @sum A B R S _ _ heR heS =>
      filter_upwards [heR (half_pos he),heS (half_pos he),
        Long.thin_tags R S (by positivity : 0 < ε/4)] with i hR hS hv
      rw [show ε = ε/2 + 2*(ε/4) by ring]
      convert hR.sum a.realizes hS (by positivity) hv using 1
      rfl

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
