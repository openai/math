module

public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.Beal.PowerPrice.Cost
public import OAI.NumberTheory.Beal.PowerPrice.Torus
public import OAI.NumberTheory.Beal.Cone.Costs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.PowerPrice

open Gauss Cone OAI.NumberTheory.Transcendence.Arith Finset
open scoped BigOperators

variable {K A X S B : Type} {ι : S → Type} [Field A] [Field B]

lemma charges_mono (m : S → ℝ) (α : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (s : S) :
    Monotone (charges m α b ε s) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pen_mono _ hb h) hε

namespace Rig

variable [Fintype S] [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Finite

variable [Finite X] [Nonempty X]
variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p)
variable (w : ∀ s, ι s → ℝ)

def bid (a : Arena A B) (p : PriceAt B) (w : ∀ s, ι s → ℝ) : ℝ :=
  R.trial.price a p (extend X w 0)

include ha

lemma leg_eq {f : S → ℕ → ℝ} (s : S) (hf : f s 0 = 0) :
    R.trial.leg a p (extend X w f) s = R.leg p a.emb (vars X a w) s (f s) := by
  apply (R.trial.gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => mark (a.x (extend X w f)) s k •
          R.signal a.emb (vars X a w) s ^ k.val)
      from funext fun k => funext fun x => R.trial_eval_gauss a w f s k x]
  exact (Leg.gen_series_card _ _ hf).rescale fun k =>
    (av_mark ha w f s hf k).trans (p.lab.av_scl _).symm

lemma price_eq {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) :
    R.trial.price a p (extend X w f) = R.charge p a.emb (vars X a w) f := by
  unfold Trial.price charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body body
  change Body.view p.lab R.tap + (∑ s : S, _) = _
  congr 1
  exact sum_congr rfl fun s _ => congrArg (Leg.atSite · _) (R.leg_eq ha w s (hf s))

lemma bid_eq :
    R.bid a p w = R.cost p a.emb (vars X a w) :=
  R.price_eq ha w (fun _ => rfl)

lemma price_le [Costs] {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0)
    (hm : ∀ s, Monotone (f s)) :
    R.trial.price a p (extend X w f) ≤ R.bid a p w := by
  rw [R.bid_eq ha, R.price_eq ha w hf]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun s _ => Leg.atSite_mono ?_ _))
  apply (Leg.gen_series_card p.lab _ (hf s)).le
  intro k
  exact p.lab.shrink_scl ((hf s).ge.trans (hm s (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)

end Finite

variable [Field K] [NumberField K] {e : K →+* A} {P : System e}

section Finite
variable [Finite X] [Nonempty X]

def cold (P : System e) (w : ∀ s, ι s → ℝ) :=
  R.bid P.arena P.cold w

lemma cold_scale (h : P.Valid) (w : ∀ s, ι s → ℝ) {g : ℝ} (hg : 0 < g) :
    (R.scale g).cold P (g • w) = g * R.cold P w := by
  unfold cold bid
  rw [trial_scale, ← smul_extend]
  exact h.hom _ _ hg

def drop (P : System e) (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  R.cold P w - P.coldPrice R.trial (extend X w f)

/-- Left side with possible penalties. -/
def debit (P : System e) (V : Finset (FinPlace K)) (t : ℝ)
    (w : ∀ s, ι s → ℝ) (f : S → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * P.mean v t (P.loss R.trial (extend X w f))

lemma debit_transfer [Costs] (h : P.Valid) (V : Finset (FinPlace K))
    {t : ℝ} (ht : 0 < t) (w : ∀ s, ι s → ℝ)
    {f : S → ℕ → ℝ} (hf : ∀ s, f s 0 = 0) (hm : ∀ s, Monotone (f s)) :
    R.debit P V t w 0 ≤
      R.debit P V t w f + (∑ v ∈ V, v.place.weight) * R.drop P w f := by
  rw [debit, debit, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  rw [add_comm, ← sub_le_iff_le_add, ← map_sub]
  apply (P.mean v t).le_const ((h.bdd _ _ _ ht).sub (h.bdd _ _ _ ht))
  intro s
  rw [Pi.sub_apply, System.loss, System.loss, sub_sub_sub_comm]
  exact sub_le_self _ (sub_nonneg.mpr (R.price_le (P.generic_lab s) w hf hm))

end Finite

private lemma estimate {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' W : ℝ} {M c' : ι' → ℝ}
    (hb : 0 < b) (hk : 0 < κ) (hM : 𝔼 i, M i ≤ b * a)
    (ht : z ≤ z' + W * (c-p))
    (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (c' i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  linear_combination ht + hpf + ub

lemma empirical [Costs] [Fintype X] [Nonempty X] (h : P.Valid)
    (V : Finset (FinPlace K)) (Q : ∀ s, ι s → ℝ) (α : ℝ)
    {ρ : (K →+* ℂ) → ∀ s, ι s → ℝ} (hR : R.RMS e ρ)
    {m : S → ℝ} (hm : ∀ s, 0 < m s) {κ b q : ℝ} (hk : 0 < κ) (hb : 0 < b) (hq : 0 ≤ q) :
    R.debit P V (κ/b) (wt Q b) 0 ≤
      (𝔼 σ, (R.cold P (wt (shift Q κ α (ρ σ)) b) - R.cold P (wt Q b)))
      + κ/b * R.trial.dim + κ * (∑ s, m s / 2)
      + (1 + q + ∑ v ∈ V, v.place.weight) *
        R.drop P (wt Q b) (charges m α b (κ/(1+q))) := by
  classical
  obtain ⟨M,hM,harch⟩ := arch_exists R Q α hR hm hk hb hq
  have ht : 0 < κ/b := by positivity
  exact estimate hb hk hM
    (R.debit_transfer h V ht _ (charges_zero m α b (κ/(1+q)))
      (charges_mono m α hb (by positivity)))
    (h.pf R.trial _ V ht M
      (fun σ => extend X (wt (shift Q κ α (ρ σ)) b) 0)
      (fun _ => extend X (wt Q b) 0)
      q hq id harch)

end Rig
end OAI.NumberTheory.Beal.PowerPrice
