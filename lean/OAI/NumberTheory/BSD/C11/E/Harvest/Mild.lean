module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Payment
public import OAI.NumberTheory.BSD.C11.E.Harvest.Scene
public import OAI.NumberTheory.BSD.C05.Frame.Output

/-!
# Frame limits to two-grade limits
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Filter Topology
open scoped Matrix

namespace OAI.NumberTheory.BSD.C11.E

open Walk D
open Paints GFrame
open scoped GFrame.Studio.Fast

namespace Paymaster

def sale (t : Paymaster) (b : Bool) (x : Vec) :=
  t.B.c (input t.U b x)

lemma sale_true (t : Paymaster) (x) : t.sale true x = 0 := by
  change t.B.c (run t.U (x,0)) = 0
  simp [Bench.c, run_def]

def rate (t : Paymaster) (x : Vec) :=
  t.B.r false (input t.U false x)

structure Fit {C : Stage} [C.Tensor] [C.Full] {s : Scene C}
    (t : Paymaster) (β : ℝ) (f : Sowing s) : Prop where
  ready : f.Ready
  receipt : t.Receipt f.day
  k : t.B.κ false = β
  toll (x y) :
    t.B.e (t.X false x) (t.X false y) = s.h.toll (ray f.m x) (ray f.m y)
  night (x y) :
    (f.fall β).pack.cov x y = wdot t.B.w (t.rate x) (t.rate y)

namespace Fit

variable {C : Stage} [C.Tensor] [C.Full] {s : Scene C}
  {t : Paymaster} {β : ℝ} {f : Sowing s} (q : t.Fit β f)

include q

lemma cov (x y) : (f.rise β).pack.cov x y = t.vv false false x y :=
  q.receipt.av false false x y

lemma calib (x y) : (f.rise β).pack.test β (.fee x y) = t.pairErr x y := by
  rw [← q.receipt.fee, q.k, q.toll]
  rfl

lemma cost (w) : f.day.cost w = t.purse true (rvec w) - t.vv true true (rvec w) (rvec w) := by
  rw [Voucher.cost, q.receipt.bank, ← q.receipt.av]
  simp only [sq]
  rfl

end Fit

def Mild (t : ℕ → Paymaster) (α Z : ℝ) : Prop :=
  Output (B := fun n => (t n).B) (fun n => (t n).s) (fun n => (t n).U) α Z

namespace Mild

lemma allowed (b : Bool) (x) : Allowed b (inject b x) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

variable {t : ℕ → Paymaster} {α Z : ℝ} (g : Mild t α Z)

include g

lemma pair (b c : Bool) (x y) :
    Tendsto (fun n => (t n).vv b c x y -
      wdot (t n).B.w ((t n).sale b x) ((t n).sale c y))
      atTop (𝓝 (gram α (inject b x) (inject c y))) :=
  Output.pair_tendsto g (allowed b x) (allowed c y)

lemma hh (x y) :
    Tendsto (fun n => (t n).vv false false x y -
      wdot (t n).B.w ((t n).sale false x) ((t n).sale false y))
      atTop (𝓝 0) := by
  simpa [gram, inject, GFrame.J] using g.pair false false x y

lemma hd (x y) :
    Tendsto (fun n => (t n).vv false true x y) atTop (𝓝 (α * (x ⬝ᵥ y)^2)) := by
  simpa [sale_true, gram, inject, GFrame.J] using g.pair false true x y

lemma dd (x y) :
    Tendsto (fun n => (t n).vv true true x y)
      atTop (𝓝 (α * ((x ⬝ᵥ y)^2 + (x ⬝ᵥ x)*(y ⬝ᵥ y)/2))) := by
  simpa [sale_true, gram, inject, GFrame.J] using g.pair true true x y

lemma calib (x y) :
    Tendsto (fun n => (t n).pairErr x y) atTop (𝓝 0) :=
  Output.centered_tendsto g (allowed false x) (allowed false y)

lemma purse [GFrame.Palette] (b x) :
    Tendsto (fun n => (t n).purse b x - (t n).vv b b x x) atTop (𝓝 0) := by
  have h := (Output.res_tendsto g (allowed b x)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  simp_rw [purse_sub]
  exact h

lemma sale (x) : ∃ M, ∀ᶠ n in atTop, wnorm (t n).B.w ((t n).sale false x) ≤ M := by
  obtain ⟨M,h⟩ := Output.bound g ‖inject false x‖
  exact ⟨M,h.mono fun n hn => hn _ le_rfl⟩

lemma err (x) :
    Tendsto (fun n => wnorm (t n).B.w ((t n).rate x - (t n).sale false x)) atTop (𝓝 0) :=
  Output.r_tendsto g false (inject false x)

lemma tight (x) : ∃ M, ∀ᶠ n in atTop, (t n).vv false false x x ≤ M := by
  obtain ⟨M,h⟩ := g.sale x
  refine ⟨1 + M^2, ?_⟩
  filter_upwards [h, (g.hh x x).eventually_le_const zero_lt_one] with n hn k
  refine (sub_le_iff_le_add.mp k).trans (add_le_add le_rfl ?_)
  rw [← wnorm_sq (t n).B.w_nonneg]
  exact pow_le_pow_left₀ (wnorm_nonneg ..) hn _

lemma rate (x) : ∃ M, ∀ᶠ n in atTop, wnorm (t n).B.w ((t n).rate x) ≤ M := by
  obtain ⟨M,h⟩ := g.sale x
  refine ⟨1 + M, ?_⟩
  filter_upwards [h, (g.err x).eventually_le_const zero_lt_one] with n hn k
  rw [← sub_add_cancel ((t n).rate x) ((t n).sale false x)]
  exact (wnorm_add_le (t n).B.w_nonneg ..).trans (add_le_add k hn)

lemma rate_sub (x) {z : (n : ℕ) → (t n).B.Lane → ℝ}
    (hz : ∃ M, ∀ᶠ n in atTop, wnorm (t n).B.w (z n) ≤ M) :
    Tendsto (fun n => wdot (t n).B.w ((t n).rate x) (z n) -
      wdot (t n).B.w ((t n).sale false x) (z n)) atTop (𝓝 0) := by
  obtain ⟨M,h⟩ := hz
  have hu := (g.err x).mul_const M
  rw [zero_mul] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [h] with n hn
  rw [← wdot_sub_left, Real.norm_eq_abs]
  exact (abs_wdot_le (t n).B.w_nonneg ..).trans
    (mul_le_mul_of_nonneg_left hn (wnorm_nonneg ..))

lemma hh_rate (x y) :
    Tendsto (fun n => (t n).vv false false x y -
      wdot (t n).B.w ((t n).rate x) ((t n).rate y))
      atTop (𝓝 0) := by
  have h := (g.hh x y).sub ((g.rate_sub x (g.rate y)).add (g.rate_sub y (g.sale x)))
  rw [add_zero, sub_zero] at h
  refine h.congr fun n => ?_
  rw [wdot_comm _ ((t n).rate y), wdot_comm _ ((t n).sale false y)]
  ring

theorem warm [GFrame.Palette]
    {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    {s : ∀ n, Scene (C n)} {β : ℝ} {f : ∀ n, Sowing (s n)}
    (ha : 0 < α) (q : ∀ n, (t n).Fit β (f n)) :
    Warm β α f where
  ready n := (q n).ready
  alpha_pos := ha
  pulse := {
    calib := fun x y => (g.calib x y).congr fun n => ((q n).calib x y).symm
    tight := fun x => by
      obtain ⟨M,h⟩ := g.tight x
      exact ⟨M,h.mono fun n hn => ((q n).cov x x).le.trans hn⟩
    residual := fun i => (g.purse false (unit i)).congr fun n => by
      rw [(q n).cov, (q n).receipt.capital]
  }
  cost w := (g.purse true (rvec w)).congr fun n => ((q n).cost w).symm
  cov x y := (g.hh_rate x y).congr fun n => by rw [(q n).cov, (q n).night]
  mix x y := (g.hd x y).congr fun n => ((q n).receipt.av false true x y).symm
  gram x y := (g.dd x y).congr fun n => ((q n).receipt.av true true x y).symm

end Mild
end Paymaster
end OAI.NumberTheory.BSD.C11.E
