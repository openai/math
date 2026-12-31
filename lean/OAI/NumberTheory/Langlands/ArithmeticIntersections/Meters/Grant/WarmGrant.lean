module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant

/-!
# Warming requests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Measurements Epoch Drawer
open scoped Topology

namespace Grant

def warmer (S : ChainShelf) (a : ℝ) : Grant S :=
  fun n l m t => l.r.base (m+t*a) (S n)

lemma paid_warmer [VerticalSystem] (E sch F) (S : ChainShelf) (a : ℝ) :
    Paid E sch F (warmer S a) 0 := by
  refine Eventually.of_forall fun ε h _ => ?_
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-(h*a))] with m hm hm'
  rw [zero_mul]
  refine ⟨_,tendsto_const_nhds,Eventually.of_forall fun n => ?_⟩
  have ht : 0 ≤ reds (J := n.factorial) m + reds (h*a) := by
    intro d
    simp only [Pi.zero_apply, Pi.add_apply, reds, ← add_mul]
    exact mul_nonneg (by linarith) (red_pos d).le
  refine ⟨.heat (S n) (reds m) (reds (h*a)), Visa.bill_heat ..,
    Visa.valid_heat _ (reds_nonneg hm) ht .., fun l u k => ?_⟩
  rw [Visa.show_heat,warmer,base]
  congr 1
  funext d
  unfold reds
  ring

private lemma on {m t a : ℝ} (ht : 0 ≤ t) (hm : t*|a| ≤ m) : 0 ≤ m+t*a := by
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs a) ht]

variable [VerticalSystem] [TestAPI]

private lemma run_warmer (S : ChainShelf) (a : ℝ) (n) (l : Listener)
    (h : ∀ m t, 0 ≤ m → 0 ≤ m+t*a →
      White l.r (S n) (l.r.base m (S n)) (l.r.base (m+t*a) (S n))) :
    Runs (warmer S a) n l |a| (inertia (S n) * a^2) where
  zero m := by simp [warmer]
  tame ht hm := Epoch.oven_tame _ _ (reds_nonneg (on ht hm))
  white ht hm := h _ _ ((mul_nonneg ht (abs_nonneg a)).trans hm) (on ht hm)
  travel {m t u} ht hu i j := by
    rw [show inertia (S n) * a^2 * (t-u)^2 =
      inertia (S n) * ((m+t*a) - (m+u*a))^2 by ring]
    exact Epoch.base_curve _ _ (on ht i) (on hu j)
  hot ht i j := by
    simpa only [warmer, add_sub_add_right_eq_sub] using
      Epoch.base_curve l.r (S n) (on ht i) (on ht j)

lemma sailed_zero (E F) (S : ChainShelf) :
    Sailed E F (warmer S 0) 0 := by
  refine ⟨|0|,abs_nonneg _,_,tendsto_const_nhds,Eventually.of_forall fun n l _ => ?_⟩
  suffices Runs (warmer S 0) n l |0| (inertia (S n) * 0^2) from by simpa
  apply run_warmer
  intro m t hm _
  rw [mul_zero,add_zero]
  exact .same (Epoch.oven_tame _ _ (reds_nonneg hm))

lemma white_base {J} (B : Belt (Drawer J)) (A : Lab finiteKit) (l : Listener)
    {m m'} (h : 0 ≤ m) (h' : 0 ≤ m') :
    White l.r (B.register A) (l.r.base m (B.register A)) (l.r.base m' (B.register A)) := by
  simp only [base, ← belt_heat]
  exact .belt _ _ _ _
    (fun _ => Epoch.heat_letter _ _ (reds_nonneg h _))
    (fun _ => Epoch.heat_letter _ _ (reds_nonneg h' _))
    (fun _ => ⟨_,Epoch.heat_letter_curve _ _ (reds_nonneg h _) (reds_nonneg h' _), by
      rw [sub_sq_comm]
      exact Epoch.heat_letter_curve _ _ (reds_nonneg h' _) (reds_nonneg h _)⟩)

lemma sailed_warmer (E) {F} (B : ∀ n : ℕ, Belt (Drawer n.factorial))
    (A : ℕ → Lab finiteKit) (a : ℝ) {v}
    (hv : Tendsto (fun n => inertia ((B n).register (A n))) F (𝓝 v)) :
    Sailed E F (warmer (fun n => (B n).register (A n)) a) (v * a^2) :=
  ⟨_,abs_nonneg _,_,hv.mul_const _,Eventually.of_forall fun _ l _ =>
    run_warmer _ _ _ _ (fun _ _ => white_base _ _ l)⟩

end Grant
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
