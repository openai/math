module

public import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import Mathlib.Tactic.Linarith

/-!
# Capacity of a cut

Paper 1 (§23). Capacity `D.capacity a v` is analogous to `D.profit (-v)`
but with domain restricted below `a`, possibly itself of degree −∞.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- Reward at width `v` (net objective at strike `-v`). -/
def reward (D : Degree L) (v : ℝ) (x : L) : EReal :=
  D x + ↑(v * rk x)

/-- Capacity at width `v`. -/
def capacity (D : Degree L) (a : L) (v : ℝ) : ℝ :=
  (⨆ x ≤ a, D.reward v x).toReal

variable (D : Degree L) {a b x : L} {v w : ℝ}

theorem reward_eq_net (v : ℝ) : D.reward v = D.net (-v) := by
  funext
  simp only [reward, net, neg_mul, EReal.coe_neg, sub_eq_add_neg, neg_neg]

@[simp] theorem reward_ne_top (v : ℝ) (x : L) : D.reward v x ≠ ⊤ :=
  EReal.add_ne_top (D.ne_top _) (EReal.coe_ne_top _)

@[simp] theorem reward_eq_bot : D.reward v x = ⊥ ↔ D x = ⊥ := by
  rw [reward_eq_net, net_eq_bot]

theorem reward_shift (v w : ℝ) (x : L) :
    D.reward v x = D.reward w x + ↑((v-w)*rk x) := by
  rw [reward_eq_net, reward_eq_net, net_shift D _ (-w), neg_sub_neg]

@[simp] theorem capacity_top (v : ℝ) :
    D.capacity ⊤ v = D.profit (-v) := by
  unfold capacity profit
  simp only [reward_eq_net, le_top, iSup_true]

variable [CutOK L]

@[simp] theorem reward_bot (v : ℝ) : D.reward v ⊥ = 0 := by simp [reward]

theorem reward_supermod (v : ℝ) : Supermodular (D.reward v) := by
  rw [reward_eq_net]
  exact D.net_supermod _

theorem reward_mono (h : v ≤ w) (x : L) : D.reward v x ≤ D.reward w x :=
  add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right h (rk_nonneg x)))

theorem coe_capacity (a : L) (v : ℝ) : (D.capacity a v : EReal) = ⨆ x ≤ a, D.reward v x := by
  apply EReal.coe_toReal
  · rw [reward_eq_net]
    exact ((iSup₂_le fun x _ => D.net_le_profit (-v) x).trans_lt (EReal.coe_lt_top _)).ne
  · refine ne_of_gt ((show ⊥ < D.reward v ⊥ by simp).trans_le ?_)
    exact le_iSup₂_of_le ⊥ bot_le le_rfl

theorem reward_le_capacity (v : ℝ) (hx : x ≤ a) :
    D.reward v x ≤ D.capacity a v := by
  rw [coe_capacity]
  exact le_iSup₂_of_le x hx le_rfl

theorem capacity_nonneg (a : L) (v : ℝ) : 0 ≤ D.capacity a v :=
  EReal.coe_nonneg.mp <| (D.reward_bot v).ge.trans <| D.reward_le_capacity v bot_le

theorem capacity_le {C : ℝ} (h : ∀ x ≤ a, D.reward v x ≤ C) : D.capacity a v ≤ C := by
  rw [← EReal.coe_le_coe_iff, coe_capacity]
  exact iSup₂_le h

/-- Prove a capacity bound by testing finite lower bounds on degrees. -/
theorem capacity_le_of_forall {C : ℝ}
    (h : ∀ x ≤ a, ∀ d : ℝ, ↑d ≤ D x → d + v*rk x ≤ C) :
    D.capacity a v ≤ C := by
  refine D.capacity_le fun x hx => ?_
  by_cases hbot : D x = ⊥
  · rw [(D.reward_eq_bot (v := v)).mpr hbot]
    exact bot_le
  have hd := EReal.coe_toReal (D.ne_top x) hbot
  rw [reward, ← hd, ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr (h x hx _ hd.le)

theorem le_capacity (v : ℝ) (hx : x ≤ a) {d : ℝ} (hd : ↑d ≤ D x) :
    d + v*rk x ≤ D.capacity a v := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add]
  exact (add_le_add hd le_rfl).trans (D.reward_le_capacity v hx)

@[simp] theorem capacity_bot (v : ℝ) : D.capacity ⊥ v = 0 :=
  le_antisymm (D.capacity_le fun _ hx => by rw [le_bot_iff.mp hx, reward_bot, EReal.coe_zero])
    (D.capacity_nonneg ..)

theorem capacity_mono (h : a ≤ b) (v : ℝ) :
    D.capacity a v ≤ D.capacity b v :=
  D.capacity_le fun _ hx => D.reward_le_capacity v (hx.trans h)

theorem capacity_monotone (a : L) : Monotone (D.capacity a) :=
  fun _ _ h => D.capacity_le fun x hx => (D.reward_mono h x).trans (D.reward_le_capacity _ hx)

theorem capacity_sub_le (a : L) (h : v ≤ w) :
    D.capacity a w - D.capacity a v ≤ (w-v)*rk a := by
  rw [sub_le_iff_le_add']
  refine D.capacity_le fun x hx => ?_
  rw [D.reward_shift w v, EReal.coe_add]
  exact add_le_add (D.reward_le_capacity v hx) (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (rk_mono hx) (sub_nonneg.mpr h)))

theorem abs_capacity_sub_le (a : L) (v w : ℝ) :
    |D.capacity a v - D.capacity a w| ≤ |v-w| * rk a := by
  wlog h : w ≤ v
  · rw [abs_sub_comm, abs_sub_comm v w]
    exact this _ _ _ _ (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr (D.capacity_monotone a h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact D.capacity_sub_le a h

/-- Chord inequality. -/
theorem capacity_convex (a : L) (v w : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s+t=1) :
    D.capacity a (s*v+t*w) ≤ s*D.capacity a v + t*D.capacity a w := by
  refine D.capacity_le_of_forall fun x hx d hd => ?_
  linarith only [mul_le_mul_of_nonneg_left (D.le_capacity v hx hd) hs,
    mul_le_mul_of_nonneg_left (D.le_capacity w hx hd) ht,
    congrArg (· * d) hst]

theorem capacity_add_le_of_forall (E : Degree L) {C : ℝ}
    (h : ∀ x ≤ a, ∀ y ≤ b, D.reward v x + E.reward w y ≤ C) :
    D.capacity a v + E.capacity b w ≤ C := by
  rw [← le_sub_iff_add_le]
  refine D.capacity_le_of_forall fun x hx d hd => ?_
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  refine E.capacity_le_of_forall fun y hy e he => ?_
  rw [le_sub_iff_add_le', ← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add]
  exact (add_le_add (add_le_add hd le_rfl) (add_le_add he le_rfl)).trans (h x hx y hy)

theorem capacity_supermod (v : ℝ) :
    Supermodular (fun a => D.capacity a v) := by
  refine fun a b => D.capacity_add_le_of_forall D fun x hx y hy => ?_
  rw [EReal.coe_add]
  exact (D.reward_supermod v x y).trans
    (add_le_add (D.reward_le_capacity v (sup_le_sup hx hy))
      (D.reward_le_capacity v (inf_le_inf hx hy)))

end OAI.NumberTheory.Langlands.Degree
