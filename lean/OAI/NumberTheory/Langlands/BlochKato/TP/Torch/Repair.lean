module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ready
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.D1Add
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Bare repair

At field tower stage n, choose bare replacements for every pin.
For each fixed dial, this eventually gives a ready interpretation below
its literal value with small normalized L¹ error.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

variable {μ : Type}

abbrev Repair (μ : Type) := Pin → Dial μ

@[simp]
def Dial.fix (p : Repair μ) : Dial μ → Dial μ
  | .const x => .const x
  | .site i x => .site i x
  | .pin e => p e
  | .shift r d => .shift r (d.fix p)
  | .scale r d => .scale r (d.fix p)
  | .min d e => .min (d.fix p) (e.fix p)
  | .plus d e => .plus (d.fix p) (e.fix p)

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

def Cartridge.fix (c : Cartridge μ L) (p : Repair μ) : Cartridge μ L :=
  ⟨c.site, fun e => c.eval (p e)⟩

lemma Cartridge.eval_fix (c : Cartridge μ L) (p : Repair μ) (d : Dial μ) :
    (c.fix p).eval d = c.eval (d.fix p) := by
  induction d <;> simp [*] <;> rfl

structure Debt (x y : Score L) (b : ℝ) : Prop where
  le : y ≤ x
  left : x.L1
  right : y.L1
  fee : x.mean - y.mean ≤ b

namespace Debt

variable {x x' y y' : Score L} {a b : ℝ}

lemma via_d1 (hle : y ≤ x) (hx : x.L1) (hy : y.L1) (h : y.d1 x ≤ a) :
    Debt x y a := by
  rw [Score.d1_via_sup_mean hy hx, sup_eq_right.mpr hle, sub_self, add_zero] at h
  exact ⟨hle, hx, hy, h⟩

lemma gap (h : Debt x y b) {s t : ℝ} (hst : s ≤ t) :
    gap (x.ge t) (y.ge s) * (t-s) ≤ b := by
  apply (Score.gap_ge_mul_le_d1 h.left h.right hst).trans
  rw [Score.d1_via_sup_mean h.left h.right, sup_eq_left.mpr h.le, sub_self, zero_add]
  exact h.fee

omit [CutOK L] in
lemma self (hx : x.L1) (hb : 0 ≤ b) : Debt x x b :=
  ⟨le_rfl, hx, hx, by simpa⟩

omit [CutOK L] in
lemma mono (h : Debt x y a) (hab : a ≤ b) : Debt x y b :=
  ⟨h.le, h.left, h.right, h.fee.trans hab⟩

lemma plus (h : Debt x y a) (g : Debt x' y' b) :
    Debt (x+x') (y+y') (a+b) := by
  refine ⟨add_le_add h.le g.le, h.left.add g.left, h.right.add g.right, ?_⟩
  rw [Score.mean_add h.left g.left, Score.mean_add h.right g.right]
  linarith only [h.fee, g.fee]

lemma shift (h : Debt x y a) (r : ℝ) : Debt (x.addConst r) (y.addConst r) a := by
  rw [Score.addConst_eq_add, Score.addConst_eq_add]
  simpa using h.plus (self (Score.bounded_constant r).l2.l1 (le_refl 0))

lemma scale (h : Debt x y a) (r : ℝ) :
    Debt (x.scale r) (y.scale r) (max r 0 * a) := by
  refine ⟨Score.scale_mono h.le _, h.left.scale _, h.right.scale _, ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [Score.scale_neg_or_zero _ hr, hr]
  rw [Score.mean_scale _ hr.le, Score.mean_scale _ hr.le, ← mul_sub, max_eq_left hr.le]
  exact mul_le_mul_of_nonneg_left h.fee hr.le

lemma inf (h : Debt x y a) (g : Debt x' y' b) :
    Debt (x ⊓ x') (y ⊓ y') (a+b) := by
  refine ⟨inf_le_inf h.le g.le, h.left.inf g.left, h.right.inf g.right, ?_⟩
  linarith only [h.fee, g.fee, Score.mean_sup_add_inf h.left g.left,
    Score.mean_sup_add_inf h.right g.right,
    Score.mean_monotone (h.right.sup g.right) (h.left.sup g.left) (sup_le_sup h.le g.le)]

end Debt

end

variable {L : ℕ → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    (K : ℕ → GField) (c : ∀ i, Cartridge μ (L i))

def RepairFast (p : ℕ → Repair μ) :=
  ∀ d : Dial μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (d.fix (p n)).Ready (K n) ∧
      Debt ((c n).eval d) ((c n).eval (d.fix (p n))) (ε * (K n).d)

theorem repair (hk : Tendsto K atTop atTop)
    (int : ∀ n {d : Dial μ}, d.Over (K n) → ((c n).eval d).L1)
    (supply : ∀ e : Pin, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ d : Dial μ,
      d.Ready (K n) ∧ Debt ((c n).pin e) ((c n).eval d) (ε * (K n).d)) :
    ∃ p, RepairFast K c p := by
  classical
  let OK n e d (δ : ℝ) :=
    Dial.Ready (K n) d ∧ Debt ((c n).pin e) ((c n).eval d) (δ * (K n).d)
  let rate (k : ℕ) : ℝ := 1 / (k+1)
  have pos k : 0 < rate k := by unfold rate; positivity
  let poss n e k := ∃ d, OK n e d (rate k)
  let best n e := Nat.findGreatest (poss n e) n
  let p : ℕ → Repair μ := fun n e =>
    if h : poss n e (best n e) then h.choose else .const 0
  refine ⟨p, fun d => ?_⟩
  induction d with
  | const r =>
    intro ε he
    refine .of_forall fun n => ⟨trivial, ?_⟩
    rw [Dial.fix]
    exact Debt.self (int n trivial) (by positivity)
  | site i x =>
    intro ε he
    have hb : (Dial.site i x).Bare := trivial
    filter_upwards [hk.eventually hb.eventually_ready] with n hn
    rw [Dial.fix]
    exact ⟨hn, Debt.self (int n hn.over) (by positivity)⟩
  | pin e =>
    intro ε he
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
    filter_upwards [supply e _ (pos k), eventually_ge_atTop k] with n hn hnk
    change poss n e k at hn
    rw [Dial.fix, Cartridge.eval]
    have hh : poss n e (best n e) := Nat.findGreatest_spec hnk hn
    have le : k ≤ best n e := Nat.le_findGreatest hnk hn
    have hrate : rate (best n e) ≤ ε :=
      le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right le 1)) hk.le
    unfold p
    rw [dite_eq_left hh]
    exact ⟨hh.choose_spec.1, hh.choose_spec.2.mono
      (mul_le_mul_of_nonneg_right hrate (by positivity))⟩
  | shift r d ih =>
    intro ε he
    filter_upwards [ih ε he] with n h
    rw [Dial.fix, Cartridge.eval, Cartridge.eval]
    exact ⟨h.1, h.2.shift _⟩
  | scale r d ih =>
    intro ε he
    have hm := le_max_right r 0
    filter_upwards [ih (ε / (max r 0+1)) (by positivity)] with n h
    rw [Dial.fix, Cartridge.eval, Cartridge.eval]
    refine ⟨h.1, (h.2.scale r).mono ?_⟩
    rw [← mul_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) (by positivity)
  | min d e ih jh =>
    intro ε he
    filter_upwards [ih _ (half_pos he), jh _ (half_pos he)] with n h k
    rw [Dial.fix, Cartridge.eval, Cartridge.eval]
    exact ⟨⟨h.1, k.1⟩, (h.2.inf k.2).mono (by linarith only)⟩
  | plus d e ih jh =>
    intro ε he
    filter_upwards [ih _ (half_pos he), jh _ (half_pos he)] with n h k
    rw [Dial.fix, Cartridge.eval, Cartridge.eval]
    exact ⟨⟨h.1, k.1⟩, (h.2.plus k.2).mono (by linarith only)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
