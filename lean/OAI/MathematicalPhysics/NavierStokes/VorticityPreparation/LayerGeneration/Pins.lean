module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.Analysis.AsymptoticField.Sequence
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAI.Analysis.AsymptoticField.Growth

/-!
# Reserved tiers

`fund`: lift any eventually funded theorem/content to the large-parameter
setting. We get actual banks with selected tiers **pinned** at prescribed
powers of the large parameter. See `Pinned` for the dictionary.

To realize all tiers, just interpolate the required exponents, with smaller
gaps; then iterate exponentials.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LayerGeneration

open Analysis.AsymptoticField Filter

@[expose] public section

/-- Anchors for the polynomial tiers. -/
structure Pinned [p : Params] (n : ℝ) (b : TierBudgets) : Prop where
  at_0 : b.tierBudget 0 = n ^ p.S 302
  at_20000 : b.tierBudget 20000 = n ^ p.S 300
  at_30000 : b.tierBudget 30000 = n ^ p.S 252
  at_40000 : b.tierBudget 40000 = n ^ p.S 246
  at_50000 : b.tierBudget 50000 = n ^ p.S 242
  at_60000 : b.tierBudget 60000 = n ^ p.S 240
  at_70000 : b.tierBudget 70000 = n ^ p.S 235
  at_72000 : b.tierBudget 72000 = n ^ (1e100 * p.S 232)
  at_79000 : b.tierBudget 79000 = n ^ p.S 219.5
  at_80000 : b.tierBudget 80000 = n ^ p.S 219
  at_81000 : b.tierBudget 81000 = n ^ p.S 218.5
  at_85000 : b.tierBudget 85000 = n ^ p.S 216
  at_90000 : b.tierBudget 90000 = n ^ p.S 214
  at_97500 : b.tierBudget 97500 = n ^ p.S 213.6
  at_100000 : b.tierBudget 100000 = n ^ p.S 213.5
  at_110000 : b.tierBudget 110000 = n ^ p.S 211
  at_120000 : b.tierBudget 120000 = n ^ p.B 600
  at_140000 : b.tierBudget 140000 = n ^ p.B 785
  at_150000 : b.tierBudget 150000 = n ^ p.B 795
  at_160000 : b.tierBudget 160000 = n ^ Expo.κ
  at_170000 : b.tierBudget 170000 = n ^ p.B 860
  at_180000 : b.tierBudget 180000 = n ^ p.B 870
  at_190000 : b.tierBudget 190000 = n ^ p.B 880
  at_200000 : b.tierBudget 200000 = n ^ Expo.gain
  at_210000 : b.tierBudget 210000 = n ^ p.B 902
  at_220000 : b.tierBudget 220000 = n ^ Expo.eulerDepth
  at_230000 : b.tierBudget 230000 = n ^ Expo.cellExp
  at_240000 : b.tierBudget 240000 = n ^ Expo.memSpec
  at_250000 : b.tierBudget 250000 = n ^ Expo.visc
  at_260000 : b.tierBudget 260000 = n ^ Expo.prepareIn
  at_270000 : b.tierBudget 270000 = n ^ Expo.prepareOut
  at_280000 : b.tierBudget 280000 = n ^ p.B 1250

  n_pos : 0 < n

lemma Pinned.T [Params] {n b} (h : Pinned n b) : b.T = n ^ Expo.memOrd := by
  rw [TierBudgets.T, TierBudgets.E, h.at_230000, ← Real.rpow_mul h.n_pos.le]

/-- Carry a bank through applications. -/
class Cache where
  p : RepresentativeSequence TierBudgets

class Cache.Pins [Params] [Scale] [Cache] : Prop where
  has : Ev i, Pinned (Scale.n i) (Cache.p i)

end

namespace Interpolation

/-- Extend the initial block by iterated exponentials. -/
def ladder (s : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if _h : i < s ∨ s = 0 then f i else Real.exp (ladder s f (i-s))
termination_by i

section
variable {s : ℕ} {f : ℕ → ℝ}

lemma low {i} (hi : i < s) : ladder s f i = f i := by
  rw [ladder, dite_eq_left (.inl hi)]

lemma bond (hs : 0 < s) (i) :
    ladder s f (s + i) = Real.exp (ladder s f i) := by
  rw [ladder, dite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Check the steps only through the seam. -/
lemma extend (hs : 0 < s) {a : ℝ} (ha : 2 ≤ a)
    (h₀ : (2:ℝ) ^ a ≤ f 0) (first : a ≤ f 0)
    (step : ∀ i, i + 1 < s → f i ^ a ≤ f (i+1))
    (seam : f (s-1)^a ≤ Real.exp (f 0)) :
    Pockets a (ladder s f) := by
  have ha1 : 1 ≤ a := by linarith
  have le {x} (hx : a ≤ x) : x ≤ x ^ a := Real.self_le_rpow_of_one_le (ha1.trans hx) ha1
  have seq i : a ≤ ladder s f i ∧ ladder s f i ^ a ≤ ladder s f (i+1) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      constructor
      · cases i with
        | zero => rwa [low hs]
        | succ j =>
          obtain ⟨b, r⟩ := ih j (Nat.lt_succ_self _)
          exact b.trans ((le b).trans r)
      rcases lt_trichotomy (i+1) s with hi|hi|hi
      · rw [low hi, low (by omega)]
        exact step _ hi
      · have e := bond (f := f) hs 0
        rw [Nat.add_zero, low hs] at e
        rw [low (by omega), hi, e, show i = s-1 by omega]
        exact seam
      · obtain ⟨j, rfl⟩ : ∃ j, i = s + j := ⟨i-s, by omega⟩
        obtain ⟨b, r⟩ := ih j (by omega)
        rw [bond hs, add_assoc, bond hs, ← Real.exp_mul, Real.exp_le_exp]
        calc
          _ ≤ ladder s f j ^ (2:ℝ) := by rw [Real.rpow_two, sq]; gcongr; linarith
          _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (ha1.trans b) ha).trans r
  have mono : Monotone (ladder s f) :=
    monotone_nat_of_le_succ fun i => (le (seq i).1).trans (seq i).2
  rw [← low (f := f) hs] at h₀
  exact ⟨fun i => zero_lt_one.trans_le (ha1.trans (seq i).1),
    fun _ => h₀.trans (mono (Nat.zero_le _)), fun {i _} hij => (seq i).2.trans (mono hij)⟩

end

variable [p : Params]

/-!
### Filling between anchors, on the exponents

Process the list in `Pinned` by treating `@Pinned.mk` as consuming a queue of
equalities `b.cash j = n ^ y`. Once we've processed through tier `i` with exponent
`x`, write `Q` for the remaining function type (as a predicate on n and b).
`Finish i x Q` says we can fill all the exponents from here on: a realization
at these exponents will supply the remaining arguments.

Do one pin at a time (`nextPin`), then fill an infinite tail (`lastPin`).
At the first pin (`beginPin`) also build the whole bank for all large n.
-/

def Finish (i : ℕ) (x : ℝ) (Q : ℝ → TierBudgets → Prop) : Prop :=
  0 ≤ x → ∃ d : ℕ → ℝ, d i = x ∧
    (∀ m, i ≤ m → d m * p.B 0 ≤ d (m+1)) ∧
    ∀ n : ℝ, 0 < n → ∀ b : TierBudgets, (∀ j, i ≤ j → j < 300000 → b.tierBudget j = n ^ (d j)) →
      Q n b → Pinned n b

lemma lastPin {i x} : Finish i x (fun n b => 0 < n → Pinned n b) := by
  intro _
  refine ⟨fun m => x * p.B 0 ^ (m-i), by simp, ?_, fun n h b _ q => q h⟩
  intro m hm
  simp [Nat.succ_sub hm, pow_succ, mul_assoc]

lemma nextPin [Separated p] {i j : ℕ} {x y : ℝ} {Q} (rem : Finish j y Q)
    (hij : i < j) (hj : j < 300000) (h : x * p.B 1 ≤ y) :
    Finish i x (fun n b => b.tierBudget j = n ^ y → Q n b) := by
  intro hx
  have B : p.B 0 ^ (j-i) ≤ p.B 1 := calc
    _ ≤ p.B 0 ^ (600 * 500) := pow_le_pow_right₀ (by separate) (by omega)
    _ = (p.B 0 ^ 600) ^ 500 := pow_mul ..
    _ ≤ (p.B 0.5) ^ 500 :=
      pow_le_pow_left₀ (pow_nonneg (by separate) _) (by separate) _
    _ ≤ _ := by separate
  have hxy := (mul_le_mul_of_nonneg_left B hx).trans h
  obtain ⟨d, hy, hm, ht⟩ := rem ((mul_nonneg hx (by separate)).trans h)
  let f (m : ℕ) := if j ≤ m then d m else x * p.B 0 ^ (m-i)
  have h₀ : f i = x := by simp [f, hij.not_ge]
  refine ⟨f, h₀, ?_, ?_⟩
  · intro m lo
    rcases lt_trichotomy (m+1) j with lt|eq|gt
    · simp [f, lt.not_ge, (show m < j by omega).not_ge, Nat.succ_sub lo, pow_succ, mul_assoc]
    · subst j
      simp only [f, Nat.not_succ_le_self, ↓reduceIte, le_refl, hy]
      simpa [mul_assoc, pow_succ, Nat.succ_sub lo] using hxy
    · have ge : j ≤ m := by omega
      simpa [f, ge, gt.le] using hm m ge
  · intro n hn b anchors q
    have hjd (m : ℕ) (ge : j ≤ m) (hi : m < 300000) :=
      anchors m (hij.le.trans ge) hi
    exact ht n hn b (fun m ge hi => by simpa [f, ge] using hjd m ge hi)
      (q (by simpa [f, hy] using hjd j le_rfl hj))

lemma beginPin [Separated p] {x : ℝ} {Q : ℝ → TierBudgets → Prop}
    (mk : ∀ n b, b.tierBudget 0 = n ^ x → Q n b)
    (hx : 0 < x) (h : Finish 0 x Q) :
    ∀ᶠ n : ℝ in atTop, ∃ b : TierBudgets, Pinned n b ∧ b.Rich (p.B 0) := by
  obtain ⟨d, hEq, hm, ht⟩ := h hx.le
  have h₀ : 0 < d 0 := hEq.symm ▸ hx
  -- Clearing the seam requires a single asymptotic inequality.
  let D := d (300000-1) * p.B 0 / d 0
  have tn := tendsto_rpow_atTop h₀
  filter_upwards [eventually_ge_atTop 1, tn.eventually (eventually_ge_atTop ((2:ℝ)^p.B 0)),
    tn.eventually (eventually_ge_atTop (p.B 0)),
    ((tendsto_exp_div_rpow_atTop D).comp tn).eventually (eventually_ge_atTop 1)]
    with n hn hb ha he
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have H : Pockets (p.B 0) (ladder 300000 fun i => n ^ d i) := by
    apply extend (by decide) (by separate) hb ha
    · intro i _
      rw [← Real.rpow_mul hn₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hn (hm i i.zero_le)
    · change 1 ≤ Real.exp (n ^ d 0) / _ at he
      have hx : d 0 * D = d (300000-1) * p.B 0 := mul_div_cancel₀ _ h₀.ne'
      rw [← Real.rpow_mul hn₀.le, hx, le_div_iff₀ (by positivity), one_mul,
        Real.rpow_mul hn₀.le] at he
      exact he
  let b : TierBudgets := ⟨_, H.mono (by separate) (by separate), bond (by decide)⟩
  refine ⟨b, ht n hn₀ b (fun _ _ hi => low hi) (mk n b ?_), H⟩
  rw [← hEq]
  exact low (by decide)

lemma build [Separated p] :
    ∀ᶠ n : ℝ in atTop, ∃ b : TierBudgets, Pinned n b ∧ b.Rich (p.B 0) := by
  refine beginPin (@Pinned.mk p) (by separate) ?_
  repeat refine nextPin ?_ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by separate)
  exact lastPin

end Interpolation

/-- One can use the same bank witnesses for a finite list of applications of theorems
on funded budgets. -/
public theorem fund {G : TierBudgets → Prop} (hG : ∀ᶠ b in funded, G b) :
    ∀ᶠ p in separated, ∀ [Scale], Ev i, ∃ b, @Pinned p (Scale.n i) b ∧ G b := by
  obtain ⟨c, _, hG⟩ := hG
  have e : Earlier 0 (fun _ => c) := fun _ _ _ => rfl
  filter_upwards [eventually_isSeparated, e.eventually_lt_B] with p sp hc
  intro _
  filter_upwards [Scale.tendsto.eventually Interpolation.build] with i hi
  obtain ⟨b, pin, h⟩ := hi
  exact ⟨b, pin, hG _ (h.mono (by separate) hc.le)⟩

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
