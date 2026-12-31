module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Params
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Expense
import Mathlib.Tactic.NoncommRing

/-!
# Cost to compose levers

A round of the integral feedback m₀ consists of applying all knobs in
descending order (large j first). At each step the lever/knob has very
small expense compared with its local modulus. The precision `bit n j`
grows with j to absorb possible repeated growth of previous errors,
adapted to the constant-factor losses in adding.

We prove:
* crude cost for the round, allowing very large ambient envelopes;
* sharper **difference** cost for m₀ − 2^(total bits).

All balls here are on ambient modules; as usual this may include containment
in particular subspaces (e.g. fixing budgets).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Scale

universe u

/-- The feedback element for one round. Highest j applied first. -/
def echo {S : Type u} [Ring S] (n : ℕ) (f : ℕ → S) : S :=
  ((List.range (count n)).map (fun j => 2 ^ bit n j - f j)).prod

lemma map_echo {S : Type u} {Y : Type*} [Ring S] [Ring Y]
    (n : ℕ) (f : ℕ → S) (g : S →+* Y) :
    g (echo n f) = echo n (fun j => g (f j)) := by
  simp [echo, map_list_prod, Function.comp_def, map_ofNat]


variable {V : Type} [AddCommGroup V] (E : Point) [Module E.R V]
variable (P : ℝ → ℝ → Set V) (f : ℕ → Module.End E.R V)
variable (n : ℕ) (D : ℕ → ℝ)

/-- Expense inputs: monotone budget axis, available from budget 0
to one full toll; uniform lever cost. -/
structure Stringed (A v : ℝ) : Prop where
  one_le : 1 ≤ A
  nonneg : 0 ≤ v
  ball {s} : 0 ≤ s → Expense.Ball E (P s)
  increase {s t} : 0 ≤ s → s ≤ t → ∀ r, 1 ≤ r → P s r ⊆ P t r
  fee_nonneg (j) : 0 ≤ D j
  fees : ((List.range (count n)).map D).sum ≤ toll n
  cost (j) {s} : 0 ≤ s → s + D j ≤ toll n →
    Expense E (P s) (P (s + D j)) (f j) A v

namespace Stringed
variable {E P f n D} {A v : ℝ}

private lemma then_cost {P Q S : ℝ → Set V} {a b c d : ℝ}
    {f g : Module.End E.R V} (hP : Expense.Ball E P)
    (hg : Expense E Q S g b d) (hf : Expense E P Q f a c) :
    Expense E P S (g*f) (b*a) (d+c) :=
  hg.comp hP hf

private lemma inc (h : Stringed E P f n D A v) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Expense E (P s) (P t) (1 : Module.End E.R V) 1 0 := by
  refine Expense.strict (h.ball hs) le_rfl ?_
  intro r hr
  rw [one_mul]
  exact h.increase hs hst r hr

private lemma scalar (h : Stringed E P f n D A v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (k : ℕ) :
    Expense E (P s) (P t) ((2:Module.End E.R V)^k) (4*2^k) 0 := by
  have g := Expense.intCast (h.ball hs) (2^k)
  have hg := then_cost (h.ball hs) (h.inc hs hst) g
  push_cast at hg
  simpa [abs_of_nonneg, one_le_pow₀] using hg


private lemma pull (h : Stringed E P f n D A v) (j : ℕ)
    {s : ℝ} (hs : 0 ≤ s) (hfee : s + D j ≤ toll n)
    {B : ℝ} (hb : 1 ≤ B) (ha : A ≤ mag n j * B) :
    Expense E (P s) (P (s + D j)) (2 ^ bit n j - f j) (16*B*mag n j) v := by
  have hst : s ≤ s + D j := by simpa using h.fee_nonneg j
  have ht := h.ball (hs.trans hst)
  rw [sub_eq_add_neg]
  apply Expense.mono ht (Expense.add (h.ball hs) ht
    (h.scalar hs hst (bit n j)) (Expense.neg ht (h.cost j hs hfee)))
  · rw [show 16*B*mag n j = 4*(4*(mag n j*B)) by ring]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simpa [mag] using mul_le_mul_of_nonneg_left hb (show 0 ≤ mag n j by unfold mag; positivity)
    · gcongr
  · simp

private def nodes (n : ℕ) (f : ℕ → Module.End E.R V) (js : List ℕ) :=
  (js.map (fun j => 2 ^ bit n j - f j)).prod
private def digits (n : ℕ) (js : List ℕ) := (js.map (bit n)).sum

private lemma available (h : Stringed E P f n D A v) (js : List ℕ) :
    0 ≤ (js.map D).sum := List.sum_nonneg fun _ hm => by
  rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
  exact h.fee_nonneg j


private lemma gross_aux (h : Stringed E P f n D A v) (js : List ℕ)
    {t} (hjs : (js.map D).sum ≤ t) (ht : t ≤ toll n) :
    Expense E (P 0) (P t) (nodes n f js) ((16*A)^js.length*2^digits n js)
      (js.length * v) := by
  induction js generalizing t with
  | nil => simpa [nodes,digits] using h.inc le_rfl (by simpa using hjs : 0 ≤ t)
  | cons j js ih =>
    obtain ⟨s,rfl⟩ : ∃ s, t = s+D j := ⟨_, (sub_add_cancel t _).symm⟩
    have hjs' : (js.map D).sum ≤ s := by simpa [add_comm (D j)] using hjs
    have hs := (h.available js).trans hjs'
    have hA := h.one_le
    have hp := h.pull j hs ht hA (le_mul_of_one_le_left
      (zero_le_one.trans hA) (one_le_mag _ _))
    have h0 := then_cost (h.ball le_rfl) hp
      (ih hjs' ((le_add_of_nonneg_right (h.fee_nonneg j)).trans ht))
    rw [show nodes n f (j::js) = (2^bit n j - f j) * nodes n f js by simp [nodes],
        show digits n (j::js) = bit n j + digits n js by simp [digits]]
    simpa only [List.length_cons, pow_succ', pow_add, Nat.cast_add, Nat.cast_one,
      mag, mul_mul_mul_comm (16*A) (2^bit n j), add_mul, one_mul, add_comm v] using h0

lemma gross (h : Stringed E P f n D A v) :
    Expense E (P 0) (P (toll n)) (echo n f) ((16*A)^count n * 2^clicks n)
      (count n * v) := by
  simpa only [List.length_range,nodes,echo,digits,clicks] using h.gross_aux _ h.fees le_rfl


private lemma telescoping {R : Type} [Ring R] (a F m b : R) :
    (a-F)*m - a*b = (a-F)*(m-b) + (-F)*b := by noncomm_ring

private lemma sharp_aux (h : Stringed E P f n D A v)
    (h0 : loss n 0 ≤ 1/(10^6:ℝ))
    (hgain : ∀ j, 10^6*A ≤ loss n j * mag n j)
    (js : List ℕ) {i : ℕ} (hsort : js.Pairwise (· < ·)) (hi : ∀ j ∈ js, i ≤ j)
    (hne : js ≠ []) {t} (hjs : (js.map D).sum ≤ t) (ht : t ≤ toll n) :
    Expense E (P 0) (P t) (nodes n f js - 2^digits n js)
      (loss n i * 2 ^ digits n js) (js.length * (2*v)) := by
  induction js generalizing t i with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨s,rfl⟩ : ∃ s, t = s+D j := ⟨_, (sub_add_cancel t _).symm⟩
    have hjs' : (js.map D).sum ≤ s := by simpa [add_comm (D j)] using hjs
    have hs := (h.available js).trans hjs'
    have hb := h.ball (add_nonneg hs (h.fee_nonneg j))
    have hfee := then_cost (h.ball le_rfl)
      (Expense.neg hb (h.cost j hs ht)) (h.scalar le_rfl hs (digits n js))
    rw [show nodes n f (j::js) = (2^bit n j-f j)*nodes n f js by simp [nodes],
        show digits n (j::js) = bit n j + digits n js by simp [digits],

        pow_add, pow_add, telescoping]
    have hA := h.one_le
    have hi' := loss_antitone n (hi j List.mem_cons_self)
    have tail : 4*((4*A)*(4*2 ^ digits n js)) ≤ loss n i*(2 ^ bit n j*2 ^ digits n js) := by
      simp only [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change _ ≤ _ * mag n j
      exact le_trans (by linarith [hgain j])
        (mul_le_mul_of_nonneg_right hi' (zero_le_one.trans (one_le_mag _ _)))
    by_cases hempty : js = []
    · rw [show nodes n f js - 2 ^ digits n js = 0 by simp [hempty,nodes,digits],
          mul_zero, zero_add]
      refine Expense.mono hb hfee ((le_mul_of_one_le_left (by positivity)
        (by norm_num : (1:ℝ) ≤ 4)).trans tail) ?_
      simp [hempty]
      linarith [h.nonneg]
    have hp := h.pull j hs ht le_rfl <| by
      rw [mul_one]
      calc A ≤ loss n j * mag n j := by linarith [hgain j]
           _ ≤ _ := mul_le_of_le_one_left (zero_le_one.trans (one_le_mag _ _)) <|
              (loss_antitone n (Nat.zero_le _)).trans (by linarith)
    obtain ⟨hijs,hsort⟩ := List.pairwise_cons.mp hsort
    have prev := then_cost (h.ball le_rfl) hp
      (ih (i:=j+1) hsort hijs hempty hjs'
        ((le_add_of_nonneg_right (h.fee_nonneg j)).trans ht))
    apply Expense.mono hb (Expense.add (h.ball le_rfl) hb prev hfee)
    · rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
      refine max_le ?_ tail
      rw [loss_succ, mag]
      calc _ = ((4*16*loss n 0)*loss n j)*(2 ^ bit n j * 2 ^ digits n js) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_left (loss_pos _ _).le (by linarith)).trans hi') (by positivity)
    · simp
      linarith


lemma sharp (h : Stringed E P f n D A v)
    (h0 : loss n 0 ≤ 1/(10^6:ℝ))
    (hgain : ∀ j, 10^6*A ≤ loss n j * mag n j) :
    Expense E (P 0) (P (toll n)) (echo n f - 2^clicks n)
      (loss n 0 * 2^clicks n) (count n * (2*v)) := by
  have he : List.range (count n) ≠ [] := by
    intro he
    simpa [(count_pos n).ne'] using congrArg List.length he
  simpa only [List.length_range,nodes,echo,digits,clicks] using
    h.sharp_aux h0 hgain (List.range _) List.pairwise_lt_range
      (fun j _ => Nat.zero_le _) he h.fees le_rfl

end Stringed
end OAI.NumberTheory.Langlands.BlochKato.TP.Regen

