module

public import OAI.Analysis.AsymptoticField.Growth
public import OAI.Analysis.AsymptoticField.Saturation

/-!
# Slack factors

An alternative to working with n^ε for all ε > 0 is to work with a single
slack factor, at most n^ε (eventually) for every ε > 0.

`NClosed.exists_slack` and `exists_slack` are general-purpose diagonalizations.
-/

namespace OAI.Analysis

@[expose] public section

namespace AsymptoticField
open Filter
variable [Scale]

/-- Sub-power loss factor. -/
structure Slack (c : RepresentativeSequence ℝ) : Prop where
  one_le : ∀ i, 1 ≤ c i
  growth : c ≼ 1

namespace Slack

variable {c d : RepresentativeSequence ℝ}

lemma pos (hc : Slack c) (i : ℕ) : 0 < c i := zero_lt_one.trans_le (hc.one_le i)

lemma nonneg (hc : Slack c) (i : ℕ) : 0 ≤ c i := (hc.pos i).le

lemma abs (hc : Slack c) (i : ℕ) : |c i| = c i := abs_of_nonneg (hc.nonneg i)

lemma const {b : ℝ} (hb : 1 ≤ b) : Slack (fun _ => b) := ⟨fun _ => hb, Growth.const b⟩

lemma one : Slack 1 := const le_rfl

lemma add (hc : Slack c) (hd : Slack d) : Slack (c + d) :=
  ⟨fun i => le_add_of_le_of_nonneg (hc.one_le i) (hd.nonneg i), hc.growth.add hd.growth⟩

lemma mul (hc : Slack c) (hd : Slack d) : Slack (c * d) :=
  ⟨fun i => one_le_mul_of_one_le_of_one_le (hc.one_le i) (hd.one_le i),
    by simpa only [mul_one] using hc.growth.mul hd.growth⟩

lemma pow (hc : Slack c) (k : ℕ) : Slack (c ^ k) :=
  ⟨fun i => one_le_pow₀ (hc.one_le i), by simpa only [one_pow] using hc.growth.pow k⟩

lemma le_scalePower (hc : Slack c) {a : ℝ} (ha : 0 < a) : Ev i, c i ≤ scalePower a i :=
  (hc.growth a ha).mono fun i hi => by
    simpa only [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs, hc.abs] using hi

lemma mul_growth (hc : Slack c) (r : RepresentativeSequence ℝ) : c * r ≼ r := by
  simpa only [one_mul] using hc.growth.mul (Growth.refl r)

lemma growth_div (hc : Slack c) (r : RepresentativeSequence ℝ) : r ≼ r / c :=
  (hc.mul_growth (r/c)).congr (holds_of_all fun i => mul_div_cancel₀ _ (hc.pos i).ne')

lemma mul_abs_growth (hc : Slack c) (r : RepresentativeSequence ℝ) : (fun i => c i * |r i|) ≼ r := by
  exact (hc.mul_growth (mag r)).trans (Growth.refl r).mag

lemma growth_abs_div (hc : Slack c) (r : RepresentativeSequence ℝ) : r ≼ (fun i => |r i| / c i) :=
  (Growth.self_mag r).trans (hc.growth_div _)

end Slack

lemma NClosed.exists_slack {P : RepresentativeSequence ℝ → Prop} (hp : NClosed P)
    (h : ∀ ε : ℝ, 0 < ε → P (scalePower ε)) : ∃ c : RepresentativeSequence ℝ, Slack c ∧ P c := by
  let a (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have ha (k) : 0 < a k := by unfold a; positivity
  obtain ⟨k, hk, hk'⟩ := overspill (hp.comp (fun i k => scalePower (a k) i)) (fun k => h _ (ha k))
  refine ⟨_, ⟨fun i => one_le_scalePower (ha (k i)).le i, ?_⟩, hk'⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hk m] with i hi
  rw [Real.norm_eq_abs, abs_scalePower, Pi.one_apply, abs_one, mul_one]
  apply scalePower_mono
  refine le_trans ?_ hm.le
  unfold a
  gcongr

lemma exists_slack (p : ℕ → ℝ → Prop) (h : ∀ ε : ℝ, 0 < ε → Ev i, p i (scalePower ε i)) :
    ∃ c : RepresentativeSequence ℝ, Slack c ∧ (Ev i, p i (c i)) :=
  (NClosed.ev p).exists_slack h

variable {E : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]
  {x : ∀ i, E i} {r c : RepresentativeSequence ℝ}

lemma Growth.slack (h : x ≼ r) :
    ∃ c : RepresentativeSequence ℝ, Slack c ∧ (Ev i, ‖x i‖ ≤ c i * |r i|) :=
  exists_slack (fun i z => ‖x i‖ ≤ z * |r i|) h

lemma Slack.of_le (hc : Slack c) (h : Ev i, ‖x i‖ ≤ c i * |r i|) : x ≼ r :=
  (hc.mul_abs_growth r).mono <|
    h.mono fun _ hi => hi.trans (le_abs_self _)

end AsymptoticField

end

end OAI.Analysis
