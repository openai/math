module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Tango
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail.Lunge

/-!
# Remote pole recurrence
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail

open Stars P2 P4 Real Set Filter
open scoped NNReal Topology

variable {F : Level} {γ : F.G} {p q : Window} {v : Place ℚ}


open Raw
open _root_.CategoryTheory CategoryTheory

variable {C : Context} {B : Block C} {D : Sheet C}
variable {x y : ℝ} {s : ℝ≥0}

/-- Base budget: enough for the bounded case, also for propagation everywhere. -/
def base (v : Place ℚ) (s : ℝ≥0) : ℝ := max (s:ℝ) (exp 0.1 * (2*s + stride v))

lemma pass_bound (hx : x ≤ 0) (hp : Current x p) :
    Pass v γ p s (base v s) := by
  apply (pass_span (exp_pos _).le s.prop hp.band hp.max).mono
  refine le_trans ?_ (le_max_right ..)
  rw [add_comm x,exp_add,mul_assoc,mul_add (exp x), ← mul_assoc (exp x) (ceiling x),exp_ceiling]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply add_le_add
  · exact mul_le_of_le_one_left (mul_nonneg zero_le_two s.prop) (exp_le_one_iff.mpr hx)
  · exact mul_le_of_le_one_left (by linarith [stride_lower v]) (exp_le_one_iff.mpr (by linarith))

def fee (x : ℝ) := slack⁻¹ * decay x

def budget (v : Place ℚ) (s : ℝ≥0) (x : ℝ) :=
  base v s + slack⁻¹ - fee x

lemma room (hx : x ≤ 0) : base v s ≤ budget v s x := by
  have : fee x ≤ slack⁻¹ :=
    mul_le_of_le_one_right (inv_pos.mpr slack_pos).le (exp_le_one_iff.mpr (by linarith))
  unfold budget; linarith

lemma advance (h : x+1.95 ≤ y) : budget v s y ≤ budget v s x - fee x := by
  have d : 2 * decay x ≤ decay y := by
    calc
      _ ≤ exp 1 * decay x := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1])
        (exp_pos _).le
      _ ≤ _ := by unfold decay; rw [← exp_add,exp_le_exp]; linarith
  have : 2 * fee x ≤ fee y := by
    unfold fee
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left d (inv_pos.mpr slack_pos).le
  unfold budget; linarith

section

variable {M : FAb} {ρ : F.G → (M ⟶ M)} {z : LocalReadings B D M F v}

lemma recurrence (ok : Accord ρ z) {a : Window} {c : ℝ} (hc : c ≤ -3)
    (mass : ∀ γ, B.bound D < (Spoke.single F γ a).mass)
    (cover : ∀ x ≤ c, ∀ p, Current x p → Covers p.transpose a (bridge x))
    (ha : AllDeep z a (-s))
    (branch : ∀ x ∈ Icc c 0, ∀ p, Current x p → AllDeep z p (-s))
    (hx : x ≤ 0) (hp : Current x p) :
    AllDeep z p (-(budget v s x)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-x)
  induction n generalizing x p with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    have length : (s:ℝ) ≤ budget v s x := (le_max_left ..).trans (room hx)
    rcases le_total c x with h|h
    · exact (branch x ⟨h,hx⟩ p hp).looser length
    apply ok.propagate mass (cover x h p hp) s.prop (s.prop.trans length)
      (fun _ => (pass_bound hx hp).mono (room hx)) ha
    obtain ⟨l,m,r,e,L,R,cheap⟩ := split F v x
    rw [e, ← sub_add_cancel (budget v s x) (fee x)]
    push_cast at hn
    exact AllDeep.recombine ok.trim cheap
      ((ih (by linarith) L (by linarith)).looser (advance le_rfl))
      ((ih (by linarith) R (by linarith)).looser (advance (by linarith)))

end

public lemma launch (B : Block C) (D : Sheet C) (F : Level) (v : Place ℚ) :
    ∃ A : Window, ∀ s : ℝ≥0, ∃ h : ℝ≥0,
      ∀ {M : FAb} {ρ : F.G → (M ⟶ M)} (z : LocalReadings B D M F v),
        Accord ρ z → AllDeep z A (-s) →
        ∀ x ≤ 0, ∀ p, Current x p → AllDeep z p (-h) := by
  obtain ⟨a,mass,band⟩ := Window.exists_mass_large (by norm_num : (1.96 : ℝ) < 2)
    (B.bound D * Nat.card F.G)
  obtain ⟨c,hc⟩ := eventually_atBot.mp
    ((eventually_le_atBot (-3)).and (covers_bridge band))
  let q := hill c 0.1 1
  refine ⟨a+q, fun s => ⟨(base v s + slack⁻¹).toNNReal, ?_⟩⟩
  intro M ρ z ok poles x hx p hp
  have fee0 : 0 ≤ fee x := mul_nonneg (inv_pos.mpr slack_pos).le (exp_pos _).le
  refine (recurrence ok (hc c le_rfl).1 ?_ (fun y hy => (hc y hy).2)
    (poles.shrink ok.trim (plus_right _ _)) ?_ hx hp).looser
    ((sub_le_self _ fee0).trans (le_coe_toNNReal _))
  · intro γ
    rwa [Spoke.mass_single, lt_div_iff₀ (by rw [Nat.card_eq_fintype_card]; positivity)]
  · rintro y ⟨hy,h0⟩ w hw
    apply poles.shrink ok.trim
    refine le_trans ?_ (plus_left _ _)
    intro t
    rcases (w.nonneg t).eq_or_lt with e|e
    · exact e.ge.trans (q.nonneg _)
    obtain ⟨l,u⟩ := hw.band _ e
    exact (hw.under t).trans_eq (hill_top zero_lt_one ⟨hy.trans l,by linarith⟩).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail
