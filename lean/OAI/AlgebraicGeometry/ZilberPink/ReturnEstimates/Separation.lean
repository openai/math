module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Concentrate
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolydiskBound

/-!
# Price from separation

Uses/adapts OpenAI release PeriodBounds.ReturnBounds.Heights.PolydiskBound.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

def overhead (n : ℕ) : ℝ := max (max (varfare n) (start n)) (max 100 n)
where
  varfare (n : ℕ) := max (fare n) (fee 3 n)

def drag (n : ℕ) : ℝ := 5 * (1000 : ℝ)^(n+1) + 2

lemma budget_drag : Budgeted drag := by
  unfold drag; fun_prop (disch := positivity)

lemma drag_ge (n : ℕ) : 1 ≤ drag n := by
  exact (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_left (by positivity))

section

@[local fun_prop] private lemma budget_probeR : Budgeted probeR := by
  unfold probeR probeC
  have := gridC_nn
  fun_prop (disch := positivity)

@[local fun_prop] private lemma budget_depth : Budgeted depth := by
  unfold depth; fun_prop (disch := positivity)

@[local fun_prop] private lemma budget_fee : Budgeted (fun p : ℝ × ℕ => fee p.1 p.2) := by
  unfold fee ebase pbase arm
  fun_prop (disch := positivity)

@[local fun_prop] private lemma budget_a : Budgeted lossA := by
  unfold lossA lossC
  fun_prop (disch := positivity)

lemma budget_overhead : Budgeted overhead := by
  unfold overhead overhead.varfare fare start tintCost
  fun_prop (disch := positivity)

end

variable {ι : Type} [Fintype ι]

open OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc Real

theorem focusHead {K κ ξ : ℝ} {a : ι → ℂ}
    (ha : ‖a‖ ≤ 3 ∧ ∀ j, 1 ≤ (a j).im)
    (sep : Separates a κ K)
    (big : 1 ≤ K)
    (hx : 0 < ξ)
    (rel : ξ = κ / drag (Fintype.card ι))
    (hk : κ < 1)
    (high : overhead (Fintype.card ι) ≤ K^ξ) :
    ∃ H ≥ (1 : ℝ), ∃ ρ > (0 : ℝ), Packets (omega a (2*K)) H ρ ∧
      H ≤ overhead (Fintype.card ι) * K^(1-ξ) * ρ := by
  have kp : 0 < K := by positivity
  have ed := drag_ge (Fintype.card ι)
  have xl : ξ < 1 := rel.trans_lt ((div_lt_one (by positivity)).mpr (hk.trans_le ed))
  obtain ⟨⟨_,start_le⟩,hr,n⟩ := (show (_ ∧ _) ∧ _ ∧ _ from
    ⟨max_le_iff.mp (max_le_iff.mp high).1,max_le_iff.mp (max_le_iff.mp high).2⟩)
  have cost : extCost ((K ^ ξ)^5) (Nat.card ι) * (K ^ ξ)^2 ≤ K^κ := by
    rw [Nat.card_eq_fintype_card]
    apply le_of_eq
    rw [extCost, ← rpow_natCast_mul, ← rpow_natCast _ 2, ← rpow_add, ← rpow_mul]
    · norm_num; rw [rel,show _ + 2 = drag (Fintype.card ι) from rfl, div_mul_cancel₀ κ (by positivity)]
    all_goals positivity
  have ball : BallBound a ξ K := by
    intro d d1 P hp deg h
    rw [rpow_sub kp,rpow_one]
    exact Heights.arch_run hr (by rwa [Nat.card_eq_fintype_card])
      (ha.1.trans ((by norm_num : (3:ℝ) ≤ 100).trans hr)) rfl
      (one_le_rpow (one_le_pow₀ (by linarith only [hr])) (by positivity)) cost
      (rpow_le_self_of_one_le big hk.le)
      (fun Q ne sz => by simpa [rpow_sub kp] using sep Q ne sz) d1 P hp deg h
  have b : overhead.varfare (Fintype.card ι) ≤ overhead (Fintype.card ι) :=
    (le_max_left ..).trans (le_max_left ..)
  rcases isEmpty_or_nonempty ι with emp | ⟨⟨i⟩⟩
  · obtain ⟨ρ,⟨p,_⟩,H,g,w,c⟩ := unit_cost (ι := ι)
    refine ⟨H,g,ρ,p,?_,c.trans ?_⟩
    · convert! w using 1
      ext; simp [omega,exp_pos,Subsingleton.elim (α:=ι → ℂ) _ a]
    rw [Nat.card_eq_fintype_card]
    have nn : 0 ≤ overhead (Fintype.card ι) := by unfold overhead; positivity
    exact mul_le_mul_of_nonneg_right (((max_le_iff.mp b).2).trans
      (le_mul_of_one_le_right nn (one_le_rpow big (sub_nonneg.mpr xl.le)))) p.le
  · obtain ⟨ρ,⟨p,_⟩,H,g,w,c⟩ := heavy ⟨hx,xl⟩ ha.1 ⟨i,ha.2 i⟩
      (start_le.trans (rpow_le_self_of_one_le big xl.le)) start_le ball
    exact ⟨H,g,ρ,p,w,c.trans (by gcongr; exact (max_le_iff.mp b).1)⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
