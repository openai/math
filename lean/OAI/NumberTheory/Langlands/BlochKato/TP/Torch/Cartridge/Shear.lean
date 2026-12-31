module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.MBasic

/-!
# Affine fans: encoding rails into two dials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Topology

namespace Cartridge

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {F E : GField}
variable {w : ℝ} {a : μ → ℝ} {c : ℝ} {d : Dial μ}

private def turn (d : Dial μ) (b m : ℝ) :=
  Dial.scale m⁻¹ (.shift (-b) d)

private lemma lit_turn {p : Pin} (b : ℝ) {m : ℝ} (hm : 0 < m) (z : ℝ) :
    (turn d b m).lit u F p a z = d.lit u F p a (b + z*m) := by
  rw [turn, Dial.lit_scale (inv_pos.mpr hm), Dial.lit_shift,
    div_inv_eq_mul, sub_neg_eq_add, add_comm]

private lemma ge_turn (b : ℝ) {m : ℝ} (hm : 0 < m) (z : ℝ) :
    (C.eval (turn d b m)).ge z = (C.eval d).ge (b + z*m) := by
  rw [turn, eval, Score.ge_scale _ (inv_pos.mpr hm), eval, Score.ge_addConst,
    div_inv_eq_mul, sub_neg_eq_add, add_comm]

variable {p : Pin} {ι : Type*}

/-- Build the positive-side dial.

Its GE(z), for |z| ≤ K and z ≤ B, is above the joint raw cell
at z with a little slack. Conversely its abstract GE(z) satisfies all
the positive-slope rails at z (with slightly more slack). The slope-zero
constraints are handled too by tilting the thresholds slightly. -/
lemma rising [Finite ι] (C : Cartridge μ L) (u : Ultrafilter ℕ) (p : Pin)
    (a : μ → ℝ) (R : ι → Rail μ)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (B : ℝ) :
    ∃ d : Dial μ,
      (∀ s > B, (C.eval d).ge s = ⊥) ∧
      (∀ F z, |z| ≤ K → z ≤ B →
        deck u F p a ⊓ (⨅ i, (R i).dial.lit u F p a ((R i).level z - ε/4)) ≤
          d.lit u F p a z) ∧
      ∀ z, |z| ≤ K → ∀ i, 0 ≤ (R i).slope →
        (C.eval d).ge z ≤ (C.eval (R i).dial).ge ((R i).level z - ε) := by
  classical
  let := Fintype.ofFinite ι
  let RawCell (F : GField) (z : ℝ) :=
    deck u F p a ⊓ (⨅ i, (R i).dial.lit u F p a ((R i).level z - ε/4))
  suffices H : ∀ S : Finset ι, ∃ d : Dial μ,
      (∀ s > B, (C.eval d).ge s = ⊥) ∧
      (∀ F z, |z| ≤ K → z ≤ B → RawCell F z ≤ d.lit u F p a z) ∧
      ∀ z, |z| ≤ K → ∀ i ∈ S, 0 ≤ (R i).slope →
        (C.eval d).ge z ≤ (C.eval (R i).dial).ge ((R i).level z - ε) by
    obtain ⟨d,h₁,h₂,h₃⟩ := H Finset.univ
    exact ⟨d,h₁,h₂,fun z hz i => h₃ z hz i (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨.const B, fun s hs => ?_, fun F z _ hz => ?_,by simp⟩
    · rw [eval, Score.ge_constant, ite_eq_right hs.not_ge]
    · rw [Dial.lit_const, ite_eq_left hz]
      exact inf_le_left
  | @insert i S _ ih =>
    obtain ⟨d,h₁,h₂,h₃⟩ := ih
    by_cases hi : 0 ≤ (R i).slope
    · let k := (ε/4)/K
      have hk : 0 < k := by unfold k; positivity
      let b := (R i).base - ε/2
      let m := (R i).slope + k
      have hm : 0 < m := add_pos_of_nonneg_of_pos hi hk
      have err (z : ℝ) (hz : |z| ≤ K) :
          (R i).level z - ε ≤ b + z*m ∧ b + z*m ≤ (R i).level z - ε/4 := by
        obtain ⟨lo,hi⟩ : -(ε/4) ≤ z*k ∧ z*k ≤ ε/4 := by
          rw [← abs_le, abs_mul, abs_of_pos hk]
          refine (mul_le_mul_of_nonneg_right hz hk.le).trans ?_
          exact (mul_div_cancel₀ _ hK.ne').le
        unfold Rail.level b m
        constructor <;> linarith
      refine ⟨.min d (turn (R i).dial b m), fun s hs => ?_,
        fun F z hz h => ?_, fun z hz j hj hj' => ?_⟩
      · rw [eval, Score.ge_inf, h₁ s hs, bot_inf_eq]
      · rw [Dial.lit_min, lit_turn _ hm]
        refine le_inf (h₂ F z hz h) (inf_le_right.trans (iInf_le_of_le i ?_))
        exact Dial.lit_anti (err z hz).2
      · rw [eval, Score.ge_inf, ge_turn _ hm]
        rcases Finset.mem_insert.mp hj with he|hj
        · subst j
          exact inf_le_right.trans ((C.eval _).ge_antitone (err z hz).1)
        · exact inf_le_left.trans (h₃ z hz j hj hj')
    · refine ⟨d,h₁,h₂,fun z hz j hj hj' => ?_⟩
      rcases Finset.mem_insert.mp hj with he|hj
      · subst j; exact (hi hj').elim
      · exact h₃ z hz j hj hj'

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
