module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Raft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Gather

/-!
# Recovery in raw block jets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

namespace Raft

variable {d : Pin} {r δ t : ℝ} (R : Raft a d r δ)

private theorem gap (v : PinPoint) (hv : 0 < d v) : 0 ≤ R.h*d v - R.C := by
  apply nonneg_of_mul_nonneg_right _ R.P.thin
  rw [mul_sub,← mul_assoc,R.eq]
  have h : R.P.η * R.C ≤ R.P.η * (R.C + 3*R.b + 7) :=
    mul_le_mul_of_nonneg_left (by linarith [R.bp]) R.P.thin.le
  exact sub_nonneg.mpr (h.trans ((R.sharp v hv).trans
    (mul_le_mul_of_nonneg_right (by linarith [R.pos,R.lt]) hv.le)))

private theorem gain (p : Pin) (v : PinPoint) (hv : 0 < d v) {B}
    (small : B ≤ R.P.η) (big : t + δ/4 ≤ B*R.h) :
    R.P.Gain root R.y B v p (p - t • d) := by
  refine ⟨R.b,_,R.bp.le,R.gap v hv, ?_, fun i j _ => R.pays v i j,
    fun j => (R.partners.here v hv j).2, ?_⟩
  · exact fun j => (root_abv v j).trans (Real.exp_le_exp.mpr
      ((mul_le_of_le_one_right (Nat.cast_nonneg _) (H_le v)).trans R.b_le))
  · simp only [Voice.sub_apply,Voice.smul_apply]
    linarith only [mul_le_mul_of_nonneg_right small R.cn,
      mul_le_mul_of_nonneg_right big hv.le, R.sharp v hv,
      mul_le_mul_of_nonneg_left (H_le v) R.P.thin.le]

theorem pair_far (hu : (u : Filter ℕ) ≤ atTop)
    (ht : 0 ≤ t) (ht' : t + δ ≤ r) :
    ∃ s k, s+k < (t+δ)/R.h ∧
      (⨅ j, ((deck u F p a ⊓ R.P.wood u (root j) s) ⊔
              (deck u F p a ⊓ R.P.wood u (R.y j) k))) ≤
        deck u F (p - t • d) a := by
  obtain ⟨k,hk,hk'⟩ := exists_rat_btwn
    (show (t+δ/2)/R.h < (t+3*δ/4)/R.h from
      (div_lt_div_iff_of_pos_right R.hp).mpr (by linarith [R.pos]))
  have kp : 0 ≤ (k:ℝ) := (div_nonneg (by linarith [R.pos]) R.hp.le).trans hk.le
  rw [div_lt_iff₀ R.hp] at hk
  rw [lt_div_iff₀ R.hp] at hk'
  let s := R.P.η / R.N
  have sp := div_nonneg R.P.thin.le (Nat.cast_nonneg R.N)
  have hs : s * R.h < δ/8 := by
    unfold s
    rw [div_mul_eq_mul_div, R.eq]
    exact R.fine
  have small : k-s ≤ R.P.η := by
    apply le_trans (sub_le_self _ sp)
    rw [← mul_le_mul_iff_left₀ R.hp, R.eq]
    linarith [R.pos]
  have big : t+δ/4 ≤ (k-s)*R.h := by linarith [R.pos]
  have : Nonempty (Fin R.N) := ⟨⟨0,R.many⟩⟩
  refine ⟨s, k, (lt_div_iff₀ R.hp).mpr (by linarith [R.pos]),
    Plank.gather hu (by simp [s]) kp ⟨k,rfl⟩ le_rfl root_inj ?_⟩
  intro v
  rcases (R.dpos.le v).lt_or_eq with h|h
  · exact .inr (R.gain p v h small big)
  · change 0 = d v at h
    exact .inl (by simp [← h])

end Raft

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
