module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Raft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Carve
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Leaf

/-!
# The inexpensive direction of the ramp
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

namespace Raft

variable {d : Pin} {r δ t : ℝ} (R : Raft a d r δ)

theorem le_eta (ht : t ≤ r) : t / R.h ≤ R.P.η :=
  (div_le_iff₀ R.hp).mpr (ht.trans R.eq.ge)

private theorem hard (v : PinPoint) (hv : 0 < d v) (ht : t ≤ r) :
    t / R.h * (R.h*d v + R.C) + R.P.η*(2*R.N + 4*Pin.H v)
      ≤ (t + δ)*d v + δ*Pin.H v := by
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ R.hp.ne']
  have c := mul_le_mul_of_nonneg_right (R.le_eta ht) R.cn
  have g : R.P.η*(2*R.N + 4*Pin.H v) ≤ R.P.η*(3*R.b+7) :=
    mul_le_mul_of_nonneg_left (by linarith [R.bp,R.b_le,H_le v]) R.P.thin.le
  linarith only [c,g,R.sharp v hv,mul_nonneg R.pos.le hv.le,mul_nonneg R.pos.le (H_nonneg v)]

private theorem easy (v : PinPoint) (ht : t ≤ r) :
    t / R.h * (R.C * Pin.H v) + R.P.η*(2*(R.N*Pin.H v) + 4*Pin.H v) ≤ δ*Pin.H v := by
  have c := mul_le_mul_of_nonneg_right (R.le_eta ht) (mul_nonneg R.cn (H_nonneg v))
  linarith only [c,mul_le_mul_of_nonneg_right R.tiny (H_nonneg v)]

theorem charged (p : Pin) (ht : t ≤ r) (v) (j : Fin R.N) :
    R.P.Charge (root j) [R.y j] (t/R.h) v
      (p - (t + δ) • d - δ • Pin.H) p := by
  rcases (R.dpos.le v).lt_or_eq with hv|hv
  · change 0 < d v at hv
    refine ⟨R.N, R.h*d v + R.C, Nat.cast_nonneg _, add_nonneg (mul_nonneg R.hp.le hv.le) R.cn,
      (root_abv v j).trans (Real.exp_le_exp.mpr
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (H_le v))), ?_, ?_⟩
    · simpa using (R.partners.here _ hv j).1
    · simp only [Voice.sub_apply,Voice.smul_apply]
      linarith only [R.hard v hv ht]
  · change 0 = d v at hv
    refine ⟨_, _, mul_nonneg (Nat.cast_nonneg _) (H_nonneg v), mul_nonneg R.cn (H_nonneg v),
      root_abv v j, ?_, ?_⟩
    · simpa using R.partners.away _ hv.symm j
    · simp only [Voice.sub_apply,Voice.smul_apply,← hv]
      linarith only [R.easy v ht]

include R in
theorem drop_le (p : Pin) (ht : 0 ≤ t) :
    p - (t + δ) • d - δ • Pin.H ≤ p :=
  fun v => le_trans (sub_le_self _ (mul_nonneg R.pos.le (H_nonneg v)))
    (sub_le_self _ (mul_nonneg (add_nonneg ht R.pos.le) (R.dpos.le v)))

/-- Triangle in raw block jets. -/
theorem pair_near (hu : (u : Filter ℕ) ≤ atTop) (ht : 0 ≤ t) (ht' : t ≤ r)
    (j : Fin R.N) (hy : R.y j ∈ F.subfield) {s k : ℝ} (hs : s + k ≤ t / R.h) :
    deck u F (p - (t+δ) • d - δ • Pin.H) a ≤
      (deck u F p a ⊓ R.P.wood u (root j) s) ⊔ (deck u F p a ⊓ R.P.wood u (R.y j) k) := by
  rcases le_total s 0 with e|e
  · rw [Plank.wood_low e, inf_top_eq]
    exact le_sup_of_le_left (deck_mono (R.drop_le p ht))
  rcases le_total k 0 with f|f
  · rw [Plank.wood_low f, inf_top_eq]
    exact le_sup_of_le_right (deck_mono (R.drop_le p ht))
  have g : R.P.Intent F (root j) s [R.y j] k :=
    ⟨root_mem F j, by simpa, e,f, by simpa using hs.trans (R.le_eta ht')⟩
  refine (Plank.split hu g (by simpa using R.partners.diff j) (R.drop_le p ht)
    (by simpa using hs) (fun v => R.charged p ht' v j)).trans ?_
  exact sup_le_sup_left (inf_le_inf le_rfl (iInf₂_le _ List.mem_cons_self)) _

end Raft

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
