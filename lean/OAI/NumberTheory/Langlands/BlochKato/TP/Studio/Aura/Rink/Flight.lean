module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Kick

/-!
# Expense control for a kick
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Y Scale Filter

private lemma qp_fee {I : Batch} {w : RowSeq I ℝ} (h : RowQP w) :
    ∃ H : ℕ → ℝ, QP' H ∧ (∀ n, 2 ≤ H n) ∧
      ∀ᶠ n in uf.f, (∑ i, w n i / H n) ≤ 1 := by
  obtain ⟨c, hc, lo, ok⟩ := h.bound
  let H (n) := 2 + Fintype.card (I n) * c n
  have lb (n) : 2 ≤ H n :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans (lo n)))
  refine ⟨H, QP'.add (qp_std _) (QP'.mul I.small hc), lb, ?_⟩
  filter_upwards [ok] with n hn
  rw [← Finset.sum_div, div_le_one (by linarith [lb n])]
  calc
    _ ≤ ∑ _ : I n, c n := Finset.sum_le_sum (fun i _ => (le_abs_self _).trans (hn i))
    _ ≤ _ := by simp [H]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable {r : A.Rink R χ}
variable {I : Batch} {x : ℕ} {p : d → GaussRat} {v : Place ℚ}
variable {a : RowSeq I ℝ} {f : RowSeq I (Paint K)}
variable (hx : r.active x) (hp : OnPitch χ p) (lane : r.Lane I x v a f)
variable (g : Gauge (fun _ => A.E) (A.etching f))

include hx hp lane g

lemma flight :
    ((r.lamp.good.deck I).ball A.T).Map (g.ball A.T) Flash (r.throwMap I x p v a f) := by
  have fee : RowQP (fun n i => r.k.unary * a n i * (1 + Real.log (mg n))) :=
    ((RowQP.const _).mul lane.qp).mul
      (RowQP.uniform (QP'.add qp_one (by growth [qp_logM])))
  obtain ⟨H, qH, lb, budget⟩ := qp_fee fee
  refine Gauge.ball_map A.T _ _ (l := fun n => H n ^ r.k.unary * flash n)
    ?_ ?_ den_flash (QP.pow qH r.k.unary) le_rfl
  · exact Eventually.of_forall fun n => one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [lb n])) (by exact_mod_cast flash_pos n)
  filter_upwards [lane.ok, kick_ae hx hp lane, budget] with n hn eq budget s hs
  refine le_trans (Point.Force.h_le ?_) ENNReal.ofReal_one.le
  intro t ht
  have row (i) := (r.laws n).plays.radius hx hp (flash_pos n) v (hn i).1 hs (ht i) (lb n)
  refine ((Point.Force.pi row).mono budget).imp fun m hm i => ?_
  rw [A.E.equivar_linearMap]
  change m • (r.kick I x p v a f n t i).val ∈ _
  rw [eq, (hn i).2, mul_comm _ s, mul_comm _ (flash n : ℝ), ← mul_assoc]
  exact hm i

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
