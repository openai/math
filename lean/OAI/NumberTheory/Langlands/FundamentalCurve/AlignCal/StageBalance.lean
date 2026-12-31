module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Balance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Widen
import OAI.NumberTheory.Langlands.Sb.SbTensorLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
The stage Laws give the centered A trace meter: starts at zero,
flow on passive arrows by exchange and rank identity, each matched
piece has nonpositive degree on cuts and zero total degree
by Riccati normalization. Amplifier equality uses empty-context
rectangles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var Matrix Pivot

private lemma rank_exchange {C : Ac} [Abel C] [Measured C] {X Y : C}
    (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    (len C).sb U + (len C).sb V =
      (len C).sb (U ⊓ f.pull V) + (len C).sb (f.push U ⊔ V) := by
  change rk U + rk V = rk (U ⊓ f.pull V) + rk (f.push U ⊔ V)
  have h := f.gap_gc U V
  rw [gap_eq, gap] at h
  linarith

variable {M : ModeAlg}

open scoped ComplexOrder Classical in
lemma psd_diag {ι : Type} {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : M.PSD (Oracle.diag M d) := by
  have h : M.flat (Oracle.diag M d) = diagonal (fun i => (d i.1 : ℂ)) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    change ((Oracle.diag M d) i j).val k l = _
    by_cases e : i = j
    · subst j
      by_cases g : k = l
      · subst l; simp [Oracle.diag]
      · simp [Oracle.diag, g]
    · simp [Oracle.diag, e]
  rw [ModeAlg.PSD, h]
  refine .diagonal fun i => ?_
  change (0:ℂ) ≤ d i.1
  exact_mod_cast hd i.1

lemma traceBill_smul (w : Ctx Noise) (g : M.Sq w.pos) (r c : ℝ) :
    traceBill M w (c • g) (c * r) = c * traceBill M w g r := by
  simp [traceBill_eq, ModeAlg.eval]
  ring

variable {N C : Ac.{0}} [Abel N] [Tensor N] [Measured N] [Abel C] [Tensor C]
  [Measured C] {S : Stage M N C} {w : Ctx Noise} {E F : N}
variable (h : S.Laws)

private lemma psd : M.PSD (Oracle.diag M (speed w)) :=
  psd_diag fun _ => (d_pos _).le

include h
private lemma flow (f : Mor E F) :
    Meter.Flow (scanner S w E) (scanner S w F) (S.move w f) := by
  intro U V hu hv
  refine ⟨h.regular_inf hu (h.regular_pull f hv), h.regular_sup (h.regular_push f hu) hv, ?_⟩
  have hd := h.exchange f hu hv psd
  simp only [scanner, traceBill_eq, add_add_add_comm ( _ / _) (gas w * _) (_ / _),
    ← add_div, ← mul_add]
  rw [rank_exchange (S.move w f)]
  exact add_le_add (div_le_div_of_nonneg_right hd M.a_pos.le) le_rfl

private lemma matched (m : Matching w) :
    let U : Sb (S.room w E) := (S.matched m).tensor ⊤
    S.Regular w E U ∧ (scanner S w E).d U = 0 ∧
      ∀ V ≤ U, S.Regular w E V → (scanner S w E).d V ≤ 0 := by
  let r : Roster w E Unit := ⟨fun _ => m, fun _ => E, fun _ => aid _⟩
  let i : Unit := ()
  have he : S.sector r i = (S.matched m).tensor ⊤ := by
    simp [r, Stage.sector]
  have hz (t : ℝ) : traceBill M w (t • (r.mat i).mean M) t = 0 := by
    simpa only [mul_one, traceBill_mean, mul_zero] using traceBill_smul w ((r.mat i).mean M) 1 t
  rw [← he]
  refine ⟨h.regular_sector .., ?_, fun V le hv => ?_⟩
  · simp only [scanner, h.g_sector]
    exact hz _
  · rw [← hz (rk V)]
    simp only [scanner, traceBill_eq]
    have hd := h.sector_semistable r i hv le psd
    refine add_le_add (div_le_div_of_nonneg_right (hd.trans_eq ?_) M.a_pos.le) le_rfl
    simp [ModeAlg.eval]

theorem balance [TensorMeasured C] : Balanced S where
  bot := h.regular_bot
  lo w E := by simp [scanner, traceBill_eq, h.g_bot, ModeAlg.eval]
  move := flow h
  matched := matched h
  amp F {w E U} hu := by
    have hr : (len C).sb (widen U F) = len C (S.amp F) * (len C).sb U := by
      rw [widen, (len C).sb_push_monic (ampRoom ..).hom_monic, Sb.len_sb_tensor]
      simp [mul_comm]
    refine ⟨widen_regular h hu F, ?_⟩
    change traceBill M w (S.g w _ (widen U F)) ((len C).sb (widen U F)) = _
    rw [g_widen h hu F, hr, traceBill_smul, mul_comm]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
