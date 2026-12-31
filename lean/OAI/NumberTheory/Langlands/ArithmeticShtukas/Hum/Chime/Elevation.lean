module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Chime.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tone.ToneLaw
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.StringLaw
import OAI.NumberTheory.Langlands.Row.FlareGap

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Chime

open CategoryTheory.Langlands
open FB Row Filter Topology BLine Cyc Rack
variable [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {A : Row (FB C)} {p : ℕ} [Fact p.Prime]
variable {W : Set (BLine (K p)) → Gens (system C) (K p) → Prop}

set_option backward.isDefEq.respectTransparency.types false in
private lemma flare_padded (y : A.Burst) (Q : Row (FB C)) :
    Flaring (fun t => (system C).mul (A.flare y t) (0 : system C Q)) (FG.tensorFlag y 0) where
  le ht := by rw [flare_mul _ _ ht, flare_zero]
  close := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [flare_mul _ _ ht, flare_zero, dist_self, zero_div]

variable (χ : Chime W A)

private def test (y : K p → A.Burst) (a : K p) (t : ℝ) :=
  hum χ.h (χ.floor a t) (χ.bg a t)
    ((system C).mul (A.flare (y a) t) (0 : system C χ.Q))

variable {ε : ℝ} {a : K p} {x : A.Burst}


private lemma upper (h : χ.Cross ε a x) (y : K p → A.Burst) {t : ℝ} (ht : 0 < t) :
    test χ y a t ≤ (χ.level + (gap (y a) x / A.dim + ε)) * t := by
  obtain ⟨l,z,g,hl,hz,mirror,lv,hd⟩ := h
  rw [mul_comm]
  refine (mirror.upper hl hz (flare_padded (y a) χ.Q) ht).trans
    (mul_le_mul_of_nonneg_left ?_ ht.le)
  rw [add_div, lv]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right (gap_triangle _ (FG.tensorFlag x 0) _)
    (A * χ.Q).dim_pos.le).trans ?_
  rw [add_div, flare_pad]
  exact add_le_add le_rfl (((A * χ.Q).normalized_gap_le ..).trans hd)

private lemma lower (h : χ.Cross ε a x) (y : K p → A.Burst) (c : ℝ)
    (hb : ∀ t : ℝ, 0 < t → test χ y a t ≤ (χ.level + c) * t) :
    gap (y a) x / A.dim ≤ c + ε := by
  obtain ⟨l,z,g,hl,hz,mirror,lv,hd⟩ := h
  rw [← flare_pad _ _ _ χ.Q]
  refine (div_le_div_of_nonneg_right (gap_triangle _ g _) (A * χ.Q).dim_pos.le).trans ?_
  rw [add_div]
  apply add_le_add
  · rw [← add_le_add_iff_left χ.level, ← lv, ← add_div]
    refine le_of_tendsto (mirror.tendsto hl hz (flare_padded (y a) χ.Q)) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [lv]
    exact (div_le_iff₀ ht).mpr (hb t ht)
  · refine ((A * χ.Q).normalized_gap_le ..).trans ?_
    rwa [dist_comm]

/-- Calibration of the sweep by a probe. If at arbitrarily deep
arguments the signal flags `y` have gap to some reading within budget
`e`, the gap to every reading everywhere is bounded (with controlled
loss). -/
lemma elevation [PotentialLaw p] [TransferAPI.{0,0}] [NatTransferWorks.{0,0}]
    (hW : ∀ {U g}, W U g → Jensen.On (system C) U g)
    (y : K p → A.Burst) {fee : ℝ}
    (sig : Strum W (fun a => A.flare (y a)) fee)
    (e : ℝ)
    (deep : ∀ b : ℝ, ∃ q, Good q ∧ b < v q ∧
      ∃ x, χ.Cross ε q x ∧ gap (y q) x / A.dim ≤ e)
    (ha : Good a) (h : χ.Cross ε a x) :
    gap (y a) x / A.dim ≤ e + 8 * fee + 2 * ε := by
  have t : Tone (test χ y) (4 * fee) :=
    (sig.pad _).tone hW χ.h χ.fl χ.bl
  have late : ∀ b : ℝ, ∃ q, Good q ∧ b < v q ∧
      ∀ t : ℝ, 0 < t → test χ y q t ≤ (χ.level + e + ε)*t := by
    intro b
    obtain ⟨q,hq,hb,x,hx,bd⟩ := deep b
    refine ⟨q,hq,hb,fun d hd =>
      (upper χ hx y hd).trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)⟩
  refine (lower χ h y (e + 8 * fee + ε) (fun d hd => ?_)).trans (le_of_eq (by ring))
  exact (t.rise _ late a ha d hd).trans (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Chime
