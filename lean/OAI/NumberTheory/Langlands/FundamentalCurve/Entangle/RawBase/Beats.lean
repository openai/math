module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.RawBase.Signs

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

namespace RawBase
open Gap
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {n : ℕ}
variable {κ : Fin 2 → ℝ} {K ε : ℝ}


variable (R : RawBase C)

def baseCov (n : ℕ) : Form (ST (Fin n)) :=
  R.mass⁻¹ • 𝔼 ω, R.P.cov.pull (substitute (R.jack ω))

lemma baseCov_probe (a b) (x y : VPort n) :
    R.baseCov n (probe a x) (probe b y) =
      R.mass⁻¹ * ∑ s, len C (R.X s) * (𝔼 ω, R.beat s a x ω * R.beat s b y ω) := by
  simp only [baseCov, Form.smul_app, Form.expect_app, Form.pull_app, Placard.cov_apply,
    Finset.expect_sum_comm, ← Finset.mul_expect, beat]

namespace Raw

variable {R} (h : R.Raw κ K n ε)
include h

lemma active : R.M.A.Nonempty := by
  obtain ⟨_,_,_,_,e,-⟩ := h.test; exact e.active

lemma n_pos : 0 < n := by
  obtain ⟨_,_,_,_,e,-⟩ := h.test; exact e.pos

lemma sees : SeesSym R.P.cov := by
  have eq := sub_add_cancel R.P.cov (cross κ R.P.cov)
  rw [← h.regular.e_eq] at eq
  rw [←eq]
  exact SeesSym.add h.regular.ax.sym (sees_cross _ _)

lemma small (he : 0 < ε) (he' : ε ≤ 1) :
    FormSmall (R.baseCov n - template _) (170*ε) := by
  have symm : SeesSym (R.baseCov n) := (SeesSym.expect fun _ => h.sees.pull _).smul _
  intro X Y hx hy
  refine (symm.sub sees_template).abs_mass_of_unit ?_ hx hy
  intro a b x y hx hy
  apply le_of_mul_le_mul_left _ h.pos
  have abs (z : ℝ) : R.mass * |z| = |R.mass * z| := by rw [abs_mul, abs_of_pos h.pos]
  rw [Form.sub_app,baseCov_probe, abs, mul_sub,
    mul_inv_cancel_left₀ h.pos.ne', mass,Length.apply_bipro,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ((len C).nonneg _)]
  rcases ((len C).nonneg (R.X s)).eq_or_lt with hz|hp
  · rw [←hz]; simp
  · exact mul_le_mul_of_nonneg_left (h.cal.cov_beat he he' h.active hp a b _ _ hx hy) hp.le

lemma centered (x : VPort n) :
    (𝔼 ω, R.P.chart.deg ⊤ (substitute (R.jack ω) (probe 0 x))) = 0 := by
  rw [← Sb.face_univ]
  simp only [h.regular.sectors.value, indicator_univ, Finset.expect_sum_comm, ← Finset.expect_mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  rcases ((len C).nonneg (R.X s)).eq_or_lt with hz|hp
  · rw [←hz,mul_zero]
  · exact mul_eq_zero_of_left (h.cal.beat_centered hp x) _

lemma base_trace [GapTheory] :
    (𝔼 ω : Sample R.I n, (R.P.chart.w (R.portTrace ω)).toReal) =
      R.baseCov n ((n:ℝ)⁻¹ • 1) ((n:ℝ)⁻¹ • 1) * R.mass := by
  rw [baseCov, Form.smul_app, mul_comm _ R.mass,mul_inv_cancel_left₀ h.pos.ne',
    Form.expect_app]
  apply Finset.expect_congr rfl
  intro ω _
  rw [GapTheory.semistable h.regular.ax h.regular.sectors h.regular.semi
    (R.portTrace_mem ω), Form.pull_app, Placard.cov_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [sq]; exact mul_comm ..

lemma pay [GapTheory] {α η δ : ℝ} (law : GapLaw K α η δ)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 16 * (170 * ε) ≤ δ) :
    ∃ (m : Sample R.I n → ℕ) (G : ∀ ω, FlagChain (Sb (bipro R.X)) (m ω)),
      (∀ ω, R.P.chart.Good (G ω)) ∧
      (𝔼 ω, (R.P.chart.state κ R.P.e (G ω)).w (R.portTrace ω)) ≤ η * R.mass ∧
      Anomaly R.M R.P.chart R.P.slope κ R.P.e G α := by
  obtain ⟨k,D,s,hs,heff,hr,hw⟩ := h.test
  refine law h.regular.closed h.regular.ax h.regular.sectors h.pos heff
    R.portTrace R.portTrace_mem R.portTrace_move ?_ D hs rfl hr ?_
  · rw [h.base_trace]
    exact mul_le_mul_of_nonneg_right ((Stamped.cov_trace h.n_pos (h.small he he')).trans hd)
      h.pos.le
  · have hsq : (0:ℝ) < R.M.r := by exact_mod_cast h.active.card_pos
    have eq (a : ℝ) (x : Test R.ι) :
        a * D.readout (R.P.chart.d x) s = D.readout (R.P.chart.d (a • x)) s := by
      simp only [FlagChain.readout, Chart.d, map_smul, smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hp : 0 < √R.M.r := by positivity
    apply le_of_mul_le_mul_left _ hp
    rw [R.portTrace_mean h.n_pos,eq,smul_inv_smul₀ hp.ne',← mul_assoc,
      mul_comm _ (-δ)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show -δ ≤ -ε by linarith) hp.le) h.pos.le) hw

end Raw
end RawBase
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
