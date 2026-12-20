module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Mixture
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Budget
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Profile
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Noise score

On the evaluable sublattice, this valuation takes the length derivative
against the score, then centers to zero the endpoints of painted
intervals. It is dominated by centered degree via variation. Score
increments inside such an interval are controlled by the budget.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

open MeasureTheory Filter Topology

variable {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C) (y : Φ.Link)
local notation "Ω" => g.d.r.Ω
local notation "μ₀" => Samples.μ (g.d.r.Ω.power C)

@[expose] def center (D : Type) [Fintype D] : ℝ := Fintype.card D * (g.d.P.q.tr / 2)

@[expose] def samples (U : g.Tpl C y) (ω : g.d.r.Ω.power C) : ℝ :=
  U.rk ((g.stage a y).cov 0 ω)

/-- Centered noise score on evaluable cuts. -/
def score (U : G.Cut) : ℝ :=
  (Ω).pay g.d.centered a
    (g.samples a y (Classical.epsilon fun V => g.eval y V = U))

variable [Nonempty C] [Nonempty D] [s.Law]
variable {U V : g.Tpl C y}

omit [Nonempty C] [Nonempty D] in
theorem continuous_samples (U : g.Tpl C y) : Continuous (g.samples a y U) :=
  (g.stage a y).continuous_rk (g.stage a y).zero_mem_dom U

theorem integral_samples (U : g.Tpl C y) :
    (∫ ω, g.samples a y U ω ∂μ₀) = len (g.eval y U) := by
  rw [g.len_eval a]
  symm
  exact div_one _

omit [Nonempty C] [Nonempty D] in
theorem integrable_samples (U : g.Tpl C y) : Integrable (g.samples a y U) μ₀ :=
  Samples.integrable (g.continuous_samples ..)

omit [Nonempty C] [Nonempty D] in
theorem samples_mono : Monotone (g.samples a y) :=
  fun _ _ h ω => Term.rk_mono ((g.stage a y).cov_legal (g.stage a y).zero_mem_dom ω) h

theorem integral_gap (U V : g.Tpl C y) :
    (∫ ω, g.samples a y U ω - g.samples a y V ω ∂μ₀) =
      len (g.eval y U) - len (g.eval y V) := by
  rw [integral_sub (g.integrable_samples ..) (g.integrable_samples ..), integral_samples,
    integral_samples]

theorem samples_le (h : g.eval y U ≤ g.eval y V) :
    g.samples a y U ≤ᵐ[μ₀] g.samples a y V := by
  have hm := g.samples_mono a y (show U ⊓ V ≤ U from inf_le_left)
  have hi := (g.integrable_samples a y U).sub (g.integrable_samples a y (U ⊓ V))
  have hz := (integral_eq_zero_iff_of_nonneg (sub_nonneg.mpr hm) hi).mp
    ((g.integral_gap a y U (U ⊓ V)).trans (by rw [g.eval_inf, inf_eq_left.mpr h, sub_self]))
  filter_upwards [hz] with ω hω
  exact (sub_eq_zero.mp hω).trans_le (g.samples_mono a y inf_le_right _)

theorem samples_eq (h : g.eval y U = g.eval y V) :
    g.samples a y U =ᵐ[μ₀] g.samples a y V :=
  (g.samples_le a y h.le).antisymm (g.samples_le a y h.ge)

theorem score_eval (U : g.Tpl C y) :
    g.score a y (g.eval y U) = (Ω).pay g.d.centered a (g.samples a y U) :=
  Samples.pay_congr (g.samples_eq a y (Classical.epsilon_spec
    (show ∃ V : g.Tpl C y, g.eval y V = g.eval y U from ⟨U, rfl⟩))) _ _

theorem score_gap (U V : g.Tpl C y) :
    g.score a y (g.eval y U) - g.score a y (g.eval y V) =
      (Ω).pay g.d.centered a (g.samples a y U - g.samples a y V) := by
  rw [score_eval, score_eval, Samples.pay_sub g.laws.centered_L2 _
    (g.continuous_samples ..) (g.continuous_samples ..)]

theorem score_val {A B} (hA : g.Shows C y A) (hB : g.Shows C y B) :
    g.score a y (A ⊓ B) + g.score a y (A ⊔ B) =
      g.score a y A + g.score a y B := by
  obtain ⟨t, rfl⟩ := hA; obtain ⟨u, rfl⟩ := hB
  have h (t u : g.Tpl C y) := Samples.pay_add g.laws.centered_L2 a
    (g.continuous_samples a y t) (g.continuous_samples a y u)
  rw [← g.eval_inf, ← g.eval_sup, score_eval, score_eval, score_eval, score_eval, ← h, ← h]
  exact congrArg _ (funext fun ω =>
    Term.rk_val ((g.stage a y).cov_legal (g.stage a y).zero_mem_dom ω) t u)

private def delta (U : g.Tpl C y) (i : D) : ℝ :=
  ∫ ω, g.samples a y U ω * g.d.ξ (ω (a i)) ∂μ₀

private theorem score_eq (U : g.Tpl C y) :
    g.score a y (g.eval y U) = (∑ i, g.delta a y U i) - g.center D * len (g.eval y U) := by
  rw [score_eval]
  unfold Site.centered
  rw [Samples.pay_shift g.laws.score.mem _ (g.continuous_samples ..),
    Samples.pay_sum g.laws.score.mem _ (g.continuous_samples ..), integral_samples]
  rfl

omit [s.Law] [Nonempty C] [Nonempty D] in
private theorem deriv (U : g.Tpl C y) (i : D) :
    HasDerivAt (fun t : ℝ => (g.stage a y).ρ (t • (QMat.unitCol i).cov) U)
      (g.delta a y U i) 0 :=
  g.laws.score.deriv a U i

theorem score_eq_of_flat (U : g.Tpl C y)
    (h : ∀ᶠ Z in 𝓝 0, (g.stage a y).ρ Z U = (g.stage a y).ρ 0 U) :
    g.score a y (g.eval y U) = -(g.center D * len (g.eval y U)) := by
  have hz (i) : g.delta a y U i = 0 := by
    refine (g.deriv a y U i).unique ((hasDerivAt_const (0 : ℝ) ((g.stage a y).ρ 0 U))
      |>.congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun t : ℝ => t • (QMat.unitCol i).cov) (𝓝 0) (𝓝 0) := by
      simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).smul_const (QMat.unitCol i).cov
    exact ht.eventually h
  simp [score_eq, hz]

theorem score_le [s.FirstVar] {A} (hA : g.Shows C y A) :
    g.score a y A ≤ ((g.S.read a y).q A).tr - g.center D * len A := by
  obtain ⟨t, rfl⟩ := hA
  rw [score_eq, HMat.tr_fintype]
  refine sub_le_sub_right ?_ _
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← HMat.quad_unitCol, g.q_eval]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr =>
    le_of_tendsto (g.deriv a y t i).tendsto_slope_zero_right ?_
  let j : Unit → QCol D := fun _ => QMat.unitCol i
  filter_upwards [(g.stage a y).slope_upper (g.stage a y).zero_mem_dom t j
    (r := r) (by simpa [j] using hr), self_mem_nhdsWithin] with c hc hc0
  rw [smul_eq_mul, inv_mul_le_iff₀ (show 0 < c from hc0)]
  simpa [j] using hc

namespace Paint
variable {R Λ : Type} [Fintype R] [Nonempty R] [Fintype Λ]
  {g a y} {p : Λ → R × Bool ≃ D} {w : Λ → ℝ} {e}
variable (h : g.Paint a y p w e)
include h

theorem score_hi [s.CostLimit] [s.EndpointLaw] :
    g.score a y e.hi = -(g.center D * len e.hi) := by
  obtain ⟨v, hv, rfl⟩ := h
  exact g.score_eq_of_flat a y _ ((hv.profile g.laws).near.mono fun _ hh => hh.rankT)

theorem score_same : g.score a y e.lo = g.score a y e.hi := by
  obtain ⟨v, hv, rfl⟩ := h
  symm
  rw [← sub_eq_zero, ends_hi, ends_lo, score_gap]
  exact (hv.budget g.laws).pay_zero

theorem score_gap_bound {A B} (hA : g.Shows C y A) (hB : g.Shows C y B)
    (ha : e.lo ≤ A) (hb : B ≤ e.hi) (hab : A ≤ B) :
    (g.score a y B - g.score a y A) ^ 2 ≤
      g.d.budget * Fintype.card D * e.mass * (len B - len A) := by
  obtain ⟨u, rfl⟩ := hA; obtain ⟨t, rfl⟩ := hB; obtain ⟨v, hv, rfl⟩ := h
  rw [score_gap, ← g.integral_gap a, Ends.mass, ends_hi, ends_lo, ← g.integral_gap a]
  refine (hv.budget g.laws).pay_sq_le g.laws.centered_L2
    ((g.continuous_samples ..).sub (g.continuous_samples ..)) ?_
  filter_upwards [g.samples_le a y hab, g.samples_le a y ha, g.samples_le a y hb]
    with _ h l r using ⟨sub_nonneg.mpr h, sub_le_sub r l⟩

end Paint

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
