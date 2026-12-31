module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcSpot

/-!
# Tight tape trial along a focusing family
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Border

open Filter MeasureTheory FundamentalCurve
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : WireSys K}
    {T : NNReal → K} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (j : Arc S T Ω) {p : Ω → ℝ → WinRead S}
    {V : K → Type} {N : Type} {X}
    (t : PPTrial V N X) (x : ∀ {Y}, V Y → S.pred Y) (c : N → ℝ)

def rays (w : NNReal) (E : Set Ω) (s : ℝ) : S.pred (X ⊗ₒ T w) :=
  t.read (S := S.toRawPP.pull (tRight (T w)))
    (fun i => j.wCut w (Arc.spot E s) (x i))
    (fun i => j.den w (Arc.spot E (c i)) _)

theorem ray_tendsto
    {I : Type} {l : Filter I} (w : I → NNReal) (E : I → Set Ω) (s : ℝ)
    (hp : ∀ᵐ z ∂μ, (p z 0).Good 0)
    (hc : ∀ i, c i ∈ Set.Icc 0 s)
    (hE : ∀ i, MeasurableSet (E i))
    (hm : ∀ i, 0 < μ.real (E i))
    (hw : ∀ i, μ.real (E i) * s = w i)
    (hs : ∀ i, j.Shows μ (w i) (Arc.spot (E i) s) p)
    (r : ℝ) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z ∈ E i, |(p z s).val t x c - r| ≤ ε) :
    Tendsto (fun i => rk (rays j t x c (w i) (E i) s) / (μ.real (E i)*j.mult)) l (𝓝 r) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  obtain ⟨hint,count⟩ := (hs i).count_eq hp t x c hc (hE i)
  have tight := (Arc.integral_spot μ (hE i) s).trans (hw i)
  rw [Arc.count,(hs i).toReady.trial_full tight,(hs i).den_bot tight,S.rk_bot,sub_zero] at count
  have e : rk (rays j t x c (w i) (E i) s) / j.mult = _ := count
  have hf := (ENNReal.toReal_pos_iff.mp (hm i)).2
  rw [mul_comm,← div_div,e,div_sub' (hm i).ne', abs_div, abs_of_pos (hm i), div_le_iff₀ (hm i)]
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub hint (integrableOn_const hf.ne),
    ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae hf
  filter_upwards [ae_restrict_mem (hE i)] with z hz
  exact hi z hz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Border
