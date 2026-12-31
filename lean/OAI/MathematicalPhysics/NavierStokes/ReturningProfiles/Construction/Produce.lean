module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Annals

/-!
# The standard powers

Discharging the construction step, projecting the separated-parameter
claim to just the exponents needed for the profile results. Sufficiently
divisible dyadic bases.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction

open Analysis.AsymptoticField Filter ReturningProfiles Locking ReturningProfiles

@[expose] public section

/-- A real instance. -/
def Volume [Scale] [Params] [Width] [Calendar] [Almanac] [Markers] [Cinema] [Engine]
    (i : ℕ) (n P Q V : ℝ) : Prop :=
  ∃ d : Day i, n = ratio i ∧ (V^2)⁻¹ = d.g.ν ∧
    d.HasAnnals n P (V^2)⁻¹ ∧ Nonempty (Epic n P Q V (d.roster (V^2)⁻¹))

/-- Family for every large dyadic scale (IV convention: "large" and
"dyadic" internal, including sufficient divisibility). The machines
operate successfully and we have all the physical results, on actual
indices i in an ultrafilter-large set. Also the slot family has the
asymptotic calibration. Here p is used as instance argument. -/
def Dispatch (p : Params) (α : ℝ) (γ : ℕ) : Prop :=
  ∀ [Scale] [DyadicScale],
    ∃ (_ : Width) (_ : Calendar) (_ : Almanac) (_ : Markers) (_ : Cinema) (_ : Engine),
      Ready ∧ Ev i,
        let n := ratio i
        Volume i n (n^α) (n^(100000*α)) (n^γ)

/-- The cascade, locking and its returning profile, Paper V §§8–9.
`V = n^γ` for any sufficiently large integer γ, power bounds
`P = n^α` and `Q = n^(100000α)` with fixed exponent α independent
of γ. See also `Dispatch.standard` below for a projection to
ordinary dyadics (`Release`). -/
def Production : Prop :=
  ∃ (p : Params) (α : ℝ), 1 ≤ α ∧ ∀ᶠ γ : ℕ in atTop,
    100000 * α + 2 ≤ γ ∧ ∃ b, Params.Agree 1000 b p ∧ Dispatch b α γ

/-- Real-instance output with the pointwise certification but
forgetting asymptotic coherence. -/
def Release (p : Params) (n P Q V : ℝ) : Prop :=
  ∃ (_ : Scale) (_ : Width) (_ : Calendar) (_ : Almanac) (_ : Markers)
    (_ : Cinema) (_ : Engine) (i : ℕ), Volume i n P Q V

class Chronicled [Params] [Scale] : Prop where
  good : ∃ (_ : Width) (_ : Calendar) (_ : Almanac) (_ : Markers)
    (_ : Cinema) (_ : Engine), Ready ∧ Ev i, Nonempty (Day i)

theorem record :
    WStep (Ready Launched EventuallyLocked Classic) (: Chronicled) := by
  filter_upwards
  intros
  refine ⟨_, _, inferInstance, inferInstance, _, _, inferInstance, ?_⟩
  filter_upwards [EventuallyLocked.good, Classic.good, Launched.good]
    with i h1 h2 ⟨g, machine, h⟩
  exact ⟨⟨g, machine, h, h2, h1⟩⟩

end

public class LegendTheory : Prop where
  step : WStep (DyadicScale) (: Chronicled)

/-- Keep all parameters through q⁻ fixed; coordinate q can then
range over a tail, completing the choices above q afresh each time. -/
private theorem vary {P : Params → Prop} (h : ∀ᶠ p in separated, P p) (q : ℚ) :
    ∃ p, P p ∧ ∀ᶠ k in atTop, ∃ b, P b ∧ Params.Agree q b p ∧ b.K q = k := by
  obtain ⟨s, f, hs⟩ := eventually_separated.mp h
  obtain ⟨p, hp⟩ := Params.exists_good s f
  refine ⟨p, hs p hp, ?_⟩
  filter_upwards [eventually_gt_atTop (f q (p.cut q) + 2)] with k hk
  let g (a : Params) : Params :=
    ⟨fun r => if r < q then p.coord r else if r = q then k - 2 else a.coord r⟩
  obtain ⟨a, ha⟩ := Params.exists_good s (fun r u => f r ((g u).cut r))
  have he : Params.Agree q (g a) p := fun _ hr => ite_eq_left hr
  have eq : (g a).coord q = k - 2 := by simp [g]
  refine ⟨g a, hs _ ?_, he, by rw [Params.K, eq]; omega⟩
  intro r hr
  rcases lt_trichotomy r q with hq|rfl|hq
  · have he' : Params.Agree r (g a) p := fun _ ht => he _ (ht.trans hq)
    rw [he'.cut_eq, he r hq]
    exact hp r hr
  · rw [he.cut_eq, eq]; omega
  · have he' : Params.Agree r (g a) (g (a.cut r)) := by
      intro t ht
      simp only [g]
      split
      · rfl
      · rw [a.agree_cut r t ht]
    rw [he'.cut_eq, show (g a).coord r = a.coord r by simp [g, hq.not_gt, hq.ne']]
    exact ha r hr

public theorem ratio_dyadic [Scale] [DyadicScale] :
    Ev i, ∃ m : ℕ, 0 < m ∧ ratio i = 2 ^ m := by
  have hn : 0 < HarmonicTransfer.Ex.N := by norm_num [HarmonicTransfer.Ex.N]
  have h := DyadicScale.holds_two_zpow (10^100)
  rw [show ((10^100 : ℚ) : ℝ) = HarmonicTransfer.Ex.N by norm_num [HarmonicTransfer.Ex.N]] at h
  filter_upwards [h, holds_le_scalePower hn 2] with i ⟨z, hz⟩ hi
  have pos := (one_lt_zpow_iff_right₀ (by norm_num)).mp (hz ▸ one_lt_two.trans_le hi)
  exact ⟨z.toNat, by omega, hz.trans (by rw [← zpow_natCast, Int.toNat_of_nonneg pos.le])⟩

/-- We may raise the scale to any positive internal natural power. -/
private theorem multiples {P : ℝ → Prop}
    (h : ∀ [Scale] [DyadicScale], Ev i, P (ratio i)) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, P (2 ^ (m * (k+1))) := by
  obtain ⟨s, d⟩ := DyadicScale.exists_scale
  suffices hi : Ev i, ∀ k : ℕ, P (ratio i ^ (k+1)) by
    obtain ⟨i, hi, m, hm, eq⟩ := (hi.and ratio_dyadic).exists
    exact ⟨m, hm, fun k => by rw [pow_mul, ← eq]; exact hi k⟩
  refine holds_all.mpr fun k => ?_
  let n i := s.n i ^ (k i + 1)
  have le i : s.n i ≤ n i :=
    (pow_one _).symm.trans_le (pow_le_pow_right₀ (one_le_two.trans (s.two i)) (by omega))
  have pow (a : ℝ) i : n i ^ a = scalePower a i ^ (k i + 1) := by
    rw [scalePower, ← Real.rpow_mul_natCast (Scale.pos i).le, mul_comm,
      Real.rpow_natCast_mul (Scale.pos i).le]
  let s' : Scale :=
    ⟨n, fun i => (s.two i).trans (le i), fun m => (s.huge m).mono fun i h => h.trans (le i),
      fun i => (s.integral i).elim fun z hz => ⟨z^(k i + 1), by rw [Nat.cast_pow, hz, pow, scalePower]⟩, 0⟩
  have d' : @DyadicScale s' :=
    ⟨fun q => (d.holds_two_zpow q).mono fun i ⟨z, hz⟩ =>
      ⟨z * ↑(k i + 1 : ℕ), (pow q i).trans (by rw [hz, zpow_mul, zpow_natCast])⟩⟩
  exact (@h s' d').mono fun i hi => by rw [← pow]; exact hi

public theorem Dispatch.standard {p α γ} (h : Dispatch p α γ) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ,
      let n : ℝ := 2 ^ (m * (k+1))
      Release p n (n^α) (n^(100000*α)) (n^γ) := by
  apply multiples (P := fun n => Release p n (n^α) (n^(100000*α)) (n^γ))
  intro sc ds
  obtain ⟨_, _, _, _, _, _, _, h⟩ := @h sc ds
  exact h.mono fun i hi => ⟨_, _, _, _, _, _, _, i, hi⟩

public theorem produce [LegendTheory] [BoxTheory] : Production := by
  obtain ⟨L, _, tell⟩ := BoxTheory.tell
  have ef : Earlier 910 (fun _ => HarmonicTransfer.Ex.N) := fun _ _ _ => rfl
  obtain ⟨p, ⟨-, hle⟩, h⟩ := vary (LegendTheory.step.and ef.eventually_lt_B) 1000
  let α := p.B 910 / HarmonicTransfer.Ex.N
  have npos : 0 < HarmonicTransfer.Ex.N := by norm_num [HarmonicTransfer.Ex.N]
  have hα : 1 ≤ α := (one_le_div npos).mpr hle.le
  refine ⟨p, α, hα, ?_⟩
  have high : Tendsto (fun γ : ℕ => 10^100 * γ) atTop atTop :=
    tendsto_atTop_mono (fun γ => Nat.le_mul_of_pos_left _ (by positivity)) tendsto_id
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100000 * α + 2)),
    high.eventually h] with γ hγ hv
  obtain ⟨b, ⟨hb, -⟩, eq, hk⟩ := hv
  refine ⟨hγ, b, eq, ?_⟩
  intro sc ds
  obtain ⟨_, _, _, _, _, _, ready, days⟩ := hb.good
  refine ⟨_, _, inferInstance, inferInstance, _, _, ready, ?_⟩
  filter_upwards [days, holds_le_scalePower npos 4, holds_le_scalePower npos L] with i hi h4 hL
  have one : 1 ≤ ratio i := le_trans (by norm_num) h4
  have hP : ratio i ≤ ratio i ^ α :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one hα)
  have hQ : (ratio i ^ α)^100000 ≤ ratio i ^ (100000*α) := by
    rw [← Real.rpow_mul_natCast (by linarith only [one])]
    push_cast
    rw [mul_comm]
  have hV : ratio i ^ (100000*α) ≤ ratio i ^ γ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one ((le_add_of_nonneg_right (by norm_num)).trans hγ)
  have fee : ratio i ^ α = scalePower (b.B 910) i := by
    unfold ratio scalePower α
    rw [← Real.rpow_mul (Scale.pos i).le, mul_div_cancel₀ _ npos.ne',
      show b.B 910 = p.B 910 by unfold Params.B Params.K; rw [eq _ (by norm_num)]]
  have visc : ratio i ^ γ = scalePower (b.B 1000) i := by
    unfold ratio scalePower
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Scale.pos i).le,
      show b.B 1000 = HarmonicTransfer.Ex.N * γ by unfold Params.B; rw [hk]; norm_num [HarmonicTransfer.Ex.N]]
  obtain ⟨d⟩ := hi
  have eqν : ((ratio i ^ γ) ^ 2)⁻¹ = d.g.ν := by rw [visc]; exact d.works.cost.ν.symm
  have a : d.HasAnnals (ratio i) (ratio i ^ α) ((ratio i ^ γ) ^ 2)⁻¹ := by
    rw [eqν, fee]; exact d.hasAnnals
  exact ⟨d, rfl, eqν, a, tell _ _ _ _ h4 hP (hL.trans hP) hQ hV a.choose⟩

open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp FastSpace

public theorem sagaTheory [LegendTheory] [BoxTheory] : SagaTheory where
  large C := by
    obtain ⟨_, α, _, h⟩ := produce
    obtain ⟨γ, _, _, _, dispatch⟩ := h.exists
    obtain ⟨m, hm, hk⟩ := dispatch.standard
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
    have hle : C ≤ 2 ^ (m * (k+1)) :=
      hk'.le.trans (pow_le_pow_right₀ one_le_two
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hm)))
    obtain ⟨_, _, _, _, _, _, _, i, d, _, _, _, ⟨epic⟩⟩ := hk k
    obtain ⟨s, hs⟩ := epic.shape
    exact ⟨epic.story.profile, ⟨epic.story.y, epic.story.mem, s, fun g => (hs g).2⟩,
      epic.story.opens, fun y hy => hle.trans (epic.escapes y hy)⟩

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction
