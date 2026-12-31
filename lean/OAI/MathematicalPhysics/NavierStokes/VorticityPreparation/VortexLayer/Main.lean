module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace VorticityPreparation.VortexLayer

open Filter Set Analysis.AsymptoticField

/-! ## Analysis in the scale-separation regime -/

/-- Unwinding works uniformly, on any of our schedules. -/
@[expose] def Unwinds : Prop :=
  ∀ [Scale], ∀ {p : RepresentativeSequence Param}, Scales p →
    ∀ {h : ℕ} {σ : ℝ}, 12 ≤ h → 2 ≤ σ →
    ∀ {Pout : RepresentativeSequence ℝ}, (Ev i, 0 < Pout i) → (1 : RepresentativeSequence ℝ) ≺ Pout →
      Ev i, ∀ s : Schedule, s.Good (p i) → Prepares (p i) h σ (Pout i) s

section assembly

variable [PhysicalRegularity] [BridgeAPI] [ComparisonAPI] [EndpointAPI]

/-- Put together estimates on a line. We can spend K on the moment
and physical estimates, but need arbitrarily small powers as allowances
in Readings so that we can upgrade to the final output estimates within
cost K. -/
private theorem oneFamily [Scale] {l : RepresentativeSequence Line}
    {h : ℕ} {σ : ℝ} {Λ : RepresentativeSequence Carriers}
    {silent : RepresentativeSequence (R2 → Prop)} {Kp K : RepresentativeSequence ℝ}
    (good : GoodSeq l h σ)
    (hKp : Kp ≼ 1)
    (prep : Ev i, (l i).Prepared h (Λ i) (silent i) (Kp i))
    (ε : ℝ) (he : 0 < ε)
    (pos : Ev i, 0 < K i) (big : (1 : RepresentativeSequence ℝ) ≺ K) :
    Ev i, (l i).Success h (scalePower ε i) (K i) (Λ i) (silent i) := by
  -- Solve physical equations, with depth bounds and crude estimates on
  -- derivatives and secants. The solutions have graph longitude charts.
  obtain ⟨Kr, hKr, regular⟩ := PhysicalRegularity.regular good

  -- Propagate horizontal localization and reduce comparison to far velocities.
  obtain ⟨Kb, hKb, resolved, transfer⟩ :=
    BridgeAPI.propagate good hKp prep hKr regular

  -- Close the comparison nonlocally.
  have both := ComparisonAPI.compare good regular hKb resolved transfer pos big
  have close := both.mono (fun _ hb => hb.1)

  -- Read the estimates on actual outputs through first variation.
  have final := EndpointAPI.readings good regular hKb resolved close ε he
  have slopes := EndpointAPI.gives_slopes good hKr regular

  -- Absorb the soft cost of the physical estimates too.
  filter_upwards [pos, regular, both, final, slopes, (hKr.trans_smaller big).lt]
    with i hi hr hb hf hs hk
  rw [Real.norm_eq_abs, abs_of_pos hi] at hk
  exact ⟨hr.mono ((le_abs_self _).trans hk.le), hb.2, hf, hs⟩

variable [LaunchAPI]

/-- First stage uniformly. -/
theorem strong [Scale] {p : RepresentativeSequence Param} (hp : Scales p)
    {h : ℕ} {σ : ℝ} (hh : 12 ≤ h) (hσ : 2 ≤ σ)
    (ε : ℝ) (he : 0 < ε)
    {K : RepresentativeSequence ℝ} (pos : Ev i, 0 < K i) (big : (1 : RepresentativeSequence ℝ) ≺ K) :
    Ev i, ∀ s : Schedule, s.Good (p i) → Strong (p i) h σ (scalePower ε i) (K i) s := by
  obtain ⟨Kp, hKp, launch⟩ := LaunchAPI.rule hp h hh σ hσ
  have works : Ev i, ∀ (s : Schedule) (Λ : Carriers) (r : Rule) (q : Request),
      (r.line (p i) s Λ q).OK h σ (Kp i) →
      (r.line (p i) s Λ q).Prepared h Λ (q.silent Λ) (Kp i) →
      (r.line (p i) s Λ q).Success h (scalePower ε i) (K i) Λ (q.silent Λ) := by
    nonstandard
    intro s Λ r q ok prep
    have good : GoodSeq (fun i => (r i).line (p i) (s i) (Λ i) (q i)) h σ :=
      ⟨hh, hσ, hp, Kp, hKp, ok⟩
    exact oneFamily good hKp prep ε he pos big

  filter_upwards [launch, works] with i starts succeeds
  intro s hs Λ hΛ
  obtain ⟨r, init, prep⟩ := starts s hs Λ hΛ
  exact ⟨r, init, fun q hq => succeeds s Λ r q (prep q hq).1 (prep q hq).2⟩

theorem unwinds [FinishAPI] : Unwinds := by
  intro _ p hp h σ hh hσ K pos big
  -- We have the readings for any positive exponent. Thus we have
  -- them for some sub-power loss (uniformly).
  obtain ⟨M, hM, right⟩ := exists_slack
    (fun i m => ∀ s : Schedule, s.Good (p i) → Strong (p i) h σ m (K i) s)
    (fun ε he => strong hp hh hσ ε he pos big)

  -- This admits the upgrade. Conclude for measurable inputs.
  filter_upwards [right, EndpointAPI.upgrade hp h hM pos big] with i ready up
  exact fun s hs => FinishAPI.finish hs up (ready s hs)

end assembly

/-!
## Fixing ordinary powers

`unwinds_fixed` replaces the asymptotic scales by a finite system
of inequalities. If no finite separation works we build a sequence
contradicting `Unwinds`. We have room between the powers, in particular
between P and R_f where the auxiliary scale has to fit, so that any
such finite separation can be imposed in the end.
-/

/-- A finite separation criterion: to budget a parameter, it's enough to have
these inequalities with a sufficiently small **fixed** positive exponent. -/
private structure Room (p : Param) (j : ℕ) (Pout : ℝ) (M ε : ℝ) : Prop where
  large : M ≤ p.G
  bot : p.G ≤ j
  top : (j : ℝ) ≤ Pout
  logV : Real.log p.V ≤ p.G ^ ε
  g : p.G ≤ p.κ ^ ε
  budget : p.P ≤ (j : ℝ) ^ ε
  scale : (j : ℝ) ≤ p.Rf ^ ε
  depth : p.Rf ≤ p.S ^ ε
  amplitude : p.A ≤ p.S ^ ε

/-- Bad-sequence diagonalization. -/
private theorem unwinds_fixed (H : Unwinds) {h : ℕ} {σ : ℝ} (hh : 12 ≤ h) (hσ : 2 ≤ σ) :
    ∃ M ε : ℝ, 0 < ε ∧
      ∀ p j Pout, Room p j Pout M ε →
        ∀ s : Schedule, s.Good p → Prepares p h σ Pout s := by
  by_contra! hbad
  let ε := fun i : ℕ => 1 / (i + 1 : ℝ)
  choose p j Pout room s hs bad using
    fun i : ℕ => hbad i (ε i) (by unfold ε; positivity)
  have small {c : ℝ} (hc : 0 < c) : Ev i, ε i ≤ c :=
    Nat.hyperfilter_le_atTop <|
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hc)
  have absorb {x y : RepresentativeSequence ℝ} {c : ℝ} (h : ∀ i, x i ≤ y i ^ ε i)
      (hy : ∀ i, 2 ≤ y i) (hc : 0 < c) : Ev i, x i ≤ y i ^ c :=
    (small hc).mono fun i hi =>
      (h i).trans (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (hy i)) hi)

  have huge (a : ℝ) : Ev i, a ≤ (p i).G :=
    Nat.hyperfilter_le_atTop <|
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)).mono fun i hi =>
      hi.trans (room i).large
  have two i := (p i).two_G.trans (room i).bot
  let := Scale.ofNat j (fun i => by exact_mod_cast two i)
    (fun m => (huge m).mono fun i hi => Nat.cast_le.mp (hi.trans (room i).bot))

  have sc : Scales p := {
    huge_G := huge
    logV_G _ := absorb (fun i => (room i).logV) (fun i => (p i).two_G)
    G_κ _ := absorb (fun i => (room i).g) (fun i => (p i).two_κ)
    P := by
      intro a ha
      have hle : Ev i, (p i).P ≤ (j i : ℝ) ^ a :=
        absorb (fun i => (room i).budget) two ha
      filter_upwards [hle] with i hi
      simpa only [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs, abs_of_pos (p i).P_pos]
    n_Rf _ := absorb (fun i => (room i).scale) (fun i => (p i).two_Rf)
    Rf_S _ := absorb (fun i => (room i).depth) (fun i => (p i).two_S)
    A_S _ := absorb (fun i => (room i).amplitude) (fun i => (p i).two_S) }
  have pos i : 0 < Pout i := (Scale.pos i).trans_le (room i).top
  have big : (1 : RepresentativeSequence ℝ) ≺ Pout := by
    rw [← scalePower_zero]
    refine (smaller_scalePower zero_lt_one).trans_growth (Growth.of_le <| holds_of_all ?_)
    intro i
    rw [Real.norm_eq_abs, abs_scalePower, scalePower_one, abs_of_pos (pos i)]
    exact (room i).top
  obtain ⟨i, ok⟩ := (H sc hh hσ (holds_of_all pos) big).exists
  exact bad i (ok (s i) (hs i))

private lemma prefactor {g ε K : ℝ} (hg : 0 < g) (hε : 0 < ε) (hK : 0 < K) :
    ∀ᶠ n : ℝ in atTop, Real.log (n ^ K) ≤ (n ^ g)^ε := by
  filter_upwards [eventually_gt_atTop 0,
    (isLittleO_log_rpow_atTop (mul_pos hg hε)).bound (inv_pos.mpr hK)] with n hn h
  rw [Real.log_rpow hn, ← Real.rpow_mul hn.le, ← le_inv_mul_iff₀ hK]
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] using (le_abs_self _).trans h

private lemma ceil_cost {n B : ℝ} (hn : 0 ≤ n) (h : 2 ≤ n ^ (B/2)) :
    (⌈n ^ (B/2)⌉₊ : ℝ) ≤ n ^ B := by
  calc
    _ ≤ n ^ (B/2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (n ^ (B/2)) ^ 2 := by nlinarith only [h]
    _ = n ^ B := by rw [← Real.rpow_mul_natCast hn]; push_cast; rw [div_mul_cancel₀]; norm_num

theorem finalize [ScheduleAPI] (H : Unwinds) : VortexLayerTheorem := by
  intro h hh σ hσ g hg
  obtain ⟨M, ε, hε, ok⟩ := unwinds_fixed H hh hσ

  -- Separate the powers.
  have grow (u : ℝ → ℝ) (hu : Tendsto u atTop atTop) (x : ℝ) :
      ∀ᶠ r in atTop, x ≤ u r ∧ x ≤ u r * ε :=
    (hu.eventually (eventually_ge_atTop x)).and
      ((hu.atTop_mul_const hε).eventually (eventually_ge_atTop x))
  have halves := grow (fun x => x/2) (tendsto_id.atTop_div_const zero_lt_two)
  filter_upwards [halves g] with k hk
  intro b hb
  filter_upwards [halves b] with B hB
  have gb : g ≤ b := by linarith only [hg, hk.1, hb]
  have bB : b ≤ B := by linarith only [hg, gb, hB.1]
  filter_upwards [grow _ tendsto_id B] with f hf
  intro A hA δ hδ hδ'
  have rises : Tendsto (fun K => K * δ) atTop atTop := tendsto_id.atTop_mul_const hδ
  filter_upwards [grow _ rises f, grow _ rises (A/2), rises.eventually (eventually_gt_atTop f),
    eventually_gt_atTop g] with K hK hKA hK' gK
  intro m

  -- Take n large last, meeting even the schedule construction requests.
  have grows := tendsto_rpow_atTop hg
  filter_upwards [grows.eventually (exists_schedule (K/g) m),
    prefactor hg hε (hg.trans gK), eventually_gt_atTop 1,
    grows.eventually (eventually_ge_atTop 2), grows.eventually (eventually_ge_atTop M)]
    with n hs hlog hn hG hM
  intro κ hκ

  have hpwr {x y : ℝ} : x ≤ y → n ^ x ≤ n ^ y :=
    Real.rpow_le_rpow_of_exponent_le hn.le
  have n0 := zero_lt_one.trans hn
  have hV := hG.trans (hpwr gK.le)
  let p : Param := {
    G := n ^ g
    κ := κ
    P := n ^ b
    Rf := n ^ f
    A := n ^ (A/2)
    V := n ^ K
    S := n ^ (K * δ)
    two_G := hG
    G_κ := (hpwr hk.1).trans hκ.1
    κ_P := hκ.2.trans (hpwr hb)
    P_Rf := hpwr (bB.trans hf.1)
    one_A := Real.one_le_rpow hn.le (half_pos hA).le
    Rf_S := Real.rpow_lt_rpow_of_exponent_lt hn hK'
    two_V := hV
    S_Vpow := (Real.rpow_mul n0.le K δ).trans_le
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hV) hδ') }

  have sep {x y : ℝ} (h : x ≤ y * ε) : n ^ x ≤ (n ^ y)^ε :=
    (hpwr h).trans_eq (Real.rpow_mul n0.le _ _)
  have j1 := hpwr (gb.trans hB.1)
  have j2 := ceil_cost n0.le (hG.trans j1)
  have room : Room p ⌈n ^ (B/2)⌉₊ (n ^ B) M ε := {
    large := hM
    bot := j1.trans (Nat.le_ceil _)
    top := j2
    logV := hlog
    g := (sep hk.2).trans (Real.rpow_le_rpow (by positivity) hκ.1 hε.le)
    budget := (sep hB.2).trans (Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hε.le)
    scale := j2.trans (sep hf.2)
    depth := sep hK.2
    amplitude := sep hKA.2 }

  have hv : n ^ K = (n ^ g)^(K/g) := by rw [← Real.rpow_mul n0.le, mul_div_cancel₀ _ hg.ne']
  obtain ⟨s, hs, good, harm⟩ := hs p rfl hv.le
  exact ⟨p, rfl, rfl, rfl, rfl, rfl, rfl, Real.rpow_mul n0.le _ _,
    s, hs, harm, ok _ _ _ room s good⟩

theorem vortexLayerProof
    [ScheduleAPI] [LaunchAPI] [PhysicalRegularity] [BridgeAPI] [ComparisonAPI]
    [EndpointAPI] [FinishAPI] : VortexLayerTheorem :=
  finalize unwinds

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
