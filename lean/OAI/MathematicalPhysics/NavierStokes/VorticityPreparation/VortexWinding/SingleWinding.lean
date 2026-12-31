module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Flux.AdaptedFrameEstimates
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.AsymptoticField.SlackFactors
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding

open Set Filter
open scoped Pointwise FastVector

namespace Single

variable {w : Single} {C : ℝ}

section Chart

/-! ## Adapted chart

Transverse insertions are transported affinely. For each horizontal coordinate
estimate jets inductively, allowing a loss proportional to the degree
raised to the number of *remaining* steps. This handles the linear term,
while the offsets do not accumulate thanks to extra contraction by b. Each
offset is evaluated at a longitude slope ≤1.
-/

private theorem projJet {k : ℕ} {r : ℝ} (hr : 0 ≤ r) (a : Fin 3) :
    JetBoundAt k 2 r (fun v : R3 => v a) 0 r := by
  simpa [hr] using (JetBoundAt.id (k := k) (σ := 2) (x := (0 : R3)) (r := r)).coord a

/-- Scalar damped recurrence for either horizontal coordinate. -/
private theorem damp {k j : ℕ} (hC : 1 ≤ C)
    (a : Fin 3) (u g : ℕ → R3 → ℝ)
    {b d p : ℝ} (hb : 100 ≤ b) (hd : 1 ≤ d) (hp : |p| ≤ 1)
    (init : ∀ v, u 0 v = p + d ^ j * v a)
    (step : ∀ i v, u (i + 1) v = (b * d)⁻¹ * u i v + g i v)
    (hg : ∀ i < j, JetBoundAt k 2 C⁻¹ (g i) 0 C) :
    JetBoundAt k 2 C⁻¹ (u j) 0 (3 * C) := by
  suffices ∀ i ≤ j, JetBoundAt k 2 C⁻¹ (u i) 0 (3 * C * d ^ (j - i)) by
    simpa using this j le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [funext init, Nat.sub_zero]
    refine ((JetBoundAt.const p).add
      ((projJet (r := C⁻¹) (by pay [hC]) a).const_smul (d ^ j))).weaken ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (by pay [hd]) _)]
    pay [hp, abs_nonneg p, hC, one_le_pow₀ hd (n := j)]
  | succ i ih =>
    rw [funext (step i)]
    refine (((ih (Nat.le_of_succ_le hi)).const_smul (b * d)⁻¹).add (hg i hi)).weaken ?_
    rw [Real.norm_of_nonneg (by pay [hb, hd]), show j - i = j - (i + 1) + 1 by omega, pow_succ]
    pay [hb, hd, hC, one_le_pow₀ hd (n := j - (i + 1))]

/-- Adapted jet on the covering space, after shifting the final point to
a compact cell. -/
private theorem turnJet {k j : ℕ} (h : w.Base) (hC : 1 ≤ C)
    (jc : ∀ z, JetBoundAt k 2 C⁻¹ w.c z C)
    {p : R3} (hp : p ∈ ctube 1 1) (l : ℤ) (hl : w.turns j p + period l ∈ cell 1 1) :
    JetBoundAt k 2 C⁻¹ (fun v => w.turns j (p + w.axes j v) + period l) 0 (9 * C) := by
  have hc : 0 ≤ C⁻¹ := inv_nonneg.mpr (zero_le_one.trans hC)
  let u i v := w.turns i (p + w.axes j v)
  let s i := w.m ^ i * (w.Z j)⁻¹
  have longitude i v : u i v 2 = (w.turns i p) 2 + s i • v 2 := by
    simp [u, s, turns_thd, mul_add, mul_assoc]
  let g i v := w.c (u i v 2)
  have jg (i) (hi : i < j) : JetBoundAt k 2 C⁻¹ (g i) 0 C := by
    have hs : ‖s i‖ ≤ 1 := by
      have := h.m_pos
      unfold s Z
      rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
      exact div_le_one_of_le₀ (pow_le_pow_right₀ h.m_one hi.le) (by positivity)
    simp only [g, longitude]
    exact (jc _).shift.comp (((projJet hc 2).const_smul (s i)).weaken
      (mul_le_of_le_one_left hc hs))
  rw [show 9 * C = 3 * (3 * C) by ring]
  change JetBoundAt _ _ _ (fun v => u j v + period l) _ _
  apply JetBoundAt.of_coord_three
  intro a
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, period_fst, add_zero]
    exact damp hC 0 (fun i v => u i v 0) (fun i v => g i v 0)
      h.b_ge h.d_one hp.1 (fun _ => rfl)
      (by intros; simp [g, u, turns_succ, turn_fst, X])
      (fun i hi => (jg i hi).coord 0)
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, period_snd, add_zero]
    exact damp hC 1 (fun i v => u i v 1) (fun i v => g i v 1)
      h.b_ge h.e_one hp.2 (fun _ => rfl)
      (by intros; simp [g, u, turns_succ, turn_snd, Y])
      (fun i hi => (jg i hi).coord 1)
  · let z := (w.turns j p + period l) 2
    have hz : ‖z‖ ≤ 1 := by
      rw [Real.norm_of_nonneg hl.2.2.1]
      exact hl.2.2.2
    have hs : s j = 1 := mul_inv_cancel₀ (pow_pos h.m_pos j).ne'
    have e (v) : (u j v + period l) 2 = z + v 2 := by
      simpa [longitude, hs, z] using add_right_comm (w.turns j p 2) (v 2) (period l 2)
    change JetBoundAt _ _ _ (fun v => (u j v + period l) 2) _ _
    simp only [e]
    exact ((JetBoundAt.const z).add (projJet hc 2)).weaken (by
      linarith only [hz, inv_le_one_of_one_le₀ hC, hC])

private theorem chartBudget (h : w.Base) (hc : LocallyGevrey w.c) :
    ∀ᶠ B : ℝ in atTop, (∀ k z, JetBoundAt k 2 B⁻¹ w.c z B) ∧
      (∀ k j, ∀ p ∈ ctube 1 1, JetBoundAt k 2 B⁻¹
        (fun v => w.chart j (p + w.axes j v)) 0 (B * w.L ^ j)) := by
  have cc : GevreyOn volumeCoordinates (cell 1 1) :=
    (volumeCoordinates_chart (a := 2) Real.two_le_pi).gev.mono
      (cell_subset_tube (by norm_num) (by norm_num))
  obtain ⟨C, h1, js, jl⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((cc.eventually_jetOn isCompact_cell).and (hc.jetNorm_periodic h.periodic))).exists
  simp only [one_div] at jl
  have hC : 0 < C := one_pos.trans_le h1
  filter_upwards [eventually_ge_atTop (9 * C ^ 3)] with B hi
  have hb : C ≤ B := by pay [h1, hi]
  have hb' : 0 < B := hC.trans_le hb
  refine ⟨fun k z => ((jl k z).shrink (inv_anti₀ hC hb)).weaken hb,
    fun k j p hp => ?_⟩
  obtain ⟨l, hl⟩ := exists_add_period_mem_cell' (h.turns_mem j hp)
  have u := turnJet h h1 (jl k) hp l hl
  let f v := w.turns j (p + w.axes j v) + period l
  have jv : JetBoundAt k 2 B⁻¹ (fun v => volumeCoordinates (f v)) 0 C := by
    apply (js k (f 0) (by simpa [f] using hl)).comp' (f := f) u.smooth
    exact (u.taper (by positivity) (inv_anti₀ hC hb)).trans (by pay [hi, h1])
  simp only [f, volumeCoordinates_add_period] at jv
  refine ((jv.weaken hb).const_smul (w.L ^ j)).weaken ?_
  rw [Real.norm_of_nonneg (pow_nonneg h.L_pos.le j), mul_comm]

end Chart

section Fixed

/-! ## Fixed-model costs -/

private def Model (A K B : ℝ) (d e : ℕ) : Prop :=
  ∃ w : Single, w.d = d ∧ w.e = e ∧
    (∀ z, ‖deriv w.c z‖ ≤ A * w.m) ∧
    (∀ J P, B * K ^ J ≤ P → w.Law J P)

private def Models (A K : ℝ) : Prop :=
  ∀ d e : ℕ, 2 ≤ d → e ≤ d → Odd d → Odd e → ∀ᶠ B in atTop, Model A K B d e

open Flux

/-- One fixed model suffices for every length. Note `K` in the
exponent only needs to dominate costs independent of the degrees. -/
private theorem model {b A L K : ℝ} {d e : ℕ} {c f S}
    (hd : 2 ≤ d) (le : e ≤ d) (hx : 10 ≤ L) (he : L ^ 3 = b ^ 2)
    (vol : SingleVol b A d e c f) (hm : BodyMove disk L f S)
    (hb : b ≤ K) (hL : L ≤ K) (hr : tariff (diskCost b A) ≤ K) :
    ∀ᶠ B in atTop, Model A K B d e := by
  let R := tariff (diskCost b A)
  have hR : 1 ≤ R := one_le_tariff (diskCost_ge ..)
  obtain ⟨rank, l, r, rates, pair, top, room⟩ := disk_rates vol.toSingleRaw hx he le hm
  obtain ⟨C, hC, estimates⟩ := rates.estimates
  let w : Single := ⟨d, e, b, L, c, S, accum S L l, accum S L r⟩
  have h : w.Base := {
    e_pos := vol.e_pos
    d_ge := hd
    e_le := le
    b_ge := vol.b_ge
    L_ge := hx
    scale := he
    periodic := vol.periodic
    c_small := vol.bound
    turn_endpoint := fun p hp =>
      (hm.endpoint.self_of_nhdsSet _ (volumeCoordinates_mem_disk hp)).trans
        (congrArg (L • ·) (vol.toSingleRaw.wind_eq hp)) }
  obtain ⟨U, hcpt, -, supp⟩ := hm.supp
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop w.m,
    hm.move.eventually_bounded hm.gev ⟨U, hcpt, supp⟩, chartBudget h vol.gev_c]
    with B hBC hBm bm chart
  refine ⟨w, rfl, rfl, fun z => ?_, fun J P hp => ?_⟩
  · rw [m, ← mul_assoc]
    exact vol.slope z
  have hB := hC.trans hBC
  have bpos := one_pos.trans_le hB
  have hK := h.b_one.trans hb
  have hpB : B ≤ P := (le_mul_of_one_le_right bpos.le (one_le_pow₀ hK)).trans hp
  have hpK : K ^ J ≤ P := (le_mul_of_one_le_left
    (pow_nonneg (zero_le_one.trans hK) _) hB).trans hp
  have step {X Y : ℝ} {j : ℕ} (hx : X ≤ B) (hy : 1 ≤ Y) (hy' : Y ≤ K)
      (hj : j ≤ J) : X * Y ^ j ≤ P :=
    (mul_le_mul hx ((pow_le_pow_right₀ hy hj).trans
      (pow_le_pow_left₀ (zero_le_one.trans hy) hy' J))
      (zero_le_one.trans (one_le_pow₀ hy)) bpos.le).trans hp
  have Lstep j (hj : j ≤ J) : B * w.L ^ j ≤ P := step le_rfl h.L_one hL hj
  have warp j (hj : j ≤ J) : C * R ^ j ≤ P := step hBC hR hr hj
  refine { h with
    one_le := hB.trans hpB
    J_le := ?_
    m_le := hBm.trans hpB
    pow_b_le := (pow_le_pow_left₀ h.b_pos.le hb _).trans hpK
    pow_L_le := (pow_le_pow_left₀ h.L_pos.le hL _).trans hpK
    c_jet := fun k z => ((chart.1 k z).shrink (inv_anti₀ bpos hpB)).weaken hpB
    move := fun _ => hm.move.dilate _
    bound := ?_
    supp := ?_
    chart_jet := fun k j hj p hm =>
      ((chart.2 k j p hm).shrink (inv_anti₀ bpos hpB)).weaken (Lstep j hj)
    flux_zero := fun x => @accum_zero S L l x
    flux_lo := fun _ _ =>
      (mul_le_mul_of_nonneg_left (pair _).1 (accum_pos rates.fore).le).trans_eq accum_succ.symm
    flux_hi := fun _ _ => accum_succ.trans_le
      (mul_le_mul_of_nonneg_left (pair _).2.1 (accum_pos rates.fore).le)
    active := fun j _ hp => rates.accum_top
      (room _ (volumeCoordinates_mem_room hp)) (fun _ hx => (top _ hx).1) j
    paired := fun j x => (accum_paired (fun x => (pair x).2.2) j x).trans (mul_pow ..)
    warp := fun j hj t x => (estimates.warp j t x).mono (warp j hj)
    cone := ?_ }
  · have h2 : 2 ≤ K := (by norm_num : (2 : ℝ) ≤ 100).trans (h.b_ge.trans hb)
    refine le_trans ?_ ((pow_le_pow_left₀ (by norm_num) h2 J).trans hpK)
    exact_mod_cast Nat.lt_two_pow_self.le
  · intro j hj
    have q := pow_pos h.L_pos j
    have q1 := one_le_pow₀ h.L_one (n := j)
    refine (bm.1.dilate q1 q.ne' (abs_of_pos q).le ?_).mono (Lstep j hj)
    rw [abs_inv, abs_of_pos q]
    exact (inv_le_one_of_one_le₀ q1).trans q1
  · intro j _
    have m := hm.supp_ball (R := 4) h.L_pos fun _ hx =>
      (norm_lt_two_of_mem_disk hx).le.trans (by norm_num)
    rw [pow_succ, mul_left_comm]
    exact m.ball_of_closedBall.dilate_ball (pow_pos h.L_pos _)
  · intro j hj t x p hp
    have hy := room _ (volumeCoordinates_mem_room hp)
    refine (estimates.cone j t x _ hy (fun i => ?_)).mono (accum_pos rates.fore).le (warp j hj)
    rw [(top _ (rates.rank_stay hy i)).2]
    exact (pair _).1

private theorem models :
    ∃ A ≥ 1, ∃ K ≥ 3, Models A K := by
  obtain ⟨A, hA, hs⟩ := exists_single_vol
  obtain ⟨b, L, -, hx, he, hv, -⟩ := exists_scale_pair hs
  let K := max (max b L) (tariff (diskCost b A))
  have kl : L ≤ K := le_max_of_le_left (le_max_right ..)
  refine ⟨A, hA, K, (by norm_num : (3 : ℝ) ≤ 10).trans (hx.trans kl), ?_⟩
  intro d e hd le od oe
  obtain ⟨c, f, vol⟩ := hv d e od oe
  obtain ⟨M, hm⟩ := vol.exists_move hx he
  exact model hd le hx he vol hm (le_max_of_le_left (le_max_left ..)) kl (le_max_right ..)

end Fixed

section Round

/-! ## Matching rates -/

private theorem oddScale (J d : ℕ) (hJ : 0 < J) (hd : Odd d) (x : ℝ)
    (hx : 1 ≤ x) (hdx : x ≤ (d : ℝ) ^ J) :
    ∃ e ≤ d, Odd e ∧ (e : ℝ) ^ J ∈ Icc x (3 ^ J * x) := by
  obtain ⟨j, l, h⟩ := exists_nat_pow_near hx
    (one_lt_pow₀ (by norm_num : (1 : ℝ) < 3) hJ.ne')
  rw [pow_right_comm] at h
  have top : ((3 : ℝ) ^ (j + 1)) ^ J ≤ 3 ^ J * x := by
    rw [pow_right_comm, pow_succ']
    gcongr
  rcases le_total d (3 ^ (j + 1)) with hd' | hd'
  · refine ⟨_, le_rfl, hd, hdx, le_trans ?_ top⟩
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd') _
  · refine ⟨_, hd', (by decide : Odd (3 : ℕ)).pow, ?_⟩
    push_cast
    exact ⟨h.le, top⟩

/-- Choose the depth to meet the first request, then choose the secondary factor.
Inflate the second request proportionally to the excess on the first, so as to
preserve any power aspect bound (in particular exact isotropy). -/
private theorem fitBudget {A K B D E P : ℝ} {d : ℕ}
    (hK : 3 ≤ K) (hd : 2 ≤ d) (od : Odd d) (hB : (d : ℝ) ≤ B)
    (hw : ∀ e ≤ d, Odd e → Model A K B d e)
    (hE : 1 ≤ E) (hD : E ≤ D)
    (hp : ∀ j : ℕ, (d : ℝ) ^ j ≤ D → B * K ^ (j + 1) ≤ P) :
    ∃ (w : Single) (J : ℕ), w.FitSharp J P D E A := by
  have Ep := one_pos.trans_le hE
  have Dp := Ep.trans_le hD
  have dr : (1 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near (hE.trans hD) dr
  let J := j + 1
  have Jp : 0 < J := Nat.succ_pos _
  let F := (d : ℝ) ^ J / D
  have F1 : 1 ≤ F := (one_le_div Dp).mpr hi.le
  have Fp : 0 < F := one_pos.trans_le F1
  have FD : F * D = (d : ℝ) ^ J := div_mul_cancel₀ _ Dp.ne'
  have Fd : F ≤ (d : ℝ) := (div_le_iff₀ Dp).mpr <| by
    rw [show J = j + 1 from rfl, pow_succ']
    gcongr
  have FE := le_mul_of_one_le_left Ep.le F1
  obtain ⟨e, le, oe, el, eh⟩ := oddScale J d Jp od (F * E) (hE.trans FE)
    ((mul_le_mul_of_nonneg_left hD Fp.le).trans FD.le)
  obtain ⟨w, wd, we, slope, law⟩ := hw e le oe
  have pb := hp j lo
  have p3 : 3 ^ J * F ≤ P := le_trans (by
    rw [mul_comm]
    exact mul_le_mul (Fd.trans hB) (pow_le_pow_left₀ (by norm_num) hK J)
      (by positivity) ((by positivity : (0 : ℝ) ≤ d).trans hB)) pb
  have aspect (k : ℕ) (hk : 0 < k) (asp : D ≤ E ^ k) : w.d ≤ w.e ^ k := by
    rw [wd, we]
    have Fc : F ≤ F ^ k := le_self_pow₀ F1 hk.ne'
    have a : (d : ℝ) ^ J ≤ ((e : ℝ) ^ k) ^ J := calc
      _ = F * D := FD.symm
      _ ≤ F ^ k * E ^ k := mul_le_mul Fc asp Dp.le (by positivity)
      _ = (F * E) ^ k := (mul_pow ..).symm
      _ ≤ ((e : ℝ) ^ J) ^ k := pow_le_pow_left₀ (by positivity) el k
      _ = _ := pow_right_comm ..
    exact_mod_cast le_of_pow_le_pow_left₀ Jp.ne' (by positivity) a
  refine ⟨w, J, ⟨law J P pb, Jp, ?_, ?_, aspect⟩, slope⟩
  · rw [wd]
    refine ⟨hi.le, FD.ge.trans (mul_le_mul_of_nonneg_right ?_ Dp.le)⟩
    exact (le_mul_of_one_le_left Fp.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans p3
  · rw [we]
    rw [← mul_assoc] at eh
    exact ⟨FE.trans el, eh.trans (mul_le_mul_of_nonneg_right p3 Ep.le)⟩

end Round

open Analysis.AsymptoticField

/-- Work first to any positive loss ε. Choose d fixed, sufficiently large
relative to the fixed exponential cost. Then any fixed-model overhead,
even depending on d, is harmless. -/
private theorem at_loss [Scale] {A K : ℝ} (hK : 3 ≤ K) (modelsK : Models A K)
    {D E : RepresentativeSequence ℝ} (hE : Ev i, 1 ≤ E i) (hD : Ev i, E i ≤ D i)
    (hp : PolyGrowth D) (ε : ℝ) (hε : 0 < ε) :
    Ev i, ∃ (w : Single) (J : ℕ), w.FitSharp J (scalePower ε i) (D i) (E i) A := by
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp hp
  obtain ⟨n, hn⟩ := exists_lt_nsmul (half_pos hε) (max a 0)
  rw [nsmul_eq_mul, mul_comm] at hn
  have pn : n ≠ 0 := by
    rintro rfl
    simpa using lt_of_le_of_lt (le_max_right ..) hn
  obtain ⟨d, od, hd, kd⟩ := (Nat.frequently_odd.and_eventually ((eventually_ge_atTop 2).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (K ^ n))))).exists
  have allModels : ∀ᶠ B in atTop, ∀ e ≤ d, Odd e → Model A K B d e := by
    refine (eventually_all_finite (finite_Iic d)).mpr (fun e le => ?_)
    by_cases oe : Odd e
    · exact (modelsK d e hd le od oe).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ o => (oe o).elim
  obtain ⟨B, hB, h⟩ := ((eventually_ge_atTop (d : ℝ)).and allModels).exists
  filter_upwards [hE, hD, ha, holds_le_scalePower (half_pos hε) (B * K)] with i he hde hda hc
  apply fitBudget hK hd od hB h he hde
  intro j hj
  have k0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 3).trans hK
  have jm : K ^ j ≤ scalePower (ε / 2) i := by
    apply le_of_pow_le_pow_left₀ pn (scalePower_pos _ _).le
    calc
      _ = (K ^ n) ^ j := pow_right_comm ..
      _ ≤ (d : ℝ) ^ j := pow_le_pow_left₀ (pow_nonneg k0 _) kd _
      _ ≤ scalePower a i := hj.trans ((le_abs_self _).trans hda)
      _ ≤ scalePower (ε / 2 * n) i := scalePower_mono ((le_max_left ..).trans hn.le) i
      _ = _ := by rw [scalePower_mul_natCast, Pi.pow_apply]
  rw [pow_succ', ← mul_assoc]
  exact (mul_le_mul hc jm (pow_nonneg k0 _) (scalePower_pos _ _).le).trans_eq (by
    rw [← scalePower_add_apply, add_halves])

end Single

open Analysis.AsymptoticField

theorem exists_coil_sharp : ∃ C ≥ 1, ∀ [Scale]
    (D E : RepresentativeSequence ℝ), (Ev i, 1 ≤ E i) → (Ev i, E i ≤ D i) →
    PolyGrowth D →
    ∃ (w : RepresentativeSequence Single) (J : RepresentativeSequence ℕ)
      (P : RepresentativeSequence ℝ), P ≼ 1 ∧
      Ev i, (w i).FitSharp (J i) (P i) (D i) (E i) C := by
  obtain ⟨A, hA, K, hK, models⟩ := Single.models
  refine ⟨A, hA, ?_⟩
  intro _ D E hE hD hp
  obtain ⟨P, slack, h⟩ := exists_slack
    (fun i p => ∃ (w : Single) (J : ℕ), w.FitSharp J p (D i) (E i) A)
    (Single.at_loss hK models hE hD hp)
  obtain ⟨w, hw⟩ := holds_exists.mp h
  obtain ⟨J, hJ⟩ := holds_exists.mp hw
  exact ⟨w, J, P, slack.growth, hJ⟩

theorem exists_coil [Scale] (D E : RepresentativeSequence ℝ)
    (hE : Ev i, 1 ≤ E i) (hD : Ev i, E i ≤ D i)
    (hp : PolyGrowth D) :
    ∃ (w : RepresentativeSequence Single) (J : RepresentativeSequence ℕ)
      (P : RepresentativeSequence ℝ), P ≼ 1 ∧
      Ev i, (w i).Fit (J i) (P i) (D i) (E i) := by
  obtain ⟨_, _, H⟩ := exists_coil_sharp
  obtain ⟨w, J, P, hP, h⟩ := H D E hE hD hp
  exact ⟨w, J, P, hP, h.mono fun _ hi => hi.toFit⟩

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
