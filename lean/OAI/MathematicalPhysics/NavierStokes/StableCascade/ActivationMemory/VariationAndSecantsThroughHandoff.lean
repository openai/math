module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ActivationMemory.Scoreboard
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Palisade
public import OAI.Analysis.IncompressibleFlow.Vorticity.Families
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Vantage


open OAI.Analysis.Fourier.RectangularTorus

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.ActivationMemory

noncomputable section

open Set Filter _root_.MeasureTheory Analysis.AsymptoticField Chamber RegularStages PhysicalCascade
open Activation Main
open scoped FastCol FastNormed FastVector ContDiff Topology

open Lilt (Sky Bell shift Pilot whirl wake proxy launch breeze drift start stop
  times disk)

/-- Secant slope. -/
private abbrev slope0 {E} [AddCommGroup E] [Module ℝ E] (r : ℝ) (f : ℝ → E) :=
  r⁻¹ • (f r - f 0)

section

open Metric Complex

private lemma center : 0 ∈ disk := mem_ball_self zero_lt_one

private lemma slope_disk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {A} (hd : DifferentiableOn ℂ f disk) (hb : ∀ z ∈ disk, ‖f z‖ ≤ A)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ‖(r : ℂ)⁻¹ • (f r - f 0) - deriv f 0‖ ≤ 4 * A * r := by
  have ht : (r : ℂ) ∈ disk := by
    simpa [disk, abs_of_pos hr.1] using hr.2
  have hg := Holo.dist_dslope_le zero_lt_one hd hb ht
  rw [dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
    dslope_of_ne f (ofReal_ne_zero.mpr hr.1.ne'), dslope_same, slope, sub_zero, dist_eq_norm] at hg
  exact hg.trans_eq (by ring)

private abbrev tangent (f : ℝ → VF) : VF := fun x => deriv (f · x) 0

/-- Quantitative real-space secant bound by analytic extension. -/
private lemma slopes [HolTheory] {L A} {k : ℕ} {f : ℝ → VF}
    (hp : 0 < L) (h : Lilt.Tints L k A f) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    JetBoundOn k 1 1 (slope0 r f - tangent f) univ (4 * A * r) := by
  -- The given extension is holomorphic even into bounded smooth
  -- functions at order k; compare its BUC derivative to the desired
  -- pointwise derivative by evaluation and real part.
  obtain ⟨g, hg, hb, hd, he⟩ := h
  let G z := toBUC k (g z)
  have hG : DifferentiableOn ℂ G disk := HolTheory.hol_toBUC isOpen_ball hp hg hb hd
  let R := reVec (d := 3) ℂ
  have ha (r : ℝ) (hr : (r : ℂ) ∈ disk) (x) : R (G r x) = f r x := by
    rw [show ⇑(G r) = _ from (hg _ hr).coe_toBUC hp, he _ hr]
  have ht : tangent f = R ∘ ⇑(deriv G 0) := by
    refine funext fun x => HasDerivAt.deriv ?_
    have hb := (hG.differentiableAt (isOpen_ball.mem_nhds center)).hasDerivAt.scomp_of_eq
      0 (hasDerivAt_id _).comp_ofReal ofReal_zero.symm
    rw [one_smul] at hb
    refine ((R.comp (BUC.evalCLM ℝ x)).hasFDerivAt.comp_hasDerivAt 0 hb).congr_of_eventuallyEq ?_
    have hs : (↑(0 : ℝ) : ℂ) ∈ disk := by rw [ofReal_zero]; exact center
    filter_upwards [continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds hs)] with r hr
    exact (ha _ hr _).symm
  let v := (r : ℂ)⁻¹ • (G r - G 0) - deriv G 0
  have hv : (R ∘ v) = slope0 r f - tangent f := by
    rw [ht]
    funext x
    change R ((r : ℂ)⁻¹ • (G r x - G 0 x) - _) = _
    rw [← ofReal_inv, coe_smul, map_sub, map_smul, map_sub, ha _ (by
      simpa [disk, abs_of_pos hr.1] using hr.2), ← ofReal_zero, ha 0 (by simp)]
    rfl
  rw [← hv]
  refine (v.jetOn.map R).weaken (le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    (slope_disk hG ?_ hr))
  · exact R.opNorm_le_bound zero_le_one fun x => (norm_reVec_le x).trans_eq (one_mul _).symm
  · intro z hz
    rw [BUC.norm_eq, show ⇑(G z) = _ from (hg _ hz).coe_toBUC hp]
    exact hb _ hz

variable [Scale] [p : Params]

/-- The finite secant used for waking. -/
private abbrev tick (i) := Real.exp (-cash 291 i)

private abbrev toll (i) := high 948 i

variable [Overture] [Width] [Screens] [Pilot] [Almanac]

private abbrev page {i} (a : Sky i) (g : Lilt.Cargo i) :=
  (proxy a g, wake a g)

/-- Normalized path at one raw index, including corner quietness. -/
private structure Rib (i : ℕ) (a : Sky i) (g : Lilt.Cargo i) (v : Bell i) : Prop where
  speed : a.2 = (1, 1)
  wing : Lilt.Wing (shift a v) (fun _ => g)
  quiet (x) : x ∈ R.region i → D i stop x ≤ 0.41 →
    (∀ M : R.Mesh i, curl M x = 0) ∧
    ∀ r, |r| < 1 → ‖whirl (shift a v r) g stop x‖ ≤ chilly 0.017 i

namespace Rib

variable {i} {a : Sky i} {g : Lilt.Cargo i} {v : Bell i}

omit [Overture] [Width] [Screens] [Pilot] [Almanac] in
private lemma shift0 : shift a v 0 = a := by simp [shift]

private abbrev P (a : Sky i) (g : Lilt.Cargo i) (v : Bell i) (r) :=
  whirl (shift a v r) g

private abbrev line (a : Sky i) (v : Bell i) (r) :=
  base i (drift (shift a v r))

variable (h : Rib i a g v)

include h

private lemma baseCall : Lilt.Call a g := by simpa only [shift0] using h.wing.call 0 (by simp)

private lemma viscosity : Lilt.visc a = fun _ => vpow (-2) i := by
  funext t
  simp only [Lilt.visc, h.speed, ite_self, mul_one]
  rw [vpow, mul_neg, scalePower_neg]
  norm_cast
  have hb := congrFun (scalePower_mul_natCast Expo.visc 2) i
  push_cast at hb
  rw [Pi.inv_apply, hb]
  rfl

private lemma sol {r} (hr : |r| < 1) :
    Chamber.Sol (L i) (line a v r) (P a g v r) times := by
  have c := h.wing.call r hr
  refine ⟨scalePower_pos .., ⟨.const _, .const _, c.drift_reg⟩,
    visc_real (scalePower_pos ..), c.reg, ?_⟩
  have hp := c.pde
  rw [show Lilt.visc (shift a v r) = _ from h.viscosity] at hp
  simpa only [line, base, vel, Load.σ_mk, inducedSpeed_one] using! hp

omit h [Almanac] [Width] [Screens] [Pilot] in
private lemma expand (r) :
    drift (shift a v r) = drift a + r • breeze v := by
  funext t x
  by_cases ht : t < stop
  · simp only [drift, breeze, Pi.add_apply, Pi.smul_apply, ht, ite_true, add_assoc]
    rfl
  · simp [drift, breeze, ht]

private lemma breezeReg : CxRPer ∞ (L i) (breeze v) times := by
  have hg := (h.wing.call (1 / 2) (by norm_num)).drift_reg
  have hf := (h.wing.call (-(1 / 2)) (by norm_num)).drift_reg
  rw [expand] at hg hf
  refine (hg.sub hf (scalePower_pos ..)).congr ?_
  intro t _
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, add_sub_add_left_eq_sub, ← sub_smul]
  norm_num

private abbrev S : Set ℝ := {r | |r| < 1}

omit h [Scale] p [Overture] [Width] [Screens] [Pilot] [Almanac] in
private lemma nb : S ∈ 𝓝 0 := by
  simpa [S, Metric.ball] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one

omit h [Scale] p [Overture] [Width] [Screens] [Pilot] [Almanac] in
private lemma length : start ≤ stop := by norm_num [start, stop]

private abbrev tang (a : Sky i) (g : Lilt.Cargo i) (v : Bell i) : Movie :=
  fun t => tangent (P a g v · t)

/-- Identify the pointwise derivative as an exact PDE variation.
Apply the general coefficient result; here just an affine family. -/
private lemma pluck [SpeedJetTheory] :
    Linearized (L i) (base i (drift a)) (whirl a g) (change (breeze v)) (tang a g v) times ∧
      tang a g v start = 0 := by
  have hf : (change (breeze v)).Reg (L i) times := ⟨.const _, .const _, h.breezeReg⟩
  have pde (r) (hr : r ∈ S) :
      Chamber.Sol (L i) (Load.path (base i (drift a)) (change (breeze v)) 0 r)
        (P a g v r) times := by
    convert h.sol hr using 1
    apply Load.ext <;> simp [Load.path, base, change, line, expand]
  have init (r) (hr : r ∈ S) : P a g v r start = launch g + r • 0 := by
    rw [smul_zero, add_zero]
    exact (h.wing.call _ hr).runs
  obtain ⟨hq, _, hz, _⟩ := Load.coefficients length nb pde init .zero hf .zero
    (u := tang a g v) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨?_, hz⟩
  simpa only [P, shift0] using hq.toLinearized

private abbrev charge (i) := 4 * high 929.8 i

private abbrev pluckDiff (a : Sky i) (g : Lilt.Cargo i) (v : Bell i) (r t) :=
  tang a g v t - slope0 r (P a g v · t)

/-- The slope error too is a curl, crucial for potential slip. -/
private lemma uncurl [KernelTheory] [PreserveCore] [SpeedJetTheory]
    {t r} (ht : t ∈ times) (hr : |r| < 1) :
    let d := pluckDiff a g v r t
    SpatiallyPeriodic ∞ (L i) d ∧ curl (bsPer (L i) d) = d := by
  have hl := left_mem_Icc.mpr length
  have hp := h.pluck.1.pos
  have ho : |(0 : ℝ)| < 1 := by simp
  have zc := h.pluck.1.closed₁ length (h.baseCall.sol _ hl)
    (by rw [h.pluck.2]; exact coordDivergence_op.zero)
  have c := (h.sol hr).closed length ((h.wing.call _ hr).sol _ hl)
  have b := (h.sol ho).closed length ((h.wing.call _ ho).sol _ hl)
  have e := (c.sub b.toClosedTwo hp).smul r⁻¹ hp
  have diff := zc.sub e hp
  have hd := diff.reg.slice _ ht
  refine ⟨hd, curl_bsPer_solenoidal hp (hd.smooth.of_le (by decide)) hd.per (diff.div _ ht) ?_⟩
  have launch r (hr : |r| < 1) : P a g v r start = launch g := (h.wing.call r hr).runs
  have I {w} (h : ClosedTwo (L i) w times) :=
    continuous_integrableOn_perBox (hf := (h.reg.slice _ ht).smooth.continuous) (L i)
  refine (perAvg_sub (I zc.toClosedTwo) (I e)).trans ?_
  rw [zc.avg _ ht, h.pluck.2, perAvg_zero, zero_sub, neg_eq_zero]
  refine (perAvg_smul _ r⁻¹ (fun x => P a g v r t x - P a g v 0 t x)).trans ?_
  rw [perAvg_sub (I c.toClosedTwo) (I b.toClosedTwo),
    c.avg _ ht, b.avg _ ht, launch r hr, launch 0 ho, sub_self, smul_zero]

private lemma beats [HolTheory]
    {t r} (ht : t ∈ times) (hr : r ∈ Ioo 0 1) :
    JetBoundOn memoryOrder 1 1 (pluckDiff a g v r t) univ (charge i * r) := by
  rw [pluckDiff, ← neg_sub]
  exact ((slopes (scalePower_pos ..) (h.wing.ink t ht) hr).neg.order (by decide))

private abbrev seedCost (i) := Real.exp (-cash 290.9 i)

omit h [Almanac] in
private lemma seed (c : Lilt.Call a g) :
    ∃ P, SpatiallyPeriodic ∞ (L i) P ∧ JetBoundOn memoryOrder 1 1 P univ (seedCost i) ∧
      curl P = whirl a g stop - curl (wake a g) := by
  obtain ⟨P, hp, hP, fee⟩ := c.restart
  refine ⟨P, hP, ((hP.of_le (by per_order)).jetOn (scalePower_pos ..)).weaken fee, ?_⟩
  rw [hp]
  funext x; rw [Pi.sub_apply, curl_op.add_pi ((wake a g).differentiable x)
    (hP.smooth.differentiable (by simp) x), add_sub_cancel_left]

private abbrev mpath (a : Sky i) (g : Lilt.Cargo i) (v : Bell i) :=
  fun r => wake (shift a v r) g

private abbrev mbeat (a : Sky i) (g : Lilt.Cargo i) (v : Bell i) :=
  slope0 (tick i) (mpath a g v)

omit h [Almanac] [Overture] [Width] [Pilot] [Screens] [Scale] p in
private lemma short {r : ℝ} (hr : r ∈ Ioo 0 1) : |r| < 1 :=
  (abs_of_pos hr.1).trans_lt hr.2

/-- Scaling the seed error as we take a wake secant. -/
private lemma difference {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∃ q, SpatiallyPeriodic ∞ (L i) q ∧ JetBoundOn memoryOrder 1 1 q univ
      (r⁻¹ * (seedCost i + seedCost i)) ∧
      curl q = slope0 r (P a g v · stop) - curl ⇑(slope0 r (mpath a g v)) := by
  obtain ⟨p, hp, bp, ep⟩ := seed (h.wing.call r (short hr))
  obtain ⟨q, hq, bq, eq⟩ := seed (h.wing.call 0 (by simp))
  refine ⟨r⁻¹ • (p - q), (hp.sub hq).smul r⁻¹, ?_, ?_⟩
  · exact ((bp.sub bq).const_smul r⁻¹).weaken (by
      rw [Real.norm_of_nonneg (inv_pos.mpr hr.1).le])
  · funext x
    change _ = r⁻¹ • _ - curl (r⁻¹ • (⇑(mpath a g v r) - ⇑(mpath a g v 0))) x
    rw [curl_op.const_smul_pi, Pi.smul_apply, curl_op.sub_pi
      (hp.smooth.differentiable (by simp) x) (hq.smooth.differentiable (by simp) x),
      ep, eq, curl_op.const_smul_pi, Pi.smul_apply, curl_op.sub_pi
        ((mpath a g v r).differentiable x) ((mpath a g v 0).differentiable x)]
    simp only [smul_sub, Pi.sub_apply, P, mpath]
    abel

omit h [Almanac] [Overture] [Width] [Pilot] [Screens] in
private lemma small : tick i ∈ Ioo 0 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (scalePower_pos ..))⟩

variable [Separated p] [Funded i]

private lemma baseSlip : Slip i (whirl a g) (wake a g) := by
  constructor
  · obtain ⟨_, hp, cp, e⟩ := seed h.baseCall
    exact ⟨_, hp, cp.weaken (by bank), e⟩
  · intro x hx hd
    obtain ⟨hq, b⟩ := h.quiet x hx hd
    rw [Pi.sub_apply, hq, sub_zero]
    have hb := b 0 (by simp)
    rw [shift0] at hb
    exact hb.trans (by bank)

variable [HolTheory]

/-- Slip for the exact tangent paired with a wake secant.
Keep room for a scalar factor (to undo normalization). -/
private lemma slip [KernelTheory] [PreserveCore] [SpeedJetTheory]
    (cost : bsPerC ≤ cash 219 i) {J : ℝ} (hj : |J| ≤ Real.exp (cash 292 i)) :
    Slip i (J • tang a g v) (J • mbeat a g v) := by
  have ht := right_mem_Icc.mpr length
  constructor
  · let d := pluckDiff a g v (tick i) stop
    have hp : 0 < L i := scalePower_pos ..
    obtain ⟨hd, eb⟩ : SpatiallyPeriodic ∞ (L i) d ∧ curl (bsPer (L i) d) = d :=
      h.uncurl ht (short small)
    have hb : SpatiallyPeriodic ∞ (L i) (bsPer (L i) d) :=
      ⟨contDiff_bsPer hp hd.smooth, bsPer_isPer hd.per hp⟩
    obtain ⟨q, hq, cq, eq⟩ := h.difference (small (i := i))
    have cb := jetNorm_bsPer hp (h.beats ht small) hd.per
    refine ⟨J • (bsPer (L i) d + q), (hb.add hq).smul J,
      ((cb.add cq).const_smul J).weaken ?_, ?_⟩
    · rw [Real.norm_eq_abs]
      bank [hj, cost, bsPerC_pos]
    · change _ = J • tang a g v stop - curl (J • ⇑(mbeat a g v))
      rw [curl_op.const_smul_pi, curl_op.const_smul_pi, ← smul_sub]
      congr 1
      funext x
      rw [curl_op.add_pi (hb.smooth.differentiable (by simp) x)
        (hq.smooth.differentiable (by simp) x), eb, eq]
      simp only [d, pluckDiff, mbeat, Pi.sub_apply]
      abel
  · intro x hx hd
    obtain ⟨hq, hb⟩ := h.quiet x hx hd
    rw [Pi.sub_apply, hq, sub_zero, Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    -- Guarded price holds at real values. Use a *different* step here,
    -- small enough for this required exterior precision.
    let r := chilly 0.016 i
    have hr : r ∈ Ioo 0 1 := ⟨Real.exp_pos _, by dsimp [r]; bank⟩
    have he := (h.beats ht hr x trivial).norm_le
    change ‖tang a g v stop x - r⁻¹ • (whirl (shift a v r) g stop x -
      whirl (shift a v 0) g stop x)‖ ≤ _ at he
    rw [← sub_add_cancel (tang a g v stop x) (r⁻¹ • (whirl (shift a v r) g stop x -
      whirl (shift a v 0) g stop x))]
    unfold r at *
    bank [he, hb _ (short hr), hb 0 (by simp), hj]

private lemma echoCharge {r} (hr : r ∈ Ioo 0 1) (hd : tick i ≤ r) :
    ‖mbeat a g v - slope0 r (mpath a g v)‖ ≤ toll i * r := by
  let d := tangent (fun r => ⇑(mpath a g v r))
  have hb r := slopes (scalePower_pos ..) h.wing.color (r := r)
  rw [Sm.norm_le_iff]
  let f r := ⇑(slope0 r (mpath a g v))
  change JetBoundOn _ _ _ (f (tick i) - f r) _ _
  rw [← sub_sub_sub_cancel_right (f (tick i)) (f r) d]
  refine (((hb (tick i) small).sub (hb _ hr)).order (Nat.le_add_right ..)).weaken ?_
  change charge i * tick i + charge i * r ≤ _
  bank [hr.1, hd]

open CavityDisplay

/-- Printed exact tangent is a good match for the printed secant. -/
private lemma proxyCharge [KernelTheory] [SpeedJetTheory] (ink : Vantage i)
    (use : Usable i (r₀ i)) {f}
    (hp : firstPrint i (tang a g v) f) {r} (hr : r ∈ Ioo 0 1) :
    ‖f - slope0 r (fun r => proxy (shift a v r) g)‖ ≤ toll i * r := by
  have hu := h.wing.call _ (short hr)
  have ho := h.wing.call 0 (by simp)
  refine SmTime.norm_le_iff.mpr fun t => ?_
  change ‖f t - r⁻¹ • (proxy (shift a v r) g t - proxy (shift a v 0) g t)‖ ≤ _
  by_cases ht : t ∈ Lilt.side
  swap
  · rw [hp.off t ht, hu.off t ht, ho.off t ht, sub_self, smul_zero, sub_self, norm_zero]
    exact (mul_pos (scalePower_pos ..) hr.1).le
  rw [SolX.norm_le_iff]
  have ht' := Ico_subset_Icc_self ht
  let box := CavityDisplay.box (𝕜 := ℝ) (L i) (r₀ i)
  have cu : Continuous (P a g v r t) := (hu.reg.slice _ ht').smooth.continuous
  have co : Continuous (P a g v 0 t) := (ho.reg.slice _ ht').smooth.continuous
  have cs : Continuous (r⁻¹ • (P a g v r t - P a g v 0 t)) := (cu.sub co).const_smul _
  have cz := (h.pluck.1.cx₁.slice _ ht').smooth.continuous
  have hL : 0 < L i := scalePower_pos ..
  have h0 := use.pos
  have hb := h.beats ht' hr
  have hu' : ⇑(proxy (shift a v r) g t) = box (P a g v r t) := funext (hu.display t ht)
  have ho' : ⇑(proxy (shift a v 0) g t) = box (P a g v 0 t) := funext (ho.display t ht)
  change JetBoundOn _ _ _ (⇑(f t) - r⁻¹ • (⇑(proxy _ g t) - ⇑(proxy _ g t))) _ _
  unfold box at *
  rw [hp.shows t ht, hu', ho', ← BoxTheory.box_sub h0 hL cu co, ← BoxTheory.box_smul,
    ← BoxTheory.box_sub h0 hL cz cs]
  exact (ink.whole use (cz.sub cs)
    (fun x => (hb x trivial).norm_le)).weaken (by bank [hr.1])

variable [KernelTheory] [SpeedJetTheory]

/-- Raw output pair: approximates secants while allowing the exact PDE
and tiny handoff slip (even rescaled). -/
private lemma chime [PreserveCore] (ink : Vantage i) (cost : bsPerC ≤ cash 219 i) :
    ∃ d : Lilt.Fax i × R.Mesh i,
      (∀ r ∈ Ioo (0 : ℝ) 1, tick i ≤ r →
        ‖d - slope0 r (fun b => page (shift a v b) g)‖ ≤ toll i * r) ∧
      ∀ J : ℝ, |J| ≤ Real.exp (cash 292 i) →
        ∃ u z, Prelude i a (J • v) u z (J • d.1) (wake a g) (J • d.2) := by
  have use : Usable i (r₀ i) := ⟨by bank, by bank⟩
  obtain ⟨f, shown, off⟩ := BoxTheory.print_Ico use.pos use.small h.pluck.1.cx₁ 1000200
  have hp : firstPrint i (tang a g v) f := ⟨shown, off⟩
  refine ⟨(f, mbeat a g v), fun r hr ht =>
    max_le (h.proxyCharge ink use hp hr) (h.echoCharge hr ht),
    fun J hj => ⟨whirl a g, J • tang a g v, ?_, ?_, ?_, ?_, ?_, h.baseSlip, h.slip cost hj⟩⟩
  · have eq : change (breeze (J • v)) = J • change (breeze v) := by
      apply Load.ext <;> simp only [change, Load.ν_mk, Load.σ_mk, Load.H_mk]
      · exact (smul_zero J).symm
      · exact (smul_zero J).symm
      · funext t x
        change breeze (J • v) t x = J • breeze v t x
        unfold breeze
        split
        · rfl
        · simp
    rw [eq]
    exact linearized_smul h.pluck.1 J
  · rw [Pi.smul_apply, h.pluck.2, smul_zero]
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    exact ⟨h.baseCall.sol t ht', h.baseCall.drift_sol t ht'⟩
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    exact ⟨h.baseCall.bound t ht', h.baseCall.pace t ht'⟩
  · constructor
    · intro t ht
      change J • ⇑(f t) = _
      rw [Pi.smul_apply, hp.shows t ht, BoxTheory.box_smul]
    · intro t ht
      change J • f t = _
      rw [hp.off t ht, smul_zero]

end Rib

end

/-! ## Derivative identification and handoff -/

section
variable [Scale]

/-- Identify a model derivative by secant approximations in the growth scale. -/
private lemma caught {E : Type} {F : ℕ → Type} [Model E F]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [ModelNorm E F]
    {g : 𝓡 → E} {G : ∀ i, ℝ → F i} {d : E} {v : ∀ i, F i}
    (hd : HasDerivAt g d 0)
    (ho : Represents (fun i => G i 0) (g 0))
    (hw : ∀ a < 0, Represents (fun i => G i (scalePower a i)) (g (cpowN a)))
    (C : ℝ)
    (hv : ∀ a < 0, Ev i, ‖v i - slope0 (scalePower a i) (G i)‖ ≤ scalePower (C + a) i) :
    Represents v d := by
  obtain ⟨x, hx⟩ := exists_represents d
  refine hx.congr_rapid fun p => ?_
  have hl : Tendsto cpowN atBot (𝓝[≠] (0 : 𝓡)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
      Eventually.of_forall fun a => (cpowN_pos a).ne'⟩
    simp_rw [norm_cpowN]
    exact Real.tendsto_exp_atBot
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).comp hl
  obtain ⟨a, ha, hb⟩ := ((eventually_lt_atBot (min 0 (p - C))).and
    (hs.eventually (Metric.ball_mem_nhds d (Real.exp_pos p)))).exists
  rw [lt_min_iff] at ha
  have hr : Represents (fun i => slope0 (scalePower a i) (G i)) (slope g 0 (cpowN a)) := by
    rw [slope, sub_zero]
    exact ((represents_cpowN a).inv (cpowN_pos a).ne').smul ((hw _ ha.1).sub ho)
  let y := fun i => slope0 (scalePower a i) (G i)
  rw [← sub_add_sub_cancel v y x]
  refine Growth.add ((Growth.of_le_scalePower (hv a ha.1)).mono_scalePower (by linarith [ha.2]))
    ((hr.sub hx).norm_le_exp_iff.mp ?_)
  exact le_of_lt (by rw [← dist_eq_norm]; exact hb)

private lemma tiny {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Ev i, Real.exp (-scalePower a i) ≤ scalePower b i := by
  exact (rapid_iff_le_scalePower.mp (rapid_exp_neg ha) b).mono fun _ hi => (le_abs_self _).trans hi

/-- Shrink a direction by a nonzero model scalar to a small ball. -/
private lemma attenuate {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (v : E) {s : ℝ} (hs : 0 < s) :
    ∃ a, ‖cpowN a • v‖ < s := by
  obtain ⟨a, ha⟩ := ((Real.tendsto_exp_atBot.mul_const ‖v‖).eventually
    (gt_mem_nhds (by rwa [zero_mul] : 0 * ‖v‖ < s))).exists
  exact ⟨a, by rw [norm_smul, norm_cpowN]; exact ha⟩

section

variable [p : Params]

private abbrev Input := DCol Bell × 𝓡 × 𝓡

private lemma narrow {x : Input} {d : ∀ i, Bell i}
    (hx : Represents (fun i => ring (d i)) x)
    (hx' : ‖x‖ < Real.exp (-(Expo.visc * p.B 951))) :
    Ev i, ‖d i‖ ≤ (high 951 i)⁻¹ := by
  filter_upwards [hx.eventually_lt hx'] with i hi
  rw [scalePower_neg] at hi
  exact le_trans (le_max_left _ _) hi.le

open ControllerOperation.Main

variable [Width] [Screens] [Overture] [Pilot]

private abbrev Output := DCol Lilt.Fax × DCol R.Mesh

/-- A normalized path, with eligible calls throughout the model unit ball. -/
private structure Song (a : ∀ i, Sky i) (g : ∀ i, Lilt.Cargo i) (v : ∀ i, Bell i)
    (f : 𝓡 → Output) : Prop where
  blank : Ev i, blank (a i)
  quiet : Ev i, ‖v i‖ ≤ (high 951 i)⁻¹
  plays {r : RepresentativeSequence ℝ} {t : 𝓡} : Represents r t → ‖t‖ ≤ 1 →
    Lilt.Claim (fun i => shift (a i) (v i) (r i)) g (f t)

variable {a : ∀ i, Sky i} {g : ∀ i, Lilt.Cargo i} {v : ∀ i, Bell i} {f : 𝓡 → Output}

private lemma Song.base (s : Song a g v f) :
    Lilt.Claim a g (f 0) := by
  simpa only [Rib.shift0] using s.plays Represents.zero (by simp)

private lemma Song.pages (s : Song a g v f)
    {r : RepresentativeSequence ℝ} {t : 𝓡} (h : Represents r t) (ht : ‖t‖ ≤ 1) :
    Represents (fun i => page (shift (a i) (v i) (r i)) (g i)) (f t) :=
  (s.plays h ht).proxy.prod (s.plays h ht).wake

variable [Separated p] [Almanac] [Lilt.Guarded] [Lilt.Latent]

open scoped Arrow.RawVS in
private lemma Song.rib (s : Song a g v f) : Ev i, Rib i (a i) (g i) (v i) := by
  filter_upwards [s.base.receipt, s.blank, s.quiet, eventually_funded, Lilt.Guarded.garrison,
    Lilt.Latent.quiet] with i receipt blank quiet rich guard still
  have w : Lilt.Wing (Lilt.shift (a i) (v i)) (fun _ => g i) := by
    have pos : 0 ≤ (high 929.5 i)⁻¹ := by bank []
    have u : ‖v i‖ ≤ (high 929.5 i)⁻¹ := by bank [quiet]
    have w := receipt.wing (v i, 0) 0
      (max_le u (by rw [norm_zero]; exact pos))
      (by rw [norm_zero]; exact pos)
    have e : Lilt.shift (a i) (v i) = fun r => a i + r • (v i, 0) :=
      funext fun _ => Prod.ext rfl (by simp)
    simpa [e] using w
  refine ⟨blank.1, w, fun x hx hd => ?_⟩
  have hD := hd.trans (by norm_num : (0.41 : ℝ) ≤ 0.42)
  refine ⟨fun M => still M x hx hD, fun r hr =>
    guard _ ?_ ?_ ?_ _ (w.call r hr) _ ?_ x hx hD⟩
  · change ‖(a i).1 + r • v i‖ ≤ _
    bank [quiet, blank.2, hr.le]
  · norm_num [blank.1]
  · norm_num [blank.1]
  · exact right_mem_Icc.mpr (by norm_num [start, stop])

variable [KernelTheory] [SpeedJetTheory] [PreserveCore] [HolTheory]

/-- Pair represents the model output derivative. Use secant steps
equal to arbitrarily small powers (they dominate the fixed wake step). -/
private lemma Song.chime (s : Song a g v f) {d : Output} (hd : HasDerivAt f d 0) :
    ∃ y, Represents y d ∧ Ev i, ∀ J : ℝ, |J| ≤ Real.exp (cash 292 i) →
      ∃ u z, Prelude i (a i) (J • v i) u z (J • (y i).1) (wake (a i) (g i)) (J • (y i).2) := by
  let G i r := page (shift (a i) (v i) r) (g i)
  have h : Ev i, ∃ y : Lilt.Fax i × R.Mesh i,
      (∀ r ∈ Ioo (0 : ℝ) 1, tick i ≤ r → ‖y - slope0 r (G i)‖ ≤ toll i * r) ∧
      ∀ J : ℝ, |J| ≤ Real.exp (cash 292 i) →
        ∃ u z, Prelude i (a i) (J • v i) u z (J • y.1) (wake (a i) (g i)) (J • y.2) := by
    filter_upwards [s.rib, CavityDisplay.vantage,
      eventually_funded, holds_le_scalePower (p.S_pos 219) bsPerC]
      with i rib ink rich cheap
    exact rib.chime ink cheap
  obtain ⟨y, hy⟩ := holds_exists_dep.mp h
  refine ⟨y, caught (G := G) hd (s.pages Represents.zero (by simp)) ?_
    (Expo.visc * p.B 948) ?_, hy.mono fun _ c => c.2⟩
  · intro b hb
    exact s.pages (represents_cpowN b) (by rw [norm_cpowN, Real.exp_le_one_iff]; exact hb.le)
  · intro b hb
    filter_upwards [hy, tiny (p.S_pos 291) b] with i c tiny
    rw [scalePower_add]
    have hl : scalePower b i < 1 := (scalePower_lt hb i).trans_eq (by rw [scalePower_zero]; rfl)
    exact c.1 _ ⟨scalePower_pos .., hl⟩ tiny

/-- Transfer to model writes. First attenuate the sky direction
to allow a unit ball; then undo the scaling. -/
private lemma writes {b : Input} (F : Input → Output) (dF : Input →L[𝓡] Output)
    (hd : HasFDerivAt F dF b)
    {R : ℝ} (hp : 0 < R) {dv : Input}
    (ha : Represents a b) (hb : Ev i, blank (a i)) (hv : Represents (fun i => ring (v i)) dv)
    (play : ∀ c, ‖c - b‖ ≤ R → ∀ w, Represents w c → Lilt.Claim w g (F c)) :
    ∃ f m n, Represents f (dF dv).1 ∧ Represents m (F b).2 ∧ Represents n (dF dv).2 ∧
      (Ev i, ∃ u z, Prelude i (a i) (v i) u z (f i) (m i) (n i)) := by
  obtain ⟨q, hq⟩ := attenuate dv
    (lt_min hp (Real.exp_pos (-(Expo.visc * p.B 951))))
  let d := cpowN q • dv
  have hR : ‖d‖ < R := (lt_min_iff.mp hq).1
  let v' i := scalePower q i • v i
  have hv' : Represents (fun i => ring (v' i)) d := by
    refine ((represents_cpowN q).smul hv).congr (holds_of_all fun i => ?_)
    exact Prod.ext rfl (smul_zero _)
  let f (t : 𝓡) := F (b + t • d)
  have hs : Song a g v' f := by
    refine ⟨hb, narrow hv' (lt_min_iff.mp hq).2, fun {r t} hr ht => play _ ?_ _ ?_⟩
    · rw [add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hR.le
    · refine (ha.add (hr.smul hv')).congr (holds_of_all fun i => ?_)
      refine Prod.ext rfl ?_
      change (a i).2 + r i • 0 = (a i).2
      rw [smul_zero, add_zero]
  have hfd : HasDerivAt f (cpowN q • dF dv) 0 := by
    rw [← map_smul]
    exact hd.hasLineDerivAt d
  obtain ⟨y, hy, hworks⟩ := hs.chime hfd
  have r := ((represents_cpowN q).inv (cpowN_pos q).ne').smul hy
  rw [inv_smul_smul₀ (cpowN_pos q).ne'] at r
  refine ⟨_, _, _, r.fst, (play _ (by simpa using hp.le) _ ha).wake, r.snd, ?_⟩
  filter_upwards [hworks, tiny (p.S_pos 292) q] with i works fee
  have fee' : |(scalePower q i)⁻¹| ≤ Real.exp (cash 292 i) := by
    rw [abs_of_pos (inv_pos.mpr (scalePower_pos ..)),
      inv_le_comm₀ (scalePower_pos ..) (Real.exp_pos _),
      ← Real.exp_neg]
    exact fee
  simpa only [v', inv_smul_smul₀ (scalePower_pos q i).ne'] using! works _ fee'

end

end

open ControllerOperation.Main

public theorem echoLaw [KernelTheory] [SpeedJetTheory] [PreserveCore] [HolTheory] :
    WStep (Lilt.Guarded Lilt.Latent Lilt.Paid DryLaw) (: Echo) := by
  filter_upwards [eventually_isSeparated] with p sep
  intros
  constructor
  intro s packet x y sky d dry_at hsky hd blank
  obtain ⟨hx, rfl⟩ := dry_at
  have reg := DryLaw.reg s packet
  rw [Arrow.run, reg.push hx]
  obtain ⟨g, hg⟩ := exists_represents (dryPacket packet)
  exact writes (dry s packet).out _ (reg.hasFDerivAt hx) (inv_pos.mpr reg.pos)
    hsky blank hd (fun _ h _ rep =>
      Lilt.Paid.writes (DryLaw.bake (reg.safe hx h)) rep hg)

end
end StableCascade.ActivationMemory

end OAI.MathematicalPhysics.NavierStokes
