module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Graph
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.Two.Join
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Mass

open Filter Set Metric
open scoped Topology ContDiff FastNormed FastBox

set_option maxSynthPendingDepth 3

local instance {d : ℕ} : FastBox (Center d) := {}

section

open Wind
open scoped Real

def dial (ρ : ℝ) : Pair := (ρ^2, ρ^3)

theorem dial_zero : dial 0 = 0 := by
  simp [dial]

def grid : Filter ℝ := 𝓝[{ρ | 0 < ρ ∧ IsMesh (dial ρ)}] 0

theorem grid_lim : grid ≤ 𝓝 0 := nhdsWithin_le_nhds

theorem grid_pos : ∀ᶠ ρ in grid, 0 < ρ ∧ IsMesh (dial ρ) :=
  self_mem_nhdsWithin

local instance : grid.NeBot := by
  let r (n : ℕ) := ((n : ℝ)⁻¹) ^ (1 / 3 : ℝ)
  suffices Tendsto r atTop grid from this.neBot
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hh := ht.rpow_const (p := 1/3) (Or.inr (by positivity))
  rw [Real.zero_rpow (by norm_num)] at hh
  refine tendsto_nhdsWithin_iff.mpr ⟨hh, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨by unfold r; positivity, n, hn, ?_⟩
  have h : 0 ≤ (n : ℝ)⁻¹ := by positivity
  unfold dial mesh r
  rw [← Real.rpow_mul_natCast h, ← Real.rpow_mul_natCast h]
  norm_num

/-! ### Differential response -/

def shift (ρ : ℝ) : ℝ := ρ^4 / (6 * π)

def response (p : Pair) (ρ Δ : ℝ) : ℝ :=
  ρ * (6 * π * Wind.slope p (ρ^2) (ρ^3 * Δ))

variable {E : Type} [FastBox E]

theorem response_pos {p : Pair} {ρ Δ : ℝ} (hr : 0 < ρ) (h : Safe p (dial ρ) Δ) :
    0 < response p ρ Δ :=
  mul_pos hr (mul_pos (by positivity) h.slope_pos)

theorem differential {p : Pair} {r g : E → ℝ} {x : E}
    (hr : DifferentiableAt ℝ r x) (hg : DifferentiableAt ℝ g x)
    (h : Safe p (dial (r x)) (g x)) (v : E) :
    fderiv ℝ (fun y => wb p (dial (r y)) (g y)) x v =
      response p (r x) (g x) * (fderiv ℝ r x v + shift (r x) * fderiv ℝ g x v) := by
  have hw := h.eventually tendsto_const_nhds
    ((hr.continuousAt.pow 2).prodMk (hr.continuousAt.pow 3)).tendsto hg.continuousAt
  have he : (fun y => wb p (dial (r y)) (g y)) =ᶠ[𝓝 x]
      fun y => √(p.1^2 + r y^2 * rad p (r y^3 * g y)) - p.1 :=
    hw.mono fun _ hy => hy.wb_eq
  rw [he.fderiv_eq]
  change Regular p (r x^2) (r x^3 * g x) at h
  fd lhs [hr, hg, h.pos.rad_hasDerivAt h.lt]
  · unfold response Wind.slope shift
    vector [h.root_pos, h.lt, Real.pi_pos]
  · exact h.radius.ne'

/-! ### Recovering normal derivatives along the mesh -/

/-- Vanishing to high order, on grid only. -/
def High (n : ℕ) (f : ℝ → E) : Prop :=
  ∃ g, ContDiffAt ℝ 0 g 0 ∧ f =ᶠ[grid] fun r => r^n • g r

theorem trace {f g : ℝ → E} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (e : f =ᶠ[grid] g) : f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left grid_lim)
    (hg.tendsto.mono_left grid_lim) e

-- `f` zero on the mesh; divide by `r`, then do the same for the quotient.
theorem high_deriv (n : ℕ) {f : ℝ → E}
    (hf : ContDiffAt ℝ (n+1) f 0) (e : f =ᶠ[grid] fun _ => 0) :
    High n (deriv f) := by
  induction n generalizing f with
  | zero =>
    refine ⟨deriv f, ?_, Eventually.of_forall fun _ => by simp⟩
    cd [hf]
  | succ n ih =>
    let F (z : ℝ × ℝ) := f z.2
    let g r := divLast F (0, r)
    have hF : ContDiffAt ℝ (n.succ+1) F (0, 0) := hf.comp (0, 0) contDiffAt_snd
    have hg : ContDiffAt ℝ (n+1) g 0 :=
      (ContDiffAt.divLast hF (by rw [Nat.cast_succ])).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have he : f =ᶠ[𝓝 0] fun r => r • g r := by
      have h0 : f 0 = 0 := trace hf.continuousAt continuousAt_const e
      filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (ContDiffAt.eventually_smul_divLast hF (by simp))] with r hr
      exact ((sub_zero _).symm.trans (congrArg (f r - ·) h0.symm)).trans hr.symm
    have eg : g =ᶠ[grid] fun _ => 0 := by
      filter_upwards [e, he.filter_mono grid_lim, grid_pos] with r hr h hr0
      exact (smul_eq_zero.mp (h.symm.trans hr)).resolve_left hr0.1.ne'
    obtain ⟨u, hu, eu⟩ := ih hg eg
    refine ⟨u, hu, ?_⟩
    have hc := hg.of_le (m := 1) le_add_self
    filter_upwards [(he.deriv.filter_mono grid_lim), eu, eg,
      (hc.eventually (by decide)).filter_mono grid_lim] with r hr eu' eg' hc'
    apply hr.trans
    fd lhs [hc']
    change fderiv ℝ g r 1 = r^n • u r at eu'
    rw [pow_succ]
    vector [eu', eg']

-- `V(r,r³)` is order three along mesh; setting second argument
-- to zero retains this property and reveals the coefficients.
theorem read_coeff {V : ℝ × ℝ → ℝ} {a b : ℝ}
    (hc : ContDiffAt ℝ 1 V (0, 0))
    (hi : High 3 (fun r => V (r, r^3)))
    (he : ∀ᶠ r in 𝓝 0, V (r, 0) = a + r^2 * b) :
    a = 0 ∧ b = 0 := by
  let t (r : ℝ) := (r, r^3)
  have t0 : t 0 = (0, 0) := by simp [t]
  have ct : ContinuousAt t 0 := continuousAt_id.prodMk (continuousAt_id.pow 3)
  have ht := ct.tendsto
  rw [t0] at ht
  obtain ⟨g, hg, eg⟩ := hi
  let h r := g r - divLast V (r, r^3)
  have hh : ContinuousAt h 0 := by
    have hd := (ContDiffAt.divLast hc (by decide : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
    rw [← t0] at hd
    exact hg.continuousAt.sub (hd.comp ct)
  have e : (fun r => a + r^2 * b) =ᶠ[grid] fun r => r^3 * h r := by
    filter_upwards [eg, he.filter_mono grid_lim, (ht.mono_left grid_lim).eventually
        (ContDiffAt.eventually_smul_divLast hc one_ne_zero)] with r e1 e2 e3
    dsimp only [h, t] at *
    vector [e1, e2, e3]
  have ha : a = 0 := by
    simpa using trace (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
      ((continuousAt_id.pow 3).mul hh) e
  have e' : (fun _ => b) =ᶠ[grid] fun r => r * h r := by
    filter_upwards [e, grid_pos] with r ehr hr
    vector [ehr, ha, hr.1]
  exact ⟨ha, (trace continuousAt_const (continuousAt_id.mul hh) e').trans (zero_mul _)⟩

/-! ### Extracting two coefficients

Write `S` for the radial binding response in scale units, including the
contribution from the radial derivative `D` of the phase gap `Δ`.
Divide out `ρ`, extending regularly. Then `(S/ρ)⁻²` is affine in `ρ²`
except for errors divisible by `ρ³`. This allows extracting the two coefficients
`(χ p₁ / B)²` and `χ² / B`, where `B = p₂^(2/3)`. Here p denotes
the wind data `(k, κ k²)` at energy −1/2.
We need this *after parameter differentiation*.
-/

/-- Binding response in scale units. -/
def reading (p : Pair) (χ ρ Δ D : ℝ) : ℝ :=
  response p ρ Δ * (1 + shift ρ * D) / χ

def c₁ (p : Pair) (χ : ℝ) : ℝ :=
  (χ * p.1 / rad p 0)^2

def c₂ (p : Pair) (χ : ℝ) : ℝ :=
  χ^2 / rad p 0

-- We'll use `U` for the reading divided by `ρ` but keeping a separate
-- argument standing for `ρ³` (`factorU`). If the parameter variation
-- of the reading vanishes to order four, the same variation of `U⁻²`
-- vanishes to order three (`V` below).
theorem read_inverse {x : E}
    {U : E × ℝ × ℝ → ℝ} (hc : ContDiffAt ℝ 2 U (x, 0, 0)) (h0 : U (x, 0, 0) ≠ 0)
    {a b : E → ℝ} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (he : ∀ᶠ z : E × ℝ in 𝓝 (x, 0), (U (z.1, z.2, 0))⁻¹^2 = a z.1 + z.2^2 * b z.1)
    (v : E) (hi : High 4 (fun r => fderiv ℝ (fun y => r * U (y, r, r^3)) x v)) :
    fderiv ℝ a x v = 0 ∧ fderiv ℝ b x v = 0 := by
  let H (s : ℝ) := s⁻¹ ^ 2
  have hH : ContDiffAt ℝ 2 H (U (x, 0, 0)) := by unfold H; cd; exact h0
  let V (z : ℝ × ℝ) := fderiv ℝ (fun y => H (U (y, z))) x v
  refine read_coeff (V := V) ?_ ?_ ?_
  · unfold V; cd [hc, hH]
  · obtain ⟨g, hg, eg⟩ := hi
    let t (r : ℝ) := (x, r, r^3)
    have t0 : t 0 = (x, 0, 0) := by simp [t]
    have ct : ContDiffAt ℝ 2 t 0 := by unfold t; cd
    rw [← t0] at hc hH
    refine ⟨fun r => fderiv ℝ H (U (t r)) (g r), by cd [hH, hc, ct, hg], ?_⟩
    have ht := ct.continuousAt.tendsto.mono_left grid_lim
    filter_upwards [eg, grid_pos, ht.eventually (hc.eventually (by decide)),
      (hc.continuousAt.tendsto.comp ht).eventually (hH.eventually (by decide))]
      with r er hr hu hh
    dsimp only [V, t, Function.comp_apply] at *
    fd [hu] at er
    fd lhs [hh, hu]
    rw [← map_smul]
    apply congrArg (fderiv ℝ H _)
    vector [er, hr.1]
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        he.eventually_nhds] with r hr
    have eq : (fun y => H (U (y, r, 0))) =ᶠ[𝓝 x] fun y => a y + r^2 * b y :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hr
    unfold V
    rw [eq.fderiv_eq]
    fd lhs [ha, hb]

-- Factor in the response formula, with b playing the role of r^3.
def factorU (p : Pair) (χ r b Δ D : ℝ) : ℝ :=
  (6 * π * Wind.slope p (r^2) (b * Δ)) * (1 + b * r / (6 * π) * D) / χ

theorem mul_factorU (p : Pair) (χ r Δ D : ℝ) :
    r * factorU p χ r (r^3) Δ D = reading p χ r Δ D := by
  unfold reading response factorU shift
  vector

theorem inverse_factorU {p : Pair} (hp : Pos p) (χ r Δ D : ℝ) :
    (factorU p χ r 0 Δ D)⁻¹^2 = c₁ p χ + r^2 * c₂ p χ := by
  have h := hp.regular (sq_nonneg r) (q := 0) (by positivity)
  simp only [factorU, zero_mul, zero_div, add_zero, mul_one,
    inv_div, Wind.slope, sub_zero, c₁, c₂]
  vector [h.root_pos, Real.sq_sqrt h.radius.le, h.rad_pos, Real.pi_pos]

def Lost (p : E → Pair) (χ : E → ℝ) (x v : E) : Prop :=
  fderiv ℝ (fun y => c₁ (p y) (χ y)) x v = 0 ∧
  fderiv ℝ (fun y => c₂ (p y) (χ y)) x v = 0

attribute [local ad_rule] Wind.contDiffAt_slope

theorem lost {p : E → Pair} {χ : E → ℝ} {x : E}
    (hp : Pos (p x)) (cp : ContDiffAt ℝ 2 p x)
    (hn : χ x ≠ 0) (hc : ContDiffAt ℝ 2 χ x)
    {Δ D : E × ℝ → ℝ} (hΔ : ContDiffAt ℝ 2 Δ (x, 0)) (hD : ContDiffAt ℝ 2 D (x, 0))
    (v : E)
    (hi : High 4 (fun r =>
      fderiv ℝ (fun y => reading (p y) (χ y) r (Δ (y, r)) (D (y, r))) x v)) :
    Lost p χ x v := by
  let U (z : E × ℝ × ℝ) :=
    factorU (p z.1) (χ z.1) z.2.1 z.2.2 (Δ (z.1, z.2.1)) (D (z.1, z.2.1))
  have cr : ContDiffAt ℝ 2 (fun y => rad (p y) 0) x :=
    contDiffAt_rad cp contDiffAt_const hp hp.regular_zero.lt
  refine read_inverse (U := U) ?_ ?_ ?_ ?_ ?_ v ?_
  · unfold U factorU
    cd [cp, hc, hΔ, hD]
    · simpa using hp.regular_zero
    · exact hn
  · simp only [U, factorU, sq, zero_mul, zero_div, add_zero, mul_one]
    exact div_ne_zero (mul_pos (by positivity) hp.regular_zero.slope_pos).ne' hn
  · unfold c₁; cd [cp, hc, cr]; exact hp.regular_zero.rad_pos.ne'
  · unfold c₂; cd [hc, cr]; exact hp.regular_zero.rad_pos.ne'
  · filter_upwards [hp.eventually (cp.continuousAt.tendsto.comp continuousAt_fst)]
      with z hz using inverse_factorU hz ..
  · simp only [U, mul_factorU]
    exact hi

end

/-!
## Comparing the two walls

If a variation is invisible, both measurements (`c₁`, `c₂`) extracted from
the phase shift have zero derivative, for *each* of the two walls.
`both` below shows how this forces the mass components to vanish.
We use the calculation at the end of the proof of the paper's mass detection lemma,
without needing separate equal/unequal cases.
-/

section

open Wind Triple

/-- Wind parameters for a binary wall. -/
def pars (s : Split) (p : Param) : Pair :=
  Wind.par (s.k p.mass) (s.kappa p.mass) (-1/2)

variable {p v : Param}

theorem pars_eq (s : Split) (p : Param) :
    pars s p = (s.k p.mass, s.kappa p.mass * (s.k p.mass)^2) := by
  unfold pars Wind.par
  norm_num

/-- Logarithmic rate calculation. -/
structure Rate (p v : Param) (f : Param → ℝ) (a : ℝ) : Prop where
  pos : 0 < f p
  smooth : ContDiffAt ℝ ω f p
  dot : fderiv ℝ f p v = f p * a

section

variable {f g : Param → ℝ} {a b : ℝ}

theorem Rate.mul (hf : Rate p v f a) (hg : Rate p v g b) :
    Rate p v (fun q => f q * g q) (a + b) := by
  refine ⟨mul_pos hf.pos hg.pos, hf.smooth.mul hg.smooth, ?_⟩
  fd [hf.smooth, hg.smooth]
  vector [hf.dot, hg.dot]

theorem Rate.div (hf : Rate p v f a) (hg : Rate p v g b) :
    Rate p v (fun q => f q / g q) (a - b) := by
  refine ⟨div_pos hf.pos hg.pos, hf.smooth.div hg.smooth hg.pos.ne', ?_⟩
  fd [hf.smooth, hg.smooth]
  · vector [hf.dot, hg.dot, hg.pos]
  · exact hg.pos.ne'

theorem Rate.sq (hf : Rate p v f a) :
    Rate p v (fun q => f q ^ 2) (a + a) := by
  simp only [pow_two]
  exact hf.mul hf

theorem Rate.rpow (hf : Rate p v f a) (b : ℝ) :
    Rate p v (fun q => f q ^ b) (b * a) := by
  refine ⟨Real.rpow_pos_of_pos hf.pos b, hf.smooth.rpow contDiffAt_const hf.pos.ne', ?_⟩
  fd [hf.smooth]
  · rw [Real.rpow_sub_one hf.pos.ne']
    vector [hf.dot, hf.pos]
  · exact hf.pos.ne'

theorem Rate.sqrt (hf : Rate p v f a) :
    Rate p v (fun q => √(f q)) (1/2 * a) := by
  simp only [Real.sqrt_eq_rpow]
  exact hf.rpow _

theorem Rate.zero (hf : Rate p v f a) (hz : fderiv ℝ f p v = 0) : a = 0 :=
  (mul_eq_zero.mp (hf.dot.symm.trans hz)).resolve_left hf.pos.ne'

theorem rate (hc : ContDiffAt ℝ ω f p) (hp : 0 < f p) (v : Param) :
    Rate p v f (fderiv ℝ f p v / f p) :=
  ⟨hp, hc, by vector [hp]⟩

end

def dm (p v : Param) (i : Fin 3) : ℝ :=
  fderiv ℝ (fun q : Param => q.mass i) p v

def rateM (p v : Param) (i : Fin 3) : ℝ :=
  dm p v i / p.mass i

-- minus the log rate of the sum complementary to mass i
def qneg (p v : Param) (i : Fin 3) : ℝ :=
  dm p v i / (1 - p.mass i)

theorem rate_mass (hp : p.Valid) (v : Param) (i : Fin 3) :
    Rate p v (fun q => q.mass i) (rateM p v i) :=
  rate (by cd [p.analyticAt_mass]) (hp.2 i) v

theorem m_sum (s : Split) (p : Param) :
    p.mass s.a + p.mass s.b = 1 - p.mass s.c :=
  eq_sub_of_add_eq ((s.total_eq _).symm.trans p.mass_total)

theorem sum_pos (hp : p.Valid) (s : Split) : 0 < 1 - p.mass s.c :=
  m_sum s p ▸ add_pos (hp.2 _) (hp.2 _)

theorem rate_sum (hp : p.Valid) (v : Param) (s : Split) :
    Rate p v (fun q => q.mass s.a + q.mass s.b) (-(qneg p v s.c)) := by
  simp only [m_sum]
  have h := (rate_mass hp v s.c).smooth
  refine ⟨sum_pos hp s, contDiffAt_const.sub h, ?_⟩
  fd [h]
  unfold qneg dm
  vector [sum_pos hp s]

def rateK (p v : Param) (s : Split) : ℝ :=
  (3 * (rateM p v s.a + rateM p v s.b) + qneg p v s.c) / 2

def rateKappa (p v : Param) (s : Split) : ℝ :=
  3 * (rateM p v s.c - qneg p v s.c) / 2

theorem Rate.rename {f : Param → ℝ} {a b : ℝ} (h : Rate p v f a) (e : a = b) :
    Rate p v f b := e ▸ h

theorem rate_inner (hp : p.Valid) (v : Param) (s : Split) :
    Rate p v (fun q => s.k q.mass) (rateK p v s) := by
  simp only [Split.k, Split.yMode_red]
  have h := (rate_mass hp v s.a).mul (rate_mass hp v s.b)
  exact (h.mul (h.div (rate_sum hp v s)).sqrt).rename (by unfold rateK; vector)

theorem rate_outer (hp : p.Valid) (v : Param) (s : Split) :
    Rate p v (fun q => s.kappa q.mass) (rateKappa p v s) := by
  simp only [Split.kappa, Split.xMode_red, Param.mass_total, div_one]
  have h := (rate_sum hp v s).mul (rate_mass hp v s.c)
  exact (h.mul h.sqrt).rename (by unfold rateKappa; vector)

theorem pars_good (hp : p.Valid) (s : Split) :
    ContDiffAt ℝ ω (pars s) p ∧ Pos (pars s p) := by
  rw [show pars s = _ from funext (pars_eq s)]
  have h := rate_inner hp 0 s
  have h' := (rate_outer hp 0 s).mul h.sq
  exact ⟨h.smooth.prodMk h'.smooth, h.pos, h'.pos⟩

/-- The two Kepler constants for this wall have to vary at the common rate
given by the scale. -/
theorem common_rate (hp : p.Valid) {χ : Param → ℝ} {r : ℝ}
    (hc : Rate p v χ r) {s : Split} (h : Lost (pars s) χ p v) :
    rateK p v s = r ∧ rateKappa p v s = r := by
  have hi := rate_inner hp v s
  have ho := rate_outer hp v s
  simp only [Lost, c₁, c₂, rad, pars_eq, zero_div, sub_zero, div_one] at h
  have hb := (ho.mul hi.sq).rpow (2/3)
  have h1 := ((hc.mul hi).div hb).sq.zero h.1
  have h2 := (hc.sq.div hb).zero h.2
  constructor <;> vector [h1, h2]

theorem dm_zero (p v : Param) : dm p v 0 = v.2.1 := by
  unfold dm; simp only [Param.mass_zero]; fd

theorem dm_one (p v : Param) : dm p v 1 = v.2.2 := by
  unfold dm; simp only [Param.mass_one]; fd

theorem dm_two (p v : Param) : dm p v 2 = -v.2.1 - v.2.2 := by
  unfold dm; simp only [Param.mass_two]; fd

theorem both (hp : p.Valid) {χ : Param → ℝ}
    (hn : 0 < χ p) (hc : AnalyticAt ℝ χ p)
    (ha : Lost (pars .A) χ p v) (hb : Lost (pars .B) χ p v) :
    v.2 = 0 := by
  have h := rate hc.contDiffAt hn v
  obtain ⟨h1, h2⟩ := common_rate hp h ha
  obtain ⟨h3, h4⟩ := common_rate hp h hb
  simp only [rateK, rateKappa, Split.a, Split.b, Split.c] at h1 h2 h3 h4
  have he : qneg p v 0 = qneg p v 2 := by vector [h1, h2, h3, h4]
  have he' : 3 * rateM p v 1 + 4 * qneg p v 0 = 0 := by vector [h1, h2, h3, h4]
  have t := hp.2 1
  have ht : p.mass 1 < 3 :=
    (sub_pos.mp (sum_pos hp .C)).trans (by norm_num)
  have dm0 : v.2.1 = qneg p v 0 * (1 - p.mass 0) := by
    rw [qneg, dm_zero]
    exact (div_mul_cancel₀ _ (sum_pos hp .B).ne').symm
  have dm2 : -v.2.1 - v.2.2 = qneg p v 0 * (1 - p.mass 2) := by
    rw [he, qneg, dm_two]
    exact (div_mul_cancel₀ _ (sum_pos hp .A).ne').symm
  have dm1 : v.2.2 = rateM p v 1 * p.mass 1 := by
    rw [rateM, dm_one]
    exact (div_mul_cancel₀ _ t.ne').symm
  have ms : p.mass 0 + p.mass 1 = 1 - p.mass 2 := m_sum .A p
  have hq : qneg p v 0 = 0 := by vector [he', ht, dm0, dm1, dm2, ms]
  vector [dm0, dm2, hq]

end

section

variable {d : ℕ}

open scoped FastBoxCLM
open Symp

abbrev Frame (d : ℕ) := PC d →L[ℝ] Port d

/-- Link-tangent equations, radial component 1. -/
structure Tangent (R L : ℝ) (a b : Port d) : Prop where
  center : b.1 = a.1
  action : b.2.1 = a.2.1
  wind : a.2.1 = L * (1 + R * (b.2.2 - a.2.2))

abbrev Area (χ : ℝ) (A : Frame d) := Preserves (χ • std d) (portForm d) A

structure Law (A B : Frame d) (D : Rn d → PC d) (χ R L t : ℝ) : Prop where
  scale : χ ≠ 0
  send : Area χ A
  recv : Area χ B
  tangent (y) : Tangent R L (A (y, (D y).1)) (B (0, (D y).2))
  radial : t = (A (0, (D 0).1)).2.1 / χ

section

variable {A B : Frame d} {D : Rn d → PC d} {χ R L t : ℝ}

theorem port_eq (x y : Port d) :
    portForm d x y = centerForm d x.1 y.1 +
      (x.2.1 * y.2.2 - y.2.1 * x.2.2) := by
  rw [portForm, prodForm_apply, canon_apply]
  vector

-- x(0) = x(y) + R·(sending area − receiving area).
theorem Tangent.area {a₀ a b₀ b : Port d}
    (h₀ : Tangent R L a₀ b₀) (h : Tangent R L a b) :
    a₀.2.1 = b.2.1 + R * (portForm d a₀ a - portForm d b₀ b) := by
  rw [port_eq, port_eq, h₀.center, h.center, h₀.action, h.action, h₀.wind, h.wind]
  vector

-- With a narrow-only first tangent, the area ignores narrow
-- in the second argument.
theorem narrow_area (h : Area χ A)
    (u y v : Rn d) :
    portForm d (A (0, u)) (A (y, v)) = χ * std d (0, u) (y, 0) := by
  rw [h]
  change χ * std d (0, u) (y, v) = _
  simp only [std_apply, zero_dotProduct]

/-- Recovery identity. Valid for each fixed `y` as parameters vary. -/
theorem Law.formula (h : Law A B D χ R L t) (y : Rn d) :
    t = (B (0, (D y).2)).2.1 / χ + R * std d (0, (D 0).1) (y, 0) := by
  rw [h.radial, (h.tangent 0).area (h.tangent y),
    narrow_area h.send, narrow_area h.recv]
  vector [h.scale]

-- If ξ(y) kills receiving endpoint tangent, it gives pure fiber
-- displacement 1/R on sending side.
theorem Tangent.fiber {a : Port d} (h : Tangent R L a 0) (hn : L ≠ 0)
    (x : Port d) :
    R * portForm d x a = x.2.1 := by
  rw [port_eq, ← h.center]
  vector [h.action, h.wind, hn]

/-- The large multiplier requiring no estimate. -/
theorem Law.reciprocal (h : Law A B D χ R L t) (hn : L ≠ 0)
    {y : Rn d} (hy : (D y).2 = 0) (u : Rn d) :
    R * std d (0, u) (y, 0) = (A (0, u)).2.1 / χ := by
  have ht := h.tangent y
  rw [hy, Prod.mk_zero_zero, map_zero] at ht
  rw [← ht.fiber hn, narrow_area h.send]
  vector [h.scale]

end

/-- Suppose parameter variation of D is ε independent of y. For the y
killing receiving displacement, only one product-rule term survives
in varying the first summand of the recovery identity. Use the reciprocal
formula to convert the second summand's variation too to an endpoint test
on ε. Thus if ε is high order, so is the variation of t. -/
theorem variation {p : Param} {A B : Param → Frame d} {D : Rn d → Param → PC d}
    {χ L t : Param → ℝ} {R : ℝ}
    (hb : DifferentiableAt ℝ B p) (hc : DifferentiableAt ℝ χ p)
    (hd : ∀ y, DifferentiableAt ℝ (D y) p)
    (h : ∀ᶠ q in 𝓝 p, Law (A q) (B q) (fun y => D y q) (χ q) R (L q) (t q))
    (hn : L p ≠ 0) {y : Rn d} (hy : (D y p).2 = 0)
    {v : Param} {ε : PC d} (he : ∀ y, fderiv ℝ (D y) p v = ε) :
    fderiv ℝ t p v =
      (B p (0, ε.2)).2.1 / χ p + (A p (0, ε.1)).2.1 / χ p := by
  have hp := h.self_of_nhds
  have eqn : t =ᶠ[𝓝 p] fun q =>
      (B q (0, (D y q).2)).2.1 / χ q + R * std d (0, (D 0 q).1) (y, 0) :=
    h.mono fun _ hq => hq.formula y
  rw [eqn.fderiv_eq, ← hp.reciprocal hn hy]
  fd lhs [hb, hd, hc]
  · rw [he, he, hy]
    vector [hp.scale]
  · exact hp.scale

/-! ### Application on winding grid -/

abbrev Vars (d : ℕ) := ℝ × PC d
abbrev Cell (d : ℕ) := Param × Vars d

def ξ (y : Rn d) : Vars d := (1, y, 0)

def D (X : Cell d → PC d) (p : Param) (ρ : ℝ) (y : Rn d) : PC d :=
  fderiv ℝ X (p, ρ, 0) (0, ξ y)

variable {X : Cell d → PC d} {p v : Param} {ρ : ℝ}

def delta (X : Cell d → PC d) (p v : Param) (ρ : ℝ) : PC d :=
  fderiv ℝ X (p, ρ, 0) (v, 0)

/-- The variation of `D` is independent of y; equals the radial derivative
of `delta`. -/
theorem invisible (hc : ContDiffAt ℝ 2 X (p, ρ, 0))
    (hi : Invisible (fun z => X (z.1, ρ, z.2)) p v) :
    delta X p v ρ = 0 ∧
    ∀ y, fderiv ℝ (fun q => D X q ρ y) p v = deriv (delta X p v) ρ := by
  have eq : (fun u => fderiv ℝ X (p, ρ, u) (v, 0)) =ᶠ[𝓝 0]
      fun u => fderiv ℝ (fun z => X (z.1, ρ, z.2)) (p, u) (v, 0) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually (hc.eventually (by decide))]
      with u hu
    fd rhs [hu]
    rfl
  refine ⟨eq.self_of_nhds.trans hi.1, fun y => ?_⟩
  have hide : fderiv ℝ (fun u => fderiv ℝ X (p, ρ, u) (v, 0)) 0 (y, 0) = 0 := by
    rw [eq.fderiv_eq, hi.2]
    rfl
  fd [hc] at hide
  unfold D delta
  fd [hc]
  rw [(hc.isSymmSndFDerivAt (by simp)).eq]
  unfold ξ
  vector [hide]

/-- On-grid consequence of being genuine invisible joins. -/
def Hidden (X : Cell d → PC d) (p v : Param) (ρ : ℝ) : Prop :=
  Invisible (fun z => X (z.1, ρ, z.2)) p v ∧
  ∃ y, (D X p ρ y).2 = 0

theorem hidden {J : Join d}
    (hc : DifferentiableAt ℝ X (p, ρ, 0))
    (he : (fun z => X (z.1, ρ, z.2)) =ᶠ[𝓝 (p, 0)] J.X)
    (ht : Twist J.X (p, 0)) (hi : Invisible J.X p v) :
    Hidden X p v ρ := by
  have eq : (fun y => (X (p, ρ, y, 0)).2) =ᶠ[𝓝 0] fun y => (J.X (p, y, 0)).2 :=
    ((tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      he).mono fun _ h => congrArg Prod.snd h
  have hj : (fderiv ℝ (fun y => (X (p, ρ, y, 0)).2) 0).IsInvertible := by
    rw [eq.fderiv_eq]
    exact ht.2
  obtain ⟨y, hy⟩ := hj.surjective (-(D X p ρ 0).2)
  refine ⟨hi.congr he.symm, y, ?_⟩
  fd [hc] at hy
  · unfold D ξ at *
    vector [hy]
  · rfl

-- Apply the variation identity along the grid, using that ε
-- (the radial derivative of delta) is high order there.
theorem high_reading {A B : Param × ℝ → Frame d} {χ : Param → ℝ}
    {L t : Param × ℝ → ℝ}
    (hc : ContDiffAt ℝ 6 X (p, 0, 0))
    (ha : ContDiffAt ℝ 1 A (p, 0)) (hb : ContDiffAt ℝ 1 B (p, 0))
    (hχ : DifferentiableAt ℝ χ p)
    (hlaw : ∀ᶠ z : Param × ℝ in 𝓝 (p, 0),
      Law (A z) (B z) (D X z.1 z.2) (χ z.1) (shift z.2) (L z) (t z) ∧ (0 < z.2 → L z ≠ 0))
    (hi : ∀ᶠ ρ in grid, Hidden X p v ρ) :
    High 4 (fun ρ => fderiv ℝ (fun q => t (q, ρ)) p v) := by
  have ht := tendsto_const_nhds (x := p) |>.prodMk_nhds (show Tendsto id grid (𝓝 0) from grid_lim)
  have hX : ∀ᶠ ρ in grid, ContDiffAt ℝ 2 X (p, ρ, 0) :=
    (ht.fst_nhds.prodMk_nhds (ht.snd_nhds.prodMk_nhds tendsto_const_nhds)).eventually
      ((hc.of_le (by decide)).eventually (by decide))
  have hd : delta X p v =ᶠ[grid] fun _ => 0 := by
    filter_upwards [hi, hX] with ρ hi' hx using (invisible hx hi'.1).1
  obtain ⟨g, hg, eg⟩ := high_deriv 4 (by unfold delta; cd [hc]) hd
  refine ⟨fun ρ =>
      (B (p, ρ) (0, (g ρ).2)).2.1 / χ p +
      (A (p, ρ) (0, (g ρ).1)).2.1 / χ p, by cd [hb, ha, hg], ?_⟩
  filter_upwards [grid_pos, hi, hX, eg,
    ht.eventually hlaw.eventually_nhds, ht.eventually (hb.eventually (by decide))]
    with ρ hr hi' hx eg' law cb
  obtain ⟨hide, y, hy⟩ := hi'
  have h := variation (A := fun q => A (q, ρ)) (B := fun q => B (q, ρ))
    (D := fun y q => D X q ρ y) (L := fun q => L (q, ρ)) (t := fun q => t (q, ρ))
    (R := shift ρ)
    (by cd [cb]) hχ (fun y => by unfold D; cd [hx])
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (law.mono fun _ hz => hz.1))
    (law.self_of_nhds.2 hr.1) hy (invisible hx hide).2
  rw [h, eg']
  vector

end

/-!
## Mass detection: from a parabolic match to compact returns

Now connect the steps:
* `solve` obtains narrow positions by solving wind equations,
  starting from a transverse parabolic match.
* `tangent` evaluates differentials along `ξ(y)`.
* `key` applies `high_reading` (reading variation is high order along
  grid) and then `lost` (so both coefficients have variation zero).
  It asks for `Hidden` along grid, i.e. invisibility plus a consequence
  of twist, and for `Shore` at each side (area property).
* `shore` gets `Shore` from the regularity at the root.
* `grid_hidden` gets `Hidden`, by realizing the wind matches as actual
  compact passages (and hence joins via `BaseOK.solve`).
* `mass` concludes using the matches of `Match.Rich`.
-/

section

variable {d : ℕ}

open Wind Triple
open scoped FastBoxCLM

/-- Wind equations. -/
structure Passes (p : Pair) (ρ : ℝ) (a b : Port d) : Prop where
  center : b.1 = a.1
  action : b.2.1 = a.2.1
  match_ : Matches p (dial ρ) a.2.1 (b.2.2 - a.2.2)

theorem Passes.connects {p : Pair} {ρ : ℝ} {a b : Port d} (h : Passes p ρ a b)
    (hm : IsMesh (dial ρ)) : Connects p a b :=
  ⟨h.center, h.action, h.match_.pos hm, h.match_.phase hm⟩

-- Solve the winding equations, starting at a transverse parabolic match.
theorem solve {p : Param} {W : Param → Pair}
    (hw : ContDiffAt ℝ 6 W p) (hp : Pos (W p)) {x : PC d}
    {f g : Cell d × PC d → Port d}
    (hf : ContDiffAt ℝ 6 f ((p, 0, 0), x))
    (hg : ContDiffAt ℝ 6 g ((p, 0, 0), x))
    (he : Match.seam (f ((p, 0, 0), x)) (g ((p, 0, 0), x)) = 0)
    (hj : Match.Regular
      (fun y => Match.seam (f ((p, 0, 0), y)) (g ((p, 0, 0), y))) x) :
    ∃ X, X (p, 0, 0) = x ∧ ContDiffAt ℝ 6 X (p, 0, 0) ∧
      ∀ᶠ z in 𝓝 (p, 0, 0), Passes (W z.1) z.2.1 (f (z, X z)) (g (z, X z)) := by
  let z₀ : Cell d := (p, 0, 0)
  let w (y : Cell d × PC d) := W y.1.1
  let e (y : Cell d × PC d) := dial y.1.2.1
  let gap y := (g y).2.2 - (f y).2.2
  let b y := wb (w y) (e y) (gap y)
  have cw : ContDiffAt ℝ 6 w (z₀, x) := by unfold w z₀; cd [hw]
  have ce : ContDiffAt ℝ 6 e (z₀, x) := by unfold e dial; cd
  have cg : ContDiffAt ℝ 6 gap (z₀, x) := by unfold gap z₀; cd [hf, hg]
  have cs : Safe (w (z₀, x)) (e (z₀, x)) (gap (z₀, x)) := by
    simp only [w, e, z₀, dial_zero]
    exact hp.safe_zero _
  have cb : ContDiffAt ℝ 6 b (z₀, x) := contDiffAt_wb cw ce cg cs
  let F y := Match.seam (f y) (g y) - ((b y, b y), 0)
  have cF : ContDiffAt ℝ 6 F (z₀, x) := by
    unfold F Match.seam
    cd [hf, hg, cb]
  have F0 : (fun y => F (z₀, y)) =
      fun y => Match.seam (f (z₀, y)) (g (z₀, y)) := by
    simp only [F, b, e, z₀, dial_zero, wb_zero, Prod.mk_zero_zero, Prod.fst_zero, sub_zero]
  obtain ⟨X, hx, cX, hX, _⟩ :=
    exists_implicit cF (by decide) ((congrFun F0 x).trans he) (by rw [F0]; exact hj.2)
  refine ⟨X, hx, cX, ?_⟩
  have t : Tendsto (fun z => (z, X z)) (𝓝 z₀) (𝓝 (z₀, x)) :=
    tendsto_id.prodMk_nhds (hx ▸ cX.continuousAt.tendsto)
  filter_upwards [hX, t.eventually (cs.eventually cw.continuousAt ce.continuousAt cg.continuousAt)]
    with z hz hs
  obtain ⟨both, center⟩ := Prod.mk.inj (sub_eq_zero.mp hz)
  obtain ⟨a, b⟩ := Prod.mk.inj both
  exact ⟨sub_eq_zero.mp center, b.trans a.symm, a, hs⟩

-- Differentiate the wind equations at fixed parameters.
theorem tangent {p : Pair} {ρ : ℝ} {f g : Vars d → Port d}
    (hf : DifferentiableAt ℝ f (ρ, 0)) (hg : DifferentiableAt ℝ g (ρ, 0))
    (h : ∀ᶠ u in 𝓝 (ρ, 0), Passes p u.1 (f u) (g u)) (y : Rn d) :
    let gap u := (g u).2.2 - (f u).2.2
    let a := fderiv ℝ f (ρ, 0) (ξ y)
    let b := fderiv ℝ g (ρ, 0) (ξ y)
    let L := response p ρ (gap (ρ, 0))
    Tangent (shift ρ) L a b ∧
      a.2.1 = L * (1 + shift ρ * fderiv ℝ gap (ρ, 0) (ξ y)) := by
  intro gap a b L
  have ew : (fun u => (f u).2.1) =ᶠ[𝓝 (ρ, 0)] fun u => wb p (dial u.1) (gap u) :=
    h.mono fun _ hu => hu.match_.eq
  have hw := AutoDiff.diffEq ℝ ew (ξ y)
  have cg : DifferentiableAt ℝ gap (ρ, 0) := by unfold gap; cd [hf, hg]
  rw [differential differentiableAt_fst cg h.self_of_nhds.match_.safe] at hw
  fd [hf, cg] at hw
  refine ⟨⟨?_, ?_, ?_⟩, hw⟩
  · have e : (fun u => (g u).1) =ᶠ[𝓝 (ρ, 0)] fun u => (f u).1 :=
      h.mono fun _ hu => hu.center
    have de := AutoDiff.diffEq ℝ e (ξ y)
    fd [hf, hg] at de
    exact de
  · have e : (fun u => (g u).2.1) =ᶠ[𝓝 (ρ, 0)] fun u => (f u).2.1 :=
      h.mono fun _ hu => hu.action
    have de := AutoDiff.diffEq ℝ e (ξ y)
    fd [hf, hg] at de
    exact de
  · unfold gap at hw
    fd rhs [hf, hg] at hw
    exact hw

/-- One shore's area-preserving derivative, on the family X. -/
def Shore (p : Param) (χ : Param → ℝ) (X : Cell d → PC d)
    (b : Bool) (f : Cell d → Port d) : Prop :=
  ContDiffAt ℝ 3 f (p, 0, 0) ∧
  ∃ A : Param × ℝ → Frame d, ContDiffAt ℝ 1 A (p, 0) ∧
    ∀ᶠ z in 𝓝 (p, 0), Area (χ z.1) (A z) ∧
      DifferentiableAt ℝ (fun u => f (z.1, u)) (z.2, 0) ∧
      ∀ y, fderiv ℝ (fun u => f (z.1, u)) (z.2, 0) (ξ y) =
        A z (side b (y, 0), side b (D X z.1 z.2 y))

variable {p v : Param} {X : Cell d → PC d}

-- The core calculation. Apply the area law and coefficient extraction.
theorem key
    {W : Param → Pair} {χ : Param → ℝ} {f g : Cell d → Port d}
    (hX : ContDiffAt ℝ 6 X (p, 0, 0))
    (hw : Pos (W p)) (cw : ContDiffAt ℝ 2 W p)
    (hn : χ p ≠ 0) (hc : ContDiffAt ℝ 2 χ p)
    (hf : Shore p χ X false f) (hg : Shore p χ X true g)
    (h : ∀ᶠ z in 𝓝 (p, 0, 0), Passes (W z.1) z.2.1 (f z) (g z))
    (hi : ∀ᶠ ρ in grid, Hidden X p v ρ) :
    Lost W χ p v := by
  obtain ⟨cf, A, ca, ha⟩ := hf
  obtain ⟨cg, B, cb, hb⟩ := hg
  let gap z := (g z).2.2 - (f z).2.2
  have cdgap : ContDiffAt ℝ 3 gap (p, 0, 0) := by unfold gap; cd [cf, cg]
  let Δ (z : Param × ℝ) := gap (z.1, z.2, 0)
  let dg (z : Param × ℝ) := fderiv ℝ (fun u => gap (z.1, u)) (z.2, 0) (ξ 0)
  let L (z : Param × ℝ) := response (W z.1) z.2 (Δ z)
  let t (z : Param × ℝ) := reading (W z.1) (χ z.1) z.2 (Δ z) (dg z)
  refine lost hw cw hn hc (Δ := Δ) (D := dg)
    (by unfold Δ; cd [cdgap]) (by unfold dg; cd [cdgap]) v
    (high_reading (L := L) (t := t) hX ca cb (hc.differentiableAt (by decide)) ?_ hi)
  have c := continuousAt_id (x := (p, (0 : ℝ)))
  filter_upwards [ha, hb, c.fst.eventually (hc.continuousAt.eventually_ne hn),
    (c.fst.prodMk (c.snd.prodMk continuousAt_const)).eventually h.eventually_nhds]
    with z hzA hzB hz hzpass
  have ht := tangent (p := W z.1) hzA.2.1 hzB.2.1
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hzpass)
  refine ⟨⟨hz, hzA.1, hzB.1, ?_, ?_⟩, fun hr =>
    (response_pos hr hzpass.self_of_nhds.match_.safe).ne'⟩
  · intro y
    have hy := (ht y).1
    rw [hzA.2.2, hzB.2.2] at hy
    exact hy
  · have hy := (ht 0).2
    rw [hzA.2.2] at hy
    exact congrArg (· / χ z.1) hy.symm

variable {P : Plant d} {k : ℕ} {H : Harbor} {f g : Loc d → Port d}

def tip (b : Bool) (f : Loc d → Port d) (w : Cell d × PC d) : Port d :=
  f (w.1.1, side b w.1.2.2, side b w.2)

theorem six (h : BaseOK P k) : (6 : ℕ∞ω) ≤ k + 1 := by
  exact_mod_cast (show 6 ≤ k + 1 from (by have := h.order; omega))

theorem smooth_tip (h : BaseOK P k) {x : PC d} {b : Bool}
    (hf : Arm P k b H f (side b x)) :
    ContDiffAt ℝ 6 (tip b f) ((P.p, 0, 0), x) := by
  unfold tip
  cd [hf.cd.of_le (six h)]
  rw [map_zero]

theorem shore (h : BaseOK P k)
    (hX : ContDiffAt ℝ 6 X (P.p, 0, 0)) {b : Bool}
    (hf : Arm P k b H f (side b (X (P.p, 0, 0)))) :
    Shore P.p P.χ X b (fun z => tip b f (z, X z)) := by
  let x (z : Param × ℝ) := side b (X (z.1, z.2, 0))
  let A z := fderiv ℝ (fun v => f (z.1, v)) (0, x z)
  have cx : ContDiffAt ℝ 1 x (P.p, 0) := by unfold x; cd [hX]
  have cf : ContDiffAt ℝ 6 f (P.p, 0, x (P.p, 0)) := hf.cd.of_le (six h)
  refine ⟨by cd [smooth_tip h hf, hX], A, by unfold A; cd [cf, cx], ?_⟩
  have c := continuousAt_id (x := (P.p, (0 : ℝ)))
  filter_upwards [(c.fst.prodMk cx.continuousAt).eventually hf.preserves,
    (c.fst.prodMk (continuousAt_const.prodMk cx.continuousAt)).eventually
      (cf.eventually (by decide)),
    (c.fst.prodMk (c.snd.prodMk continuousAt_const)).eventually (hX.eventually (by decide))]
    with z hp hz hx
  refine ⟨hp, ?_⟩
  have cs : DifferentiableAt ℝ (fun v => f (z.1, v)) (0, x z) := by cd [hz]
  unfold tip
  constructor
  · cd [cs, hx]
    rw [map_zero]
  · intro y
    fd lhs [cs, hx]
    · rfl
    · rw [map_zero]

/-- Genuine mesh joins. -/
theorem grid_hidden (h : BaseOK P k) (hs : H.IsSeam)
    (hi : ∀ J : Join d, J.At P k P.p → Invisible J.X P.p v)
    (hX : ContDiffAt ℝ 6 X (P.p, 0, 0))
    (hf : Works P false H f (X (P.p, 0, 0)).1)
    (hg : Works P true H g (X (P.p, 0, 0)).2)
    (hp : ∀ᶠ z in 𝓝 (P.p, 0, 0), Passes (pars H.split z.1) z.2.1
      (tip false f (z, X z)) (tip true g (z, X z))) :
    ∀ᶠ ρ in grid, Hidden X P.p v ρ := by
  have t : Tendsto (fun ρ => (P.p, ρ, (0 : PC d))) grid (𝓝 (P.p, 0, 0)) :=
    tendsto_const_nhds.prodMk_nhds ((show Tendsto id grid (𝓝 0) from grid_lim).prodMk_nhds
      tendsto_const_nhds)
  have tx := hX.continuousAt.tendsto.comp t
  filter_upwards [grid_pos,
    tx.fst_nhds.eventually hf.eventually, tx.snd_nhds.eventually hg.eventually,
    t.eventually (hX.eventually (by decide)), t.eventually hp.eventually_nhds]
    with ρ hr hu hw hx he
  let X₀ (z : Loc d) := X (z.1, ρ, z.2)
  have cx : ContDiffAt ℝ 1 X₀ (P.p, 0) := by unfold X₀; cd [hx]
  obtain ⟨J, hJ, eq⟩ := h.solve (p := id) rfl contDiffAt_id cx hu hw (by
    intro _ hz _
    apply hs.flow_connects
    · filter_upwards [hz] with z htip
      exact ⟨(Param.analyticAt_mass _).continuousAt.comp continuousAt_fst,
        continuousAt_const, continuousAt_fst.fst, htip⟩
    · have c := continuousAt_id (x := (P.p, (0 : PC d)))
      filter_upwards [(c.fst.prodMk (continuousAt_const.prodMk c.snd)).eventually he]
        with z hy using hy.connects hr.2)
  exact hidden (hx.differentiableAt (by decide)) eq hJ.twist (hi J hJ)

end

open Triple

/-- Parameter directions invisible (for all joins) fix the masses. -/
public theorem mass {d : ℕ} {P : Plant d} {k : ℕ} {K : Set ℝ} {ε : ℝ}
    (h : BaseOK P k) (hr : Match.Rich P K ε) :
    MassRank P k := by
  intro v hi
  have each (s : Split) (hs : s ≠ .C) : Lost (pars s) P.χ P.p v := by
    obtain ⟨H, A, B, x, y, m⟩ := hr.para hs zero_lt_one
    obtain rfl := m.split
    obtain ⟨cw, hw⟩ := pars_good h.params H.split
    have hf := h.arm m.send.valid
    have hg := h.arm m.recv.valid
    obtain ⟨X, e, cx, hp⟩ := solve (x := (x, y)) (cw.of_le le_top) hw
      (smooth_tip h hf) (smooth_tip h hg) m.eqn m.fixed
    obtain rfl : (X (P.p, 0, 0)).1 = x := (Prod.ext_iff.mp e).1
    obtain rfl : (X (P.p, 0, 0)).2 = y := (Prod.ext_iff.mp e).2
    exact key cx hw (cw.of_le le_top) h.positive.ne' h.analytic.contDiffAt
      (shore h cx hf) (shore h cx hg) hp
      (grid_hidden h m.port.toIsSeam hi cx hf.toWorks hg.toWorks hp)
  exact both h.params h.positive h.analytic (each .A (by decide)) (each .B (by decide))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Mass
