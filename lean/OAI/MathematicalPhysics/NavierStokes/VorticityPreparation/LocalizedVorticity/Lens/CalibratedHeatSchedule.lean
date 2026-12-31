module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Sweep
import OAI.Analysis.VectorCalculus.CyclicSums
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.TuningDepth
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.Symbol.Basic

/-! # Calibrated heat schedule

For a chosen diffusion length, execute lens excursions to realize the
target time-integrated covariance (uniformly on the active set).
Include the weaker heat prelude, so the covariance isn't too small
during the strong excursions.

See Paper I, "Calibrating diffusion in the cell coordinates".
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Fourier.Quadrature
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Metric
open scoped RealInnerProductSpace

namespace VorticityPreparation.LocalizedVorticity.Lens

open scoped FastVector

/-- Loop delivering heat time σ² (in chamber space units). `warmup`:
get a covariance floor before strong heat depths are allowed. -/
public structure Heated (p : Cell) (r : Rig) (A : Set R3) (a b σ : ℝ) (F : Motion) : Prop where
  play : r.Play p .heat A a b F
  closed : F b = id
  warmup : ∀ t ∈ Icc a b,
    Frame p .weak r.pay.P A F t ∨
    p.V ^ (-5 : ℝ) ≤ t - a ∧
    ∀ x ∈ A, ∀ y : R3, (p.h * p.E ^ (-5.5 : ℝ)) ^ 2 * ‖y‖ ^ 2 ≤
      ⟪y, Passive.covariance p.V F a t x y⟫
  calibrated : ∀ x ∈ A,
    ‖Passive.covariance p.V F a b x - σ ^ 2 • 1‖ ≤ p.E ^ (-40 : ℝ) * σ ^ 2

/-! ## Scalar calibration

Here we calibrate at the origin, for a reference orientation, using only the
dominant row of the inverse. This gives a scalar density, the same one
to use for each orientation. It's continuous in time even without a
continuous notion of depth. In the important depths we approximate
the label noise by a rank-one matrix and the scalar density becomes
a function of the quadrature marker. We study the averaging, then assemble
the two sweeps for the target covariance.
-/

namespace Heat
open Passive Quads

abbrev refAxis : Axes := .refl ℝ _

lemma proper_ref : Proper refAxis := LinearMap.det_id

/-- At phases 0, 1/3, 2/3 the dominant axes are x, y, z. -/
def axes (θ : ℝ) : Axes :=
  if θ = 0 then refAxis
  else if θ = 1 / 3 then cyc3.symm else cyc3

lemma proper_axes (θ) : Proper (axes θ) := by
  unfold axes
  split
  · exact proper_ref
  · split
    · exact det_cyc3_symm
    · exact det_cyc3

lemma avg_pole : Trapezoidal.avg 3 (fun θ => pole (axes θ)) = (3 : ℝ)⁻¹ • 1 := by
  have hx (i : Fin 3) : axes ((i : ℝ) / 3) (unitVec 0) = unitVec i := by
    fin_cases i
    · simp [axes, refAxis]
    · norm_num [axes]; exact cyc3_symm_unitVec 0
    · norm_num [axes]; exact cyc3_unitVec 0
  unfold Trapezoidal.avg pole
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
  simp_rw [hx]
  congr 1
  exact sum_outer (1 : Mat 3 3)

def sense (V : ℝ) (x : R3) (F : Motion) (t : ℝ) : Mat 3 3 :=
  noise V F t x * transp (noise V F t x)

/-- Scalar coefficient of the rank-one covariance. -/
def coeff (V : ℝ) (F : Motion) (t : ℝ) : ℝ :=
  ‖transp (noise V F t 0) (unitVec 0)‖ ^ 2

variable {V t : ℝ} {q : Depth} {F : Motion} {x y : R3}

lemma spread (hq : q.Ordered) (hV : 0 < V) :
    Spread V q (q.ninv F t x) (noise V F t x) :=
  ⟨hq, hV, by rw [hq.stretch_mul_ninv]; rfl⟩

lemma coeff_weight (hV : 0 < V) (hq : q.Ordered) (ha : q.axes = refAxis) :
    coeff V F t = weight (size V q) (q.ninv F t 0) := by
  change ‖transp _ (refAxis (unitVec 0))‖ ^ 2 = _
  rw [← ha, (spread hq hV).transp_axes]
  rfl

section Bounds

variable {R S : ℝ}

/-- Approximate the covariance by the contribution of a
single row, which can even be evaluated at a different transverse
coordinate at the cost of a small error in deep positions. -/
lemma sense_error (hq : q.Ordered) (hV : 0 < V)
    (h : q.Basic S (closedBall 0 R) F t)
    (hx : x ∈ closedBall 0 R) (hy : y ∈ closedBall 0 R)
    (hz : q.axes.symm x 2 = q.axes.symm y 2) :
    ‖sense V x F t - weight (size V q) (q.ninv F t y) • pole q.axes‖ ≤
      2 * (size V q * S) *
        (size V q * (S * (q.e * ‖x - y‖)) + (V⁻¹ * q.e⁻¹) * S) :=
  (spread hq hV).error (h.ni x hx) (h.ni y hy) (h.lateral hq (convex_closedBall ..) hx hy hz)

lemma norm_sense (hq : q.Ordered) (hV : 0 < V)
    (h : q.Basic S (closedBall 0 R) F t) (hx : x ∈ closedBall 0 R) :
    ‖sense V x F t‖ ≤ (size V q * S) ^ 2 :=
  (spread hq hV).cov (h.ni x hx)

end Bounds

def power (V : ℝ) (L : Loop) (n : ℕ) (t : ℝ) : ℝ :=
  Trapezoidal.avg n (fun σ => coeff V (L.run refAxis σ) t)

/-- Scalar contribution of one unit-time sweep. -/
def mass (V : ℝ) (L : Loop) (n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, power V L n t) * 3⁻¹

variable {p : Cell} {r : Rig} {k : Kind} {L : Loop} {n : ℕ} {R S P : ℝ}

lemma power_bounds (h : L.Sound p r k R S P) (hR : 0 ≤ R) (hV : 0 < V) (hn : 0 < n) (t) :
    power V L n t ∈ Icc ((size V (L.base t) / S) ^ 2) ((size V (L.base t) * S) ^ 2) := by
  let q := L.depth refAxis t
  have hq : q.Ordered := (h.view _ proper_ref 0 t).safe.toOrdered
  have h0 : (0 : R3) ∈ closedBall 0 R := mem_closedBall_self hR
  constructor
  · rw [← avg_const hn ((size _ _ / _) ^ 2)]
    apply avg_mono
    intro σ
    rw [coeff_weight hV hq rfl]
    exact weight_lower (hq.ninv_mul_njac ..)
      ((h.basics _ proper_ref σ t).nj _ h0)
  · rw [← avg_const hn ((size _ _ * _) ^ 2)]
    apply avg_mono
    intro σ
    rw [coeff_weight hV hq rfl]
    exact weight_upper ((h.basics _ proper_ref σ t).ni _ h0)

lemma power_eq (hV : 0 < V) (h : L.Sound p r k R S P) (hR : 0 ≤ R) {O : Axes}
    (hO : Proper O) (ht : t ∈ Loop.middle) :
    power V L n t =
      Trapezoidal.avg n (fun σ => weight (size V (L.base t)) (L.mark O σ t 0).1) := by
  apply congrArg (Trapezoidal.avg n)
  funext σ
  rw [h.axes _ _ hO proper_ref σ t ht 0 (by simpa using hR),
    coeff_weight hV (h.view _ proper_ref σ t).safe.toOrdered rfl]
  simp only [Loop.mark, Depth.marker, zero_smul, map_zero]
  rfl

lemma sensing {A : Set R3} (hx : x ∈ interior A) : Sensor A (sense V x) where
  continuous G := continuous_diffusion V G x
  local_eq {W G t u} h := by
    have he : noise V W t x = noise V G u x :=
      congrArg (V⁻¹ • ·) (Depth.B_eq_of_germ
        (h.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)))
    rw [sense, sense, he]

lemma continuous_power : Continuous (power V L n) :=
  continuous_avg (fun _ =>
    (((transpCLM ℝ).continuous.comp (continuous_noise _ _ _)).clm_apply continuous_const).norm.pow 2)

open intervalIntegral

lemma calibrated {δ : ℝ} (h : Sweep L axes 3 n F)
    (herr : ∀ O, Proper O → ∀ t,
      ‖Trapezoidal.avg n (fun σ => sense V x (L.run O σ) t) - power V L n t • pole O‖ ≤ δ) :
    ‖covariance V F 0 1 x - mass V L n • 1‖ ≤ δ := by
  have hs : Sensor univ (sense V x) := sensing (by simp)
  change ‖(∫ t in (0 : ℝ)..1, sense V x F t) - _‖ ≤ δ
  rw [h.measure hs, mass, ← smul_smul, ← intervalIntegral.integral_smul_const, ← integral_sub]
  · refine (norm_integral_le_of_norm_le_const (C := δ) ?_).trans (by simp)
    intro t _
    rw [← avg_pole, ← avg_smul, ← avg_sub]
    exact norm_avg_le (fun s => herr _ (proper_axes s) t)
  · exact (continuous_avg fun s => continuous_avg fun σ => hs.continuous _).intervalIntegrable ..
  · exact (continuous_power.smul continuous_const).intervalIntegrable ..

lemma mass_bounds {lo hi : ℝ} (hn : ∀ t, 0 ≤ power V L n t)
    (hl : ∀ t ∈ Loop.tip, lo ≤ power V L n t)
    (hh : ∀ t, power V L n t ≤ hi) :
    mass V L n ∈ Icc (lo / 30) (hi / 3) := by
  have hc : Continuous (power V L n) := continuous_power
  have hint := hc.intervalIntegrable (μ := MeasureTheory.volume)
  constructor
  · unfold mass
    linear_combination 1 / 3 * Loop.integral_tip hc hn hl
  · have h := integral_mono (by norm_num) (hint 0 1) intervalIntegrable_const hh
    rw [integral_const, sub_zero, one_smul] at h
    rw [mass, ← div_eq_mul_inv]; gcongr

/-! ## Assembling the two loops and delivering to an interval -/

variable {W G : Motion} {A : Set R3} {a b d e : ℝ}

/-- Inputs for the assembly, i.e. a unit-time sweep with a known
calibration scalar. -/
structure UnitHeat (p : Cell) (r : Rig) (k : Kind) (A : Set R3)
    (P δ m : ℝ) (F : Motion) : Prop where
  path : ClosedLoop r P F
  view (t : ℝ) : ∃ q : Depth, q.View p k P A F t r.side
  error : ∀ x ∈ A, ‖covariance p.V F 0 1 x - m • 1‖ ≤ δ

/-- Outputs of assembly prior to scalar/error checks. -/
structure Combined (p : Cell) (r : Rig) (A : Set R3) (a b d e : ℝ) (W G F : Motion) :
    Prop where
  play : r.Play p .heat A a b F
  closed : F b = id
  weak : ∀ t ≤ a + d * (b - a), Frame p .weak r.pay.P A F t
  first : ∀ x ∈ A, covariance p.V F a (a + d * (b - a)) x =
    (b - a) • d • covariance p.V W 0 1 x
  total : ∀ x ∈ A, covariance p.V F a b x =
    (b - a) • (d • covariance p.V W 0 1 x + e • covariance p.V G 0 1 x)

variable {δ m₁ m₂ Q T : ℝ}

lemma combine (hp : StrokeSize p) (hr : r.Good p)
    (hA : A ⊆ closedBall 0 r.seat)
    (hT : r.Delivery p T)
    (h1 : UnitHeat p r .weak A P δ m₁ W)
    (h2 : UnitHeat p r .heat A P δ m₂ G)
    (hq : 1 ≤ Q) (hd : Q⁻¹ ≤ d) (he : Q⁻¹ ≤ e) (hfit : d + e = 1)
    (ht : P * Q ≤ T) (hlen : T⁻¹ ≤ b - a) :
    ∃ F, Combined p r A a b d e W G F := by
  obtain ⟨H, hH, hh⟩ := exists_pair hr h1.path h2.path hq hd he hfit
  have hp0 := zero_lt_one.trans_le h1.path.sealed.one_le
  have hs : P ≤ P * Q := le_mul_of_one_le_right hp0.le hq
  have hab := (inv_pos.mpr ((hp0.trans_le hs).trans_le ht)).trans_le hlen
  have hw : ∀ t ≤ d, ∃ q : Depth, q.View p .weak (P * Q) A H t r.side := by
    intro t htd
    obtain ⟨q, hv⟩ := h1.view (t / d)
    exact ⟨q, Depth.View.view_mono hp hv hs subset_rfl (hh.first t htd)⟩
  have hv (t : ℝ) : ∃ q : Depth, q.View p .heat (P * Q) A H t r.side := by
    rcases le_total t d with htd | htd
    · exact (hw t htd).imp fun _ => Depth.View.heat_of_weak
    · obtain ⟨q, hv⟩ := h2.view ((t - d) / e)
      exact ⟨q, Depth.View.view_mono hp hv hs subset_rfl (hh.last t htd)⟩
  obtain ⟨F, hF, -, hl, hc, hv'⟩ := hT hH.sealed ht hA hv hlen
  have loc : ∀ t ∈ Icc a b,
      EqOn (F t) (H ((t - a) / (b - a))) (closedBall 0 (p.L / 3)) :=
    fun t _ x hx => hl t x (mem_closedBall_zero_iff.mp hx)
  have sensor (x) (hx : x ∈ A) : Sensor (closedBall 0 (p.L / 3)) (sense p.V x) := by
    apply sensing
    apply ball_subset_interior_closedBall
    have hxe := mem_closedBall.mp (hA hx)
    exact mem_ball.mpr (hxe.trans_lt (by
      linarith only [hr.seat_min, hr.work_min, hr.support_min, hr.room]))
  refine ⟨F, hF, hc hH.endpoint, ?_, ?_, ?_⟩
  · intro t ht'
    obtain ⟨q, hq⟩ := hw _ ((div_le_iff₀ hab).mpr (sub_le_iff_le_add'.mpr ht'))
    exact ⟨(hF.frame t).domain, ⟨q, hv' _ q t hq⟩, (hF.frame t).speed, (hF.frame t).badge⟩
  · intro x hx
    have hm : a + d * (b - a) ∈ Icc a b := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg hh.d_pos.le hab.le), ?_⟩
      rw [← le_sub_iff_add_le']
      exact mul_le_of_le_one_left hab.le ((le_add_of_nonneg_right hh.e_pos.le).trans hfit.le)
    refine ((sensor x hx).retime_part (sub_pos.mp hab) loc hm).trans ?_
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hab.ne', hh.measure_first (sensor x hx)]
    rfl
  · intro x hx
    refine ((sensor x hx).retime (sub_pos.mp hab) loc).trans ?_
    rw [hh.measure (sensor x hx)]
    rfl

public lemma inner_lower {C : Mat 3 3} {m : ℝ} (h : ‖C - m • 1‖ ≤ m / 2) (y : R3) :
    m / 2 * ‖y‖ ^ 2 ≤ ⟪y, C y⟫ := by
  have he := (abs_real_inner_le_norm y ((C - m • 1) y)).trans
    (mul_le_mul_of_nonneg_left ((C - m • 1).le_of_opNorm_le h y) (norm_nonneg _))
  rw [sub_apply, smul_apply, inner_sub_right, show (1 : Mat 3 3) y = y by rfl,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at he
  linarith only [(abs_le.mp he).1]

end Heat

/-! ## Quantitative heat calibration

Applies `Heat` estimates in the lens scale regime.
A `Batch` is one of the two excursion families with its quadrature grid,
satisfying a finite averaging identity up to small error (`flat`).
Its mass then has the size needed to budget the durations, by optical
safety (at the top and throughout); error from imperfections of the
rank-one approximation is very small. At the end we obtain batches from
`RigScale.loop` by testing on the indicator, a polynomial.
-/

namespace Heat
open Quads

variable {p : Cell} {r : Rig} {G S : ℝ}

/-- Dimensionless version of `weight`. -/
def indicator (m : Mark) : ℝ := ‖transp m.1 (unitVec 0)‖ ^ 2

def flat (p : Cell) (L : Loop) (R : ℝ) (n : ℕ) : Prop :=
  ∀ t ∈ Loop.middle, ∀ O, Proper O → ∀ z, |z| ≤ R →
    |Trapezoidal.avg n (fun σ => indicator (L.mark O σ t z)) -
      Trapezoidal.avg n (fun σ => indicator (L.mark O σ t 0))| ≤ p.E ^ (-100 : ℝ)

lemma weight_scaled (m : Mark) (v : ℝ) :
    weight v m.1 = v ^ 2 • indicator m := by
  rw [weight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rfl

structure Batch (p : Cell) (r : Rig) (k : Kind) (L : Loop) (G S R : ℝ) (n : ℕ) : Prop
    extends RigNumbers p r G S where
  kind : k = .weak ∨ k = .heat
  sound : L.Sound p r k R S (S ^ (1000 : ℝ))
  radius : R ∈ Icc 0 (G ^ (2 : ℝ))
  grid : 0 < n
  card : (n : ℝ) ≤ S ^ (10 ^ 9 : ℝ)
  marker : flat p L R n

variable {k : Kind} {L : Loop} {n : ℕ} {R : ℝ}

namespace Batch

variable (h : Batch p r k L G S R n)
include h

lemma vpos : 0 < p.V := zero_lt_one.trans_le h.size.V_one

lemma safe (t) : (L.base t).Safe p k (S ^ (1000 : ℝ)) := by
  -- fields independent of axes
  rcases (h.sound.view _ proper_ref 0 t).safe with
    ⟨⟨a, b, c, d, e⟩, f, g, j, l, o, i, u⟩
  exact ⟨⟨a, b, c, d, e⟩, f, g, j, l, o, i, u⟩

lemma depth_small (t) :
    size p.V (L.base t) ≤ p.h * S ^ (1000 : ℝ) := by
  unfold size
  pay [h.facts, (h.safe t).pos, (h.safe t).heat_d h.kind.symm]

lemma mass_aux {f : ℝ} (hf : 0 < f)
    (hlo : ∀ t ∈ Loop.tip, p.h * f * S ^ (100 : ℝ) ≤ size p.V (L.base t))
    (hhi : ∀ t, size p.V (L.base t) ≤ p.h * f * S ^ (1000 : ℝ)) :
    p.h ^ 2 * f ^ 2 * S ^ (150 : ℝ) ≤ mass p.V L n ∧
    mass p.V L n ≤ p.h ^ 2 * f ^ 2 * S ^ (2100 : ℝ) := by
  have hb := power_bounds h.sound h.radius.1 h.vpos h.grid
  have hn (t) := (sq_nonneg _).trans (hb t).1
  have h1 : ∀ t ∈ Loop.tip, p.h ^ 2 * f ^ 2 * S ^ (198 : ℝ) ≤ power p.V L n t := by
    intro t ht
    pay [h.facts, hf, (hb t).1, hlo t ht]
  have h2 (t) : power p.V L n t ≤ p.h ^ 2 * f ^ 2 * S ^ (2002 : ℝ) := by
    pay [h.facts, hf, (hb t).2, hhi t, size_pos h.vpos (h.safe t).toOrdered]
  have h3 := mass_bounds hn h1 h2
  constructor
  · pay [h.facts, hf, h3.1]
  · pay [h.facts, hf, h3.2]

lemma weak (hw : k = .weak) :
    p.h ^ 2 * (p.E ^ (-5 : ℝ)) ^ 2 * S ^ (150 : ℝ) ≤ mass p.V L n ∧
    mass p.V L n ≤ p.h ^ 2 * (p.E ^ (-5 : ℝ)) ^ 2 * S ^ (2100 : ℝ) := by
  apply h.mass_aux
  · pay [h.facts]
  · intro t ht
    unfold size
    pay [h.facts, (h.safe t).pos, h.sound.weak hw t ht]
  · intro t
    unfold size
    pay [h.facts, (h.safe t).pos, (h.safe t).weak_d hw]

lemma heat (hk : k = .heat) :
    p.h ^ 2 * S ^ (150 : ℝ) ≤ mass p.V L n ∧
    mass p.V L n ≤ p.h ^ 2 * S ^ (2100 : ℝ) := by
  have hlo : ∀ t ∈ Loop.tip, p.h * 1 * S ^ (100 : ℝ) ≤ size p.V (L.base t) := by
    intro t ht
    unfold size
    pay [h.facts, (h.safe t).pos, h.sound.heat hk t ht]
  simpa using h.mass_aux zero_lt_one hlo (fun t => by simpa using h.depth_small t)

/-- The error budget in either sweep, in units of physical covariance. -/
def budget (p : Cell) : ℝ := p.h ^ 2 * p.E ^ (-70 : ℝ)

variable {t : ℝ} {O : Axes} {x : R3}

/-- Shallow: the full covariance and the scalar density
are separately negligible. -/
lemma shallow (hO : Proper O) (hx : x ∈ closedBall 0 R)
    (hs : (L.base t).d⁻¹ / (p.V * p.h) ≤ p.E ^ (-100 : ℝ)) :
    ‖Trapezoidal.avg n (fun σ => sense p.V x (L.run O σ) t) -
      power p.V L n t • pole O‖ ≤ budget p := by
  have hb := power_bounds h.sound h.radius.1 h.vpos h.grid t
  have hn := (sq_nonneg _).trans hb.1
  have ha : ‖Trapezoidal.avg n (fun σ => sense p.V x (L.run O σ) t)‖ ≤
      (size p.V (L.base t) * S) ^ 2 := by
    apply norm_avg_le
    intro σ
    exact norm_sense (q := L.depth O t) (h.sound.view _ hO σ t).safe.toOrdered h.vpos
      (h.sound.basics _ hO σ t) hx
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hn]
  have hu : size p.V (L.base t) ≤ p.h * p.E ^ (-100 : ℝ) := by
    unfold size
    pay [h.facts, (h.safe t).pos, hs]
  unfold budget
  pay [h.facts, hn, ha, hb.2, norm_pole O, hu, size_pos h.vpos (h.safe t).toOrdered]

/-- In the deep regime, lateral variation is negligible
and the other directions are relatively safe. -/
lemma deep_rank (hO : Proper O) (hx : x ∈ closedBall 0 R)
    (he : (L.base t).e ≤ p.V ^ (-0.1 : ℝ)) (σ : ℝ) :
    ‖sense p.V x (L.run O σ) t -
      weight (size p.V (L.base t)) (L.mark O σ t (O.symm x 2)).1 • pole O‖ ≤ budget p / 2 := by
  let y := O (O.symm x 2 • unitVec 2)
  have hy : y ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    simpa [y, norm_smul] using (PiLp.norm_apply_le (O.symm x) 2).trans
      ((O.symm.norm_map x).le.trans hx)
  have hz : O.symm x 2 = O.symm y 2 := by simp [y]
  have hxy : ‖x - y‖ ≤ R + R := (norm_sub_le ..).trans (add_le_add
    (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))
  refine (sense_error (h.sound.view _ hO σ t).safe.toOrdered h.vpos
    (h.sound.basics _ hO σ t) hx hy hz).trans ?_
  unfold budget
  -- unify depth scalars
  have hd : size p.V (L.depth O t) = size p.V (L.base t) := rfl
  have heq : (L.depth O t).e = (L.base t).e := rfl
  rw [hd, heq]
  pay [h.facts, hxy, h.radius.1, h.radius.2, he, (h.safe t).toOrdered.pos_e,
    (h.safe t).heat_e h.kind.symm, h.depth_small t, size_pos h.vpos (h.safe t).toOrdered]

lemma err (hx : x ∈ closedBall 0 R) (O) (hO : Proper O) (t) :
    ‖Trapezoidal.avg n (fun σ => sense p.V x (L.run O σ) t) -
      power p.V L n t • pole O‖ ≤ budget p := by
  rcases h.sound.deep t with he | hs
  swap
  · exact h.shallow hO hx hs
  have ht : t ∈ Loop.middle := by
    by_contra hn
    pay [h.facts, he, h.sound.shallow t hn, (h.safe t).det,
      (h.safe t).pos, (h.safe t).le_e]
  have hz : |O.symm x 2| ≤ R :=
    (PiLp.norm_apply_le (O.symm x) 2).trans
      ((O.symm.norm_map x).le.trans (mem_closedBall_zero_iff.mp hx))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Trapezoidal.avg n (fun σ => weight (size p.V (L.base t))
      (L.mark O σ t (O.symm x 2)).1 • pole O)) _).trans ?_
  rw [← avg_sub, power_eq h.vpos h.sound h.radius.1 hO ht]
  conv_rhs => rw [← add_halves (budget p)]
  refine add_le_add (norm_avg_le (h.deep_rank hO hx he)) ?_
  simp_rw [weight_scaled]
  rw [avg_smul_const, avg_smul, avg_smul, ← sub_smul, norm_smul, ← smul_sub,
    smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  unfold budget
  pay [h.facts, h.marker t ht O hO _ hz, norm_pole O,
    size_pos h.vpos (h.safe t).toOrdered, h.depth_small t]

lemma unit {A} (hA : A ⊆ closedBall 0 R) :
    ∃ F, UnitHeat p r k A (S ^ (10 ^ 10 : ℝ)) (budget p) (mass p.V L n) F := by
  obtain ⟨F, hF, hs⟩ := exists_sweep h.good h.sound proper_axes (by decide : 0 < 3) h.grid
  have hp : S * n * (3 : ℕ) ≤ S ^ (10 ^ 10 : ℝ) := by
    norm_num
    pay [h.facts, h.card]
  refine ⟨F, hF.mono h.good hp, ?_, fun x hx => calibrated hs (h.err (hA hx))⟩
  intro t
  exact hs.view h.size h.sound proper_axes (by pay [h.facts]) hA rfl

end Batch

/-- Combine the two batches, calibrating by IVT.
Choose how much of the interval to use for the strong batch.
After warming up we have a covariance lower bound; positivity gives it also during
the second batch. -/
theorem run {L₁ L₂ n₁ n₂ A a b σ}
    (h₁ : Batch p r .weak L₁ G S R n₁)
    (h₂ : Batch p r .heat L₂ G S R n₂)
    (hT : r.Delivery p (S ^ (10 ^ 16 : ℝ)))
    (hA : A ⊆ closedBall 0 R)
    (hr : R ≤ r.seat) (hab : b - a ∈ Icc (G⁻¹) 1) (hσ : σ / p.h ∈ Icc G⁻¹ G) :
    ∃ F, Heated p r A a b σ F := by
  obtain ⟨W, hw⟩ := h₁.unit hA
  obtain ⟨U, hu⟩ := h₂.unit hA
  have hw' := h₁.weak rfl
  have hu' := h₂.heat rfl
  have hf := h₁.facts
  have hb : 0 < b - a := by pay [hf, hab.1]
  let Q := S ^ (10 ^ 10 : ℝ)
  have hq : 1 ≤ Q := by unfold Q; pay [hf]
  have hhalf : Q⁻¹ ≤ 1 / 2 := by unfold Q; pay [hf]
  let f (e : ℝ) := (b - a) * ((1 - e) * mass p.V L₁ n₁ + e * mass p.V L₂ n₂)
  have hc : Continuous f := by unfold f; fun_prop
  have hlo : f Q⁻¹ ≤ σ ^ 2 := by
    have lo : 0 ≤ 1 - Q⁻¹ := sub_nonneg.mpr (hhalf.trans (by norm_num))
    have hi : 1 - Q⁻¹ ≤ 1 := sub_le_self _ (by positivity)
    unfold f
    unfold Q at *
    pay [lo, hi, hf, hw', hu', hb, hab.2, hσ.1]
  have hhi : σ ^ 2 ≤ f (1 / 2) := by
    unfold f
    rw [sub_half]
    pay [hf, hw', hu', hb, hab.1, hσ.1, hσ.2]
  obtain ⟨e, he, hfσ⟩ := intermediate_value_Icc hhalf hc.continuousOn
    (show σ ^ 2 ∈ _ from ⟨hlo, hhi⟩)
  have he0 : 0 ≤ e := (inv_nonneg.mpr (zero_le_one.trans hq)).trans he.1
  have hd : 1 / 2 ≤ 1 - e := (sub_half _).ge.trans (sub_le_sub_left he.2 _)
  have hd' : 1 - e ≤ 1 := sub_le_self _ he0
  obtain ⟨F, hF⟩ := combine (a := a) (b := b) h₁.size h₁.good
    (hA.trans (closedBall_subset_closedBall hr))
    hT hw hu hq (hhalf.trans hd) he.1 (sub_add_cancel ..)
    (by unfold Q; pay [hf]) (by pay [hf, hab.1])
  refine ⟨F, hF.play, hF.closed, ?_, ?_⟩
  swap
  · intro x hx
    rw [hF.total x hx]
    conv_lhs => rw [← hfσ]
    unfold f
    rw [mul_smul, ← smul_sub, add_smul, add_sub_add_comm, mul_smul, mul_smul,
      ← smul_sub, ← smul_sub]
    have h₁ := hw.error x hx
    have h₂ := hu.error x hx
    unfold Batch.budget at h₁ h₂
    pay [hf, hab.1, hab.2, hd, hd', he0, he.2, h₁, h₂, hσ.1]
  intro t _
  rcases le_total t (a + (1 - e) * (b - a)) with ht | ht
  · exact .inl (hF.weak t ht)
  refine .inr ⟨(le_sub_iff_add_le'.mpr (le_trans (add_le_add_right ?_ _) ht)), ?_⟩
  · pay [hf, hab.1, hd]
  intro x hx y
  refine le_trans ?_ (Passive.inner_covariance_mono _ _ _ ht x y)
  rw [hF.first x hx, smul_apply, smul_apply,
    real_inner_smul_right, real_inner_smul_right]
  have low := inner_lower ((hw.error x hx).trans (by unfold Batch.budget; pay [hf, hw'])) y
  pay [hf, hab.1, hd, low, hw']

open Symbol hiding Depth
section
variable [Scale]

lemma symbol {r : RepresentativeSequence ℝ} {x : RepresentativeSequence Mark} {s : ℝ}
    (hr : r ≼ scalePower s) (hx : (fun i => (x i).1) ≼ scalePower s) :
    SymbolAt r (fun _ => indicator) x (scalePower (s + s)) := by
  have h : SymbolAt r (fun _ (m : Mark) => m.1) x (scalePower s) :=
    ⟨HAt.id.fst.weaken hr, hx⟩
  have h' := (h.map_const (transpCLM ℝ)).map_const
    (ContinuousLinearMap.apply ℝ R3 (unitVec 0))
  unfold indicator
  simp only [← dot_self, scalePower_add]
  exact h'.bilin_const h' (dotCLM ℝ)

variable {p : RepresentativeSequence Cell} {r : RepresentativeSequence Rig} {g s b : ℝ}

lemma rapid {f : RepresentativeSequence ℝ} (h : RigScale p r g s b) (hf : Rapid f) :
    Ev i, |f i| ≤ (p i).E ^ (-100 : ℝ) := by
  obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp h.poly
  filter_upwards [ha, rapid_iff_le_scalePower.mp hf (-a), h.numbers] with i ha hi hn
  have hv := (Real.le_norm_self _).trans ha
  rw [scalePower_neg, Pi.inv_apply, Real.norm_eq_abs] at hi
  pay [hn.facts, hv, hi]

lemma batches (h : RigScale p r g s b) (hk : k = .weak ∨ k = .heat) :
    Ev i, ∃ L n, Batch (p i) (r i) k L (scalePower g i) (scalePower s i) ((r i).aperture) n := by
  obtain ⟨L, n, hL, hm⟩ := RigScale.loop h k
  have hf : Ev i, flat (p i) (L i) ((r i).aperture) (n i) := by
    unfold flat
    nonstandard
    intro t ht O hO z hz
    apply rapid h
    apply hm.test (H := fun _ => indicator) (b := s + s)
    · internal i [ht, hO, hz]
      exact ⟨hO, ht, hz⟩
    intro σ x hx
    have hr : scalePower (-(10 ^ 4 * s)) ≼ scalePower s :=
      growth_scalePower (by linarith only [h.pos, h.opt])
    let c (i) := ((L i).mark (O i) (σ i) (t i) 0).1
    have hc : c ≼ scalePower s := by
      have nn : Ev i, 0 ≤ (r i).aperture := (h.seat).mono (fun i hs => by pay [hs])
      apply Growth.of_le
      internal i [hL, hO, nn]
      refine ((hL.basics _ hO (σ i) (t i)).ni _ ?_).trans (le_abs_self _)
      simp [nn]
    have hd : (fun i => (x i).1 - c i) ≼ scalePower s :=
      (hx.growth.trans hr).mono (holds_of_all fun i =>
        norm_fst_le (x i - (L i).mark (O i) (σ i) (t i) 0))
    exact symbol hr ((hd.add hc).congr (holds_of_all fun _ => sub_add_cancel ..))
  filter_upwards [hL, hf, h.numbers, hm.pos, hm.small, h.seat] with i hL hf hn hp hc hs
  rw [Asymptotic.Npow_mul_left_apply] at hL hc
  exact ⟨_, _, hn, hk, hL, ⟨by pay [hs], by pay [hs]⟩, hp, hc, hf⟩

end

end Heat

open Analysis.AsymptoticField Heat

/-- Heat scheduling. Eventually in rig scaling: for any active set
within scope and any legal duration and length σ, a heated loop
on that interval. -/
public theorem RigScale.heated [Scale] {p r g s k} (h : RigScale p r g s k) :
    Ev i, ∀ A ⊆ closedBall 0 (r i).scope, ∀ a b σ, b - a ∈ Icc (scalePower (-g) i) 1 →
      σ / (p i).h ∈ Icc (scalePower (-g) i) (scalePower g i) →
      ∃ F, Heated (p i) (r i) A a b σ F := by
  filter_upwards [batches h (Or.inl rfl), batches h (Or.inr rfl),
    RigScale.delivery h, h.seat]
  rintro i ⟨_, _, hw⟩ ⟨_, _, hu⟩ hd hs A hA a b σ hab hσ
  rw [Asymptotic.Npow_mul_left_apply] at hd
  rw [scalePower_neg] at hab hσ
  exact Heat.run hw hu hd (hA.trans (closedBall_subset_closedBall (by pay [hs])))
    (by pay [hs]) hab hσ

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
