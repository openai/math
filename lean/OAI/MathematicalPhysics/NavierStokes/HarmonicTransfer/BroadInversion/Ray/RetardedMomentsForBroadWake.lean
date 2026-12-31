module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.SpinJetsAndGateCondition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Retarded moments for the broad wake

Kernel hypotheses and normalized local model. Compare (A10.6), (A10.9),
(A10.11). We need only the "core" fold certificate. The amplitude budget
here also reflects the way rays are used for Jacobi displacement and
velocity. It interpolates the following cases:

* two derivatives requested: displacement moment;
* one derivative: displacement times angular speed, or velocity;
* none: displacement times squared speed, or velocity times speed.

For displacement, one expects kernel size `h B width`: `h B` from density,
and one length `width` from the second-order fundamental solution.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BroadInversion.Ray

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale]

/-! ## Geometry -/

/-- Point on a lifted ray, with delay:
`((((t,z),y),q),φ), d`. -/
abbrev Pt := ((((𝓡 × 𝓡) × 𝓡) × 𝓡) × 𝓡) × 𝓡

abbrev Pt.t (p : Pt) := p.1.1.1.1.1
abbrev Pt.z (p : Pt) := p.1.1.1.1.2
abbrev Pt.y (p : Pt) := p.1.1.1.2
abbrev Pt.q (p : Pt) := p.1.1.2
abbrev Pt.φ (p : Pt) := p.1.2
abbrev Pt.d (p : Pt) := p.2

def dMax : 𝓡 := -(100 * Time.start)

abbrev lag := Ioo (-1) (dMax + 1)

/-- The rectangular domain; on the portion outside `domain`
the integrand vanishes automatically if the input vanishes off the wake. -/
def rect : Set Pt := {p |
  p.t ∈ timeTile.dom ∧ p.y ∈ yBand.dom ∧ p.q ∈ qBand.dom ∧ p.d ∈ lag}

/-- `d` includes a short negative collar for derivatives at 0.
Inputs vanish outside the wake, so we only need kernel data where
the earlier axial coordinate lies near or inside the wake. -/
def domain : Set Pt := {p |
  p.t ∈ timeTile.dom ∧ p.y ∈ yBand.dom ∧ p.q ∈ qBand.dom ∧
  Bs / 2 < p.z ∧ Bs / 2 < p.z - p.d ∧ p.d ∈ lag}

def width (d : 𝓡) := max ‖B‖ ‖d‖

/-- Testing directions at delay `d`. -/
def cap (d : 𝓡) : Set Pt := {v |
  ‖v.t‖ ≤ width d / slack ∧ ‖v.z‖ ≤ width d / slack ∧
  ‖v.y‖ ≤ slack⁻¹ ∧ ‖v.q‖ ≤ ‖B‖⁻¹ ∧
  ‖v.φ‖ ≤ slack⁻¹ ∧ ‖v.d‖ ≤ width d / slack}

def skew (u d : 𝓡) : Set Pt :=
  cap d ∩ {v | ‖v.t - u * v.z‖ ≤ width d / (‖B‖ * slack)}

/-- Speed derivative direction -/
def eqDir : Pt := (((0, 1), 0), 0)

/-- Ray geometry. -/
structure Geometry where
  /-- Average reciprocal velocity: the earlier time is `t−d*τ`. -/
  tau : Pt → 𝓡
  /-- Phase increment per delay, including the factor minus angular mode. -/
  ang : Pt → 𝓡
  /-- Center reciprocal speed, `1` or `1/2`. -/
  u : 𝓡

namespace Geometry
variable (k : Geometry)

def err (p : Pt) := k.tau p - p.q⁻¹

/-- Centered detuning, measured in terms of the actual time delay. -/
def chart (p : Pt) (step : 𝓡) (p' : Pt) : V :=
  ((k.tau p' - k.tau p) / step, p'.y - p.y, p'.φ - p.φ)

/-- Local spin model (Taylor data at the ray point). The small-error
comparison need only hold on the slightly more specialized directions
`skew`, nearly glancing in the (t,z) output. -/
def HasModel (p : Pt) (R : ℝ) : Prop :=
  ∃ (b : V → 𝓡) (step a : 𝓡), SpinJet b ∧
    GoodStep step ∧ ‖a‖ = R ∧
    JetBound (skew k.u p.d)
      (fun p' => k.ang p' - a * b (k.chart p step p')) p
      (Real.exp (-0.001) * R)

/-- Local condition at points contributing to the integral.
The angular estimate also holds on the larger directions `cap`. -/
structure Local (p : Pt) (R : ℝ) : Prop where
  /-- Representative spin scale (may use `‖sig‖` if no rotation). -/
  lo : ‖sig‖ ≤ R
  hi : R ≤ Real.exp (-0.42)
  band : ‖p.q⁻¹ - k.u‖ ≤ slack / ‖B‖
  ang : JetBound (cap p.d) k.ang p R
  model : slack * ‖sig‖ < R → k.HasModel p R

/-- Density-independent geometry estimates. Includes the reciprocal speed
on the whole domain, even outside amplitude support
(needed to change variables). -/
structure Regular : Prop where
  center : k.u = 1 ∨ k.u = 1/2
  regTau : RegularOn k.tau domain
  regAng : RegularOn k.ang domain
  jetErr (p : Pt) (hp : p ∈ domain) : JetBound (cap p.d) k.err p (Real.exp (-0.25))

end Geometry

/-! ## Integral -/

abbrev Surf := (𝓡 × 𝓡) × 𝓡

/-- Vanishes through wake start or through initial time, even outside the slab. -/
def Vanishes (f : Surf → 𝓒) : Prop :=
  ∀ s : Surf, s.2 ∈ yBand.dom → (s.1.1 ≤ Time.start ∨ s.1.2 ≤ Bs) → f s = 0

structure Data extends Geometry where
  /-- Full amplitude including density. -/
  amp : Pt → 𝓒

/-- Price of differentiating an oscillatory kernel once. The B
comes from converting spacetime offsets to local detuning offsets. -/
def rate (d : 𝓡) (R : ℝ) := ‖B‖ * max R (width d)⁻¹

/-- Amplitude budget for a kernel on which we plan to spend j derivatives. -/
def size (j : ℕ) (d : 𝓡) (R : ℝ) :=
  slack * ‖hM‖ * ‖B‖ * width d * (rate d R) ^ (2 - j)

namespace Data
variable (k : Data)

/-- Hypotheses for the ray estimate (`Conclusion`). -/
structure Good (j : ℕ) : Prop where
  le : j ≤ 2
  geom : k.Regular
  reg : RegularOn k.amp domain
  bound : ∀ p ∈ domain, k.amp p ≠ 0 → ∃ R,
    k.Local p R ∧ JetBound (cap p.d) k.amp p (size j p.d R)

def input (p : Pt) : Surf := ((p.t - p.d * k.tau p, p.z - p.d), p.y)

def integrand (f : Surf → 𝓒) (p : Pt) :=
  k.amp p * wave (p.d * k.ang p) * f (k.input p)

def periodic (f : Surf → 𝓒) : Prop := ∀ s q d,
  (((s, q), 0), d) ∈ rect →
  Function.Periodic (fun φ => k.integrand f (((s, q), φ), d)) (2 * cpi)

/-- Retarded moment: integrate along rays, average in phase and
integrate in speed. -/
def moment (f : Surf → 𝓒) (s : Surf) :=
  (2 * cpi)⁻¹ • intervalIntegral qBand.lo qBand.hi (fun q =>
    intervalIntegral 0 (2 * cpi) (fun φ =>
      intervalIntegral 0 dMax (fun d => k.integrand f (((s, q), φ), d))))

end Data

/-! ## Geometry estimates -/

open Time
variable {d t z q v : 𝓡}

theorem domain_sub : domain ⊆ rect := by
  rintro p ⟨ht, hy, hq, -, -, hd⟩
  exact ⟨ht, hy, hq, hd⟩

theorem cont_t : Continuous Pt.t := continuous_fst.fst.fst.fst.fst
theorem cont_z : Continuous Pt.z := continuous_fst.fst.fst.fst.snd
theorem cont_y : Continuous Pt.y := continuous_fst.fst.fst.snd
theorem cont_q : Continuous Pt.q := continuous_fst.fst.snd
theorem cont_d : Continuous Pt.d := continuous_snd

theorem isOpen_rect : IsOpen rect :=
  (timeTile.isOpen.preimage cont_t).inter <|
    (yBand.isOpen_dom.preimage cont_y).inter <|
      (qBand.isOpen_dom.preimage cont_q).inter
        (isOpen_Ioo.preimage cont_d)

theorem isOpen_domain : IsOpen domain :=
  (timeTile.isOpen.preimage cont_t).inter <|
    (yBand.isOpen_dom.preimage cont_y).inter <|
      (qBand.isOpen_dom.preimage cont_q).inter <|
        (isOpen_lt continuous_const cont_z).inter <|
          (isOpen_lt continuous_const (cont_z.sub cont_d)).inter
            (isOpen_Ioo.preimage cont_d)

theorem dMax_pos : 0 < dMax :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) start_neg)

theorem norm_dMax : ‖dMax‖ = ‖emissionTimescale‖ := by
  rw [dMax, norm_neg, norm_mul, norm_ofNat_col, one_mul, norm_start]

theorem Icc_lag : Icc 0 dMax ⊆ lag :=
  Icc_subset_Ioo (neg_neg_of_pos zero_lt_one) (lt_add_one _)

theorem uIcc_lag : uIcc 0 dMax ⊆ lag := by
  rw [uIcc_of_le dMax_pos.le]; exact Icc_lag

theorem zero_lag : 0 ∈ lag := Icc_lag ⟨le_rfl, dMax_pos.le⟩

theorem norm_le_of_lag_nonpos (hd : d ∈ lag) (h : d ≤ 0) : ‖d‖ ≤ 1 :=
  (norm_neg d).symm.trans_le <|
    (norm_mono (neg_nonneg.mpr h) (neg_le.mp hd.1.le)).trans_eq norm_one

theorem norm_le_lag (hd : d ∈ lag) : ‖d‖ ≤ ‖emissionTimescale‖ := by
  rcases le_total d 0 with h | h
  · exact (norm_le_of_lag_nonpos hd h).trans (by tfast)
  refine (norm_mono h hd.2.le).trans ((IsUltrametricDist.norm_add_le_max ..).trans ?_)
  rw [norm_dMax]
  tfast

theorem norm_le_width (d : 𝓡) : ‖d‖ ≤ width d := le_max_right ..

theorem B_le_width (d : 𝓡) : ‖B‖ ≤ width d := le_max_left ..

theorem width_pos (d : 𝓡) : 0 < width d := lt_of_lt_of_le (by tfast) (B_le_width d)

theorem width_le (hd : d ∈ lag) : width d ≤ ‖emissionTimescale‖ :=
  max_le (by tfast) (norm_le_lag hd)

theorem Bs_le (hz : Bs / 2 < z) : ‖Bs‖ ≤ ‖z‖ :=
  le_trans (by tfast) (norm_mono (by tfast) hz.le)

theorem width_le_z (hz : Bs / 2 < z) (hz' : Bs / 2 < z - d) (hd : d ∈ lag) :
    width d ≤ ‖z‖ := by
  refine max_le (le_trans (by tfast) (Bs_le hz)) ?_
  rcases le_total d 0 with h | h
  · exact (norm_le_of_lag_nonpos hd h).trans (le_trans (by tfast) (Bs_le hz))
  exact norm_mono h (sub_nonneg.mp (le_trans (by tfast) hz'.le))

theorem norm_le_velocity (hv : v ∈ Icc (1/5) 3) : ‖v‖ ≤ 1 :=
  (norm_mono (le_trans (by tfast) hv.1) hv.2).trans (by tfast)

theorem retarded_ok (ht : t ∈ timeTile.dom) (hd : d ∈ lag)
    (hv : v ∈ Icc (1/5) 3) (ht' : start ≤ t - d * v) : t - d * v ∈ timeTile.dom := by
  rcases le_total d 0 with h | h
  · apply Time.shift ht
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul]
    exact (ProductBound.le_one (norm_le_of_lag_nonpos hd h)
      (norm_nonneg _) (norm_le_velocity hv)).trans
      (by tfast)
  exact Time.ordConnected.out start_mem ht
    ⟨ht', sub_le_self _ (mul_nonneg h (le_trans (by tfast) hv.1))⟩

/-- Tile times fit well inside `(-∞, -start)`. -/
theorem lt_neg_start (ht : t ∈ timeTile.dom) : t < -start := by
  obtain ⟨s, hs, h⟩ := ht
  have ht' : t < emissionTimescale + s := sub_lt_iff_lt_add.mp <|
    col_lt (by tfast) (h.trans_lt radius_lt)
  refine (ht'.trans_le (add_le_add le_rfl hs.2)).trans ?_
  rw [stop, ← one_add_mul]
  have hlt : (1 : 𝓡) + 20 < clogN ^ 1 := by
    rw [show (1 : 𝓡) + 20 = ((21 : ℕ) : 𝓡) by norm_num, pow_one]
    exact natCast_lt_clogN _
  exact (mul_lt_mul_of_pos_right hlt (by tfast)).trans (lt_neg.mp (early_start.lt 1))

/-- At long lag we sample before `start`. -/
theorem retarded_start (ht : t ∈ timeTile.dom) (hd : dMax / 2 ≤ d)
    (hv : 1/5 ≤ v) : t - d * v < start := by
  rw [sub_lt_comm]
  have h : -start - start ≤ dMax / 2 * (1 / 5) := by
    rw [dMax]
    linarith only [start_neg]
  exact (sub_lt_sub_right (lt_neg_start ht) _).trans_le <|
    h.trans (mul_le_mul hd hv (by tfast) ((half_pos dMax_pos).le.trans hd))

theorem tau_mem (hq : q ∈ qBand.dom) (h : ‖v - q⁻¹‖ ≤ Real.exp (-0.25)) :
    v ∈ Icc (1/5) 3 := by
  have hy : q⁻¹ ∈ Icc (4 + 1/100)⁻¹ (1/2 - 1/100)⁻¹ :=
    ⟨inv_anti₀ (qBand.pos hq) (qBand.bounds hq).2.le,
      inv_anti₀ (by norm_num) (qBand.bounds hq).1.le⟩
  obtain ⟨a, b⟩ := near_Icc hy (h.trans_lt (by tfast))
  exact ⟨le_trans (by norm_num) a.le, b.le.trans (by norm_num)⟩

theorem Geometry.Regular.vel {k : Geometry} (hk : k.Regular) {p : Pt} (hp : p ∈ domain) :
    k.tau p ∈ Icc (1/5) 3 :=
  tau_mem hp.2.2.1 (hk.jetErr p hp).norm

end HarmonicTransfer.BroadInversion.Ray

end

end OAI.MathematicalPhysics.NavierStokes
