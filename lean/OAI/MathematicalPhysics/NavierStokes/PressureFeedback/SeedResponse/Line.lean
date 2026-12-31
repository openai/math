module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Basic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke
public import OAI.Analysis.AsymptoticField.ComplexVector
public import OAI.Analysis.AsymptoticField.Integral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-! ## Complexification -/

abbrev VecC := Fin 3 → 𝓒

/-- Complexification of physical matrix action. -/
def act (F : AsymptoticMatrix3) (z : VecC) : VecC := cMat F *ᵥ z

/-- Without conjugation. -/
def dot (v : AsymptoticVector3) (z : VecC) : 𝓒 := cVec v ⬝ᵥ z

theorem dot_cVec (u v) : dot u (cVec v) = (u ⬝ᵥ v : 𝓡) := cVec_dot u v

theorem act_cVec (F) (u) : act F (cVec u) = cVec (F *ᵥ u) := (cVec_mulVec ..).symm

theorem dot_zero (u) : dot u 0 = 0 := dotProduct_zero _

theorem dot_sub (u) (a b) : dot u (a - b) = dot u a - dot u b := dotProduct_sub ..

theorem dot_add (u) (a b) : dot u (a + b) = dot u a + dot u b := dotProduct_add ..

theorem dot_mul (u) (c : 𝓒) (a) : dot u (c • a) = c * dot u a := dotProduct_smul ..

theorem sub_dot (u v) (a) : dot (u - v) a = dot u a - dot v a := by
  simp only [dot, map_sub, sub_dotProduct]

theorem add_dot (u v) (a) : dot (u + v) a = dot u a + dot v a := by
  simp only [dot, map_add, add_dotProduct]

theorem smul_dot (c : 𝓡) (u) (a) : dot (c • u) a = (c : 𝓒) * dot u a := by
  rw [dot, cVec.map_smulₛₗ]
  exact smul_dotProduct ..

theorem act_add (M) (a b) : act M (a + b) = act M a + act M b := mulVec_add ..

theorem act_mul (M) (c : 𝓒) (a) : act M (c • a) = c • act M a := mulVec_smul ..

theorem dot_act (u) (M) (a) : dot u (act M a) = dot (Mᵀ *ᵥ u) a := by
  rw [dot, dot, act, dotProduct_mulVec, cVec_mulVec, cMat_transpose, mulVec_transpose]

/-! ## Geometry and equation -/

/-- Squared modulus (in 𝓡, not a cost). -/
def cEnergy (z : 𝓒) : 𝓡 := (cre z) ^ 2 + (cim z) ^ 2

theorem norm_cEnergy (z : 𝓒) : ‖cEnergy z‖ = ‖z‖ ^ 2 := by
  rw [cEnergy, ← cabs_sq, norm_pow, norm_cabs]

/-- Energy profile in physical coordinates; ⊙ is the symmetrized
sum, not halved. Arguments: physical velocity of the wave at post
deformation; shear velocity; its second angle derivative; contour. -/
def energy (u : VecC) (v v'' : AsymptoticVector3) (f : 𝓒) : AsymptoticMatrix3 :=
  DifferentialLayer.odot (cre ∘ u) (cre ∘ u) + DifferentialLayer.odot (cim ∘ u) (cim ∘ u)
    + cEnergy f • DifferentialLayer.odot v v''

/-- Functions of time and shear angle. -/
abbrev TY (E : Type) := 𝓡 → 𝓡 → E

/-- Pair of displacement velocity and pressure. -/
abbrev Lag := TY (VecC × 𝓒)

/-- Primitive of the displacement velocity. -/
def displace (z : Lag) (start t y : 𝓡) : VecC :=
  intervalIntegral start t (fun u => (z u y).1)

/-- Wave data used in writing. See `Stage.Wave` for the equations. -/
structure Ray where
  z : Lag
  /-- Momentum coefficient in the vertical direction. -/
  m : 𝓡 → 𝓒
  /-- Contour. -/
  f : TY 𝓒
  /-- Cutoff for color. -/
  clip : 𝓡 → 𝓡

/-- Geometry as seen by a probe first harmonic.
`F,B`: post-shear deformation and its skew.
`v,v''`: physical shear velocity and its second angle derivative.
All on one line: time × shear angle. -/
structure Stage where
  tri : GramTriple
  F : TY AsymptoticMatrix3
  B : TY AsymptoticMatrix3
  v : TY AsymptoticVector3
  v'' : TY AsymptoticVector3
  /-- Derivative of the shear vorticity (in the application,
  time independent). -/
  edge : TY 𝓡

namespace Stage
variable (s : Stage)

/-- The symmetric stress readout of one ray (after disregarding launch
correction, applying a cutoff). -/
def color (r : Ray) (t : 𝓡) : AsymptoticMatrix3 :=
  r.clip t • intervalIntegral 0 1 fun y =>
    energy (act (s.F t y) (r.z t y).1) (s.v t y) (s.v'' t y) (r.f t y)

/-- Post-shear Gram. -/
def G (t y : 𝓡) : AsymptoticMatrix3 := (s.F t y)ᵀ * s.F t y

/-- Acting on a wave, the Gram gives the velocity part of wave momentum. -/
def p (z : Lag) (t y : 𝓡) : VecC := act (s.G t y) (z t y).1

variable (a t y : 𝓡)

/-- Both rows of the displacement velocity equation, at arbitrary frequency.
A single 'beat' (point in time and angle) of a solution with momentum source
value `h` and divergence source `dive`. -/
structure Beat (z : Lag) (h : VecC) (dive freq : 𝓒) : Prop where
  ni : NearlyInternalOn (fun u => (z u y).1) (uIcc a t)
  div : HasDerivAt (fun r => dot s.tri.ky (z t r).1)
    (dive - freq * dot s.tri.kx (z t y).1) y
  eqn : ∃ dy, HasDerivAt (fun r => (z t r).2) dy y ∧
    s.p z t y + act (s.B t y) (displace z a t y) =
      h + ((freq * (z t y).2) • cVec s.tri.kx + dy • cVec s.tri.ky)

variable [Params]

/-- Eigenvalue of probe-direction differentiation at the first harmonic. -/
def j : 𝓒 := cI * ShearAmplifier.mu

/-- Divergence-free solution on the span, at the first harmonic. -/
def Sol (I : Set 𝓡) (start : 𝓡) (z : Lag) (rhs : TY VecC) : Prop :=
  ∀ t ∈ I, ∀ y, s.Beat start t y z (rhs t y) 0 j

/-- Solution beat with vertical launch `m` and current contour `f` (launched `f₀`). -/
structure Strike (z : Lag) (m f f₀ : 𝓒) : Prop extends
    s.Beat a t y z (Pi.single 2 m) 0 j where
  contour : dot s.tri.ky (displace z a t y) = f - f₀
  curl : HasDerivAt (fun r => dot s.tri.x (s.p z t r))
    (j * dot s.tri.y (s.p z t y) - s.edge t y * f) y

/-- Vertical momentum launch in a ray. -/
def launch (r : Ray) (y : 𝓡) : VecC := Pi.single 2 (r.m y)

/-- Ray solution, including contour. -/
def Wave (I : Set 𝓡) (start : 𝓡) (r : Ray) : Prop :=
  ∀ t ∈ I, ∀ y, s.Strike start t y r.z (r.m y) (r.f t y) (r.f start y)

end Stage

/-! ## Local superposition of waves

The equations (including curl and contour) all superpose. We record
this even on one beat; here using only beats with zero divergence source.
-/

namespace Stage

variable (s : Stage) (a t y : 𝓡)

theorem p_add (z w) : s.p (z + w) t y = s.p z t y + s.p w t y :=
  act_add ..

theorem p_mul (z) (c : 𝓒) : s.p (c • z) t y = c • s.p z t y :=
  act_mul ..

variable {s a t y} {z w : Lag} {h k : VecC} {freq : 𝓒}

namespace Beat

theorem displace_add (g : s.Beat a t y z h 0 freq) (d : s.Beat a t y w k 0 freq) :
    displace (z + w) a t y = displace z a t y + displace w a t y :=
  intervalIntegral_add g.ni d.ni

private def action (c : 𝓒) : VecC →L[𝓡] VecC := c • .id _ _

theorem displace_mul (g : s.Beat a t y z h 0 freq) (c : 𝓒) :
    displace (c • z) a t y = c • displace z a t y :=
  intervalIntegral_clm g.ni (action c)

theorem add (g : s.Beat a t y z h 0 freq) (d : s.Beat a t y w k 0 freq) :
    s.Beat a t y (z + w) (h + k) 0 freq where
  ni := g.ni.add d.ni
  div := by
    simpa only [Pi.add_apply, Prod.fst_add, dot_add, mul_add, zero_sub, neg_add]
      using! g.div.add d.div
  eqn := by
    obtain ⟨x, dx, hx⟩ := g.eqn
    obtain ⟨r, dr, hr⟩ := d.eqn
    refine ⟨_, dx.add dr, ?_⟩
    rw [g.displace_add d, act_add, p_add, add_add_add_comm, hx, hr]
    simp only [Pi.add_apply, Prod.snd_add, mul_add, add_smul]
    abel

theorem smul (g : s.Beat a t y z h 0 freq) (c : 𝓒) :
    s.Beat a t y (c • z) (c • h) 0 freq where
  ni := g.ni.clm (action c)
  div := by
    simpa only [Pi.smul_apply, Prod.smul_fst, dot_mul, mul_left_comm freq c,
      zero_sub, ← mul_neg c] using g.div.const_mul c
  eqn := by
    obtain ⟨x, dx, hx⟩ := g.eqn
    refine ⟨_, dx.const_mul c, ?_⟩
    rw [g.displace_mul, act_mul, p_mul, ← smul_add, hx]
    simp only [smul_add, Pi.smul_apply, Prod.smul_snd, smul_eq_mul,
      mul_left_comm freq c, mul_smul]

end Beat

namespace Strike

variable [Params]
variable {m n f f₀ p p₀ : 𝓒}

theorem add (g : s.Strike a t y z m f f₀) (d : s.Strike a t y w n p p₀) :
    s.Strike a t y (z + w) (m + n) (f + p) (f₀ + p₀) where
  toBeat := by rw [Pi.single_add]; exact g.toBeat.add d.toBeat
  contour := by rw [g.displace_add d.toBeat, dot_add, g.contour, d.contour, sub_add_sub_comm]
  curl := by
    simp only [p_add, dot_add, mul_add]
    rw [add_sub_add_comm]
    exact g.curl.add d.curl

theorem smul (g : s.Strike a t y z m f f₀) (c : 𝓒) :
    s.Strike a t y (c • z) (c * m) (c * f) (c * f₀) where
  toBeat := by rw [← smul_eq_mul, Pi.single_smul']; exact g.toBeat.smul c
  contour := by rw [g.displace_mul, dot_mul, g.contour, mul_sub]
  curl := by
    simp only [p_mul, dot_mul, mul_left_comm _ c, ← mul_sub]
    exact g.curl.const_mul c

end Strike
end Stage

/-! ## Calibration -/

/-- The two rays, with the normalization coefficient for sensing. -/
structure Duo where
  plus : Ray
  minus : Ray
  /-- Reciprocal of the calibrated factor. -/
  amp : 𝓒

/-- Bound by a function of time, uniform in shear angle. -/
def Through {E : Type} [Norm E] (I : Set 𝓡) (f : TY E) (fee : 𝓡 → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y, ‖f t y‖ ≤ fee t

variable [Params]

open Real (exp)

/-- Ray requirements where a cell is writing.
The plus ray grows into the late-time signal, the minus ray senses
and decays (pressure needn't decay). Don't clip late on plus. `r` is rise on log scale. -/
structure Duo.Pair (p : Duo) (s : Stage) (I : Set 𝓡) (start : 𝓡) (r : 𝓡 → ℝ) (C : ℝ) : Prop where
  plus : s.Wave I start p.plus
  minus : s.Wave I start p.minus
  pz : Through I p.plus.z (fun t => C * exp (r t) / ‖ShearAmplifier.gain‖)
  pf : Through I p.plus.f (fun t => C * exp (r t) / ‖ShearAmplifier.gain‖)
  pm (y) : ‖p.plus.m y‖ ≤ C / ‖ShearAmplifier.gain‖
  mz : Through I p.minus.z (fun _ => C)
  mv : Through I (fun t y => (p.minus.z t y).1) (fun t => C / exp (r t))
  mf : Through I p.minus.f (fun t => C / exp (r t))
  mm (y) : ‖p.minus.m y‖ ≤ C
  pc : ∀ t ∈ I, ‖p.plus.clip t‖ ≤ C
  cut : ∀ t ∈ I, p.plus.clip t ≠ 1 → r t ≤ 0.9 * Expo.gain
  amp : ‖p.amp‖ ≤ C

/-- Controlled correction at the first harmonic. -/
structure Fix where
  z : Lag
  coeff : 𝓒

/-- A source in a line of the stage. -/
abbrev Source := TY VecC

namespace Fix
variable (c : Fix) (s : Stage) (I : Set 𝓡) (start stop : 𝓡)
  (p : Duo) (src : Source)

/-- Ordinary solver requirements, on a given source.
We can solve cheaply after subtracting a plus-ray launch. The coefficient
of this launch (relative to the plus ray) can include the full gain. -/
structure Works (C : ℝ) : Prop where
  sol : s.Sol I start c.z
    (fun t y => src t y - (ShearAmplifier.gain * c.coeff) • Stage.launch p.plus y)
  bound (D) : Through I src (fun _ => D) →
    ‖c.coeff‖ ≤ C * D ∧ Through I c.z (fun _ => C * D)

/-- Calibration on metric sources, where `M` varies the pre-shear geometry
and `dG` the Gram after the shear.
That is, we ask for a formula accurate to inverse gain, for the launch coefficient
that the solver peeled off in `Works`. Read by pairing against the minus color.
We allow arbitrary complex `a,b`; `p.amp` is for sensor normalization. -/
def Calibrated (M : 𝓡 → AsymptoticMatrix3) (dG : TY AsymptoticMatrix3) (C : ℝ) : Prop :=
  ∀ a b : 𝓒, (∀ t ∈ I, ∀ y, src t y =
    -act (dG t y) (a • (p.plus.z t y).1 + (p.amp * b) • (p.minus.z t y).1)) →
    ∀ D, (∀ t ∈ I, ‖M t‖ ≤ D) → Through I dG (fun _ => D) →
      ‖c.coeff - b * Stroke.pair start stop M (s.color p.minus)‖ ≤
        C * D * max ‖a‖ ‖b‖ / ‖ShearAmplifier.gain‖

end Fix

/-! ## Restricting the calibration data -/

variable {S U : Set 𝓡}

theorem Duo.Pair.trim {v : Duo} {stage start log cost cost'}
    (k : v.Pair stage U start log cost) (m : S ⊆ U) (h : cost ≤ cost') :
    v.Pair stage S start log cost' :=
  have g t : cost * exp (log t) / ‖ShearAmplifier.gain‖ ≤
    cost' * exp (log t) / ‖ShearAmplifier.gain‖ := by gcongr
  have i t : cost / exp (log t) ≤ cost' / exp (log t) := by gcongr
  {
    plus t ht := k.plus t (m ht)
    minus t ht := k.minus t (m ht)
    pz t ht y := (k.pz t (m ht) y).trans (g _)
    pf t ht y := (k.pf t (m ht) y).trans (g _)
    pm y := (k.pm y).trans (by gcongr)
    mz t ht y := (k.mz t (m ht) y).trans h
    mv t ht y := (k.mv t (m ht) y).trans (i _)
    mf t ht y := (k.mf t (m ht) y).trans (i _)
    mm y := (k.mm y).trans h
    pc t ht := (k.pc t (m ht)).trans h
    cut t ht := k.cut t (m ht)
    amp := k.amp.trans h
  }

theorem Fix.Calibrated.congr {v : Fix} {stage start stop duo src M A B cost}
    (k : v.Calibrated stage U start stop duo src M A cost)
    (m : ∀ t ∈ U, ∀ y, B t y = A t y) :
    v.Calibrated stage U start stop duo src M B cost :=
  fun a b u D h j => k a b (fun t ht y => by rw [← m t ht]; exact u t ht y) D h
    (fun t ht y => by rw [← m t ht]; exact j t ht y)

end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
