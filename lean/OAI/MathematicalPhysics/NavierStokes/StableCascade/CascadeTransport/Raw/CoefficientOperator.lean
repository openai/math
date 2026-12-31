module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Cradle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Point
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Forecast


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport.Raw

open Set Analysis.AsymptoticField CapsuleExposure PacketTravel ParabolicEvolution
open scoped FastVector FastNormed

variable [Scale] [p : Params] {i : ℕ}

/-- Data supplied by a pod (unposed). Matrix and inverse treated as independent. -/
abbrev PodData := (Mat3 × R3) × (Mat3 × R3) × Mat3

def podData (r : Pod) (t : ℝ) : PodData :=
  ((r.arm t, r.center t), (r.speed t, r.velocity t), (r.arm t).inverse)

namespace PodData

variable (r : PodData)

abbrev arm := r.1.1
abbrev center := r.1.2
abbrev speed := r.2.1.1
abbrev velocity := r.2.1.2
abbrev inverse := r.2.2

def anchor (u : R3) := r.arm u + r.center

end PodData

abbrev MessageAt (i m : ℕ) := StableCascade.Sol m (scalePower (p.S 218) i)
abbrev Message (i : ℕ) := MessageAt i 1000200

/-- Relevant data on a slice:
`((vapor, group speed, wide jet), far wall, Main proxy, near wall in the cell)`.

Grades `m` (periodic far and proxy), `b` (near field)
matter only for norm estimates; the formulas are read at default grades. -/
abbrev Dial (i : ℕ) (m : ℕ := 1000200) (b : ℕ := grade) :=
  (Vapor ℝ × Sim ℝ × FrameRegistration.HighJet) × MessageAt i m × MessageAt i m × Sm b

/-- Forecast (including the landing normalization) and the two walls. -/
abbrev Pond (i : ℕ) := Forecast i × Lane × Fax.raw i

def dial (p : Pond i) (t : ℝ) : Dial i :=
  let ((v, s, _, h, f), n, z) := p
  ((vapor v t, sim s t, h t), z t, f t, n t)

def pond [Width] {l : Leg} (a : (Air l).raw i) (j : Cell (route l) i) : Pond i :=
  (prepare 1 l a.1, a.2.1 j, a.2.2)

def bump : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩

abbrev cloakScale := scalePower (0.45 * p.S 146)

def cloak (i : ℕ) (u : R3) := bump ((cloakScale i)⁻¹ • u)

theorem cloak_eq_one {u} (h : ‖u‖ ≤ cloakScale i) : cloak i u = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (scalePower_pos ..)]
  exact (inv_mul_le_one₀ (scalePower_pos ..)).mpr h

theorem cloak_eq_zero {u} (h : 2 * cloakScale i ≤ ‖u‖) : cloak i u = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (scalePower_pos ..)]
  exact (le_inv_mul_iff₀ (scalePower_pos ..)).mpr (by rw [mul_comm]; exact h)

namespace Dial

section

variable {m b : ℕ} (d : Dial i m b)

abbrev fog := d.1.1
abbrev speed := d.1.2.1
abbrev wide := d.1.2.2
abbrev far := d.2.1
abbrev proxy := d.2.2.1
abbrev near := d.2.2.2

def regrade (k l : ℕ) : Dial i k l :=
  (d.1, d.far.toSol k, d.proxy.toSol k, d.near.atOrder l)

end

variable (d : Dial i)

abbrev α := 1 + d.fog.1
abbrev pose := d.fog.2.1
abbrev main := d.fog.2.2
abbrev power := d.α / d.pose.2.1 ^ 2

def wind (x : R3) : R3 :=
  d.α • (VJet.eval d.wide ((PhysicalCascade.rc i)⁻¹ • x) + d.far x) +
    FrameRegistration.Raw.lin d.main (d.proxy (FrameRegistration.Raw.unput d.main x))

variable (r : PodData)

def pos (u : R3) : R3 := FrameRegistration.Raw.put d.pose (r.anchor u)

def vel (u : R3) : R3 :=
  FrameRegistration.Raw.dlin d.pose d.speed (r.anchor u) +
    FrameRegistration.Raw.lin d.pose (r.speed u + r.velocity) +
    WithLp.toLp 2 d.speed.2.2

def inv : Mat3 := r.inverse * (FrameRegistration.Raw.lin d.pose).inverse

def diffusivity : Mat3 :=
  (d.α * (scalePower Expo.visc i ^ 2)⁻¹) • (d.inv r * transp (d.inv r))

/-- Dry drift, before extending outside the packet region. -/
def drift (u : R3) : R3 :=
  d.inv r (d.wind (d.pos r u) - d.vel r u)

def dry (u : R3) : R3 :=
  d.drift r 0 + cloak i u • (d.drift r u - d.drift r 0)

def full (u : R3) : R3 :=
  d.dry r u + d.power • d.near u

end Dial

/-! ## Coefficient law -/

abbrev high := grade + 11

abbrev Throttle := Wire × Breeze high

/-- Formula on and off the leg. -/
structure Fueled (l : Leg) (r : Pod) (x : Pond i) (y : Throttle) : Prop where
  dry {t} (ht : t ∈ Ico l.start l.stop) (u) : y.2 t u = (dial x t).dry (podData r t) u
  drift {t} (ht : t ∈ Ico l.start l.stop) (u) : y.1.1 t u = (dial x t).full (podData r t) u
  diffusion {t} (ht : t ∈ Ico l.start l.stop) : y.1.2 t = (dial x t).diffusivity (podData r t)
  off {t} (ht : t ∉ Ico l.start l.stop) : y.1.1 t = 0 ∧ y.1.2 t = 0 ∧ y.2 t = 0

def throttle (l : Leg) (r : Pod) (x : Pond i) : Throttle :=
  Classical.epsilon (Fueled l r x)

/-- Room for the raw chord theorem: warm poses and crude price. -/
def Fueled.At (l : Leg) (x : Pond i) : Prop :=
  ‖x‖ ≤ PhysicalCascade.high 929.31 i ∧
    ∀ t ∈ Ico l.start l.stop, ‖vapor x.1.1 t - calm‖ ≤ 1 / 2

/-- Conservative lower diffusion length. -/
def cushion (i : ℕ) :=
  let r := MemoryGeometry.Root.system i
  (r.V * r.Q ^ 10 * r.h r.Em)⁻¹

abbrev throttlePrice := PhysicalCascade.high 929.32

structure Fueled.Prices (l : Leg) (r : Pod) (i : ℕ) : Prop where
  runs {x : Pond i} (hx : Fueled.At l x) : Fueled l r x (throttle l r x)
  bound {x : Pond i} (hx : Fueled.At l x) : ‖throttle l r x‖ ≤ throttlePrice i
  lip {x y : Pond i} (hx : Fueled.At l x) (hy : Fueled.At l y) :
    ‖throttle l r y - throttle l r x‖ ≤ throttlePrice i * ‖y - x‖
  chord {x y : Pond i} (hx : Fueled.At l x) (hy : Fueled.At l y)
      {s : ℝ} (hs : s ∈ Icc 0 1) :
    let f := throttle l r (i := i)
    ‖f (x + s • (y - x)) - f x - s • (f y - f x)‖ ≤
      throttlePrice i ^ 2 * s * ‖y - x‖ ^ 2
  viscosity {x : Pond i} (hx : Fueled.At l x) :
    let w := (throttle l r x).1
    ‖w.2‖ ≤ PhysicalCascade.vpow (-0.62) i ∧
    ∀ t ∈ Ico l.start l.stop, G w t = w.2 t ∧ cushion i ^ 2 • 1 ≤ G w t

def Fragrant (k : ℕ) (a : ℝ) (f : Fax.raw i) : Prop :=
  ∀ j ≤ k, ‖SmTime.order f j‖ ≤ a * PhysicalCascade.vpow 0.1 i ^ j

class ThrottleLaw : Prop where
  prices : Ev i, ∀ l r, Pod.Sound r (MemoryGeometry.Root.system i) l → Fueled.Prices l r i
  high (k : ℕ) :
    Ev i, ∀ l r, Pod.Sound r (MemoryGeometry.Root.system i) l → ∀ x : Pond i, Fueled.At l x →
      ∀ a : ℝ, 1 ≤ a → Fragrant k a x.1.2.2.2.2 → Fragrant k a x.2.2 →
      ‖(throttle l r x).2.atOrder k‖ ≤ throttlePrice i * a

end StableCascade.CascadeTransport.Raw

end

end OAI.MathematicalPhysics.NavierStokes
