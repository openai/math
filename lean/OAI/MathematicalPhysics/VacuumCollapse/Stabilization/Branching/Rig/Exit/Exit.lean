module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.EscapeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Quantitative escape certificates

The weights and escape data of Me3.1 (v), in the nonstandard
regime of `Rig.Zoom`. The smooth case takes weight 1 and scale 1;
the rough case takes scale r (pulse width) and a variable weight W.
Estimates are imposed after any dyadic recentering.

We request the rough data for the **actual trial metric**, while the
smooth data concern a reference metric at the same echo period.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Zoom Set MeasureTheory
open scoped ContDiff Matrix SmoothBranching.FastInstances

/-- Log frequency function; see `Damping.Escape`. -/
abbrev Symbol := V 4 × V 4 → ℝ

/-- Recentered symbol. -/
def F (j : ℤ) (f : Symbol) (z : V 4 × V 4) : ℝ :=
  f (dy j z.1, dy (-j) z.2)

def gradX (f : Symbol) (z : V 4 × V 4) : V 4 :=
  grad (fun y => f (y,z.2)) z.1

/-- Same annulus as in the correction norm estimates. -/
def ann : Set (V 4) := {x | rad x ∈ Icc (1/128) (1/5)}

variable [Zoom]

def rate : Hy ℝ := 1.0001 / (S : ℝ)

/-- Estimates on the working annulus. -/
structure Patch (B : Budget) (δ : Hy ℝ)
    (g : Hy Fabric) (W a : Hy (V 4 → ℝ)) (f : Hy Symbol) : Prop where
  one : Ev (∀ x ∈ ann, 1 ≤ W x)
  cost : ∃ w : Hy (ℝ → ℝ),
    Ev (Continuous w ∧ Integrable w ∧ (∀ t, 0 ≤ w t) ∧ ∀ x ∈ ann, W x ≤ w (x 0)) ∧
    (∫ t, w t) ≲[subp] 1
  size {x : Hy (V 4)} (hx : Ev (x ∈ ann)) : δ * W x ≲[subp] 1
  tempered {x y : Hy (V 4)} (hx : Ev (x ∈ ann)) (hy : Ev (y ∈ ann)) :
    W y ≲[subp] W x * (1 + ‖x - y‖ / δ)^10
  lower {x k : Hy (V 4)} (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1)
    (hn : Ev (bil (met g x)⁻¹ k k = 0))
    (ht : Ev (0 < ((met g x)⁻¹ *ᵥ k) 0)) :
    W x ≲[subp] Damping.D g a (x,k)
  exp {x k : Hy (V 4)} (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1) :
    Real.exp (f (x,k)) ≐[subp] 1
  Wjet {x : Hy (V 4)} (hx : Ev (x ∈ ann)) :
    AllJetAt subp (W x) (fun y => W (x + δ • y)) 0
  ajet {x : Hy (V 4)} (hx : Ev (x ∈ ann)) :
    AllJetAt subp 1 (fun y => a (x + δ • y)) 0
  dajet {x : Hy (V 4)} (hx : Ev (x ∈ ann)) :
    AllJetAt subp (W x) (fun y => grad a (x + δ • y)) 0
  fjet {x k : Hy (V 4)} (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1) :
    AllJetAt B 1 (fun y : V 4 × V 4 => f (x + δ • y.1, y.2)) (0,k)
  dfjet {x k : Hy (V 4)} (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1) :
    AllJetAt B (W x) (fun y : V 4 × V 4 => gradX f (x + δ • y.1, y.2)) (0,k)

/-- Escape data compatible with echo, and quantitative estimates. -/
structure Certificate (B : Budget) (δ : Hy ℝ) (p : Hy ℕ)
    (g : Hy Fabric) (W a : Hy (V 4 → ℝ)) (f : Hy Symbol) : Prop where
  echo : Ev (Echo p W)
  escape : Ev (Damping.Escape g p rate a f)
  local_escape : Ev (∀ j, Damping.Escape (recenter j g) p rate (recenter j a) (F j f))
  patch (j : Hy ℤ) : Patch B δ (recenter j g) (recenter j W) (recenter j a) (F j f)

/-- Smooth case. -/
def Smooth (p : Hy ℕ) (g : Hy Fabric) : Prop :=
  ∃ a : Hy (V 4 → ℝ), ∃ f : Hy Symbol, Certificate subp 1 p g (fun _ => 1) a f

variable [Depth]

def thin (b r W : ℝ) : ℝ := min (b ^ (0.39 : ℝ)) (b ^ (-0.61 : ℝ) * r * W)

/-- Bound on difference from the reference metric, with weight W. -/
def Thin (h : Hy Fabric) (W : Hy (V 4 → ℝ)) : Prop :=
  ∀ j : Hy ℤ, ∀ x : Hy (V 4), Ev (x ∈ ann) →
    JetAt subp 300 (thin b r (recenter j W x)) (fun y => recenter j h (x + r • y)) 0

/-- Rough case, including the comparison bound. -/
def Rough (p : Hy ℕ) (base g : Hy Fabric) : Prop :=
  ∃ W a : Hy (V 4 → ℝ), ∃ f : Hy Symbol,
    Certificate poly r p g W a f ∧ Thin (g - base) W

/-- Allowed trial perturbation, controlled in time L². -/
structure Trial (u : Hy Fabric) : Prop where
  cd : Ev (∀ x ∈ X, ContDiffAt ℝ 301 u x)
  cost : Ev (∀ j : ℤ, ∃ w : ℝ → ℝ,
    Continuous w ∧ (∫ t in Icc (-1 : ℝ) 1, w t ^ 2) ≤ r ^ (2.2 : ℝ) ∧
    ∀ x ∈ ann, jnorm 301 (fun y => recenter j u (x + r • y)) 0 ≤ w (x 0))

/-- Escape hypothesis for correction. -/
structure Safe (p : Hy ℕ) (base g : Hy Fabric) : Prop where
  smooth : Smooth p base
  rough {u : Hy Fabric} (hu : Trial u) (he : Ev (Echo p u)) :
    Rough p base (g + u)

/-! ## Outer shell hypothesis -/

namespace Outer

/-- Error type piece: the first derivative is already small. -/
def Light (Ω : Hy (Set (V 4))) (u : Hy Fabric) : Prop :=
  ∀ y : Hy (V 4), Ev (y ∈ Ω) → ‖fderiv ℝ u y‖ ≲[subp] b ^ (0.1 : ℝ)

/-- Wave type piece: approximate transversality and polarization
at a fixed null characteristic k, with m the frozen metric. -/
structure Beam (Ω : Hy (Set (V 4))) (m : Hy (Mat 4 4)) (D : Hy ℝ)
    (u : Hy Fabric) (k : Hy (V 4)) : Prop where
  freq : ‖k‖ ≐[subp] 1
  null : Ev (bil m⁻¹ k k = 0)
  small {y : Hy (V 4)} (hy : Ev (y ∈ Ω)) : ‖u y‖ ≲[subp] √b * r / D
  bound {y : Hy (V 4)} (hy : Ev (y ∈ Ω)) : ‖fderiv ℝ u y‖ ≲[subp] √b / D
  tangent {y v : Hy (V 4)} (hy : Ev (y ∈ Ω)) (hv : ‖v‖ ≲[subp] 1)
    (ht : Ev (k ⬝ᵥ v = 0)) :
    ‖fderiv ℝ u y v‖ ≲[subp] b ^ 10 / D
  polar {y v : Hy (V 4)} (hy : Ev (y ∈ Ω)) (hv : ‖v‖ ≲[subp] 1) :
    ‖EAlg.mat (fderiv ℝ u y v) *ᵥ (m⁻¹ *ᵥ k)‖ ≲[subp] b ^ 10 / D

abbrev neighborhood (x : Hy (V 4)) : Hy (Set (V 4)) := Metric.ball x (r / b ^ 6)

end Outer

/-- Local decomposition on a small neighborhood at an outer point,
after recentering. Used to control changes of frequency in the strong array.
Here g is the old metric, h a shell perturbation, D a (regularized and
normalized) distance to the nearest vertex. Require only where D/r
exceeds all powers of b⁻¹. -/
def Outer (g h : Hy Fabric) (x : Hy (V 4)) (D : Hy ℝ) : Prop :=
  let Ω : Hy (Set (V 4)) := Outer.neighborhood x
  ∃ (ι : Type) (s : Hy (Finset ι)) (u : Hy (ι → Fabric)),
    Nonempty ι ∧ Nat.cast s.card ≲[subp] 1 ∧
    Ev (∀ y ∈ Ω, h y = ∑ i ∈ s, u i y) ∧
    ∀ i : Hy ι, Ev (i ∈ s) →
      Ev (∀ y ∈ Ω, ContDiffAt ℝ 1 (u i) y) ∧
      (Outer.Light Ω (u i) ∨
        ∃ k : Hy (V 4), Outer.Beam Ω (met g x) D (u i) k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
