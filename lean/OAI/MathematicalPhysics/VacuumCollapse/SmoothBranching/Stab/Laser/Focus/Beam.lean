module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Transport and diffraction at the focus: interface

[V] L6 produces an oscillating inverse on the pair of cones. Here is the
form we need. It is linear in a lower frequency field `w`. There are two
kinds of estimates on the correction `v`.

* Small residual applying a slowly varying wave operator `Q` to `v`.
* Small result of interacting the normalized jets with a coefficient `H`.
  Though this interaction has a very small L² norm in the exterior,
  near the core an angular negative norm is needed; encoded below
  using a divergence.

In particular the frequency-localization condition on the output only
concerns `v` itself (`Lift`). This lets the wave residual iteration use
the whole correction instead of many separate residual terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory

/-! ### Conventions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Core-rounded radius, agreeing with `radius` on `K*r ≥ 2`. -/
def rr (K : ℝ) (x : X) : ℝ :=
  K⁻¹ + Real.smoothTransition (K * radius x - 1) * (radius x - K⁻¹)

abbrev Magnify (b : Budget) (s r : Hy ℝ) (x : Hy X) (A : Hy ℝ) (u : Hy (X → E)) : Prop :=
  SmoothJetAt b A (fun y => u (zoom s r x y)) 0

def rot (i j : Fin 3) (f : X → E) (x : X) : E :=
  x i.succ • pd j.succ f x - x j.succ • pd i.succ f x

/-- Ideal normalized jets of an infinitesimal phase shift.
If the carrier at phase `Kφ` is `wavelet A (Kφ)`, these are the leading
jets of its variation when `Kφ` varies. -/
def ideal (K : ℝ) (i : Bool) (x : X) (A : E × E) : Jet2 E :=
  let ξ := grad (cone i) x
  let θ := K * cone i x
  let h := wavelet A (θ + Real.pi / 2)
  ((h, modGrad ξ (-wavelet A θ)), topHess ξ (-h))

variable (W : Scale)

/-- Pointwise interpretation of L² estimates normalized for measure
`R⁻³ dt dx`. See `Ultra.Major`: interprets a predicate binding a
hyperpoint `x` and an amplitude (arbitrary common L² envelope). -/
abbrev RingMajor (P : Hy X → Hy ℝ → Prop) : Prop :=
  Major volume (fun x B => P x (rr W.K x * √(rr W.K x) * B))

def h : Hy ℝ := W.a ^ 3 * √W.a

/-- Exterior for wave/phase identities. -/
def Exterior (x : Hy X) : Prop := Ev ((Real.log W.K) ^ 2 < W.K * radius x)

/-! ### The diffraction problem -/

structure Beam (I : Type) where
  Q : X → LC I ℝ
  H : X → LC I ℝ
  amp : Bool → X → (I → ℝ) × (I → ℝ)
  trace : Bool → ℝ × V 3 → (I → ℝ) × (I → ℝ)
  /-- For the linear form λ on each branch. -/
  coeff : Bool → X → I → ℝ

namespace Beam

variable {I : Type} [Fintype I]
local notation "U" => I → ℝ

section
variable (B : Beam I)

def G (x : X) : Mat 4 4 := (B.Q x).a

def coneAmp (i : Bool) (θ : ℝ) (x : X) : U :=
  (radius x)⁻¹ • wavelet (B.amp i x) θ

def forcing (K : ℝ) (w : X → U) (x : X) : U :=
  ∑ i : Bool, (B.coeff i x ⬝ᵥ w x) • B.coneAmp i (K * cone i x) x

end

variable (B : Hy (Beam I))

/-- Optical and coefficient hypotheses at a point in the patch. -/
structure At (x : Hy X) : Prop where
  symm : Ev (B.G x).IsSymm
  optical : Ev (0 < radius x → ∀ i, symb (B.G x) (grad (cone i) x) = 0)
  flat_core : Ev (W.K * radius x ≤ 1 → B.G x = eta 4)
  metric : Magnify W.sub 1 (rr W.K x) x (rr W.K x + W.a^2) (fun z => B.G z - eta 4)
  metric_base : Magnify Budget.base 1 (rr W.K x) x (rr W.K x + W.a) (fun z => B.G z - eta 4)
  low : Magnify W.sub 1 (rr W.K x) x (1 + W.a^2 / rr W.K x) (fun z => (B.Q z).2)
  hnorm : Ev (ContDiffAt ℝ ∞ B.H x) ∧ ‖B.H x‖ ≲[W.sub] 1
  ang (j k : Fin 3) :
    ‖rot j k B.H x‖ ≲[W.sub] 1 + W.a^2 * W.K * rr W.K x
  amp : Exterior W x → ∀ i, Magnify W.sub 1 (rr W.K x) x 1 (B.amp i)
  coeff : Exterior W x → ∀ i, Magnify W.sub 1 (rr W.K x) x 1 (B.coeff i)
  trace : ∀ i (n : Hy (V 3)), Ev (rad n = 1) →
    SmoothJetAt W.sub 1 (B.trace i) (x 0, n)
  matching : Ev (∀ n, rad n = 1 → B.trace true (x 0, n) = -B.trace false (x 0, -n))
  axis : Exterior W x → ∀ i,
    ‖B.amp i x - B.trace i (cone i x, dir (sp x))‖ ≲[W.sub] rr W.K x + W.a^2
  transport : Exterior W x → ∀ i (θ : Hy ℝ),
    ‖(B.Q x).transport (jCov (cone i) x) (j1 (B.coneAmp i θ) x)‖
      ≲[W.sub] W.a^2 / (rr W.K x)^2
  ideal : Exterior W x → ∀ i,
    ‖(B.H x).resid (ideal W.K i x (B.amp i x))‖
      ≲[W.sub] W.a^2 + (W.K * rr W.K x)⁻¹

variable (δ s : Hy ℝ) (time : Hy (X → ℝ))
variable (w v : Hy (X → I → ℝ))

/-- Problem parameters.

* Working size δ, with all standard constants available as margins.
* `s` controls a low-frequency saving, a small power of K⁻¹ (its precise
  value unimportant).
* `time`: the time variable defining the desired zero-past property. -/
structure Patch : Prop where
  small : Ev (0 < δ) ∧ δ ≺ 1 ∧ 1 ≲[W.sub] δ
  gain : Ev (0 < s) ∧ s ≺[W.sub] 1 ∧ W.a ≺[W.sub] s^100
  data (x : Hy X) : ‖x‖ ≲ δ → At W B x
  clock (x : Hy X) : ‖x‖ ≲ δ →
    Ev (ContDiffAt ℝ 1 time x) ∧ Near (𝓝 (tx 1 0)) (grad time x)

/-- Lower-frequency field tested by λ on each branch.
We solve approximately for the resulting oscillatory forcing. -/
structure Input : Prop where
  sm : Ev (ContDiff ℝ ∞ w ∧ HasCompactSupport w)
  supp (x : Hy X) : Ev (x ∈ tsupport w) →
    ‖x‖ ≲ δ ∧ Ev (h W ≤ radius x)
  past : Ev (∀ x, time x ≤ 0 → w x = 0)
  crude : ∃ A : Hy ℝ, A ≲[W.poly] 1 ∧ ∀ x : Hy X, Magnify W.sub (h W) (h W) x A w
  bounds : RingMajor W fun x M =>
    (‖w x‖ ≲[W.sub] M) ∧
    (rr W.K x * ‖grad w x‖ ≲[W.sub] M) ∧
    (rr W.K x ^ 2 * ‖boxJet (B.G x) (hess w x)‖ ≲[W.sub] M) ∧
    rr W.K x * ‖w x‖ ≲[W.sub] M * s^8

/-- Normalized jets. -/
def wavJet : Hy (X → Jet2 (U)) :=
  fun x => (rr W.K x / W.a) • scaleJ W.K⁻¹ (j2 v x)

def interaction : Hy (X → U) :=
  fun x => (B.H x).resid (wavJet W v x)

/-- Crudely the amplitude has slow time dependence. -/
def Lift : Prop :=
  ∃ A : Hy ℝ, A ≲[W.poly] 1 ∧
  ∃ c : Hy (X → (U) × (U)), ∀ x : Hy X, Ev (‖x‖ < δ) →
    Magnify W.sub (h W) (W.K⁻¹ ^ 2) x A c ∧ Ev (v x = wavelet (c x) (W.K * x 0))

def seam : Hy ℝ := W.a^2 / s

/-- The oscillatory corrector. No assertions outside the working patch.

`inner` says the interaction has the form
`(tiny + rotations(tiny))/(KR)` where tiny means small (in ring norms).
This is the only estimate where a derivative is given up.
-/
structure Output : Prop where
  lift : Lift W δ v
  past (x : Hy X) : Ev (‖x‖ < δ) →
    Ev (ContDiffAt ℝ ∞ v x ∧ (time x ≤ 0 → v x = 0))
  jets : RingMajor W fun x M => Ev (‖x‖ < δ) →
    ‖wavJet W v x‖ ≺₀[W.sub] M
  wave : RingMajor W fun x M => Ev (‖x‖ < δ) →
    rr W.K x ^ 2 * ‖(B.Q x).resid (j2 v x) - (W.a * W.K) • B.forcing W.K w x‖
      ≺₀[W.sub] M / W.a
  outer : RingMajor W fun x M => Ev (‖x‖ < δ ∧ seam W s / 4 ≤ radius x) →
    ‖interaction W B v x‖ ≺₀[W.sub] M * W.a^2
  inner : ∃ D : Hy (Fin 3 → Fin 3 → X → U),
    (∀ i j (x : Hy X), Ev (‖x‖ < δ ∧ radius x < seam W s / 2) →
      Ev (ContDiffAt ℝ 1 (D i j) x)) ∧
    RingMajor W fun x M => Ev (‖x‖ < δ ∧ radius x < seam W s / 2) →
      (∀ i j, ‖D i j x‖ ≺₀[W.sub] M) ∧
      ‖(W.K * rr W.K x) • interaction W B v x - ∑ i, ∑ j, rot i j (D i j) x‖
        ≺₀[W.sub] M

end Beam

class Diffraction : Prop where
  through {W : Scale} {I : Type} [Fintype I] {B : Hy (Beam I)} {δ s : Hy ℝ}
      {time : Hy (X → ℝ)} {w : Hy (X → I → ℝ)} :
    Beam.Patch W B δ s time → Beam.Input W B δ s time w →
      ∃ v : Hy (X → I → ℝ), Beam.Output W B δ s time w v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
