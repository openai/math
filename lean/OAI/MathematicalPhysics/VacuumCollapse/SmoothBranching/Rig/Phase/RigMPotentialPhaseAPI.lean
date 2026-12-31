module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# The two phases of a pulse

Contracts for the phases in Mp1. The metric in the pulse frame is
`mink + k`. The amplitude A here **includes** the small factor;
thus the scale for k near the center, as well as A, is the square root
of b in the strong case, the square root of r in the weak case.

* `Base`, `Input`: field hypotheses for construction of phases
* `Strong`, `Weak`: properties of phases
* `Theory`: construction results

We work in the nonstandard regime of `Zoom`. Estimates are generally up
to subpowers of 1/b, through standard-order derivatives. There is no
width r in the strong result; space is measured directly in width units
and the phases need not be limited to a fixed polynomial window in advance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Profile EAlg Ultra Filter Set Zoom
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff Topology

sb_fix_matrix

def M (z : V 4) : ℝ := 1 + rad z

def Q (z : V 4) : ℝ := (z 0)^2 - sp z ⬝ᵥ sp z

def flux (n : V 3) (z : V 4) : ℝ :=
  1 / (M z)^2 + |U n z| / (M z * (M z + |Q z|))

abbrev Tensor := V 4 → Ten ℝ

def metric (k : Tensor) (z : V 4) : Mat 4 4 :=
  mat (Pulse.mink + k z)

def LL (n : V 3) (k : Tensor) (z : V 4) : ℝ :=
  bil (mat (k z)) (L n) (L n)

/-- Eikonal error. -/
def eik (k : Tensor) (u : V 4 → ℝ) (z : V 4) : ℝ :=
  bil (metric k z)⁻¹ (grad u z) (grad u z)

def quad (p : Profile) (k₂ : Tensor) (a : ℝ) : Tensor :=
  a • p.wave + a^2 • k₂

/-- Slightly enlarged amplitude domain. -/
def box (b : ℝ) : Set ℝ := {a | |a| ≤ b ^ (0.49 : ℝ)}

/-- Vacuum through quadratic order. -/
def Vacuum (p : Profile) (k₂ : Tensor) : Prop :=
  ∀ z, (fun a => Coord.ricci (metric (quad p k₂ a)) z) =o[𝓝 0] (fun a => a^2)

section
variable [Zoom]

/-! ## Field hypotheses -/

/-- Allow subpower losses in the space radius too. -/
abbrev slack (z : Hy (V 4)) := Budget.subpow 0 (b⁻¹ * M z)

/-- Decay hypotheses. In the double-null contraction,
the first derivative gains a line-integrable weight. -/
structure Radiating (f : Hy Tensor) : Prop where
  size (z : Hy (V 4)) : AllJetAt (slack z) (M z)⁻¹ f z
  null {n : Hy (V 3)} (hn : Ev (rad n = 1)) (z : Hy (V 4)) :
    AllJetAt (slack z) (flux n z) (fderiv ℝ (LL n f)) z

/-- Quadratic input. -/
structure Base (p : Hy Profile) (k₂ : Hy Tensor) : Prop where
  good : Ev (Good p)
  vacuum : Ev (Vacuum p k₂)
  first : Radiating (wave p)
  second : Radiating k₂

/-- Input for the strong construction: an amplitude family of fields,
with a quadratic splitting and controlled remainder. -/
def Input (p : Hy Profile) (k : Hy (ℝ → Tensor)) : Prop :=
  ∃ k₂ : Hy Tensor, ∃ k₃ : Hy (ℝ → Tensor), Base p k₂ ∧
    Ev (∀ a ∈ box b, k a = quad p k₂ a + a^3 • k₃ a) ∧
    (∀ a : Hy ℝ, Ev (a ∈ box b) → Radiating (k₃ a)) ∧
    ∀ j : ℕ, Ev (∀ a ∈ box b, ∀ z, TendsCAt j (𝓝[box b] a) k₃ (k₃ a) z)

/-! ## Phase properties -/

/-- Admissible temporal form. -/
structure Temporal (t : Hy (V 4)) : Prop where
  pos : Ev (rad (sp t) < t 0)
  margin : 1 ≲[subp] t 0 - rad (sp t)
  size : ‖t‖ ≲[subp] 1

/-- On the appropriate side of some temporal cut (with some overlap). -/
def Side (h : Hy Half) (z : Hy (V 4)) : Prop :=
  ∃ t : Hy (V 4), Temporal t ∧ max 0 (-Half.sign h * (t ⬝ᵥ z)) ≲[subp] 1

/-- Common regularity and normalization. -/
structure Regular (H : Hy HalfPhase) : Prop where
  cd (j : ℕ) : Ev (∀ h n, rad n = 1 → ContDiff ℝ j (H h n))
  zero : Ev (∀ h n, rad n = 1 → H h n 0 = 0)

/-- Difference of the phase covector from its value for a flat wave. -/
def bend (H : HalfPhase) (h : Half) (n : V 3) (z : V 4) : V 4 :=
  grad (H h n) z - tx 1 (-n)

/-- Weak phases: exact jump identity; eikonal equation through
quadratic order. -/
structure Weak [Depth] (p : Hy Profile) (A : Hy ℝ) (k : Hy Tensor) (H : Hy HalfPhase) : Prop
    extends Regular H where
  flat : Ev (A = 0 → ∀ h n, rad n = 1 → H h n = U n)
  size (z : Hy (V 4)) : AllJetAt subp (√r / M z ^ (0.99 : ℝ)) k z
  small {n : Hy (V 3)} (hn : Ev (rad n = 1)) {h : Hy Half} {z : Hy (V 4)} (hz : Side h z) :
    AllJetAt subp (√r / M z ^ (0.99 : ℝ)) (bend H h n) z
  error {n : Hy (V 3)} (hn : Ev (rad n = 1)) {h : Hy Half} {z : Hy (V 4)} (hz : Side h z) :
    AllJetAt subp (r ^ (1.5 : ℝ) / M z ^ (0.99 : ℝ)) (eik k (H h n)) z
  jump : Ev (∀ n, rad n = 1 → H .future n - H .past n = A^2 • phi p n)
  decay {n : Hy (V 3)} (hn : Ev (rad n = 1)) {z : Hy (V 4)}
    (hf : Side Half.future z) (hp : Side Half.past z) :
    AllJetAt subp (1 / M z ^ (0.99 : ℝ)) (grad (phi p n)) z
  value {n : Hy (V 3)} (hn : Ev (rad n = 1)) {h : Hy Half} {z : Hy (V 4)} (hz : Side h z) :
    H h n z - U n z ≲[subp] √r * M z ^ (0.01 : ℝ)

/-- Strong phases. On polynomial windows they solve the eikonal equation
to all orders, and the jump formula holds up to a cubic-size error.
They also furnish the end phases on entire seams. -/
structure Strong (p : Hy Profile) (A : Hy ℝ) (k : Hy Tensor) (H : Hy HalfPhase) : Prop
    extends Regular H where
  flat : Ev (A = 0 → ∀ h n, rad n = 1 → H h n = U n)
  endPhase (j : ℕ) {t : Hy (V 4)} (ht : Temporal t) :
    Ev (EndPhase j b A p t H)
  size {z : Hy (V 4)} (hw : ‖z‖ ≲[poly] 1) : AllJetAt subp (√b / M z) k z
  small {n : Hy (V 3)} (hn : Ev (rad n = 1)) {h : Hy Half} {z : Hy (V 4)}
    (hz : Side h z) (hw : ‖z‖ ≲[poly] 1) :
    AllJetAt subp (√b / M z) (bend H h n) z
  value {n : Hy (V 3)} (hn : Ev (rad n = 1)) {h : Hy Half} {z : Hy (V 4)}
    (hz : Side h z) (hw : ‖z‖ ≲[poly] 1) :
    H h n z - U n z ≲[subp] √b
  error {n : Hy (V 3)} (hn : Ev (rad n = 1)) {h : Hy Half} {z : Hy (V 4)}
    (hz : Side h z) (hw : ‖z‖ ≲[poly] 1) (j : ℕ) :
    AllJetAt subp (b ^ j) (eik k (H h n)) z
  angle {n m : Hy (V 3)} (hn : Ev (rad n = 1)) (hm : Ev (rad m = 1))
    {h : Hy Half} {z : Hy (V 4)} (hz : Side h z) (hw : ‖z‖ ≲[poly] 1) :
    ‖bend H h n z - bend H h m z‖ ≲[subp] √b * (‖n - m‖ + b)
  jump {n : Hy (V 3)} (hn : Ev (rad n = 1)) {z : Hy (V 4)}
    (hf : Side Half.future z) (hp : Side Half.past z) (hw : ‖z‖ ≲[poly] 1) :
    ‖grad (phi p n) z‖ ≲[subp] 1 ∧
      ‖bend H .future n z - bend H .past n z - A^2 • grad (phi p n) z‖ ≲[subp] b ^ (1.5 : ℝ)

/-- Family of strong phases. -/
structure Family (p : Hy Profile) (k : Hy (ℝ → Tensor)) (H : Hy (ℝ → HalfPhase)) : Prop where
  strong (A : Hy ℝ) (hA : A ≲[subp] √b) : Strong p A (k A) (H A)
  tends (j : ℕ) : Ev (∀ h, ∀ a ∈ box b, ∀ n, rad n = 1 → ∀ z,
    TendsCAt j (𝓝[box b] a ×ˢ 𝓝[{m | rad m = 1}] n)
      (fun y => H y.1 h y.2) (H a h n) z)

end

/-- Existence of phases (Mp1). The weak statement gives a single choice
function to permit batched use. -/
class Theory : Prop where
  weak [Zoom] [Depth] [Early] [Slow] :
    ∃ make : Profile → Tensor → ℝ → HalfPhase, ∀ {p : Hy Profile} {k₂ : Hy Tensor}
      {A : Hy ℝ}, Base p k₂ → A ≲[subp] √r → Weak p A (quad p k₂ A) (make p k₂ A)
  strong [Zoom] [Early] {p : Hy Profile} {k : Hy (ℝ → Tensor)} :
    Input p k → ∃ H : Hy (ℝ → HalfPhase), Family p k H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase
