module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Core

/-!
# Resonant beat contract

Local version of Hj's resonance argument (V.J3–J4), separated
from geometry of public probes, realizability of variations and the
persistence argument.

Given a persistent dark field (`Shade`) and two probe packets interacting
at an event, examine the mixed variation at *difference* phase along
a testing ray called the arc. We ask for the conclusion on the exact
resonance sheet: the vertical derivative of `y` (optical variation of
the dark field) in the direction of the spatial phase gradient equals
the difference of the two evaluations of `y` at the probe gradients.
Note the RHS; this eliminates the gauge and allows us to compare
*y itself*, not only the Hessian-test. Later we'll vary the configuration
so these identities determine `y` locally on the full sky patch!

As hypotheses around the arc we use demodulation profiles with phases
globally extended, harmless where the packet variations are negligible.
Cells at vertices (central tests) have `Dark`. All first and mixed
differences are encoded as a grid, with polynomial estimates. Profiles
are imposed on the variation of the *metric* but not of the *dark field*.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Topology
open Ultra Generic Distr EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Phase notation -/

/-- A pair of real phases. -/
abbrev Phases := Bool → V 4 → ℝ

/-- For a pair of optical phases, sign convention (row +, column −). -/
def signed (ψ : Phases) : Phases := fun i => if i then -ψ i else ψ i

def diff (ψ : Phases) : V 4 → ℝ := ψ false - ψ true

def graph (φ : V 4 → ℝ) (x : V 4) : Sky := (x, sp (grad φ x))

structure Eik (g : Bichar.Met) (φ : V 4 → ℝ) (x : V 4) : Prop where
  sm : Sm φ x
  wav : ∀ᶠ t in 𝓝 x, Bichar.Wav (g t) (grad φ t)

/-- Covector direction as vertical vector at the arc. -/
def verticalOf (φ : V 4 → ℝ) (z : Sky) : Sky := (0, sp (grad φ z.1))

def vdiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : V 4 → ℝ) (f : Sky → E) (z : Sky) : E :=
  fderiv ℝ f z (verticalOf φ z)

def speed (g : Bichar.Met) (φ : V 4 → ℝ) (z : Sky) : ℝ :=
  fderiv ℝ φ z.1 (z.rayGen g).1

/-- Resonance identity, restricted to paths lying in the sheet
`speed=0` (for `diff ψ`) and nonstationary for every nonzero horizontal
null covector at `z`. Thus we can e.g. test on timelike lines. -/
def OnPath (a : Shade) (ψ : Phases) (z : Sky) : Prop :=
  ∀ (F : ℝ → Sky) (c : ℝ), F c = z → Sm F c →
    (∀ᶠ t in 𝓝 c, speed a.g (diff ψ) (F t) = 0) →
    (∀ k : V 4, bil (a.g z.1)⁻¹ k k = 0 → k ⬝ᵥ (fderiv ℝ F c 1).1 = 0 → k = 0) →
    (fun t => vdiff (diff ψ) a.y (F t)) =ᵈ[c]
      (fun t => a.y (graph (ψ false) (F t).1) - a.y (graph (ψ true) (F t).1))

/-! ## Profiles

`some i` for one of the two singles, `none` for the beat.
-/

def frequency (φ : Phases) : Option Bool → V 4 → ℝ
  | some i => φ i
  | none => φ false + φ true

def coeff {E : Type} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [UIdx] :
    Option Bool → Grid E → E
  | some i => Grid.first i
  | none => Grid.beat

/-- Demodulated chamber metric coefficient. -/
def profileG (φ : Phases) (j : Option Bool) [UIdx] (G : Grid Bichar.Met) (x : V 4) :
    Ten ℂ :=
  osc (K * frequency φ j x) •
    coeff j (fun b c i => (ten (G b c x) i : ℂ))

/-- Demodulated Hamiltonian coefficient. -/
def profileH (φ : Phases) (j : Option Bool) [UIdx] (G : Grid Bichar.Met) (z : Sky) : ℂ :=
  osc (K * frequency φ j z.1) *
    coeff j (fun b c => (Bichar.ham (G b c z.1) z.2 : ℂ))

/-- Leading mixed Hamiltonian after eliminating the two singles,
first the row then the column. -/
def beta (g : Bichar.Met) (φ : Phases) (h : Option Bool → Sky → ℂ) (z : Sky) : ℂ :=
  let s (t : Sky) := h (some false) t / speed g (φ false) t
  h none z +
    (vdiff (φ true) s z * h (some true) z - s z * vdiff (φ false) (h (some true)) z)

/-- Arc packet hypotheses. `φ` extends row, *signed* column phases
from the interaction through the arc (non-optical extension OK). -/
structure Profiles (g : Bichar.Met) (G : Hy (Grid Bichar.Met)) (φ : Phases)
    (z : Sky) (c r : ℝ) : Prop where
  phases (s : ℝ) : s ∈ uIcc c r → ∀ i,
    Sm (φ i) (flow g s z).1 ∧ speed g (φ i) (flow g s z) ≠ 0
  boundedG (s : ℝ) : s ∈ uIcc c r → ∀ j, CB .base (profileG φ j G) (flow g s z).1 1
  boundedH (s : ℝ) : s ∈ uIcc c r → ∀ j, CB .base (profileH φ j G) (flow g s z) 1
  limit : ∃ h : Option Bool → Sky → ℂ, (∀ j, CNear (profileH φ j G) (h j) z) ∧
    beta g φ h z ≠ 0

/-! ## Gate -/

structure Lit (a : Shade) (γ : Hy (Grid Shade)) (z : Sky) : Prop where
  good : a.Good z
  clear : a.Clear z
  fine : Fine γ z

def metrics (γ : Grid Shade) : Grid Bichar.Met := fun i j => (γ i j).g

/-- Central patch. -/
def Black (γ : Hy (Grid Shade)) (z : Sky) : Prop :=
  Nearby z (fun t => ∀ i j, (γ i j).Dark t)

def Lives (g : Bichar.Met) (s : ℝ) (z : Sky) : Prop :=
  Bichar.Lives g z.t z.phase (z.t + s)

/-- Packet on a segment of one probe ray from `x`. `b` the elapsed
time of the central endpoint (before or after the event). -/
structure Segment (a : Shade) (γ : Hy (Grid Shade))
    (ψ : Phases) (x : V 4) (i : Bool) (b : ℝ) : Prop where
  nz : b ≠ 0
  lives : Lives a.g b (graph (ψ i) x)
  during (s : ℝ) : s ∈ uIcc 0 b →
    let t := flow a.g s (graph (ψ i) x)
    Lit a γ t ∧ Eik a.g (ψ i) t.1 ∧ graph (ψ i) t.1 = t ∧
    CB .base (profileG (signed ψ) (some i) (metrics γ)) t.1 1
  central : Black γ (flow a.g b (graph (ψ i) x))

def VerticalTest (f : Sky → ℝ) (t : Sky) : Prop :=
  ∃ v : V 3, fderiv ℝ f t (0, v) ≠ 0

/-- Arc and packet hypotheses. `c`, `r` are elapsed times of the central
and remote endpoints on the arc. Only used for a *single* configuration. -/
structure Hit (a : Shade) (γ : Hy (Grid Shade)) (ψ : Phases) (z : Sky) (c r : ℝ) : Prop where
  base : Ev (Grid.base γ = a)
  between : 0 ∈ uIoo c r
  during (s : ℝ) : s ∈ uIcc c r → Lives a.g s z ∧ Lit a γ (flow a.g s z)
  packets : ∃ φ : Phases, (∀ i, φ i =ᶠ[𝓝 z.1] signed ψ i) ∧
    Profiles a.g (metrics γ) φ z c r
  resonance : speed a.g (diff ψ) z = 0
  spacelike : 0 < bil (a.g z.1)⁻¹ (grad (diff ψ) z.1) (grad (diff ψ) z.1)
  vertical : VerticalTest (speed a.g (diff ψ)) z
  vertical_far (s : ℝ) : s ∈ uIcc c r → s ≠ 0 →
    VerticalTest (fun t => diff ψ (flow a.g (-s) t).1) (flow a.g s z)
  central : Black γ (flow a.g c z)
  endpoint : Nearby (flow a.g r z) (fun t => ∀ i j, (γ i j).y =ᵈ[t] 0) ∨
    (Fades a.g γ z r (diff ψ) ∧
      ∀ i, ∃ d : Hy ℝ, d ≺[poly] 1 ∧
        CB poly (profileH 0 (some i) (metrics γ)) (flow a.g r z) d)
  probe (i : Bool) : ∃ b, Segment a γ ψ z.1 i b

class HitAPI : Prop where
  onPath {a : Shade} {γ : Hy (Grid Shade)} {ψ : Phases} {z : Sky} {c r : ℝ} :
    Hit a γ ψ z c r → OnPath a ψ z

/-! ## Gauge calculus -/

/-- Subtract the Lie variation and corresponding optical variation. -/
def subGauge (a : Shade) (X : Sq (V 4 → V 4)) : Shade where
  g := a.g
  w := a.w - gauge a.g X
  y := a.y - qdot a.g X

def tracePart (g : Bichar.Met) (w : V 4 → Ten ℝ) (x : V 4) : ℝ :=
  tr (ten (g x)) (w x) / 4

/-- Some calculus of the gauge freedom. -/
class GaugeAPI : Prop where
  good_sub {a : Shade} {z : Sky} {X : Sq (V 4 → V 4)}
      (ha : a.Good z) (hX : Weak X z.1) :
      (subGauge a X).Good z

  conformal {a : Shade} {z : Sky} (ha : a.Good z) (hy : a.y =ᵈ[z] 0) :
      a.w =ᵈ[z.1] (fun x => tracePart a.g a.w x • ten (a.g x))

  /-- Gauge on an optical graph kills the double-null component. -/
  null_null {a : Shade} {x : V 4} {φ : V 4 → ℝ} {X : Sq (V 4 → V 4)}
      (ha : a.Good (graph φ x)) (hc : a.Clear (graph φ x)) (he : Eik a.g φ x)
      (hX : Weak X x) (h : (fun t => (subGauge a X).y (graph φ t)) =ᵈ[x] 0) :
      (fun t => let l := (a.g t)⁻¹ *ᵥ grad φ t
                bil (mat ((subGauge a X).w t)) l l) =ᵈ[x] 0

  /-- Gauge on the central patch. -/
  central {a : Shade} {γ : Hy (Grid Shade)} {z : Sky}
      (hbase : Ev (Grid.base γ = a)) (h : Fine γ z) (hd : Black γ z) :
      ∃ X : Hy (Grid (Sq (V 4 → V 4))), ∃ V : Sq (V 4 → V 4),
        Ev (∀ [Distr.RIdx], Grid.base X = V) ∧ Mild X z.1 ∧
        Nearby z (fun t => ∀ i j, (subGauge (γ i j) (X i j)).y =ᵈ[t] 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat
