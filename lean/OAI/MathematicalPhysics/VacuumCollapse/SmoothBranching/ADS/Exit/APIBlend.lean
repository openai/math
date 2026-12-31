module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Perturbation regime for exit

Specification at the compact calibration stage
(ADd; ADS exit, and an ingredient in the ADS probe).

We take a core modeled on an exact scri compactification.
In its use with actual data the fields can have defects, and
in some uses the perturbation can be high frequency, not
even small in high norms.

`Blend` specifies the room to work in and the estimates we have.
Importantly, in high-frequency use:

* the milder connection and scale tractor are simply C⁰ close;
* a transverse-crossing estimate is *input*, in a form of bounded
  integrals along would-be generator curves (`Blend.along`);
* we have through-room on the early scri collar, with exact gauge
  normalization on scri. Not a claim of any fixed-width collar of
  exact asymptotically flat vacuum (for the AdS uses, a cutoff will
  have been made very close to scale zero).

Defects negligible at the exit-depth scale. All poly/cheap budgets
for the compact calibration are on a much smaller scale. What this
file abstracts is usage just of this regime; no block structure
or global configuration is needed here.

Predicates `Firm` (strong comparison, e.g. the AF box applications)
and `Varies` (continuous parameter dependence) are add-ons, not
implicit unless specified.

`Pad` and `Arcs` serve to delimit through-room for using calibration
through endpoints. They're standard; there'll be padding for every
sufficiently small positive margin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter Set Cartan Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### Budgets -/

structure Depth where
  h : Hy ℝ
  R : Hy ℝ
  h_pos : Ev (0 < h)
  tiny : h ≺ 1
  positive : Ev (0 < R)
  gap : 1 ≺[Budget.poly 0 h⁻¹] R

def Depth.cheap (z : Depth) := Budget.poly 0 z.h⁻¹
def Depth.large (z : Depth) := Budget.poly 0 z.R

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Depth.Affords (z : Depth) (k : ℕ∞ω) (f : Hy (E → F)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ k f x)
  bound (n : ℕ) (low : (n : ℕ∞ω) ≤ k) : jnorm n f x ≲[z.cheap] 1

def CloseJet (k : ℕ∞ω) (f g : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ n : ℕ, (n : ℕ∞ω) ≤ k → jnorm n (fun y => f y - g y) x ≺ 1

end

/-! ### Through-room -/

def Sleeve.Collar (l : Sleeve) (ρ : ℝ) : Set (V 4) :=
  {q | |q 0 - l.early| < ρ ∧ |zed q| < ρ}

namespace Model
variable (m : Model)

/-- Neighborhood of K, except one-sided at much of the bottom. -/
def Room (ρ : ℝ) : Set (V 4) :=
  {p | p ∈ Metric.thickening ρ m.K ∧
    (0 ≤ p 0 ∨ p ∈ Metric.thickening ρ m.Rim)}

def Arcs (δ : ℝ) : Set (V 4) :=
  {c | sp c ≠ 0 ∧ c 0 ∈ Ioo (m.edge (sp c) - δ) (1 + δ)}

/-- Standard margin to continue calibration into. -/
structure Pad (k : ℕ∞ω) (ρ δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < ρ
  small : δ < 1/10
  margin {c} : c ∈ m.Arcs δ → m.Margin k c
  exact_ {c} : c ∈ m.Arcs δ → ∀ᶠ p in 𝓝 (m.line.pos c), m.f.Exact k p
  mem {c} : c ∈ m.Arcs δ → m.line.pos c ∈ interior (m.Room ρ)
  sleeve {q} : q ∈ m.sl.Collar δ →
    m.sl.map q ∈ interior (m.Room ρ) ∧ m.f.Exact k (m.sl.map q) ∧
      m.sl.Gauge m.f k q ∧ m.sl.Still m.f q

/-- Near a standard point of the arc region. -/
def Arc (δ : ℝ) (c : Hy (V 4)) : Prop :=
  ∃ c' ∈ m.Arcs δ, ‖c - c'‖ ≺ 1

end Model

class PadAPI : Prop where
  pad {m : Model} {k ρ} : m.Valid k → 0 < ρ → ∀ᶠ δ in 𝓝[>] (0 : ℝ), m.Pad k ρ δ

/-! ### Fields -/

/-- Unsplit CEFE defect, with null norm target. -/
def Rig.defect (f : Rig) (p : V 4) : ℝ :=
  ‖CEFE.unsplitAt f.raw p 0‖ + |(f.raw p).I.dot (f.raw p).I|

/-- Tracks C¹ close to part of a standard calibration curve, within room. -/
def Shadow (m : Model) (ρ : ℝ) (c : V 4) (p : Hy (ℝ → V 4)) : Prop :=
  c ∈ m.Arcs ρ ∧
    ∀ t : Hy ℝ, Ev (t ∈ uIcc (c 0) 1) →
      Ev (p t ∈ m.Room ρ ∧ ContDiffAt ℝ 1 p t) ∧
      ‖p t - m.line.pos (tx t (sp c))‖ ≺ 1 ∧
      ‖deriv p t - pd 0 m.line.pos (tx t (sp c))‖ ≺ 1

structure Blend (m : Model) (k : ℕ∞ω) (ρ : ℝ) (z : Depth) (f : Hy Rig) : Prop where
  valid : m.Valid k
  low : 32 ≤ k
  pos : 0 < ρ
  regular (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) :
    Ev (∀ᶠ q in 𝓝 p, f.Regular k q)
  defect (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) : f.defect p ≺[z.large] 1
  raw (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) : z.Affords k f.raw p
  B (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) : z.Affords k f.B p
  near_B (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) : ‖f.B p - m.f.B p‖ ≺ 1
  near_I (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) : ‖f.I p - m.f.I p‖ ≺ 1
  along (c) (p : Hy (ℝ → V 4)) (tracks : Shadow m ρ c p) :
    (∫ t in (c 0)..1, (‖fderiv ℝ f.B (p t)‖ + ‖f.A (p t)‖)) ≲ 1
  sleeve : Ev (∀ q ∈ m.sl.Collar ρ,
    m.sl.Gauge f k q ∧ m.sl.Still f q ∧ (zed q = 0 →
      ∀ᶠ p in 𝓝 (m.sl.map q), f.Exact k p))

structure Firm (m : Model) (k : ℕ∞ω) (ρ : ℝ) (f : Hy Rig) : Prop where
  raw (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) : CloseJet k f.raw m.f.raw p
  B (p : Hy (V 4)) (mem : Ev (p ∈ m.Room ρ)) : CloseJet k f.B m.f.B p

/-- Strong convergence through the bottom (used with ray tracking). -/
structure Extended (m : Model) (k : ℕ∞ω) (ρ : ℝ) (f : Hy Rig) : Prop where
  cd (p : Hy (V 4)) (mem : Ev (p ∈ Metric.thickening ρ m.K)) :
    Ev (ContDiffAt ℝ k f.g p)
  close (p : Hy (V 4)) (mem : Ev (p ∈ Metric.thickening ρ m.K)) :
    CloseJet k f.g m.f.g p

/-- Ordinary continuous dependence through the room region.
Use e.g. with filter `𝓝[S] a`, target rig `F a`. -/
def Varies (m : Model) (ρ : ℝ) {ι : Type*} (l : Filter ι) (F : ι → Rig) (f : Rig) : Prop :=
  ∀ p ∈ m.Room ρ,
    TendsCAt ∞ l (fun i => (F i).raw) f.raw p ∧ TendsCAt ∞ l (fun i => (F i).B) f.B p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
