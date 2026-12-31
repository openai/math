module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStageCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Ray transport contracts

Compare ADS ysetup, weights and filters. Contracts here concern
**principal symbols**, before quantization.

* `Global`: global frequency weight, with very slow growth along
  the true flow.
* `Divides`: exact radial division; also empty conformal relation.
* `Transport`: Lyapunov matrices for leakage. Applied to the symbols
  of the angular generators and the full gradient. We give **both**
  a transport matrix and a positive metric. On the active interval
  one thus has a whole negative semidefinite form in the transport
  identity for the metric (indeed the construction can make this
  negative definite). This applies on redundant rows as well,
  and globally in phase space, not just on the characteristic.
  It allows a direct positive commutator argument with a
  resolvent-based filter.

Symbols involving the dispersion use smooth completions from each side;
identities involving it are required only on that side (see `onSide`).
Wall agreement of symbols sets up the rough calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open RM Ultra Action Years Matrix
open scoped Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Poisson bracket of a scalar and an E-valued symbol. -/
def poissonAct (a : ESU → V 4 → ℝ) (g : ESU → V 4 → E) : ESU → V 4 → E :=
  letI : HMul ℝ E E := ⟨(· • ·)⟩
  poisson a g

namespace Rays

abbrev Profile (E : Type) := ESU → V 4 → E
abbrev Split (E : Type) := Bool → Profile E

def free (s : Sense) : Profile ℝ :=
  fun _ => dPi ESU.eta s

def disp [StagePt] (s : Sense) : Split ℝ :=
  fun side p => dPi (splitMetric side p) s

/-- Derivation of transport in increasing past-time. -/
def drift [StagePt] (s : Sense) (side : Bool) (a : Profile E) : Profile E :=
  (-s.val) • poissonAct (disp s side) a

structure Twin [HPeriod] (b : Budget) (A : Hy ℝ) (f : Hy (Split E)) : Prop where
  symbol (side : Bool) : Symbol b A 0 (f side)
  seam : Ev (∀ p : ESU, ∀ ζ : V 4, ζ ≠ 0 →
    (ESU.z p = 0 ∨ |ζ 0| ≤ ‖ζ‖/100) → f true p ζ = f false p ζ)

def boosts : Profile (V 3) :=
  fun p ζ i => ζ ⬝ᵥ Z (.boost i) p

variable [Request] [Design] [Scene] [Stage]

class Divides : Prop where
  divide (s : Sense) :
    ∃ (a : Hy (Split (V 3))) (b : Hy (Split ℝ)),
      Twin .base kitSize a ∧ Twin .base kitSize b ∧
      Ev (∀ (side : Bool) (p : ESU), onSide side p → ∀ ζ : V 4, ζ ≠ 0 →
        disp s side p ζ - free s p ζ =
          a side p ζ ⬝ᵥ boosts p ζ + b side p ζ * free s p ζ)
  conformal (s : Sense) :
    ∃ c : Hy (Profile (V 3)), Symbol .base 1 0 c ∧
      Ev (∀ (p : ESU) (ζ : V 4), ζ ≠ 0 →
        poissonAct (free s) boosts p ζ = free s p ζ • c p ζ)

variable [Pace]

/-- A growing weight for the global frequency bound. -/
class Global : Prop where
  bound [Span] (ht : Ev TimeOK) (s : Sense) :
    ∃ (f : Hy (Profile ℝ)) (r : Hy ℝ),
      Symbol faint 1 1 f ∧ Ev (FrameHomog 1 f) ∧
      (1 ≲[faint] r) ∧ Ev (0 < r) ∧
      Ev (∀ (p : ESU) (ζ : V 4), ζ ≠ 0 →
        r * ‖ζ‖ ≤ f p ζ ∧
        f (ESU.mirror p) (ESU.mirrorRot p *ᵥ ζ) = f p ζ ∧
        ∀ side : Bool, onSide side p → foldTime p.1 ∈ hearth →
          disp s side p ζ = 0 →
          drift s side f p ζ ≤ iota / 10 * sigma * f p ζ)

end Rays

/-- Row indices, keeping the three boosts separate from
the remaining rows. -/
abbrev RayRow := Fin 3 ⊕ ((Fin 3 ⊕ Unit) ⊕ Fin 4)

def RayRow.index : RayRow ≃ (ZIdx ⊕ Fin 4) :=
  (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumAssoc _ _ _).symm.sumCongr (.refl _))

def RayRow.v (l w : ℝ → ℝ) (i : RayRow) (p : ESU) : V 4 :=
  match RayRow.index i with
  | .inl k => (l p.1)⁻¹ • Z k p
  | .inr k => (w p.1)⁻¹ • Pi.single k 1

def RayRow.j (l w : ℝ → ℝ) (p : ESU) (ζ : V 4) : RayRow → ℝ :=
  fun i => ζ ⬝ᵥ RayRow.v l w i p

namespace Rays

abbrev Form := Matrix RayRow RayRow ℝ

section

variable [StagePt]

/-- The matrix transport identities. The term involving `chi` permits
inactivity in the far reaches of the auxiliary time circle. -/
structure Flux (s : Sense) (l w : ℝ → ℝ) (chi : ESU → ℝ) (r : ℝ)
    (G U : Profile Form) (A F : Split Form) (B : Split (RayRow → ℝ)) : Prop where
  positive (p : ESU) (ζ : V 4) (hne : ζ ≠ 0) :
    G p ζ = r • (1 : Form) + (U p ζ)ᵀ * U p ζ
  motion (side : Bool) (p : ESU) (hp : onSide side p) (ζ : V 4) (hne : ζ ≠ 0) :
    drift s side (RayRow.j l w) p ζ =
      A side p ζ *ᵥ RayRow.j l w p ζ + disp s side p ζ • B side p ζ
  decay (side : Bool) (p : ESU) (hp : onSide side p) (ζ : V 4) (hne : ζ ≠ 0) :
    drift s side G p ζ + G p ζ * A side p ζ + (A side p ζ)ᵀ * G p ζ =
      (chi p / r)^2 • (1 : Form) - (F side p ζ)ᵀ * F side p ζ

end

variable [Request] [Design] [Scene] [Pace]

/-- Widths in two regimes: the growing threshold for the early and main
energy arguments, and the **decreasing** threshold for joint leakage.
`cost` bounds the inverse angular width; used to specify gains. -/
structure Scale [Span] (cost : Hy ℝ) (l w : Hy (ℝ → ℝ)) : Prop where
  shape : ∃ a : ℝ, (a = -1 ∨ a = iota) ∧
    Ev (∃ L W : ℝ, 0 < L ∧ 0 < W ∧
      ∀ t : ℝ, l t = L * Real.exp (iota * slow t) ∧ w t = W * Real.exp (a * slow t))
  angular (t : Hy ℝ) : (l t)⁻¹ ≲[faint] cost
  comparison (t : Hy ℝ) : l t ≲[faint] w t

variable [Stage]

class Transport : Prop where
  lyapunov [Span] (ht : Ev TimeOK) {cost : Hy ℝ} {l w : Hy (ℝ → ℝ)}
    (width : Scale cost l w)
    {cut : Hy (ESU → ℝ)}
    (small : Coeff faint 1 cut)
    (off : Ev (∀ p : ESU, foldTime p.1 ∉ hearth → cut p = 1)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ (r ≐[faint] 1) ∧ ∀ s : Sense,
      ∃ (G U : Hy (Profile Form)) (A F : Hy (Split Form)) (B : Hy (Split (RayRow → ℝ))),
        Symbol faint 1 0 G ∧ Symbol faint 1 0 U ∧
        Twin faint 1 A ∧ Twin faint 1 F ∧ Twin faint cost B ∧
        Ev (Flux s l w cut r G U A F B)

end Rays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
