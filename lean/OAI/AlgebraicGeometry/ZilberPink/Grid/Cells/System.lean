module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Parameters
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Sharp

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus

abbrev south (P : ℕ) : ℤ × ℤ := (-P,-P)
abbrev north (P : ℕ) : ℤ × ℤ := (P,P)

variable [M : World] [Arith M]

/-- Scale reading activity. -/
def pulse (k β : ★ ℝ) : ★ ℂ := (sExp (-(k ^ β)) : ★ ℝ)

structure Listen (β : ★ ℝ) : Prop where
  nonneg : 0 ≤ β
  limited : Limited β
  upper : st β < 1

variable [BandRules M]

def GridFrame.eta {k : ★ ℝ} {a : ★ Arena} {c : ℕ}
    (m : GridFrame k a c) (β : ★ ℝ) :=
  gap (scale (pulse k β) (m.node (1,0))) (m.node (0,0))

structure GridSystem (k : ★ ℝ) (a : ★ Arena) (c : ℕ) extends GridFrame k a c where
  marker (i : Ix) [Finite i.E] (K : Band) :
    Near (sLog k)
      (((cellAt W (0,0)).copies i).band K) (K.podium a rig i)
  node_inf (i j) : toGridFrame.node (i ⊓ j) = toGridFrame.node i ⊓ toGridFrame.node j
  node_sup (i j) : toGridFrame.node (i ⊔ j) = toGridFrame.node i ⊔ toGridFrame.node j
  ht_node (i) : tally (toGridFrame.node i) = i.1 + (i.2 : ★ ℝ)
  conj_node (i) : conj (toGridFrame.node i) = toGridFrame.node i.swap
  focused_node (P : ℕ) {i} :
    south P ≤ i → i ≤ north P → Focused (24*P) (toGridFrame.node i)
  exp_small {z : ★ ℂ} : z ≠ 0 → cnorm z ≤ sExp (-((c + 2 : ★ ℝ) * k)) →
    ∀ i j, scale z (toGridFrame.node i) ≤ toGridFrame.node j
  eta_lo {β} : Listen β → 1 - trim β ≤ toGridFrame.eta β
  eta_x {β} : Listen β → ∀ p q,
    gap (scale (pulse k β) (toGridFrame.node (p+1,q))) (toGridFrame.node (p,q)) = toGridFrame.eta β
  eta_y {β} : Listen β → ∀ p q,
    gap (scale (pulse k β) (toGridFrame.node (p,q+1))) (toGridFrame.node (p,q)) = toGridFrame.eta β

variable [Nonempty Arena]

@[implicit_reducible] def engineArena (e : ★ Engine) : ★ Arena := ☆(e.arena)
@[implicit_reducible] def engineK (e : ★ Engine) : ★ ℝ := ☆(e.k)
@[implicit_reducible] def sheet (s : ★ ScaleFamily) (e : ★ Engine) :
    Sheet (engineArena e) := ☆(s e)

/-- Grid theorem will give ∃ c ≥ 1, ∀ᵂ M, (BandRules ...) → GridConditions c. -/
def GridConditions (c : ℕ) : Prop :=
  ∀ k : ★ ℝ, Huge k → ∃ s : ★ ScaleFamily,
    ∀ e : ★ Engine, engineK e = k → ∃ m : GridSystem k (engineArena e) c, m.W = sheet s e

attribute [simp] GridSystem.ht_node GridSystem.conj_node

end OAI.AlgebraicGeometry.ZilberPink.Grid
