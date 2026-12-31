module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthDrives
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase

/-!
# Low prescriptions

Ideal spots are computed with these inputs at reduced cap. We allow a
large expense on the drives in their external price units here, e.g.
to study their effect individually at unit scale. `Low.range` also
records how to test synchronization and plot behavior on these inputs.
See Send.1.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep

/-- Low drive input, positive fundamental at external drive price;
epoch index at usage (final gate). -/
abbrev LowDrive := Spout → ℤ → Profile

/-- Low prescription. -/
abbrev Low := LF × LowDrive

abbrev Low.lf (v : Low) := v.1
abbrev Low.drive (v : Low) := v.2

variable [Epoch]

def LowDrive.Good (cost : ℝ) (w : ℋ LowDrive) : Prop :=
  ∀ j : ℋ Spout, Ev (j ∈ drives) → ∀ n : ℋ ℤ, K.Rapid (6*q - a) cost (w j n)

def LowDrive.Sync (τ : RefTime) (v w : ℋ LowDrive) : Prop :=
  ∀ j : ℋ Spout, Ev (j ∈ drives) → ∀ n : ℋ ℤ, τ.has (mark n) →
    K.Similar (v j n) (w j (n + τ.epochs))

def LowDrive.Plots (k : PlotKind) (w : ℋ (ℝ → LowDrive)) : Prop :=
  ∀ j : ℋ Spout, Ev (j ∈ drives) → ∀ n : ℋ ℤ, K.Plots k (fun t => w t j n)

namespace Low

/-- Ideal-shot disk: LF cap `z`, cost `1.008`. Drive cap `6*q`
(subtract `a` for width labels), cost `-1000`. -/
structure Good (v : ℋ Low) : Prop where
  lf : LFGood z 1.008 v.lf
  drive : LowDrive.Good (-1000) v.drive

structure Sync (τ : RefTime) (u v : ℋ Low) : Prop where
  lf : τ.Agrees lfView u.lf v.lf
  drive : LowDrive.Sync τ u.drive v.drive

structure Plots (k : PlotKind) (v : ℋ (ℝ → Low)) : Prop where
  lf : lfView.Plot k (fun t => (v t).lf)
  drive : LowDrive.Plots k (fun t => (v t).drive)

end Low

def LowDrive.range (cost : ℝ) : Range LowDrive :=
  ⟨LowDrive.Good cost, LowDrive.Sync, LowDrive.Plots .arc⟩

def Low.range : Range Low :=
  ⟨Low.Good, Low.Sync, Low.Plots .arc⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
