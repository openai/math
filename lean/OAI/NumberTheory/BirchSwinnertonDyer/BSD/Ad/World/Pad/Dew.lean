module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.HeatDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.DewPoint

/-!
# VHS field API

A tuple of nodes indexed by Hodge numbers. Build a point on their
complex wires by turning to an orthonormal Hodge frame.
We prove frame independence and the density estimate on disks.

## Conventions
Weight orientation matches lowering in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.NormalAt`.
No opposedness or monodromy required here.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

open VHS RS Metric

variable {α : Type} [Fintype α] [DecidableEq α]
variable {S : World} {I : Span}
variable {x : α → S.Pad I (Fin 2)}
variable {w : α → ℤ} {B g h : Matrix α α ℂ} {F : Fil α}

@[expose] def point
    (w : α → ℤ) (B : Matrix α α ℂ)
    (x : α → S.Pad I (Fin 2)) (F : Fil α) :
    S.Pad I (α × Fin 2) :=
  (multi x).turn (polarFrame w B F)

theorem turn_eq (hx : ∀ i, (x i).Node)
    (same : ∀ i j, w i = w j → x i = x j)
    (hg : Ortho w B F g) (hh : Ortho w B F h) :
    (multi x).turn g = (multi x).turn h := by
  exact Dew.turn_eq hx same hg hh

theorem point_eq (hx : ∀ i, (x i).Node)
    (same : ∀ i j, w i = w j → x i = x j)
    (hg : Ortho w B F g) :
    point w B x F = (multi x).turn g :=
  turn_eq hx same ((show Polar w B F from ⟨_,hg⟩).frame) hg

theorem point_disk (w : α → ℤ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : World} {I : Span} (x : α → S.Pad I (Fin 2)),
      (∀ i, (x i).Node) → (∀ i, (x i).Local) →
      ∀ {K E : ℝ}, 0 ≤ K → 0 ≤ E →
      (∀ i j, (x i).SPD (x j) K) →
      (∀ i j, w i = w j - 1 → H (x i, x j) ≤ E) →
      ∀ {B : Matrix α α ℂ} {V : ℂ → Fil α} (f : ℂ → S.Pad I (α × Fin 2)),
      ∀ {z : ℂ} {r : ℝ},
      (∀ t ∈ ball z r, ∀ g, Ortho w B (V t) g → f t = (multi x).turn g) →
      0 < r → (∀ t ∈ ball z r, GoodAt w B V t) →
      NiceAt f z ∧
      (∃ a ≤ (C / r)^2 * E, HasDensityAt ((prim S I _).mass f) z a) ∧
      LipschitzOnWith (C*(K+1)/r).toNNReal f (closedBall z (r/2)) := by
  exact Dew.point_disk w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
