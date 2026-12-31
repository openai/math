module

public import OAI.MathematicalPhysics.NewtonianGravity.Setting
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs

/-!
# Placement rules for terminals (§T(iii))

Coarse and full placements in wide level coordinates. Both rules are explicitly
evaluable without any dynamical reference data; `n` is the size index
($\log_2 L$). At a given n, a header determines the coarse placement; a full
setting determines the full placement.

`designated side axis` is the nominal center for that terminal; the wide placements
must tend uniformly to this center. This lets later steps use the covered interior
bands guaranteed by the choice of centers. Terms `coarse` and `full` **do not**
refer to different levels of the band hierarchy.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open NC Filter

structure Rule (D : Dim) where
  coarse : ℕ → Header D → Side → Fin D.d → ℝ
  full : ℕ → Setting D → Side → Fin D.d → ℝ

structure CoarseSpec {D : Dim} (designated : Side → Fin D.d → Fin D.d → ℝ)
    (coarse : ℕ → Header D → Side → Fin D.d → ℝ) : Prop where
  close_coarse (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ h, Header.Fits h n → ∀ side,
      ‖coarse n h side - designated side (h.axis side)‖ ≤ ε
  runs_coarse {α : Type} {m : Mode} {C : Ctx α} {n : α → ℕ} {h : α → Header D}
      {side : α → Side} :
    C.Poly n → Runs m C n → Runs m C h → Runs m C side →
      RunsR m C (fun x => coarse (n x) (h x) (side x))

structure PlaceSpec {D : Dim} (k : Knobs) (designated : Side → Fin D.d → Fin D.d → ℝ)
    (r : Rule D) : Prop extends CoarseSpec designated r.coarse where
  close_full (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Fits k n → ∀ side,
      ‖r.full n s side - designated side (s.head.axis side)‖ ≤ ε
  error :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Fits k n → ∀ side,
      ‖r.full n s side - r.coarse n s.head side‖ ≤ (2 ^ n : ℝ) ^ (-0.1 * k.A)
  yaw :
    ∀ᶠ n in atTop, ∀ s t : Setting D, s.Fits k n → t.Fits k n →
      s.head = t.head → s.m0 = t.m0 → s.m1 = t.m1 → ∀ side,
      ‖r.full n s side - r.full n t side‖ ≤ (2 ^ n : ℝ) ^ (-1.1 * k.A)
  /-- Coarse placement stores n and the header, given the side.
  Separation even large compared to the coarse placement error. -/
  stores_header :
    ∀ᶠ n in atTop, ∀ n' ≥ n, ∀ h h', Header.Fits h n → Header.Fits h' n' →
      (n, h) ≠ (n', h') → ∀ side,
      (2 ^ n : ℝ) ^ (-0.05 * k.A) ≤ ‖r.coarse n h side - r.coarse n' h' side‖
  /-- Full placement stores all words, given n and side. -/
  stores :
    ∀ᶠ n in atTop, ∀ s t : Setting D, s.Fits k n → t.Fits k n → s ≠ t → ∀ side,
      (2 ^ n : ℝ) ^ (-1.8 * k.A) ≤ ‖r.full n s side - r.full n t side‖
  runs_full {α : Type} {m : Mode} {C : Ctx α} {n : α → ℕ} {s : α → Setting D}
      {side : α → Side} :
    C.Poly n → Runs m C n → Runs m C s → Runs m C side →
      RunsR m C (fun x => r.full (n x) (s x) (side x))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

noncomputable section

open scoped Real

variable {D : Dim}

/-- Nominal turn commanded up to the wide band. -/
def Setting.turn (s : Setting D) (k : Knobs) (n : ℕ) (out : Side) : ℝ :=
  bif out then 2 * π * s.turns k n else 0

end

end OAI.MathematicalPhysics.NewtonianGravity.Three
