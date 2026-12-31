module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterAPI
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Propagation from the center end and turns

For a single angular cutoff and frequency (PRS I.C and SB Rb), we need
propagation on the primary, up to (not including) the horizon:

* forced Ricci solving with vanishing data;
* homogeneous solving with prescribed data for the state at the
  center end and gas at the turns;
* their analytic and compact structure, for continuation.

We take snapshots at a potential value `0 < r < 1`, after crossing the
turn range. Continuous turn data are sufficient for snapshots; classical
solutions use higher regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Function Set Filter Sphere
open scoped Topology FastInstances FastInstances.Normed Tempo

variable {m : ℕ}

/-- Homogeneous snapshot operator. -/
abbrev Box (m : ℕ) :=
  State m × BandData m →L[ℂ] State m × BandData m × BandData m

/-- Snapshot (between turns and horizon), in ordinary unweighted fields.
Second and third slots: transverse and tail packets. -/
def snap (p : Pair) (i : Bool) (P : Profile m) (r : ℝ) :
    State m × BandData m × BandData m :=
  let y := p.yOf i r
  let q := (p.rad i).q y
  (P.state y, Packet.mk fun e => P.gas y (Pair.zTr q e),
    Packet.mk fun e => P.gas y (Pair.zTail q e))

/-- Turn input to transverse snapshot slot. -/
def block (L : Box m) : BandData m →L[ℂ] BandData m :=
  (ContinuousLinearMap.fst ..).comp ((ContinuousLinearMap.snd ..).comp
    (L.comp (ContinuousLinearMap.inr ..)))

theorem block_apply (L : Box m) (b : BandData m) :
    block L b = (L (0,b)).2.1 := rfl

structure Carries (p : Pair) (i : Bool) (lam : ℂ) (L : ℝ → Box m) : Prop where
  captures : ∀ (P : Profile m) s, P.Starts s →
    (∀ y ∈ Ioo (-4) (p.c i), ReducedAt (p.rad i) lam 1 0 P y) →
      ∃ b, (∀ r ∈ Ioo 0 1, snap p i P r = L r (s,b)) ∧
        (s = 0 → b = 0 → ∀ y ∈ Ioo (-4) (p.c i), P.IsAt y 0)
  realizes : ∀ (n : ℕ), 1 ≤ n → ∀ s (b : BandData m), ContDiff ℝ n b →
    ∃ P : Profile m, P.Starts s ∧
      (∀ y ∈ Ioo (-4) (p.c i), ReducedAt (p.rad i) lam n 0 P y) ∧
      (∀ r ∈ Ioo 0 1, snap p i P r = L r (s,b)) ∧
      ((∀ y ∈ Ioo (-4) (p.c i), P.IsAt y 0) → s = 0 ∧ b = 0)
  regular : ∀ r ∈ Ioo 0 1, ∀ (n : ℕ) s b,
    ContDiff ℝ n (L r (s,b)).2.1 → ContDiff ℝ n b
  fred : ∀ r ∈ Ioo 0 1, ∃ B : BandData m →L[ℂ] BandData m,
    Bijective B ∧ IsCompactOperator (block (L r) - B)
  vacuum : ¬p.Live → ∀ r ∈ Ioo 0 1, Bijective (block (L r))

abbrev Bundle (m : ℕ) := Pair → Bool → ℂ → ℝ → Box m

structure Good (L : Bundle m) : Prop where
  actual : ∀ p : Pair, p.Valid → ∀ i lam, Carries p i lam (L p i lam)
  hol : ∀ r ∈ Ioo 0 1, ∀ (E : Pair.Arc.Ext) A ρ ε, IsOpen A → E.Good A ρ ε →
    ∃ H : ℂ × ℂ → Box m, DifferentiableOn ℂ H (A ×ˢ univ) ∧
      ∀ a : ℝ, (a : ℂ) ∈ A → ∀ (p : Pair), p.Valid → ∀ i, E.Realizes i p a →
        ∀ lam, H (a,lam) = L p i lam r

class API : Prop where
  kernel : ∀ m, ∃ L : Bundle m, Good L
  forced {p : Pair} (hp : p.Valid) (i : Bool) (lam : ℂ) {m n : ℕ} (hn : 1 ≤ n)
      (F : Force m)
      (reg : ∀ y ∈ Ioo (-4) (p.c i), F.RegAt (p.rad i) n y)
      (zero : ∀ᶠ y in 𝓝[>] (-4), F.IsAt y 0)
      (dry : ∀ y ∈ Ioo (-4) (p.c i), ∀ z, 0 < z → F.gas y z = 0) :
    ∃ P, (∀ y ∈ Ioo (-4) (p.c i), ReducedAt (p.rad i) lam n F P y) ∧
      (∀ᶠ y in 𝓝[>] (-4), P.IsAt y 0) ∧
      ∀ y ∈ Ioo (-4) (p.c i), (∀ t ∈ Ioc (-4) y, F.state t = 0) → P.IsAt y 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn
