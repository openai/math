module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBFeedback

/-!
# Stabilization and transposition for outward chambers

This interface applies to the linear waves on outward chambers (PRS III.G1).
Finite-dimensional feedback is used in two ways. One can choose *physical*
actuations for stabilization under a density hypothesis. Or one can freely
use artificial stabilizing channels; this extra forcing is then smoothing
and permits comparison with the exact transpose in a backward problem. In
either case all channels can use displacement sensors before actuation:
`FIR` format.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ha Ground WJ MeasureTheory Set

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
open scoped ContDiff ENat

sb_fix_matrix

open Ultra

namespace FIR

variable {I : Type} [Fintype I] {d : FIR I} {r P : ℝ}

theorem Firm.back (h : d.Firm r P) (hP : 0 < P) : d.back.Firm r P :=
  ⟨h.nice.back hP, h.held.back⟩

theorem Firm.nice_one (h : d.Firm r P) : d.Nice P 1 :=
  h.nice.of_le (by norm_num [base])

end FIR

class FloorAPI : Prop where
  /-- Stationarity and regularity to high levels with a delay. -/
  post_high {I : Type} [Fintype I] {r P s : ℝ} {back : Bool}
      {L : Ground (LC I ℝ)} {d : FIR I} {k : ℕ} :
    Coast back r P L → d.Firm r P →
    Machine.threshold ≤ s → s + 1 ≤ k → L.Class k univ → d.Nice P k →
    (mach L (d.toDelay P)).Post (shop back r) P s

  /-- Proximity for low-norm stability. -/
  closer {I : Type} [Fintype I] {r P : ℝ} {d : FIR I} {d' : Hy (FIR I)} {ε : Hy ℝ} :
    d.Firm r P → Ev (d'.Firm r P) → Ev (d.Close d' ε) → ε ≺ 1 →
      (d.toDelay P).Closer (d'.toDelay P) 0 univ

  /-- Complex operator formula at classical waves. -/
  op_eq {I : Type} [Fintype I] {P : ℝ} {d : FIR I}
      (L : Ground (LC I ℝ)) {u : Ground (I → ℂ)} :
    d.Nice P 1 → 0 < P → u.Class 2 univ →
    op L (d.toDelay P) u = wcC L u + d.act P u

  slab_op_eq {I : Type} [Fintype I] {P : ℝ} {d : FIR I}
      (L : Ground (LC I ℝ)) {u : Ground (I → ℂ)} :
    d.Nice P 1 → 0 < P → u.Class 2 (Icc 0 P) →
    EqOn (op L (d.toDelay P) u) (wcC L u + d.act P u) (Icc 0 P)

  profile {I : Type} [Fintype I] {P : ℝ} {d : FIR I} {k : ℕ∞} :
    d.Nice P k → 0 < P → ∀ u, Profile k (d.act P u)

  in_ball {I : Type} [Fintype I] {r P : ℝ} {d : FIR I} :
    d.Firm r P → ∀ u, InBall r (d.act P u)

  twist {I : Type} [Fintype I] {P : ℝ} {d : FIR I} {k : ℕ∞}
      {z : ℂ} {u : Ground (I → ℂ)} :
    d.Nice P k → 0 < P → Twist P z u → Twist P z (d.act P u)

  price {I : Type} [Fintype I] {P C : ℝ} {d : FIR I} {k : ℕ∞}
      {u : Ground (I → ℂ)} :
    d.Nice P k → 0 < P → d.Bounded C → u.Class 0 (Icc 0 P) →
    ∀ t ∈ Icc 0 P, ∀ x, ‖d.act P u t x‖ ≤
      (Fintype.card I * √P * C^3) * dn (cell P) 1 u.uncurry

  iso {I : Type} [Fintype I] {P C D : ℝ} {d : FIR I} {k : ℕ∞}
      {m : ℕ} {u : Ground (I → ℂ)} :
    d.Nice P k → 0 < P → d.Bounded C →
    (∀ i, Iso m (Icc 0 P) (d.sender i) D) →
    u.Class 0 (Icc 0 P) →
    Iso m (Icc 0 P) (d.act P u)
      ((Fintype.card I * √P * C^2 * D) * dn (cell P) 1 u.uncurry)

  /-- IBP against reciprocal twist. -/
  slab_ibp {I : Type} [Fintype I] {P : ℝ} {z : ℂ} {u v : Ground (I → ℂ)} :
    0 < P → z ≠ 0 →
    u.Class 1 univ → u.Per univ → Twist P z u →
    v.Class 1 univ → v.Per univ → Twist P z⁻¹ v →
    ∀ i : Fin 4,
      (∫ x in cell P, u.uncurry x ⬝ᵥ pd i v.uncurry x) =
        -(∫ x in cell P, pd i u.uncurry x ⬝ᵥ v.uncurry x)

  /-- Bilinear transposition with same twist, due to time reversal. -/
  slab_green {I : Type} [Fintype I] [DecidableEq I]
      {P : ℝ} {z : ℂ} {u v : Ground (I → ℂ)} {q : DivLC I} {d : FIR I} :
    q.Nice P 2 → (∀ t x, (q.a t x).IsSymm) →
    d.Nice P 1 → 0 < P →
    u.Class 2 univ → u.Per univ → Twist P z u →
    v.Class 2 univ → v.Per univ → Twist P z v →
    (∫ x in cell P, v.uncurry (revT P x) ⬝ᵥ (op q.lc (d.toDelay P) u).uncurry x) =
      ∫ x in cell P, u.uncurry x ⬝ᵥ (op q.back.lc (d.back.toDelay P) v).uncurry (revT P x)

  /-- A source exclusion consequence of the expanding geometry. -/
  clear {I : Type} [Fintype I] {r R P : ℝ} {L : Ground (LC I ℝ)}
      {u : Ground (I → ℂ)} :
    Coast false R P L → 0.11 ≤ r → r ≤ R →
    Efflux (mach L .off).g (-1) (Icc r R) →
    u.Class 2 univ → u.Per univ → InBall R u →
    (∀ t x, rad x ∈ Icc r R → wcC L u t x = 0) →
    InBall r u

  /-- Choose forward channels suppressing ancient waves. -/
  tune {I : Type} [Fintype I] [DecidableEq I]
      {R P α : ℝ} {L : Ground (LC I ℝ)} :
    Coast false R P L →
    Icicle false R P L 1 α → Icicle false R P L 32 α → Icicle false R P L 40 α →
    ∃ d : FIR I, d.Firm R P ∧ d.Nice P ⊤ ∧
      (mach L (d.toDelay P)).Zero (fshop R) P 32 α

  /-- As `tune`, but with constrained actuations. The actuation
  region can be shrunk as allowed by the radial geometry; finitely
  many verticals can be excluded. -/
  play {I : Type} [Fintype I] [DecidableEq I] {r R P α : ℝ}
      {L : Ground (LC I ℝ)} {X : Set (V 3)} {S : Set (Ground (I → ℝ))} :
    Coast false R P L →
    Icicle false R P L 1 α → Icicle false R P L 32 α → Icicle false R P L 40 α →
    0.11 ≤ r → r ≤ R → Efflux (mach L .off).g (-1) (Icc r R) → X.Finite →
    Feedback.Play P (actRegion r X) S → (∀ s ∈ S, Profile base s) →
    ∃ d : FIR I, d.Firm R P ∧ d.Held (actRegion r X) ∧
      (∀ i, Profile ⊤ (d.sensor i)) ∧
      (∀ i < d.count, d.sender i ∈ S) ∧
      (mach L (d.toDelay P)).Zero (fshop R) P 32 α

  /-- Stability passes to the backward adjoint system. -/
  back_zero {I : Type} [Fintype I] [DecidableEq I] {r P : ℝ} {q : DivLC I} {d : FIR I} :
    q.Nice P 2 → Coast false r P q.lc → Coast true r P q.back.lc →
    d.Firm r P → Icicle false r P q.lc 32 0 →
    (mach q.lc (d.toDelay P)).Zero (fshop r) P 32 0 →
    (mach q.back.lc (d.back.toDelay P)).Zero (bshop r) P 32 0

theorem FloorAPI.post [FloorAPI] {I : Type} [Fintype I] {r P : ℝ} {back : Bool}
    {L : Ground (LC I ℝ)} {d : FIR I}
    (hl : Coast back r P L) (hd : d.Firm r P) :
    (mach L (d.toDelay P)).Post (shop back r) P Machine.threshold :=
  FloorAPI.post_high hl hd le_rfl (by norm_num [Machine.threshold, base]) hl.smooth hd.nice

section

variable [FloorAPI] {I : Type} [Fintype I] {P : ℝ} {d : FIR I}
  {u : Ground (I → ℂ)}

theorem FloorAPI.pair_act (hd : d.Nice P 1) (hP : 0 < P) (hu : u.Class 2 univ) :
    pairConj (d.toDelay P).actL u = d.act P u := by
  have h := FloorAPI.op_eq 0 hd hP hu
  rw [op_delay, LinearMap.add_apply, op_off _ hu] at h
  exact add_left_cancel h

theorem FloorAPI.slab_pair_act (hd : d.Nice P 1) (hP : 0 < P) (hu : u.Class 2 (Icc 0 P)) :
    EqOn (pairConj (d.toDelay P).actL u) (d.act P u) (Icc 0 P) := by
  intro t ht
  have h := FloorAPI.slab_op_eq 0 hd hP hu ht
  rw [op_delay, LinearMap.add_apply, Pi.add_apply, op_off_apply _ hu ht] at h
  exact add_left_cancel h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
