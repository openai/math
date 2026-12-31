module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Evolution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic

/-!
# Through the pulse parameter

The same weak-pulse argument including the signed scaling parameter r
among the smooth parameters, for a pulse followed by a regular block.
Thus the unscaled output face is regular through r = 0 and can be used
directly for joint regularity of the next block.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Trivial plane state (stretched frame without radiation). -/
def flatState : State := .mk 0 (quad 0 (-1) 0 0) 0 0 0 0

namespace Flat

lemma psi (j : ℕ) : flatState.ψ j = 0 := by simp [State.ψ, flatState]
lemma a : flatState.a = 0 := by simp [flatState]
set_option backward.isDefEq.respectTransparency.types false in
lemma b : flatState.b = quad 0 (-1) 0 0 := by simp [flatState]
lemma c : flatState.c = 0 := by simp [flatState]
lemma t : flatState.t = 0 := by simp [flatState]
lemma q : flatState.q = 0 := by simp [flatState]

lemma z (w : ℝ) : flatState.z w = basis 1 := by
  funext i
  fin_cases i <;> simp [State.z, b, t, basis_apply]

lemma det (w : ℝ) : flatState.det w = 1 := by
  simp [State.det, z, basis_apply]

lemma good (w : ℝ) {l : ℝ} (hl : 0 < l) : flatState.Good w l :=
  ⟨hl, (det w).symm ▸ zero_lt_one⟩

lemma stretch (r : ℝ) : flatState.stretch r = flatState := by
  rw [State.stretch, a, b, c, t, q, flatState, State.mk_psi]
  simp only [Pi.zero_apply, mul_zero]
  congr 1
  funext i
  fin_cases i <;> simp [Stretch.wt]

end Flat

/-- The spin-kick setup: a pulse followed by regular evolution,
both with joint regularity through scaling parameter zero.

Assume quiet incident data with ψ₄=0, and a reference evolution valid
at the ideal jumped data. At scale r we play the pulse in the stretched
variables (`b`) and the follow-up cue in ordinary variables (`c`).
Exactly at r=0 we get the trivial plane solution for b, and the
reference solution for c (even including their extensions).

For small r ≠ 0, these statements can be combined using `SupportAPI`
and `JoinAPI` to get a single solution. `CanUpgrade` is then used at
such r to improve regularity given smooth inputs. -/
def CanTwin (k n : ℕ) : Prop :=
  ∀ {d h : Cue ℝ} {x : Face} {z : ℝ → Face} {ref : Cell ℝ}
    (_ : d.Good {0}) (_ : d.T = 1)
    (_ : x.Ready n 1 d.start) (_ : x.psi = 0)
    (_ : d.finish = h.start)
    (_ : ref.Valid n {0} h (fun _ => x.jump d 0) z)
    {W : ℝ} (_ : ref.top 0 < W),
  ∃ (b c : Cell ℝ) (y z' : ℝ → Face),
    Face.CD k {0} (ref.top 0) y ∧
    y 0 = x.jump d 0 ∧
    b.top = taper W (ref.top 0) ∧ c.top = ref.top ∧
    b.u 0 = (fun _ => flatState) ∧
    c.u 0 = ref.u 0 ∧
    b.Plays k {0} id (d.amp id)
      (fun r => x.stretch r) (fun r => (y r).stretch r) ∧
    c.Valid k {0} h y z'

/-- Smooth persistence at one parameter, returning an upgraded solution
and exiting face valid to every order (with a new extension). -/
def CanUpgrade (k : ℕ) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {d : Cue P} {x y : P → Face} {c : Cell P} {p : P}
    (_ : c.Valid k {p} d x y)
    (_ : ∀ z : Sky, z.2 ≠ 0 → ContDiffAt ℝ ∞ (x p).psi z)
    (_ : ((x p).problem 1 (fun _ => d.start) 0).Corner ∞ ⟨0, 1, 0, 1⟩),
  ∃ (u : Pt → State) (f : Face), (∀ z ∈ (c.box d).set, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y) ∧
    EqOn u (c.u p) (c.box d).set ∧
    (∀ n, (Cell.mk c.top (fun _ => u)).Valid n {p}
      (d.reindex (fun _ => p)) (fun _ => x p) (fun _ => f)) ∧
    ∀ n, Face.CD n {p} (c.top d.T) (fun _ => f)

class TwinAPI : Prop where
  twin (k : ℕ) : ∃ n : ℕ, CanTwin k n
  upgrade : ∃ k : ℕ, CanUpgrade k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
