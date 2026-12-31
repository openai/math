module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Grid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Core
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# PBH probe report

Each probe deformation request is a stack of spatial replicas with two rays each.
We specify observation segments near the event via the windows.
Then the realization picks up the interaction of one pair in the stack.
Frequencies use phase signs + (row) and − (column).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic

open Set Filter SmoothBranching.Ultra SmoothBranching.Distr SmoothBranching.Bichar Cal Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open SmoothBranching.Stab
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Target real polarization on a screen. -/
structure Target where
  frame : Fin 2 → V 4
  a : V 2

namespace Target

def Valid (s : Shell) (l : Pose) (t : Target) : Prop :=
  IsScreen (body (encode (s.i l.e))) (l.q s l.e) t.frame

/-- Leading coefficient at event (in wave variables) realizes the target. -/
structure Hit (s : Shell) (l : Pose) (t : Target) (k : Ten ℝ) : Prop where
  lorenz : sC (encode (s.i l.e)) (l.q s l.e) *ᵥ k = 0
  target : face (encode (s.i l.e)) t.frame *ᵥ k = t.a

end Target

/-- List of spatial replicas for PBH probing; false=row, true=column. -/
structure Stack (n : ℕ) where
  pose : Fin n → Bool → Pose
  target : Fin n → Bool → Target
  /-- `look` parameter -/
  δ : ℝ

namespace Stack

variable {n : ℕ} (φ : Farm) (r : ℝ) (s : Shell) (v : Stack n)

structure Valid : Prop where
  pos : 0 < v.δ
  valid (i c) : (v.pose i c).Valid φ r s
  target (i c) : (v.target i c).Valid s (v.pose i c)
  event (i) : (v.pose i false).e = (v.pose i true).e
  pair (i) : Pose.Pair s (v.pose i false) (v.pose i true)
  privacy {i j} : i ≠ j → ∀ b c,
    Pose.Pair s (v.pose i b) (v.pose j c) ∧ Pose.Apart s (v.pose i b) (v.pose j c)

/-- All replica tubes and echoes. -/
def region (ε : ℝ) : Set (V 4) :=
  {x | ∃ i c, x ∈ (v.pose i c).tube s ε}

def Ready (w : Fin n → Bool → Window) : Prop :=
  ∀ i c, Window.Ready s (v.pose i c) v.δ (w i c)

/-- Demodulated profile in wave variables, single. -/
def single [UIdx] (c : Bool) (w : Window) (g : Port.Grid Met) (x : V 4) : Ten ℂ :=
  osc (K * (if c then -w.phase x else w.phase x)) •
    Port.Grid.first c (fun b d j => (encode (g b d x) j : ℂ))

/-- Demodulated profile in wave variables, beat. -/
def beat [UIdx] (w : Bool → Window) (g : Port.Grid Met) (x : V 4) : Ten ℂ :=
  osc (K * ((w false).phase x - (w true).phase x)) •
    Port.Grid.beat (fun b d j => (encode (g b d x) j : ℂ))

def leading (f : Hy (V 4 → Ten ℂ)) (x : V 4) (k : Ten ℝ) : Prop :=
  ‖f x - (fun j => (k j : ℂ))‖ ≺ 1

/-- Report for winning replica i in a grid deformation of the metric. -/
structure Report (w : Fin n → Bool → Window) (ε : ℝ) (g : Hy (Port.Grid Met)) (i : Fin n) :
    Prop where
  quiet {x : Hy (V 4)} : Ev (s.sheet.gap x ≤ 0 ∧ x ∉ v.region s ε) →
    ∀ t ⊆ Port.Grid.axes, t.Nonempty → ∀ b c,
    Ev (ContDiffAt ℝ 2 (Port.Grid.coef t b c g) x) ∧
    jnorm 2 (Port.Grid.coef t b c g) x ≺[poly] 1
  silent {x : V 4} : s.sheet.gap x ≤ 0 → sp x ≠ (s.red (x 0)).1 →
    x ∉ closure (v.region s ε) →
    ∀ t ⊆ Port.Grid.axes, t.Nonempty → ∀ b c,
    ∃ d : Hy ℝ, d ≺[poly] 1 ∧ CB poly (Port.Grid.coef t b c g) x d
  single (c) {x} : x ∈ (w i c).cloud → CB .base (single c (w i c) g) x 1
  beat {x} : (∀ c, x ∈ (w i c).cloud) → CB .base (beat (w i) g) x 1
  limit :
    let e := (v.pose i false).e
    let q (c) := (v.pose i c).q s e
    ∃ k : Bool → Ten ℝ,
      (∀ c, (v.target i c).Hit s (v.pose i c) (k c)) ∧
      (∀ c, leading (Stack.single c (w i c) g) e (k c)) ∧
      leading (Stack.beat (w i) g) e
        (cross (encode (s.i e)) (q false) (-(q true)) (k false) (k true))

end Stack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
