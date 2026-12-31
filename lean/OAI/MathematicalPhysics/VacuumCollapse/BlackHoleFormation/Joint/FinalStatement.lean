module

public import OAI.MathematicalPhysics.VacuumCollapse.VIJointAF
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.TrapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIJointNoTrapSolid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.ExactMiddle
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.PhysicalNormalization

/-!
# Visible collapse and hidden smooth continuations; comparison (VI §21)

See `Results`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Result
open SmoothBranching

open Physical.Area Physical.Area.Exact
open scoped Matrix.Norms.Elementwise

def sites (n m : ℕ) : Fin n ⊕ Fin m → Hidden.Dir :=
  Sum.elim (fun _ => .future) (fun _ => .past)

/-- A marked development with choices at its visible boundary and emitter launches. -/
structure Report where
  X : Mission
  a : Account X

namespace Report

variable (r : Report)

/-- Visible and horizon results, `thm:joint` 1–2.
For area of horizon sections use `MiddleUpper.finite`, `MiddleLower.late`,
`MiddleLower.diverges` on `Visible.finite`, `Visible.grows`. -/
structure Exposes (A : ℝ) (p : AF) : Prop where
  mg : r.X.Valid
  gh : r.X.g.GH r.X.U
  data : r.X.data = p.d
  visible : r.a.Visible
  hessian : r.a.sky.ZeroHessian
  affine {N : Mfd 4} (b : Bridge r.X.M N) : b.End r.X.g r.X.U → b.DivergenceFree →
    ∃ S f j c, r.a.sky.toBridge.Match b S f j c ∧ r.a.sky.Affine S c
  enclosing : ∃ N : ℝ, A * p.m ^ 2 < N ∧
    ∀ K : Set (V 3), IsCompact K → r.X.σ ⁻¹' r.a.eh ⊆ K →
      ENNReal.ofReal N ≤ area r.X.g (r.X.σ '' frontier K)

/-- Hidden crossings and prescribed records, `thm:joint` 3–4:
n sites in the future and m in the past.
In particular for m positive there are past-incomplete timelike geodesics
(`Hidden.Success.incomplete`). -/
def Inside (n m : ℕ) : Prop :=
  Hidden.Success r.X r.a.exhibit (sites n m)

/-- Ball strictly inside the black hole. -/
def Black (B : Ball) : Prop :=
  r.X.σ '' B.closed ⊆ r.X.U \ closure r.a.vis

end Report

/-- Visible collapse and hidden smooth continuations (`thm:joint`).
We include an extra site to the past. -/
def JointPhenomenon : Prop :=
  ∀ A : ℝ, 0 < A → ∀ n : ℕ, 0 < n →
    ∃ U : Set AF, IsOpen U ∧
      (∀ E : ℝ, 0 < E → ∃ p ∈ U, p.m = E) ∧
      ∀ p ∈ U, ∃ r : Report, r.Exposes A p ∧ r.Inside n 1

def sign {k l : ℕ} : Fin k ⊕ Fin l → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => -1)

/-- The boundaries are strictly trapped, future for k, past for l. -/
def Spheres {k l : ℕ} (T : Fin k ⊕ Fin l → Ball) (p : AF) : Prop :=
  (Pairwise fun i j => Disjoint (T i).closed (T j).closed) ∧
  ∀ i, trapped p.d (sign i) (T i)

namespace Report

variable (r : Report)

/-- Comparison: base development, without traps or past incompleteness. -/
def Original (A : ℝ) (B : Ball) (p : AF) : Prop :=
  r.Exposes A p ∧ r.Black B ∧ r.X.g.PastComplete r.X.U ∧
  r.X.g.NoWeakTrap r.X.U ∧ r.X.g.NoWeakSolid r.X.U

/-- Comparison: results in an altered development of the same visible future. -/
def Altered (A : ℝ) (B : Ball) (n m : ℕ) (p q : AF) : Prop :=
  q.m = p.m ∧ EqOn q.d p.d B.closedᶜ ∧
  ∃ s : Report, s.Exposes A q ∧ s.Black B ∧ r.a.Match s.a ∧ s.Inside n m

end Report

/-- Comparison: nearby version (base data allowed to vary). If q is Fine then
of course p is Fine too by compact agreement. -/
def HasOriginal (A : ℝ) (B : Ball) (n m : ℕ) (q : AF) : Prop :=
  ∃ p, ∃ r : Report, r.Original A B p ∧ r.Altered A B n m p q

/-- A common visible future (`thm:comparison`).
Site counts n, m; sphere counts k, l; dimension d. The parameter domain
is even all of d-space. The persistence including variable-base comparison
is stated on a Smooth AF neighborhood, thus also on a Fine AF neighborhood.

`Excludes` rules out a local conformal immersion into any other development,
even C¹ by `Distinguish.BridgeAPI`, without marking or orientation requirements. -/
def Comparison : Prop :=
  ∀ A E : ℝ, 0 < A → 0 < E →
    ∃ (p : AF) (B : Ball) (r : Report),
      p.m = E ∧ p.d.Fine p.m ∧ r.Original A B p ∧
      ∀ n m k l d : ℕ, 0 < n → 0 < m →
        ∃ (u : V d → AF) (T : Fin k ⊕ Fin l → Ball) (c : V 3),
          ContDiff ℝ ∞ (Function.uncurry (fun x => (u x).d)) ∧
          ∀ x,
            (u x).d.Fine (u x).m ∧
            r.Altered A B n m p (u x) ∧
            Spheres T (u x) ∧
            Distinguish.Excludes c (u x).d p.d ∧
            (∀ y, x ≠ y → Distinguish.Excludes c (u x).d (u y).d) ∧
            (∀ᶠ q in 𝓝 (u x), Spheres T q ∧ HasOriginal A B n m q)

end Result

/-- Joint and comparison theorems, with accompanying facts about data topology,
ADM energy and the meaning of conformal exclusions. -/
structure Results : Prop where
  af : AF.API
  bridge : Distinguish.BridgeAPI
  joint : Result.JointPhenomenon
  comparison : Result.Comparison

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
