module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Projection

/-!
# Exact segments with contraction

The calendar may remain frozen at a late year. Despite not having decay
of the approximation parameter in time, a **fixed finite-order** precision
suffices to launch and to relaunch with definite room. Furthermore we
get synchronization: comparing any pair of launches, their difference contracts
at seams on a certain sublattice (the block seams). Between them we also have
Lipschitz control of the trajectories. We use two high wave orders, measuring
differences at the lower one to accommodate derivative loss.

* `Boarded`: A single trajectory. Compared with
  `Plant.Launched`, no deep all-orders bound; we require a return bound.
* `Lines`: Solver, also controlling differences.
* `API`: placing this solver in the fixed absolute camera. We choose
  cutoff, orders and precision. The calendar hypotheses are those of
  `Interior.Shine.project`, replacing `Long.Ends` with a camera clock
  frozen at a late year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Ultra SmoothBranching.CPU
open SmoothBranching.Interior.Plant (Input Path)
open SmoothBranching.Param (YY)
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

/-- State and adjusted cosmological term at a seam. -/
def seam (p : Path) (i : ℕ) : Input :=
  ⟨state (p.w i) 0, p.lam i⟩

/-- Comparison distance on good data; higher weight on the cosmological term. -/
def cost (k : ℕ) (ε : ℝ) (x y : Input) : ℝ :=
  max (energy k (x.data - y.data)) ((ε ^ 8)⁻¹ * |x.lam - y.lam|)

/-- Data allowed. -/
structure Small (j : ℕ) (ε : ℝ) (z : Input) : Prop where
  good : GoodState z.data
  bound : energy j z.data ≤ ε ^ 11 / 4
  lam : |z.lam| ≤ ε ^ 20

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (s : Plant P)

/-- Segment of arbitrary forward length. `B` is an inter-seam stride. -/
structure Boarded (ε : ℝ) (B a : ℕ) (z : Input) (p : Path) : Prop where
  data : state (p.w a) 0 = z.data
  lam : p.lam a = z.lam
  solves : ∀ i, a ≤ i → s.Solves i (p.lam i) (p.w i)
  update : ∀ i, a ≤ i → p.lam (i+1) = p.lam i * s.gain i (p.w i)
  reset : ∀ i, a ≤ i → state (p.w (i+1)) 0 = s.reset (p.w i)
  glue : ∀ i, a ≤ i → s.Join (p.w i) (p.w (i+1))
  lam_small : ∀ i, a ≤ i → |p.lam i| ≤ ε ^ 20
  small : ∀ i, a ≤ i → ∀ x ∈ slab s.J, jnorm (s.j - 3) (p.w i) x ≤ ε ^ 8
  returns : ∀ i, a < i → B ∣ i-a → energy s.j (seam p i).data ≤ ε ^ 11 / 8

structure Lines (k : ℕ) (ε : ℝ) (B a : ℕ) (run : Input → Path) : Prop where
  start : ∀ z, Small s.j ε z → Boarded s ε B a z (run z)
  contract : ∀ y z, Small s.j ε y → Small s.j ε z →
    ∀ i, a < i → B ∣ i-a →
      cost k ε (seam (run y) i) (seam (run z) i) ≤ cost k ε y z / 2
  lip : ∀ y z, Small s.j ε y → Small s.j ε z →
    ∀ i, a ≤ i → ∀ x ∈ slab s.J,
      jnorm (k - 3) ((run y).w i - (run z).w i) x ≤ (ε ^ 4)⁻¹ * cost k ε y z

end

/-- YY-standard choices. -/
structure Format where
  book : Book
  χ : V 3 → ℝ
  j : ℕ
  k : ℕ
  d : ℕ

def Format.ε (f : Format) (h : ℝ) : ℝ := h ^ f.d

def Format.keys (f : Format) (h : ℝ) : Camera.Keys :=
  ⟨f.χ, f.j, fun _ => f.ε h⟩

/-- Solver placed in a camera. -/
structure OnAir [Target] (c : Camera) (f : Format) (h β : ℝ) : Prop where
  book : f.book.Ok c.toConsole
  cutoff : Short.Cutoff f.χ
  -- Also room for late targets up to the period.
  orders : Merger.reserve Target.r + ⌈c.T⌉₊ + 100 ≤ f.k ∧ f.k + 20 ≤ f.j
  positive : 0 < f.d
  tiny : h ∈ Ioo 0 1
  rate : β ∈ Ioc 0 1
  smooth : ContDiff ℝ ∞ c.U
  exposed : ∀ i, c.Exposed f.book.toStockroom i
  low : ∀ i, c.Window i (Merger.reserve Target.r) f.book.B
  main : ∀ i, c.Window i (f.j + 2) (f.ε h)⁻¹
  read : ∀ i, |c.b i 0| ≤ h ^ β
  lines : ∃ B > 0, ∀ᶠ a in atTop, ∃ run, Lines (c.rig (f.keys h)) f.k (f.ε h) B a run

class API : Prop where
  openLines [Clock] [ClockOK] [Scale] [Target]
    (frozen : Ev (∀ t, Param.Y ≤ yr t ∧ hc t = hh))
    {c : Hy Camera} {s : Hy Stockroom} {β : Hy ℝ}
    (shine : Shine c s β) (action : Action c) :
    ∃ f : Hy Format, Std YY f ∧ Ev (f.book.toStockroom = s ∧ OnAir c f hh β)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment
