module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# The literal dual machine

For sufficiently regular coefficients and a timed layout. No allocator
or gauge conditions are needed to define this machine: it is simply the
formal transpose, run in the reversed clock.

`Shiny` is a sufficient regularity package used internally in duality
and also in bordered solves.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace SmoothBranching.Ground
open Stabilization.Branching.Ground

variable {E : Type*}

/-- Plain clock reversal with no other coordinate or fiber change. -/
def rev (u : Ground E) : Ground E := fun t => u (-t)

lemma rev_apply (u : Ground E) (t : ℝ) : u.rev t = u (-t) := rfl

@[simp] lemma rev_rev (u : Ground E) : u.rev.rev = u := funext fun _ => by
  simp only [rev_apply, neg_neg]

end SmoothBranching.Ground

namespace Stabilization
open SmoothBranching

def revSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

def revMat (a : Mat 4 4) : Mat 4 4 :=
  Matrix.of fun i j => revSign i * revSign j * a i j

end Stabilization

variable {I : Type}

namespace SmoothBranching.WJ.LC
open Stabilization.Branching.WJ.LC

open Stabilization

/-- Time reversal for coefficients at a point. -/
def rev (l : LC I ℝ) : LC I ℝ :=
  (revMat l.a, fun i => revSign i • l.b i, l.c)

/-- Dual coefficients. -/
def dual [Fintype I] [DecidableEq I] (l : Ground (LC I ℝ)) : Ground (LC I ℝ) :=
  fun t x => (formal l (-t) x).rev

end SmoothBranching.WJ.LC

namespace SmoothBranching.Ha

/-- Complementary shops. -/
def Shop.BackToBack (c d : Shop) : Prop :=
  ∀ t, closure (c.inner t) = d.outᶜ ∧ closure (d.inner t) = c.outᶜ

lemma Shop.BackToBack.symm {c d : Shop} (h : c.BackToBack d) : d.BackToBack c :=
  fun t => (h t).symm

variable [Fintype I]

/-- Dual delay. Reflecting a timed schedule interchanges early and late. -/
def Delay.dual (d : Delay I) : Delay I where
  span := d.span
  count := d.count
  sensor i t x := (d.sender i (-t) x, 0)
  sender i := (d.demodSensor i).rev

namespace Machine
open Stabilization.Branching.Ha.Machine

section
variable [DecidableEq I] (m : Machine I)

/-- Dual machine for actual (`Layout`) problems. -/
def dual : Machine I where
  lc := LC.dual m.lc
  choice := .actual
  delay := m.delay.dual
  damp := 0
  k := 0

/-- Formal transpose taken in place (no time reversal). -/
def formal (v : Ground (I → ℝ)) : Ground (I → ℝ) :=
  LC.run (LC.formal m.lc) v + m.delay.formal v

end

structure Shiny (m : Machine I) (P : ℝ) (k : ℕ) : Prop where
  one : 1 ≤ P
  layout : m.Layout
  period : m.Periodic P
  lc : Profile k m.lc
  sensor (i : ℕ) : i < m.delay.count → Profile k (m.delay.sensor i)
  sender (i : ℕ) : i < m.delay.count → Profile k (m.delay.sender i)

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground

structure ShinyNear (m : Machine I) (P : ℝ) (k : ℕ) (m' : Hy (Machine I)) : Prop where
  base : m.Shiny P k
  moving : Ev (m'.Shiny P k)
  count : Ev (m'.delay.count = m.delay.count)
  span : Ev (m'.delay.span = m.delay.span)
  lc : m'.lc - m.lc ≺₀g[Iso k univ] 1
  sensor (i : ℕ) : i < m.delay.count →
    m'.delay.sensor i - m.delay.sensor i ≺₀g[Iso k univ] 1
  sender (i : ℕ) : i < m.delay.count →
    m'.delay.sender i - m.delay.sender i ≺₀g[Iso k univ] 1

end Machine
end SmoothBranching.Ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse
