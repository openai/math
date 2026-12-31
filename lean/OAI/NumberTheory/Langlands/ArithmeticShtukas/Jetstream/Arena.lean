module

public import OAI.NumberTheory.Langlands.Cube.Round
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Raw rank scores

A cubical assay with yearly ambient objects and endpoint cuts. Each layer
has three rank tests — object, incoming, outgoing — from which we form a
nonnegative rank-shortage score. None of this assumes interval inclusions,
compatibility with the cuts, complex equations, or bounded ranks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}


structure Arena (C : Ac) [Abel C] (n : ℕ) where
  obj : Vtx n → C
  edge (v w : Vtx n) : Edge v w → Mor (obj v) (obj w)
  hi (v : Vtx n) : Sb (obj v)
  lo (v : Vtx n) : Sb (obj v)

/-- Layers used in a test. -/
def Ringed (k : ℕ) (v : Vtx n) :=
  k ≤ level v + 1 ∧ level v ≤ k + 1

inductive Runway | mid | source | target

def Runway.src (k : ℕ) : Runway → ℕ
| .mid => k
| .source => k-1
| .target => k

def Runway.tgt (k : ℕ) : Runway → ℕ
| .mid => k
| .source => k
| .target => k+1

variable {C : Ac} [Abel C]

namespace Arena
variable (x : Arena C n)

abbrev row (k) := bipro fun v : Layer n k => x.obj v
abbrev upper (k) := layerCut x.obj x.hi k
abbrev lower (k) := layerCut x.obj x.lo k


def arrow (k) (t : Runway) : Mor (x.row (t.src k)) (x.row (t.tgt k)) :=
  match t with
  | .mid => aid _
  | .source => Round.incoming x.obj x.edge k
  | .target => diff x.obj x.edge k

def gauge (k : ℕ) (t : Runway) : C :=
  ((x.arrow k t).push (x.upper _)).defect (x.lower _)

def hole (k) := gap x.obj x.edge x.hi x.lo k

end Arena

def shortage (f : Runway → ℝ) :=
  max 0 (f .mid - (f .source + f .target))

/-- We can specify any amount function; often this is a multiple of length. -/
def Arena.cost (x : Arena C n) (size : C → ℝ) (k : ℕ) :=
  shortage (fun t => size (x.gauge k t))

theorem Arena.cost_nonneg (x : Arena C n) (size : C → ℝ) (k : ℕ) :
    0 ≤ x.cost size k :=
  le_max_left ..

theorem Runway.src_near (t : Runway) (k) (v : Layer n (t.src k)) : Ringed k v.val := by
  unfold Ringed
  rw [v.property]
  cases t <;> simp only [Runway.src] <;> omega

theorem Runway.tgt_near (t : Runway) (k) (v : Layer n (t.tgt k)) : Ringed k v.val := by
  unfold Ringed
  rw [v.property]
  cases t <;> simp only [Runway.tgt] <;> omega

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
