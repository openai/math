module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs

/-!
# Shaping frames

Derived shape operations in a full shell:

* `domain`, `range`: framing a subobject or quotient;
* `slice`: framing a slice;
* `total`: framing a stack, `amp`: stack of copies.

We will also use predicates for frames **realizing** such shapes
(`Tight`, `Sliced`, `Stable`): they can be defined in a chart even
without fullness. An important part of frame calculus is the preservation
of these predicates (or of shapes up to isometry) by operations such as
taking products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {G : Sheet} {S : Shell G} {ι : Type*} [Finite ι]

namespace Chart

variable (c : Chart S ℝ)

/-- Regular interval. -/
structure SliceOK (A : S.F) (s : G.Slice) : Prop where
  valid : s.Valid
  host : s.host = S.η A
  lo : c.Reg A s.lo
  hi : c.Reg A s.hi

/-- B frames the slice of A (with a tight presentation). -/
structure Sliced (A : S.F) (s : G.Slice) (B : S.F) : Prop where
  valid : s.Valid
  tight : ∃ M : S.F, c.Tight M A s.i ∧ c.Tight M B s.p

/-- B is a framed stack of (Aᵢ). -/
structure Stable (t : G.Stack ι) (A : ι → S.F) (B : S.F) : Prop where
  ok : S.Ok B
  total : t.total = S.η B
  inc (i) : c.Integral (A i) B (t.inc i)
  pr (i) : c.Integral B (A i) (t.pr i)

end Chart

namespace Shell.Shapes

variable [G.Ab] (q : S.Shapes)

/-- Carrier equalities hold even off-domain. -/
structure Strict : Prop where
  sub (A X) : S.η (q.sub A X) = (S.η A).sub X
  quot (A X) : S.η (q.quot A X) = (S.η A).quot X
  move (A f) : S.η (q.move A f) = f.tgt

def domain (A : S.F) (f : G.Arr) : S.F :=
  q.move (q.sub A f.im) (((S.η A).incl f.im).into f)

def range (A : S.F) (f : G.Arr) : S.F :=
  q.move (q.quot A f.ker) (f.outOf ((S.η A).proj f.ker))

def slice (A : S.F) (s : G.Slice) : S.F :=
  q.range (q.domain A s.i) (s.obj.id ⊚ s.p)

/-- Stack frame simultaneously for every full lawful chart.
`O` is an arbitrary anchor frame (for empty stacks). -/
def TotalSpec (O : S.F) (t : G.Stack ι) (A : ι → S.F) (B : S.F) : Prop :=
  ∀ c : Chart S ℝ, c.Law → c.Full q → S.Ok O →
    (∀ i, S.Ok (A i)) → (∀ i, t.part i = S.η (A i)) →
    c.Stable t A B

opaque totalChoice (O : S.F) (t : G.Stack ι) (A : ι → S.F) :
    {B // (∃ B, q.TotalSpec O t A B) → q.TotalSpec O t A B} := by
  classical
  exact if h : ∃ B, q.TotalSpec O t A B then ⟨_, fun _ => h.choose_spec⟩
    else ⟨O, fun h' => (h h').elim⟩

def total (O : S.F) (t : G.Stack ι) (A : ι → S.F) : S.F :=
  q.move (q.totalChoice O t A).1 t.total.id

def amp (A : S.F) (t : G.Stack ι) : S.F :=
  q.total A t (fun _ => A)

namespace Strict
variable {q} (h : q.Strict)
include h

theorem domain (A f) : S.η (q.domain A f) = f.src :=
  (h.move ..).trans (Arr.tgt_into ..)

theorem range (A f) : S.η (q.range A f) = f.tgt :=
  (h.move ..).trans (Arr.tgt_outOf ..)

theorem slice (A s) : S.η (q.slice A s) = s.obj :=
  h.range _ _

theorem total (O) (t : G.Stack ι) (A) : S.η (q.total O t A) = t.total :=
  h.move _ _

theorem amp (A) (t : G.Stack ι) : S.η (q.amp A t) = t.total :=
  h.total _ _ _

end Strict
end Shell.Shapes
end OAI.NumberTheory.BSD.RADCOM
