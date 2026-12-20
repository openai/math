module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Pack
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.AmpDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.CohDefs

/-!
# Frames and stacks for packs

We use mixed conventions: for stacks `D.Stable`; for tightness
and sliced property `D.chart.Tight`, `D.chart.Sliced`. On bundles
these have equivalent characterizations with saturated arrows.

As with the elementary pack operations, derived shapes are also
available as total operations. Not literally choice-independent,
but well-defined up to `Same`. On valid shapes, their targets are
literally choice-independent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Strict] [V.Strict]
variable {F : W.Strong V} {L : Joint U V D}

structure SliceOK (P : Pack F L) (s : D.G.Slice) : Prop where
  valid : s.Valid
  host : s.host = P.base
  lo : P.Wit s.lo
  hi : P.Wit s.hi

section Slice
variable [D.Strict]

/-- Witnessed and tight (saturated image). -/
structure Tight (P Q : Pack F L) (f : D.G.Arr) : Prop extends P.Graph Q f where
  tight : D.chart.Tight P.tgt Q.tgt f

structure Isom (P Q : Pack F L) (f : D.G.Arr) : Prop extends P.Tight Q f where
  iso : f.Iso

structure Sliced (P : Pack F L) (s : D.G.Slice) (Q : Pack F L) : Prop where
  valid : s.Valid
  tight : ∃ R : Pack F L, R.Tight P s.i ∧ R.Tight Q s.p

/-- Use on SliceOK; has target `D.shapes.slice P.tgt s`
and preserves NL. -/
def slice (P : Pack F L) (s : D.G.Slice) : Pack F L :=
  Classical.epsilon fun Q => P.Sliced s Q ∧ (P.NL → Q.NL)

variable {P Q : Pack F L} {s : D.G.Slice} {f : D.G.Arr}

lemma SliceOK.ok (h : P.SliceOK s) : D.chart.SliceOK P.tgt s :=
  ⟨h.valid,h.host,h.lo.reg,h.hi.reg⟩

lemma Tight.graph (h : P.Tight Q f) : P.Graph Q f := h.toGraph
lemma Isom.isom (h : P.Isom Q f) : D.chart.Isom P.tgt Q.tgt f := ⟨h.tight,h.iso⟩

lemma Sliced.sliced (h : P.Sliced s Q) : D.chart.Sliced P.tgt s Q.tgt :=
  let ⟨_,hi,hp⟩ := h.tight
  ⟨h.valid,_,hi.tight,hp.tight⟩

end Slice

variable {J : Type*} [Finite J]

structure Stable (t : D.G.Stack J) (P : J → Pack F L) (Q : Pack F L) : Prop where
  total : Q.base = t.total
  part (j) : (P j).base = t.part j
  inc (j) : (P j).Graph Q (t.inc j)
  pr (j) : Q.Graph (P j) (t.pr j)

/-- Use when bases equal stack parts; has target
`D.total t (fun j => (P j).tgt)` and preserves NL. -/
def total (t : D.G.Stack J) (P : J → Pack F L) : Pack F L :=
  Classical.epsilon fun Q => Stable t P Q ∧ ((∀ j, (P j).NL) → Q.NL)

abbrev amp {X : D.G.Ob} (p : X.Col) (P : Pack F L) : Pack F L :=
  total p.stack (fun _ => P)

lemma Stable.stable {t : D.G.Stack J} {P : J → Pack F L} {Q} (h : Stable t P Q) :
    D.Stable t (fun j => (P j).tgt) Q.tgt where
  bundle := Q.bundle
  eta := h.total
  part j := ⟨(P j).bundle,h.part j⟩
  inc j := (h.inc j).integral
  pr j := (h.pr j).integral

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
