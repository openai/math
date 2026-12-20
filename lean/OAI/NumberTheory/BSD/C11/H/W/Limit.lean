module

public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
public import OAI.NumberTheory.BSD.C11.H.W.Pale
public import OAI.NumberTheory.BSD.C11.H.W.Print
public import OAI.NumberTheory.BSD.C11.H.W.Raw
public import OAI.NumberTheory.BSD.C11.Script.Grading
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.C11.H.Ultra.Limit

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD.C11.RawW

open ShaFiniteness ShaFiniteness.Stage

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
  [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol] {R : RawW C}

/-- The two stage gradings on the same book, plus their tensor properties. -/
structure Grades.Good (g : R.Grades) : Prop where
  raw (n : ℕ) : (R.P n).initial.Grading (g.raw n) (g.book n) 0
  ctr (n : ℕ) : (R.P n).initial.Grading (g.ctr n) (g.book n) (R.P n).shift
  raw_warps (n : ℕ) : (g.raw n).Warps
  ctr_warps (n : ℕ) : (g.ctr n).Warps
  raw_zero (n : ℕ) (w : Word (R.P n).Y (Fin 2)) (s : Sheet w.obj) :
    (((g.raw n).col w).d s).d ⊤ = 0

variable {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
  {tr : Transport C B} [tr.Exact] [tr.Monoidal]

/-- The conclusion of producing W, with the input and the stage properties. -/
structure Print.Limit (p : R.Print tr) (hu : tr.Ultra wFilter) (a : ℝ)
    (β : Set.Ioc (0:ℝ) 1) : Prop where
  good : R.Good a β
  grades : p.gr.Good
  raw : Script.IsLimit p.link hu p.gr.raw p.raw β
  ctr : Script.IsLimit p.link hu p.gr.ctr p.ctr β
  raw_cov : p.raw.Covariant
  ctr_cov : p.ctr.Covariant
  raw_zero (w : Word p.Y (Fin 2)) (s : Sheet w.obj) :
    ((p.raw.col w).d s).d ⊤ = 0
  pale : p.ctr.Pale β
  ctr_prewarp : p.ctr.Prewarp
  ctr_spect (hs : ∀ n, (R.P n).initial.Spect) (hw : p.ctr.Warps) :
    p.ctr.Spect
  raw_scalars {K : Type} [CommRing K] {k : ∀ n, (C n).Scalars K} {k' : B.Scalars K}
    (hl : tr.Linear k k') (h : ∀ n, (R.P n).initial.Scalars (k n)) : p.raw.Scalars k'
  ctr_scalars {K : Type} [CommRing K] {k : ∀ n, (C n).Scalars K} {k' : B.Scalars K}
    (hl : tr.Linear k k') (h : ∀ n, (R.P n).initial.Scalars (k n)) : p.ctr.Scalars k'

class Produce : Prop where
  /-- Pure degree part of producing W. -/
  exists_print {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
    {tr : Transport C B} [tr.Exact] [tr.Monoidal]
    (hu : tr.Ultra wFilter) {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
    {R : RawW C} (h : R.Good a β) : ∃ p : R.Print tr, p.Limit hu a β

end OAI.NumberTheory.BSD.C11.RawW
