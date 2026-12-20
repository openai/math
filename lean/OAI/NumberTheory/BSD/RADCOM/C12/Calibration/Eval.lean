module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Germ
public import OAI.NumberTheory.BSD.RADCOM.C12.BasisStage
public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Canonical
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge

/-!
# Evaluation through stencils

A stencil represents widths and sections on ordinary lines;
evaluating gives raw pens. The task constructs stencils to
get a basis stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open Coh Filter
open scoped Quaternion

structure Stencil (T : Tower) (X : AG.Space KB) where
  line : HMat ℕ → AG.Line X
  sec : HMat ℕ → HMat ℕ → T.A → X.Fn

variable {T : Tower} {W D : Coh} {κ : Type*}

namespace Stencil

variable {X : AG.Space KB}

def eval (e : Stencil T X) (S : Finset ℕ) (A : W.LineAction X) : Pen T W.C where
  supp := S
  dom := Pen.all S
  obj u := A.obj (e.line u)
  map u v t := A.map (e.line u) (e.line v) (e.sec u v t)
  map_on _ _ _ := A.map_on ..

def Secure (e : κ → Stencil T X) (H : Ultrafilter κ) (S : Finset ℕ) : Prop :=
  ∀ ⦃u v t⦄, u ∈ Pen.all S → v ∈ Pen.all S → t ∈ T.H (v-u) →
    ∀ᶠ k in H, (e k).sec u v t ∈ ((e k).line v - (e k).line u).sects

end Stencil

namespace CalBase
namespace Germ

variable {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type*}
  {c : CalBase W a I Z}
  (p : c.Germ κ) (r : κ → Z' → Z) (e : I → κ → Stencil T c.X)

def pen (i : I) (ρ : Setting Z') (k : κ) : Pen T W.C :=
  (e i k).eval {1} (p.unaryRow r ρ k)

structure Usable (H : Ultrafilter κ) : Prop where
  secure (i) : Stencil.Secure (e i) H {1}
  adm (i ρ) : Pen.Admissible (W := fun _ => W) H (p.pen r e i ρ) (Pen.all {1})

variable [Small.{1} κ] [Sheet.UPTheory] {H : Ultrafilter κ} [W.Metric]

def stage (M : Limit H (fun _ => W) D) : BasisStage T D a I Z' where
  v := p.v
  F i ρ := Pen.blimit M.toUltra (p.pen r e i ρ) {1} (Pen.all {1})

end Germ

class EvalThm : Prop where
  eval [Sheet.UPTheory] (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Core] [D.Core] [W.Linear KB] [D.Linear KB]
    {κ : Type 1} {H : Ultrafilter κ} [FreeUl H]
    (M : Limit H (fun _ => W) D) [M.Linear KB]
    {a : ℕ} {I : Type} [Fintype I] {Z Z' : Type 1}
    {c : CalBase W a I Z} {p : c.Germ κ} {r : κ → Z' → Z} {s : Z' → ℍ} :
    p.Good r H s →
    ∃ e : I → κ → Stencil T c.X, p.Usable r e H ∧ (p.stage r e M).Good s

end CalBase
end OAI.NumberTheory.BSD.RADCOM.C12
