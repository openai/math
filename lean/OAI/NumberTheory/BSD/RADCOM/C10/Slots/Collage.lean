module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Prog
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {s : Kit} {Ω : Samples}

/-- Model of the unqueried full-exit cut. -/
structure Desk.Table (d : Desk) (s : Kit) (E : s.N.Ob) (f : s.N.Arr) : Prop where
  on : f :ₒ E ⟶ d.board s
  mono : f.Mono
  im : f.im = d.core s

/-- Evaluate through a table inclusion. -/
def Ctx.read {I : Type} [Fintype I] {P : Pins I} (c : Ctx P)
    (f : s.N.Arr) {Y} (T : Term s P Y) : s.N.Cut :=
  (f * Y.id).comap (T.eval c)

/-- Each island determined by a label. `X` is its realized covariance on
displayed anchors. -/
structure Islands (g : Prog s Ω) (ι : Type) [Fintype ι] where
  X : ι → HMat g.geo.I
  stack : s.N.Stack ι
  c : ι → Ctx g.geo.P
  f : ι → s.N.Arr

variable {g : Prog s Ω} {ι : Type} [Fintype ι]

namespace Islands

variable (A : Islands g ι)

structure Good : Prop where
  weighs (i) : (A.c i).Weighs (A.X i)
  table (i) : (A.c i).toDesk.Table s (A.stack.part i) (A.f i)

/-- Neutral slot object. -/
def M : s.N.Ob := A.stack.total * g.Cf

/-- Cell total slot block. -/
def obj {C : Type} [Fintype C] (j : C → ι) : s.N.Ob :=
  Finset.univ.ten (fun c => A.stack.part (j c))

/-- Cell covariance on displayed anchors. -/
def cov {C : Type} [Fintype C] (j : C → ι) : HMat (C × g.geo.I) :=
  HMat.blockDiag (A.X ∘ j)

/-- Unzip the word ambient into the island-stack word and program
coefficient. `A.M.letter C Y` to `(A.stack.word C).total * g.Cf.letter C Y`. -/
def unzip (C : Type) [Fintype C] (Y : s.N.Ob) : s.N.Arr :=
  Ob.unzipTen Finset.univ (fun _ : C => A.stack.total) (fun _ => g.Cf) * Y.id

/-- Built by retagging and sums (for nonempty words). -/
inductive Built :
    {C : Type} → [Fintype C] → (C → ι) →
      Ctx (g.geo.P.repeat C) → s.N.Arr → Prop
  | one {C} [Fintype C] [Subsingleton C] (j : C → ι) (a : C)
      (d : Ctx (g.geo.P.repeat C)) (e : (A.c (j a)).toDesk.Iso d.toDesk)
      (h : (A.c (j a)).incl.trans e.toPinEmb = (g.geo.P.slot a).trans d.incl) :
      Built j d (e.retag s ⊚ A.f (j a))
  | split {C C₁ C₂} [Fintype C] [Fintype C₁] [Fintype C₂] (j : C → ι)
      {d₁ : Ctx (g.geo.P.repeat C₁)} {d₂ : Ctx (g.geo.P.repeat C₂)} {f₁ f₂}
      (d : Ctx (g.geo.P.repeat C)) (e : C₁ ⊕ C₂ ≃ C) (he : GoodSplit e)
      (b₁ : Built (fun i => j (e (.inl i))) d₁ f₁)
      (b₂ : Built (fun i => j (e (.inr i))) d₂ f₂)
      (add : Desk.Sum d₁.toDesk d₂.toDesk d.toDesk)
      (h₁ : d₁.incl.trans add.left.toPinEmb =
        (g.geo.P.repeatEmb (Function.Embedding.inl.trans e.toEmbedding)).trans d.incl)
      (h₂ : d₂.incl.trans add.right.toPinEmb =
        (g.geo.P.repeatEmb (Function.Embedding.inr.trans e.toEmbedding)).trans d.incl) :
      Built j d (f₁ * f₂)

end Islands

structure Collage (A : Islands g ι) where
  c {C : Type} [Fintype C] [Nonempty C] : (C → ι) → Ctx (g.geo.P.repeat C)
  f {C : Type} [Fintype C] [Nonempty C] : (C → ι) → s.N.Arr

namespace Collage

variable {A : Islands g ι} (D : Collage A)

/-- On one cell, in `A.obj j * Y`. -/
def read {C : Type} [Fintype C] [Nonempty C] (j : C → ι)
    {Y} (T : Term s (g.geo.P.repeat C) Y) : s.N.Cut :=
  (D.c j).read (D.f j) T

/-- Assembled over the island stack, still in unzipped form. -/
def total {C : Type} [Fintype C] [Nonempty C]
    {Y} (T : Term s (g.geo.P.repeat C) Y) : s.N.Cut :=
  ((A.stack.word C).tensorRight Y).box (fun j => D.read j T)

/-- In `A.M.letter C Y`. -/
def eval {C : Type} [Fintype C] [Nonempty C]
    {Y} (T : g.Tpl C Y) : s.N.Cut :=
  (A.unzip C Y).comap (D.total T)

structure Natural : Prop where
  built {C : Type} [Fintype C] [Nonempty C] (j : C → ι) :
    A.Built j (D.c j) (D.f j)
  weighs {C : Type} [Fintype C] [Nonempty C] (j : C → ι) :
    (D.c j).Weighs (A.cov j)
  table {C : Type} [Fintype C] [Nonempty C] (j : C → ι) :
    (D.c j).toDesk.Table s (A.obj j) (D.f j)
  eval_bot (C : Type) [Fintype C] [Nonempty C] (Y) : D.eval (⊥ : g.Tpl C Y) = ⊥
  eval_top (C : Type) [Fintype C] [Nonempty C] (Y) :
    D.eval (⊤ : g.Tpl C Y) = (A.M.letter C Y).full
  eval_sup {C : Type} [Fintype C] [Nonempty C] {Y} (T U : g.Tpl C Y) :
    D.eval (T ⊔ U) = D.eval T ⊔ D.eval U
  eval_inf {C : Type} [Fintype C] [Nonempty C] {Y} (T U : g.Tpl C Y) :
    D.eval (T ⊓ U) = D.eval T ⊓ D.eval U
  eval_exterior (C : Type) [Fintype C] [Nonempty C] {Y : s.N.Ob} {U} : U ≤ Y.full →
    D.eval (g.exterior C Y U) = (Finset.univ.ten fun _ : C => A.M).full * U
  eval_image {C : Type} [Fintype C] [Nonempty C] {Y Z} {f : s.N.Arr} :
    (f :ₒ Y ⟶ Z) → ∀ T : g.Tpl C Y,
      D.eval (g.image Z f T) = (A.M.withCoeff C f).map (D.eval T)
  eval_preimage {C : Type} [Fintype C] [Nonempty C] {Y Z} {f : s.N.Arr} :
    (f :ₒ Y ⟶ Z) → ∀ T : g.Tpl C Z,
      D.eval (g.preimage Y f T) = (A.M.withCoeff C f).comap (D.eval T)
  eval_amp {C : Type} [Fintype C] [Nonempty C] {Y} (Z) (T : g.Tpl C Y) :
    D.eval (g.amp Z T) = D.eval T * Z.full
  eval_rename {C J : Type} [Fintype C] [Fintype J] [Nonempty C] [Nonempty J]
      (e : C ≃ J) {Y} (T : g.Tpl C Y) :
    D.eval (g.rename e T) = (A.M.rename e Y).comap (D.eval T)
  eval_peel {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]
      [Nonempty C] [Nonempty J]
      (e : C ⊕ C' ≃ J) {Y} (Z) (T : g.Tpl C Y) :
    D.eval (g.peel e Z T) = (A.M.peel e Y Z).comap (D.eval T * (A.M.letter C' Z).full)

end Collage
end OAI.NumberTheory.BSD.RADCOM.C10
