module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Input
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Loom
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs

/-!
# Vertical axis families after normalization

Intermediate interface.

* `Anchor`: vertical rotation family with witnessed arrows,
  keeping all generic representatives fixed. Abstracted from Diag:
  this doesn't mention intervals; see Prep.
* `Seated`: slot lifts carrying a pencil compatible via the generic
  comparison.
* `SeatTheory`: lifted objects carry such a pencil.
* `MixedTheory`: comparison of mixed degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here] [D.C.Linear KB]
variable {G : QGroup} {T : Tower}
variable {L : Joint U W D}

/-- Vertical family with common generic representatives. -/
structure Anchor (x : ℕ) (K : ZSeq G ι → Pen T D.C) (A : HMat ℕ → Part L) : Prop
    extends Vertical x K where
  placed {u : HMat ℕ} (hu : u.Width {x}) : Placed (A u) (fun z => (K z).obj u)
  consistent {u v : HMat ℕ} (hu : u.Width {x}) (hv : v.Width {x})
      {s} (hs : s ∈ T.H (v-u)) (z) :
    D.η.arr ((K z).map u v s) = D.η.arr ((K 1).map u v s)
  graph {u v : HMat ℕ} (hu : u.Width {x}) (hv : v.Width {x}) {s} (hs : s ∈ T.H (v-u)) :
    (A u).Graph (A v) (D.η.arr ((K 1).map u v s))
  d_zero (z) : D.d ((K z).obj 0) = 0

/-- Slot family lifting. -/
structure Loom.Seated (p : Loom L G) (x : ℕ) (K : ZSeq G ι → Pen T D.C)
    (A : HMat ℕ → Part L) (F : Pen T D.C) : Prop where
  unary : Unary x F
  lifts {u : HMat ℕ} (hu : u.Width {x}) : p.lifts (A u) (fun z => (K z).obj u) (F.obj u)
  map {u v : HMat ℕ} (hu : u.Width {x}) (hv : v.Width {x}) {s} (hs : s ∈ T.H (v-u)) :
    D.η.arr (F.map u v s) = p.base.id * D.η.arr ((K 1).map u v s)

end

class SeatTheory : Prop where
  seat [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB]
    {G : QGroup} {T : Tower} [T.Laws]
    {L : Joint U W D}
    {x : ℕ} {K : ZSeq G ι → Pen T D.C} {A : HMat ℕ → Part L}
    (h : Anchor x K A) {p : Loom L G} (hp : p.Sound)
    (X : HMat ℕ → D.C.Ob)
    (lift : ∀ {u : HMat ℕ}, u.Width {x} → p.lifts (A u) (fun z => (K z).obj u) (X u)) :
    ∃ F, p.Seated x K A F ∧ F.obj = X
  neutral [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB]
    {G : QGroup} {T : Tower} [T.Laws]
    {L : Joint U W D}
    {x : ℕ} {K : ZSeq G ι → Pen T D.C} {A : HMat ℕ → Part L}
    (h : Anchor x K A) :
    ∃ J : Pen T D.C, Unary x J ∧ J.obj = (fun u => (A u).tgt) ∧
      ∀ {u v : HMat ℕ}, u.Width {x} → v.Width {x} → ∀ {s}, s ∈ T.H (v-u) →
        D.η.arr (J.map u v s) = D.η.arr ((K 1).map u v s)

class MixedTheory : Prop where
  mixed [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB]
    {G : QGroup} {T : Tower} [T.Laws]
    {L : Joint U W D}
    {x : ℕ} {K : ZSeq G ι → Pen T D.C} {A : HMat ℕ → Part L}
    (h : Anchor x K A) {p : Loom L G} (hp : p.Sound)
    {F} (hf : p.Seated x K A F) {y H g} (pair : PairInput L x K y H g) :
    D.d ((F.prod H).obj (QMat.unitRow x + QMat.unitRow y).sq) =
      D.d (F.obj 0) + p.ρ * ∫ z, g z * p.profile z ∂kappa G

end OAI.NumberTheory.BSD.RADCOM.Renew
