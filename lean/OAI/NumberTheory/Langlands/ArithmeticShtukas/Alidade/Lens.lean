module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Aim
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Annual

/-!
# Syntax at fixed multiplier (and donor)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade
open AbsPlan

open Film.Fountain _root_.CategoryTheory Wall.Ordnance.ChartBook.Bounty
variable [Serre.Available.{0}] {D : Depot L} {r : Q.RHitch R} {q : Fuel} {m : Multiplier}

structure Lens (D : Depot L) (R : RGov g K L) (d : Donor K)
    (Q : Service g.setup L d.p) where
  pay {c} (i : R.Pad mainU) {B : Forecourt Q.scope}
    (s : ℝ) {y} (T : Terrain Q.scope y) (A : B.Stage c) :
    A.book.Bounty (R.hub D c i)

namespace Lens
variable (lens : Lens D R d Q)

abbrev pot {c : Face} {B : Forecourt Q.scope} (v : Vista g K) (i : R.Pad mainU)
    (t : Ray g d) (A : B.Stage c) :=
  lens.pay i (t.cost v) (t.terrain Q) A

abbrev Aims (t : Ray g d) (p) (R : RGov g K L) (n x i) :=
  Aim d t.l t.r t.X p R n x i

structure Focused (border : Legend.Patch Q.scope) (n : ℕ) : Prop where
  pays {p i} {x : Palette g.clock mainU} (t : Ray g d) {B : Forecourt Q.scope} {A : B.Stage x.shape} :
    Aims t p R n x i → Source border A (t.terrain Q) n →
    ∃ T, (lens.pot p.vista i t A).Pays T
  calm {p i} {x : Palette g.clock mainU} (t : Ray g d) {B : Forecourt Q.scope}
      {A : B.Stage x.shape} :
    Aims t p R n x i → Source border A (t.terrain Q) n →
    (lens.pot p.vista i t A).Calm
  rise {p i j} {x y : Palette g.clock mainU} (t : Ray g d) {B C : Forecourt Q.scope}
      {A : B.Stage x.shape} {A' : C.Stage y.shape} :
    Aims t p R n x i → Aims t p R n y j → x ≤ y →
    Source border A (t.terrain Q) n → Source border A' (t.terrain Q) n →
    Delivers (calls B C .still) (x.shape.extendTo y.shape)
      (lens.pot p.vista i t A) (lens.pot p.vista j t A') (R.absInc D p x y i j) 1
  turn {p p' i} {x : Palette g.clock mainU} (t t' : Ray g d) {B C : Forecourt Q.scope}
      {A : B.Stage x.shape} {A' : C.Stage x.shape} {jog : g.setup.Jog} :
    Aims t p R n x i → Aims t' p' R n x i → (p' = p ∨ p'.Tip p) →
    Source border A (t.terrain Q) n → Source border A' (t'.terrain Q) n →
    jog.Runs x.shape (t.terrain Q) (t'.terrain Q) n →
    Delivers (calls B C jog) LinearMap.id
      (lens.pot p.vista i t A) (lens.pot p.vista i t' A') (𝟙 _) 1

end Lens
end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
