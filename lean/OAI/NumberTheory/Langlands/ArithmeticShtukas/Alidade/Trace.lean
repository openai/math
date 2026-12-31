module

import OAI.NumberTheory.Langlands.PriceCuts

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Restricts
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.DuetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Current

/-!
# Tracing wages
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
open _root_.CategoryTheory Wall Wall.Ordnance.ChartBook.Bounty
open Film.Fountain
open AbsPlan

variable [Serre.Available.{0}] {D : Depot L} {r : Q.RHitch R} {q : Fuel}
variable {lens : Lens D R d Q} {border : Legend.Patch Q.scope}

namespace Lens.Focused

variable {n : ℕ} {t t' : Ray g d} {p p' : AbsPlan g K}
    {x y : Palette g.clock mainU} {i j : R.Pad mainU}
    {B C : Forecourt Q.scope}

private theorem motion {c c' : Face} {A : B.Stage c} {A' : C.Stage c'}
    {v : Vista g K} {F' : (R.hub D c i).C ⟶ (R.hub D c' j).C}
    {r f X Y} (d : Delivers r f (lens.pot v i t A) (lens.pot v j t' A') F' 1)
    (ps : ∃ T, (lens.pot v j t' A').Pays T) (e : Nonempty (F'.h.obj X ≅ Y)) :
    A.book.FromBelow A'.book r f 1
      ((lens.pot v i t A).stamp X) ((lens.pot v j t' A').stamp Y) := by
  obtain ⟨_, pay⟩ := ps
  have below := d.fromBelow one_ne_zero X
  rw [Complex.ofReal_one] at below
  intro _ _ _ _ hy i j _ hs
  exact ((pay.isCharge hy (j.eligible hs)).iso e.some).symm.trans (below i j hs)

variable (h : lens.Focused border n)
include h


section
variable {A : B.Stage x.shape} {A' : B.Stage y.shape}

theorem high (a : Aims t p R n x i) (a' : Aims t p R n y j) (le : x ≤ y)
    (src : Source border A (t.terrain Q) n) (dst : Source border A' (t.terrain Q) n)
    {X Y} (e : Nonempty ((R.absInc D p x y i j).h.obj X ≅ Y)) :
    A.book.FromBelow A'.book Eq (x.shape.extendTo y.shape) 1
      ((lens.pot p.vista i t A).stamp X) ((lens.pot p.vista j t A').stamp Y) := by
  have d := Duet.enlarge (h.rise t a a' le src dst) callsStill
  exact motion d (h.pays t a' dst) e

end

section
variable {A : B.Stage x.shape} {A' : C.Stage x.shape}

theorem round (a : Aims t p R n x i) (a' : Aims t' p' R n x i)
    (tip : p' = p ∨ p'.Tip p) (ref : p'.vista = p.vista)
    (src : Source border A (t.terrain Q) n) (dst : Source border A' (t'.terrain Q) n)
    {jog : g.setup.Jog} (runs : jog.Runs x.shape (t.terrain Q) (t'.terrain Q) n) (X) :
    A.book.FromBelow A'.book (calls B C jog) LinearMap.id 1
      ((lens.pot p.vista i t A).stamp X) ((lens.pot p.vista i t' A').stamp X) :=
  motion (h.turn t t' a a' tip src dst runs)
    (ref ▸ h.pays t' a' dst) ⟨(DG.DMap.hId _).app X⟩

theorem still {A' : B.Stage x.shape}
    (a : Aims t p R n x i) (a' : Aims t' p R n x i)
    (src : Source border A (t.terrain Q) n) (dst : Source border A' (t'.terrain Q) n)
    (runs : FieldSetup.Jog.still.Runs x.shape (t.terrain Q) (t'.terrain Q) n) (X) :
    A.book.FromBelow A'.book Eq (x.shape.extendTo x.shape) 1
      ((lens.pot p.vista i t A).stamp X) ((lens.pot p.vista i t' A').stamp X) := by
  rw [Face.extendTo_self]
  exact motion (Duet.enlarge (h.turn t t' a a' (.inl rfl) src dst runs) callsStill)
    (h.pays t' a' dst) ⟨(DG.DMap.hId _).app X⟩


open Lab

theorem beyond {A'' : C.Stage y.shape}
    (a : Aims t p R n x i) (b : Aims t' p' R n x i) (c : Aims t' p' R n y j)
    (tip : p' = p ∨ p'.Tip p) (ref : p'.vista = p.vista)
    (src : Source border A (t.terrain Q) n) (mid : Source border A' (t'.terrain Q) n)
    (dst : Source border A'' (t'.terrain Q) n)
    (res : A'.book.Restricts A''.book (x.shape.extendTo y.shape))
    {jog : g.setup.Jog} (runs : jog.Runs x.shape (t.terrain Q) (t'.terrain Q) n)
    (le : x ≤ y) {X Y} (e : Nonempty ((R.absInc D p' x y i j).h.obj X ≅ Y)) :
    A.book.FromBelow A''.book (calls B C jog) (x.shape.extendTo y.shape) 1
      ((lens.pot p.vista i t A).stamp X) ((lens.pot p'.vista j t' A'').stamp Y) := by
  have high := h.high b c le mid dst e
  rw [ref] at high ⊢
  rw [← one_mul (1:ℂ), ← LinearMap.comp_id (x.shape.extendTo y.shape)]
  have e' (w : x.shape → ℝ) : rx LinearMap.id w = w :=
    congrArg (fun r => r.vec w) (Route.ofRat_id (ι := x.shape))
  exact res.chain (fun _ hw => by rwa [e'])
    (h.round a b tip ref src mid runs X) high

end

theorem trusted {A : B.Stage x.shape}
    (a : Aims t p R n x i) (v : (R.hub D x.shape i).Staffed)
    (src : Source border A (t.terrain Q) n) (X) :
    A.book.Trusted ((lens.pot p.vista i t A).stamp X) :=
  let ⟨_,pay⟩ := h.pays t a src
  pay.trusted X v

end Lens.Focused

open Lab

def Crew (D : Depot L) (R : RGov g K L) (d : Donor K) : Prop :=
  ∀ {t : Ray g d} {p n x i}, Lens.Aims t p R n x i →
    (R.hub D x.shape i).Staffed

theorem Primed.crew (h : Primed r q) (l : D.Law) (m : Multiplier) :
    Crew D R d := by
  intro _ _ _ x _ a
  exact ⟨inferInstanceAs (Finite ↥x.shape), _, l.base.bench (h.shot a m).delivers.src⟩

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
