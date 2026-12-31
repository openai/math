module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Lace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Exhibit
public import OAI.NumberTheory.Langlands.Curtain
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# A priced pane

We use a single width price and (measured-test) charge. A Badge puts
these data on a category with seeds, enough to value a ticket.
A Pane observes many badges with common seeds at once: on one live
grid it supplies their positive realizations, thus realizing the
pricing marker on master salon observations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open CategoryTheory.Langlands

open _root_.CategoryTheory DG LatticeModifications Peak

set_option backward.isDefEq.lazyProjDelta false

variable {G : Graph}

def Badge.toKnot (x : Badge G) : Knot where
  C := x.C
  price := x.price
  pay := x.pay

def challenge (a : Form.Ticket G) : Challenge G where
  val {D} _ x := a.eval (C := D.triCat) x

theorem ok_challenge (a : Form.Ticket G) : (challenge a).OK where
  iso i := a.eval_iso i
  post {C D} _ _ F ex x :=
    (a.eval_post (C := C.triCat) (D := D.triCat) x F ex).map (·.symm)

/-- Main witness for a family of readings sharing positive data. -/
structure Pane (G : Graph) (A : Ac.{0}) {σ : Type}
    (L : Lab σ) (z : σ → ℂ) (k : ℝ) where
  {ι : Type}
  tester : Test ι
  b : Branch tester L
  roll : Roll G tester.Packet A
  resolves : tester.Resolves
  tail (i) : tester.Tail (roll.live i)
  nn : 0 ≤ k
  tied : b.Tied z k
  feasible (M : Metal) : M.Good → tester.Feasible M.C


namespace Pane

variable {A : Ac.{0}} {σ : Type} {L : Lab σ} {z : σ → ℂ} {k : ℝ}
  (P : Pane G A L z k)

abbrev Witness (v : Sight A) (m : Mint v.H)
    (x : G.Rep (P.tester.Rep m.metal.C).Obj) : Prop :=
  Nonempty (((P.roll.post (Sheet.showAF v.read)).post m.up).Frame
      (x.post (P.tester.curtain.view _)))

/-- A paid reading of the pane.

A coupon maps the badge into a branch display while preserving
prices and measurements (up to a positive scale), matching seeds.
The imagined investment and realization use the same scale as mint. -/
def Reads (v : Sight A) (b : Badge G) : Prop :=
  ∃ (m : Mint v.H) (r : ℝ) (_ : m.Good r)
    (x : G.Rep (P.tester.Rep m.metal.C).Obj),
    P.Witness v m x ∧
    ∃ (e : P.tester.Feasible m.metal.C)
      (F : b.C ⟶ (P.b.face m.metal e).C),
      b.toKnot.Offers (P.b.spot z m.metal e) F r ∧
      Nonempty (b.gen.post F.h ≅ x.post (P.b.showRep m.metal e).h)

abbrev sheet : Sheet G P.tester.Packet := ⟨P.roll.live⟩

def reader (a : Form.Ticket G) (s : Stripe) : Recorder P.sheet.Q :=
  (s.marker P.b z P.feasible).recorder (challenge a) P.sheet P.tester.curtain

variable [StripeLaw]

theorem ok [RoofLaw] [MarkerLaw] (a : Form.Ticket G) (s : Stripe) :
    (P.reader a s).OK k (s.c k) := by
  have high : P.tester.curtain.High P.tester.high :=
    fun _ h => (P.resolves _ h).curtain
  exact MarkerLaw.ok (P.sheet.clear _ high P.tail)
    (StripeLaw.ok s P.nn P.tied _) (ok_challenge a)

/-- A reading pays the observed sight the value on every ticket. -/
theorem pays (a : Form.Ticket G) (s : Stripe)
    {v : Sight A} {b : Badge G} (h : P.Reads v b) :
    (P.reader a s).Pays (P.sheet.diagram P.roll) v (b.value a s) := by
  obtain ⟨m, r, g, x, draw, e, F, offer, ⟨iso⟩⟩ := h
  refine ⟨m, r, g, x, P.sheet.drawMap _ v.read (fun _ _ => id) draw, ?_⟩
  refine StripeLaw.fare s (P.tied.good _ g.metal.complete e) offer ?_
  exact ((ok_challenge a).post _ F.exact _).some.symm ≪≫
    ((ok_challenge a).iso iso).some ≪≫
    ((ok_challenge a).post _ (P.b.showRep m.metal e).exact _).some

theorem exhibit [RoofLaw] [MarkerLaw]
    {I : Type*} {v : I → Sight A} {b : I → Badge G}
    (h : ∀ i, P.Reads (v i) (b i)) :
    Exhibit k v b :=
  fun a s => ⟨_,_,P.ok a s, P.sheet.diagram P.roll, 1, zero_lt_one, fun i => by
    rw [one_smul]
    exact P.pays a s (h i)⟩

end Pane
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
