module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.BrightRow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Exhibits.Same

/-! Partner criterion for pegged motion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Lab Probe _root_.Filter

open scoped Ac

variable {σ : Type} {d : σ → ℕ} {G : Graph}

variable [Fintype σ] {ι : Type} {L : Lab ι} {H : Heart}

def Backed (V : Venue L) (s : Stencil σ ι)
    (x : G.Rep V.C.Obj) (R : Roll G (Line ℚ d) H.C)
    (v : G.Obj) {Z} (u : x.obj v ⟶ Z)
    (good : Line ℚ d → Prop) (k : ∀ t, Sb (R.obj v t)) :=
  ∃ Y : Mint H, Y.Good 1 ∧ ∃ j, Light.Shines j L s V.P.price 1 ∧
    Receives (Y := Y) j R x v u good k

variable {V : Venue L} {s : Stencil σ ι}
    {R : Roll G (Line ℚ d) H.C} {v : G.Obj}
    {good : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}
    {A : Scene L} {c : Seal.Mode} {f : G.Map A.seed} {F : (A.sec c).C ⟶ V.C}
    {Z} {u : ((A.gen c).pre f).obj v ⟶ Z} {rate r : ℝ}

theorem Backed.align [CanvasLaw]
    {x : G.Rep V.C.Obj} {Z'} {u' : x.obj v ⟶ Z'}
    (ba : Backed (H := H) V s x R v u' good k)
    (src : BrightRow (H := H) (A.sec c) s r ((A.gen c).pre f) R v u good k)
    (ready : A.Ready) (res : (A.gen c).Resolves f) (covers : s.Covers L)
    (showF : ∀ ⦃z⦄, z ∈ L.tube → F.Shows ((A.sec c).P.price z) (V.P.price z) rate)
    (high : R.High) (peg : ((A.gen c).pre f).post F.h ≅ x) :
    Align (F.h.map u) u' (Graph.Rep.isoAt peg v) := by
  obtain ⟨Y,m,j,sh,sq,h⟩ := ba
  exact Exhibits.same src.ex ready res covers showF high peg m sh h
    (src.high.mono fun _ p => ⟨p.2,p.2,rfl⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
