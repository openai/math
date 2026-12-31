module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Caption

/-!
Both played charge and translated readings priced via one salary route.
For readings take motion before taking exposure; bring moved references.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}] {w : Street g K L}

open DG SatakeEq


variable {p : Premiere w} {x : Estate w} (b : Program p x) (a : Preface b.B)

theorem captions (h : b.original.Good) :
    ∃ f, Projects (venue p).film w.D ((rankVenue p).coupon _) (venue p).dials g.dimensions
        p.m.p.face (terrain (venue p) p.m.p) (width p.c) (exposure p) b.i f 1 ∧
      (∀ X, Quote _ (fee p x)
        (f.h.obj (b.board.h.obj (a.e.h.obj X)))
        ((b.played a).y X)) ∧
      ∀ X z, Quote _ (refFee (fee p x) (direction g z))
        (f.h.obj (b.board.h.obj ((b.move z).h.obj (a.e.h.obj X))))
        ((b.played a).m motionWeight X z) := by
  obtain ⟨f,hf,u,v⟩ := b.itinerary.caption
  refine ⟨f,hf,fun _ => u _,fun X z => ?_⟩
  rw [show (b.played a).m motionWeight X = b.original.m motionWeight (a.e.h.obj X) from
    prefixed_reading a.e b.move b.y motionWeight h X]
  exact v _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
