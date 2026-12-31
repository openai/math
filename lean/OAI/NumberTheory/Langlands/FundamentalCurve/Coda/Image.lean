module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.TapeMapLabel

/-! # Image of a parade

On ambient bundles; slot comparison for each test. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {φ : Map R S} {Q : PrimePlaces S} {t' : Tape Q L}

section

variable (φ Q)

/-- Image pennant: literal tape/label mapping (including box slots). -/
def postPennant (X : Pennant P L G) : Pennant Q L G :=
  ⟨X.tape.map φ Q,X.label.map φ Q,X.shift⟩

/-- Candidate comparison on derived slots. -/
structure Patch (X : Pennant P L G) where
  out (w : ℝ) (f : Profile G) :
    Mor (φ.c (X.slot w f).obj) ((postPennant φ Q X).slot w f).obj
  back (w : ℝ) (f : Profile G) :
    Mor ((postPennant φ Q X).slot w f).obj (φ.c (X.slot w f).obj)

end

variable {X : Pennant P L G}

section
variable (l : t.Label G) (k : Patch φ Q X)
local notation "Y" => postPennant φ Q X

/-- Image slots identified on all widths, respecting all structure. -/
structure Stitched : Prop where
  out_back (w) {f} : l.SlotOK 0 f → k.out w f ≫ₐ k.back w f = aid _
  back_out (w) {f} : l.SlotOK 0 f → k.back w f ≫ₐ k.out w f = aid _
  box (B : Box L) (w) {f} : l.SlotOK 0 f → f ≤ B.profile →
    φ.c.map (X.label.boxMap B (w + X.shift) f) ≫ₐ k.out w f =
      (Y).label.boxMap B _ _
  ev {w f} : l.SlotOK 0 f → 0 ≤ w + X.shift →
    φ.c.map (X.eval w f) ≫ₐ k.out w f = (Y).eval w f
  rad {p u w f} : p ∈ t.uses → u ≤ w → l.SlotOK 0 f →
    φ.c.map (X.rad p u w f) ≫ₐ k.out w f = k.out u f ≫ₐ (Y).rad p u w f
  res (w) {f g} : l.SlotOK 0 f → l.SlotOK 0 g → g ≤ f →
    φ.c.map (X.res w f g) ≫ₐ k.out w g = k.out w f ≫ₐ (Y).res w f g

end

variable [Division]
variable {d : Type} [Fintype d]

/-- Comparison data for an image parade. -/
abbrev Pattern (φ : Map R S) (Q : PrimePlaces S) (F : Parade P L G d) :=
  ∀ W, Patch φ Q (F W)

/-- Image parade. Arrows on tape literal; on slots through the comparisons. -/
def postParade {F : Parade P L G d} (k : Pattern φ Q F) :
    Parade Q L G d where
  obj W := postPennant φ Q (F W)
  map {W V} α := {
    tape := fun w => φ.c.map ((F.map α).tape w)
    slot := fun w f =>
      (k W).back w f ≫ₐ φ.c.map ((F.map α).slot w f) ≫ₐ (k V).out w f }

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
