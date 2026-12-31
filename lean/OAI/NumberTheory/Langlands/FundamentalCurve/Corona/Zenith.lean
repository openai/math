module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Solar

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division]
open Extension Transform.Apogee

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {s : Scalar R} {l : t.Label G} {a : Sample P G}

abbrev Short (L : ℝ) (f : Profile G) := ∃ B : Box L, f ≤ B.profile

/-- Basic inputs on either side of the extension. -/
structure Dawn (l : t.Label G) (a : Sample P G) (s : Scalar R) : Prop where
  valid : s.Valid
  scales : a.D.ScalesDegree
  setup : SlotSetup l a
  slot (w) (f : Profile G) : l.Regular f → Short L f → l.SlotOK w f

/-- Actual data on one good model, available after extension. -/
structure Sun (l : t.Label G) (a : Sample P G) (s : Scalar R)
    (M : Model a.D) {H : HilbRep (TimeGroup G)}
    (k : Marks M.R H) : Prop extends Dawn l a s, Star a s M k where
  model : Valid a.D true M
  noon (w) (f : Profile G) :
    l.Regular f → Short L f →
    ∃ i, Lamp l a M w f i ∧
      Heat (Extension.scalar a.D s M) H (fun A => k.vec A) i f

def Zenith (l : t.Label G) (a : Sample P G) (s : Scalar R) : Prop :=
  ∃ M H k, Sun l a s M (H := H) k

structure High (l : t.Label G) (a : Sample P G) (s : Scalar R)
    {S : Arith} [Ambient S] {Q : PrimePlaces S}
    (g : Map R S) (b : Sample Q G) (r : Scalar S) : Prop where
  conn : g.Matches P Q t.uses
  compat : conn.strong.wireEmb.Carries a.D b.D
  scalar (z) : g.cT.mapUnit (s z) = r z
  regular (f : Profile G) : l.Regular f → (l.map g Q).Regular f
  zenith : Zenith (l.map g Q) b r

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
