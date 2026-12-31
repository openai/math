module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Heat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Transport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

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


structure Star (a : Sample P G) (s : Scalar R) (M : Model a.D)
    {H : HilbRep (TimeGroup G)} (k : Marks M.R H) : Prop where
  good : Marked a.D s M k
  total : k.Total (Extension.scalar a.D s M)
  unitary : H.Unitary

open TimeGroup _root_.MeasureTheory

structure Solar (l : t.Label G) (a : Sample P G) (s : Scalar R) : Prop extends Facts l a where
  models (c : Bool) : ∃ M, Valid a.D c M
  shift {M c} : Valid a.D c M →
    let σ := Extension.scalar a.D s M
    ∀ z, ∃ r, σ.Similarity σ (Extension.translate a.D M z).bundleT r
  stars {M c} : Valid a.D c M →
    (Extension.scalar a.D s M).Valid ∧ ∃ H k, Star a s M (H := H) k
  slot (w) (f : Profile G) : l.Regular f → (∃ B : Box L, f ≤ B.profile) → l.SlotOK w f
  law {M c H k w f i} :
    Valid a.D c M →
    Star a s M (H := H) k →
    l.Regular f → (∃ B : Box L, f ≤ B.profile) →
    Lamp l a M w f i →
    let σ := Extension.scalar a.D s M
    σ.Dilates σ i (t.mult * f.mass) (t.mult * f.moment) (l.slots.slot w f).deg ∧
    Heat σ H (fun A => k.vec A) i f ∧
    ∀ x : H, Integrable (fun z => f.signal z • H.ρ z⁻¹ x) (kappa G) ∧
      f.mean H x = ∫ z, f.signal z • H.ρ z⁻¹ x ∂kappa G

def Conclusion : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {s : Scalar R} {l : t.Label G} {m : PrimeMotion P G},
    s.Valid → l.Phase m → t.Full → Solar l m.sample s

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
