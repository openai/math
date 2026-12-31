module

public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.RenewalTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.AtSlot
public import OAI.NumberTheory.Langlands.ED.AmbientDefs

/-!
# Mixed slot formula in renewal: ambient variant

Paper 2, `fc:alignment:renew`, vector identity step; also for use in alignment.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open Filter Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

/-- Given the real pairings with one fixed reference on all translation
limits of a sequence, we get the real pairing on a jet limit too.
Reference must have all widths recovering. Arbitrary shifts allowed.
As in `fc:alignment:renew` we apply this at positive-mass profiles. -/
class FairAPI [Division] : Prop where
  pairing
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I} [U.CI]
      {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {p : Passage U (fun _ => R) S} {s : Scalar S}
      {m : PrimeMotion P G} {l : t.Label G} {close : Bool} (h : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Provision l m close) (hs : s.Valid)
      {d e : Type} [Fintype d] [Fintype e]
      (x : d → GaussRat) (y : e → GaussRat)
      (X : I → RelDiagram d (m.horiz close).R) (v : Place R) (c : I → ℝ)
      (w : ℝ) {g : Profile G} (hg : l.SlotOK 0 g)
      {A : Diagram d S.B} (ha : s.Horizontal A)
      (slot : Lands p (fun i => (X i).post (m.atSlot close l (w + c i) g)) A)
      {Y : I → RelDiagram e R} {B : Diagram e S.B}
      (hb : s.Horizontal B) (ref : Lands p Y B)
      {a : TimeGroup G → ℝ} (cont : Continuous a)
      (moved : ∀ {z : I → TimeGroup G} {r}, Tendsto z U.f (𝓝 r) →
        IsCompact (closure (Set.range z)) →
        ∃ D, s.Horizontal D ∧
          Lands p (fun i => (X i).post (m.moved close v (c i) (z i))) D ∧
          ⟪s.vec D (GaussRat.toComplex ∘ x), s.vec B (GaussRat.toComplex ∘ y)⟫_ℝ = a r) :
    g.mass * ⟪s.vec A (GaussRat.toComplex ∘ x), s.vec B (GaussRat.toComplex ∘ y)⟫_ℝ =
      ∫ z, g z * a z ∂TimeGroup.kappa G

end OAI.NumberTheory.Langlands.ED.Mix
