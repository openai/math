module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Gala
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove

/-!
# Vertical renewal in an unrestricted ultrapower

Paper 2, `fc:alignment:renew`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable [Division]
section Final

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]

section
variable {U : UFrame I}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [S.NeutralTensor]
variable {m : PrimeMotion P G}
variable {d : Type} [Fintype d]

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

/-- Renewed system with prescribed scores and pairing formula.
Pairing takes place in ambient limit height; the vector being paired
is from code intervals, `hvec`. See `Bouquet` for completion of the
slot (with `Prices.bouquet` and `Prices.horizontal` in gala). -/
structure Spring (p : Passage U (fun _ => R) S)
    (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S)
    (X : Raise I m false d) (F : Parade Q L G d) : Prop where
  gala : Gala l' m' s' realWidths F
  shift : Set.EqOn F.shift X.r realWidths
  mixed {w f A} (hf : l'.SlotOK 0 f) (hp : 0 < f.mass)
      (ha : Bouquet m' s' realWidths F w f A) {x v a}
      (ref : Reference X p s' x v a) :
    MeasureTheory.Integrable (fun z => a z * f z) (TimeGroup.kappa G) ∧
    ⟪(m'.D.sub.hvec s' false A (asVector x)).val, v⟫_ℝ =
      (∫ z, a z * f z ∂TimeGroup.kappa G) / f.mass

/-- Conclusion for given motion etc. -/
structure Primavera (p : Passage U (fun _ => R) S)
    (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S) : Prop where
  source : Terrain l m s
  target : Terrain l' m' s'
  rates : SameRates l l'
  degree (w) {f} (hf : l.SlotOK 0 f) :
    (l'.slots.slot w f).deg = (l.slots.slot w f).deg
  renew {d : Type} [Fintype d] (X : Raise I m false d) :
    Seed X p s' → ∃ F, Spring p l' m' s' X F

end

variable (U : UFrame I)
variable (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)

/-- Vertical renewal, for a countably incomplete ultrafilter and a unit
phase in ambient arithmetic with scalar action.

Taking an unrestricted ultrapower as in Paper 1; obtain the phase lifted
to it along a diagonal, in particular matching places, motions, scalars.
At any such lift, every set of vertical input data admits renewal, with
pairing against references. -/
structure Renewal : Prop where
  limit : ∃ S : Arith, Nonempty (ALim U (fun _ => R) (Map.id S))
  diagonal {S} (u : ALim U (fun _ => R) (Map.id S)) :
    Ambient S ∧ FormComplete S ∧ ∃ f, Nonempty (Diagonal u.pass f)
  places {S} {u : ALim U (fun _ => R) (Map.id S)} {f} (diag : Diagonal u.pass f)
      {ps : Set Nat.Primes} (places : P.ValidOn ps) :
    ∃ Q : PrimePlaces S, Q.ValidOn ps ∧
      ∃ eq : ∀ p, f.place (P.place p) = Q.place p,
        ∀ p ∈ ps, (diag.place (eq p)).Spec (fun _ => P.spec p) (Q.spec p)
  ballot {S} {u : ALim U (fun _ => R) (Map.id S)} {f} (diag : Diagonal u.pass f)
      {Q : PrimePlaces S} (valid : Q.ValidOn t.uses)
      (eq : ∀ p, f.place (P.place p) = Q.place p) :
    ∃ (t' : Tape Q L) (l' : t'.Label G), ∃ m' s',
      ScalarBallot u.pass f l m s l' m' s'
  primavera {S} {u : ALim U (fun _ => R) (Map.id S)} {f}
      {Q : PrimePlaces S} {t' : Tape Q L} {l' : t'.Label G} {m' s'}
      [NeutralTensor S]
      (ballot : ScalarBallot u.pass f l m s l' m' s') :
    Primavera u.pass l m s l' m' s'

end Final

def VerticalRenewal : Prop :=
  ∀
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ} {I : Type} {U : UFrame I}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.NeutralTensor]
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
    [U.CI],
    Fair l m → s.Valid → Renewal U l m s

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
