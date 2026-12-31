module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Drill
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Gala
public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Image
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn

/-!
# Fixed renewal on a stage in an ultrapower, returning renewed systems

Paper 2, `fc:alignment:fixed-renew`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

open Cardinal Filter

variable [Division]
section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [R.NeutralTensor] [S.NeutralTensor]
variable (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)

section

variable {d : Type} [Fintype d]

/-- The list of columns of a linear map. -/
abbrev ListOf (m : PrimeMotion P G) (s : Scalar R) (d : Type) :=
  (d → ℂ) →ₗ[ℂ] m.height s false

/-- Concentration as in the manuscript. -/
abbrev Trains (v : ListOf m s d) (A : ℕ → Diagram d (m.horiz false).R.B) :=
  Approximates m s false A 0 ((m.height s false).subtype.comp v)

/-- A renewed system for the list: gala with the required score, and
the slot vector formula on code intervals (as well as ambient form). -/
structure Number (v : ListOf m s d) (F : Parade P L G d) : Prop where
  gala : Garden.Gala l m s Set.univ F
  realizes : F.Realizes l m s v
  slot (w) {f} (hf : l.SlotOK 0 f) (hp : 0 < f.mass) (x) :
    (f.mass : ℂ) • m.D.sub.hvec s false (F.slotH (m.D.sub.stage false) w f) x =
      f.mean (m.heightRep s false) (v x)

end

variable {U : UFrame ℕ} {θ : Cardinal.{0}} {φ : Map R S}
variable (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S)
variable (p : Passage U (fun _ => R) S)

/-- Renewal in the extension. -/
structure Opening : Prop where
  source : Garden.Terrain l m s
  target : Garden.Terrain l' m' s'
  rates : SameRates l l'
  height : m.height s false = m.height s true
  trains {d : Type} [Fintype d] (v : ListOf m s d) : ∃ A, Trains m s v A
  start {d : Type} [Fintype d] {v : ListOf m s d} {A}
      (a : Trains m s v A) (w : Place R) :
    (Renewal.drillRaise v A w).Valid p s' ∧
    ∃ F, (Renewal.drillRaise v A w).Renews p l' m' s' F ∧
      Garden.Gala l' m' s' Set.univ F

/-- Renewal returns as required. -/
structure Finale (r : Return φ) : Prop where
  morph : RunnerMorph r.toMap l' m' s' l m s
  image {d : Type} [Fintype d] {v : ListOf m s d} {A}
      (a : Trains m s v A) {w : Place R} {F}
      (h : (Renewal.drillRaise v A w).Renews p l' m' s' F) :
    ∃ k : Pattern r.toMap P F,
      (∀ W, Stitched l' (k W)) ∧ Number l m s v (postParade k)

end

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)

/-- Fixed renewal, at one level and tape; includes return from any
full trimmed ultralimit equipped with diagonal and large return filter. -/
structure Curtain : Prop where
  setup : l.RunSetup m
  source : Garden.Terrain l m s
  height : m.height s false = m.height s true
  trains {d : Type} [Fintype d] (v : ListOf m s d) : ∃ A, Trains m s v A
  number {d : Type} [Fintype d] (v : ListOf m s d) : ∃ F, Number l m s v F
  play {U : UFrame ℕ} (free : U.f ≤ atTop)
      {S Lg : Arith} [S.Full] [S.Trimmed] {j : Map S Lg} {φ : Map R S}
      {a : ALim U (fun _ => R) j} (diag : Diagonal a.pass φ) :
    (∃ (Q : PrimePlaces S) (t' : Tape Q L) (l' : t'.Label G),
      ∃ m' s', ScalarRunner a.pass φ l m s l' m' s') ∧
    ∀ {Q : PrimePlaces S} {t' : Tape Q L} {l' : t'.Label G} {m' s'},
      ScalarRunner a.pass φ l m s l' m' s' →
      Opening l m s l' m' s' a.pass ∧
      ∀ {θ}, 𝔠 < θ → ∀ ret : ReturnFilter φ θ, ∀ᶠ r in ret.l, Finale l m s l' m' s' a.pass r

end

/-- Full production for each EC arithmetic: return stage plus conclusion
for each unit phase, so simultaneous return with old data as well. -/
structure Playbill (R : Arith) [R.NeutralTensor] : Prop where
  stage :
    ∃ (U : UFrame ℕ) (S Lg : Arith) (j : Map S Lg) (a : ALim U (fun _ => R) j)
      (φ : Map R S) (θ : Cardinal.{0}),
      U.f ≤ atTop ∧ S.Full ∧ S.Trimmed ∧ Nonempty (Diagonal a.pass φ) ∧
        𝔠 < θ ∧ Nonempty (ReturnFilter φ θ)
  curtain
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.UnitPhase m) (hs : s.Valid) :
    Curtain l m s

def FixedRenewal : Prop :=
  ∀ {R : Arith} [R.NeutralTensor] {Λ}, R.EC Λ → Playbill R

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
