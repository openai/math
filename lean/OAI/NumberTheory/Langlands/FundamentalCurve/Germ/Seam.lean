module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.NumberTheory.Langlands.TimeMode.ModeCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Wave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Determinant
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.PSD

/-!
# fc:alignment:volume
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ

open ArithmeticIntersections Cen MatrixVolume TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

abbrev modePrice (m : PrimeMotion P G) (p : TimeMode G) :=
  p.cost (modeMeasure m.retainedᶜ m.law)

/-- Top spectator cut on the empty product. -/
def emptyTrace : Trace (R := R) Ctx.one := ⟨⊤, by simp⟩

theorem empty_spec :
    (Ctx.one : Room R).Neutral ∧ rk (emptyTrace (R := R)).val = 1 := by
  refine ⟨fun i => i.elim, ?_⟩
  rw [emptyTrace]
  dsimp only
  rw [Sb.rk_top]
  exact R.rank_unit

variable [R.Ambient] {s : Sample P G} {p : TimeMode G} {I : Type} [Fintype I] [LinearOrder I]

/-- Centering additions. **No** moment smallness required (we prove convergence
even without it). δ tends to zero at every link; equivalently their sum tends to zero. -/
structure Additions (D : Sq p.dim I) {α : Type} (l : Filter α)
    (u : α → Link I → Train p) : Prop where
  delta (e) : Tendsto (fun n => (u n e).delta) l (𝓝 0)
  coord (e) : Tendsto (fun n => (u n e).val.coord p) l (𝓝 (D e.val.2 e.val.1))

/-- v is a centered volume: every net with centering additions, tapes of
choice (at each stage for each vertex), final effective widths converging
as indicated, yields a net of volumes converging to v. -/
def Limit (p : TimeMode G) (a : ℝ) (D : Sq p.dim I) {T : Room R} (B : Venue s T I)
    (C : Link I → LProfile G) (v : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ (u : α → Link I → Train p)
    (N : α → I → Source s) (k : α → I → ℝ),
    Additions D l u → Tendsto k l (𝓝 (width a D)) →
    Tendsto (fun n => B.volume (N n) (k n) (fun e => C e + (u n e).val)) l (𝓝 v)

/-- Volume formula (all clauses) at one Hermitian matrix. -/
structure Formula (s : Sample P G) (p : TimeMode G) (a : ℝ) (D : Sq p.dim I) : Prop where
  /-- Additions exist even with forward moments tending to zero. -/
  additions : ∃ u : ℕ → Link I → Train p, Additions D atTop u ∧
    ∀ e, Tendsto (fun n => (u n e).val.moment) atTop (𝓝 0)
  /-- Centered volume exists. -/
  limit {T : Room R} (h : T.Neutral) (B : Venue s T I) (C : Link I → LProfile G) :
    ∃! v, Limit p a D B C v
  /-- On PSD, coefficient formula with trivial background (take L = `emptyTrace`,
  with `empty_spec`). More generally the scaling with rank of a spectator cut. -/
  bareLimit (hD : PSD D) {J : Type} [Fintype J] {φ : p.Mat → Matrix J J ℝ} (hφ : Model p.alg φ)
      {k : ℕ} (e : I ≃ Fin k) {T : Room R} (h : T.Neutral) (L : Trace T) :
    Limit p a D (bare s I L) 0 (rk L.val * top e (form a φ D))

/-- Centered volume theorem at a level. -/
structure Theorem (m : PrimeMotion P G) : Prop where
  spectrum (ρ) : IsSpectralPair m.retainedᶜ (poleCoeff ρ) (traceCoeff m.law ρ)
    (modeMeasure m.retainedᶜ m.law ρ) (modeResidual m.retainedᶜ m.law ρ)
  locallyFinite (ρ) : MeasureTheory.IsLocallyFiniteMeasure (modeMeasure m.retainedᶜ m.law ρ)
  source : Nonempty (Source m.sample)
  /-- Any phase at the level supplies a source; omissions may even differ
  on a sparse set. -/
  eligible {L : ℝ} {t : Tape P L} {l : t.Label G}
    {n : PrimeMotion P G} (ph : l.Phase n) (e : ∀ᶠ v in cosparse, m.h v = n.h v) :
    l.source.Good m.sample 1
  formula (p : TimeMode G) (hp : 0 < modePrice m p) {I : Type} [Fintype I] [LinearOrder I]
    {D : Sq p.dim I} (hD : Herm p.alg D) :
    Formula m.sample p (modePrice m p) D

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
