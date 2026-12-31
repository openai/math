module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance.Descent
public import OAI.NumberTheory.Langlands.Harmonic.StableRing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CurveBook.GamePowers
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Global
import OAI.NumberTheory.Langlands.Hyper.SplitProof
import OAI.NumberTheory.Langlands.Harmonic.TraceProof
import OAI.NumberTheory.Langlands.Harmonic.PresentationProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Light

/-!
# Principal cohomology conclusions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Hyper CompactlySupported
open Harmonic

variable {k : Type} [Field k] [Points k] {G : Ground} {H : Harmonic G.K}
  (A : Album k G H)
  (d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ)
  (d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ)

/-- Principal conclusions for:
* the weight and lifting theorem (`plays.toPowers`, on the given Album of
  sites, lifts, comparisons);
* higher products (`freedom`);
* the Künneth theorem, graph criterion and independence (`ring`;
  for naturality see in particular `Plays.move_play`);
* independence also in the degreewise stable algebra (`coda`);
* the descent theorem (`descent`).
-/
structure Encore : Prop where
  plays : A.Plays d₀ d
  freedom (P : Permission G.Z) : (A.leaf P).Harvest
  ring (P : Permission G.Z) : Recital (plays.prepared P)
  coda (P : Permission G.Z) : Coda (plays.prepared P)
  descent {P} {Γ : Type} [Group Γ] (r : A.Dance P Γ) (E : Twist Γ) :
    letI := plays.divisor
    letI := plays.omega
    r.Descent E plays

variable {A d₀ d}

theorem Plays.encore (p : A.Plays d₀ d) : A.Encore d₀ d := by
  have := splitResult
  have := p.divisor
  have := p.omega
  exact ⟨p,p.harvest,p.recital,fun P => (p.recital P).coda,fun r E => r.descent E p⟩

theorem Encore.natural (e : A.Encore d₀ d) :
    H.NaturalKernel G d :=
  e.plays.natural_of_recital e.ring

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

open CategoryTheory Hyper

variable {k : Type} [Field k] {D : Display k} [IsSite D]

lemma Global.whole (h : D.Global) : Whole D.J := by
  refine Light.whole ⟨?_,fun f nat => (h f nat).exists⟩
  by_contra! he
  exact zero_ne_one ((h (fun _ => 0) (fun _ => map_zero _)).unique
    (y₁ := 0) (y₂ := 1)
    (fun _ => Subsingleton.elim ..) (fun _ => Subsingleton.elim ..))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions CompactlySupported
open Harmonic

variable {k : Type} [Field k] [Points k] {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
  (m : Metering K)
  (d₀ : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ)
  (d : C_c(K.G.Pt, ℂ) →ₗ[ℂ] ℂ)

/-- The principal cohomology conclusions for the curve, for any
retained-label data. -/
structure Metering.CurveEncore : Prop where
  retained : Nonempty K.G.Retained
  all (o) : ∃ h : CurveBook m o, h.album.Encore d₀ d

variable {m d₀ d}

lemma Metering.CurveEncore.natural (e : m.CurveEncore d₀ d) :
    K.H.NaturalKernel K.G d := by
  obtain ⟨o⟩ := e.retained
  obtain ⟨_,ha⟩ := e.all o
  exact ha.natural

lemma CurveBook.encore [K.G.DivPull] [HaveOmega k]
    {o} (h : CurveBook m o)
    (det : ∀ P, (K.g.powerSetup true K.s o P).Detective (K.g.board true true _)
      ((m.powerLeaf o P).forms.restrictScalars ℝ) (wtT K.H.quat))
    (aligned : m.AlignPowers d₀)
    (ap : K.H.Approximable)
    (line : K.H.HasLine)
    (base : ∀ P : Permission K.G.Z, ((K.g.curve true).stage true P.ctx).Global)
    (compat : ∀ f, d (ccOfReal f) = d₀ f) :
    h.album.Encore d₀ d := by
  have := line.nontrivial
  exact Album.Plays.encore {
    toPowers := h.powers d₀ det K.H.tensorCriterion ap aligned
    whole := fun P => (base P).whole
    trace := K.H.mixedTrace
    nt := line.nontrivial
    presented := line.presented
    compat := compat
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
