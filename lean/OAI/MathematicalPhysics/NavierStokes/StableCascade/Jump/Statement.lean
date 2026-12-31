module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement
public import OAI.Analysis.Calculus.JetBounds.Definition


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory
open scoped ContDiff

namespace StableCascade.Jump
open scoped FastVector FastLp FastSob

local notation "X" => Leb ⊤ R3

/-- Finitely many times with a jump (possibly zero) at each. -/
structure Schedule where
  times : Finset ℝ
  jump : ℝ → X
  nonneg : ∀ t ∈ times, 0 ≤ t
  off : ∀ t ∉ times, jump t = 0

/-- Piecewise maximal mild solution. `u` is the incoming velocity; `u 0` the datum.
A nonnegative time is reached if strictly before `life`. We allow scheduled
jumps that won't be reached (these are ignored). -/
structure History (ν : ℝ) extends Schedule where
  life : EReal
  u : ℝ → X
  pos : 0 < life
  /-- On a segment `(s,t]` after any reached `s`, with no scheduled times in
  the interior: compare to ordinary mild evolution from the outgoing state
  at `s`. In particular, `t` is reached iff it's before breakdown in that
  evolution. -/
  restart (s t : ℝ) (hs : 0 ≤ s) (hl : s < life) (lt : s < t)
      (clear : ∀ r ∈ Ioo s t, r ∉ times) :
    (t < life ↔ ↑(t - s : ℝ) < BoundedMild.lifespan ν (u s + jump s)) ∧
    (t < life → u t = BoundedMild.solution ν (u s + jump s) (t - s))

namespace History

variable {ν : ℝ} (p : History ν)

def out (t : ℝ) : X := p.u t + p.jump t

/-- Incoming representative, used at positive reached times. -/
def vel (t : ℝ) : R3 → R3 := contRep (p.u t)

/-- Outgoing representative at positive reached times, for continuous jumps. -/
def velOut (t : ℝ) : R3 → R3 := contRep (p.out t)

def Sol : Prop := Solenoidal (p.u 0) ∧ ∀ t, Solenoidal (p.jump t)

/-- Total $C^k$ budget in lab coordinates. Thus also allows a sufficiently
small total $W^{k+1,\infty}$ (read as bounded $C^k$ with Lipschitz $k$th derivatives). -/
def Budget (k : ℕ) (δ : ℝ) : Prop :=
  (∀ t, contRep (p.jump t) =ᵐ[volume] p.jump t) ∧
  ∃ c : ℝ → ℝ,
    (∀ t, JetBoundOn k 1 1 (contRep (p.jump t)) univ (c t)) ∧
    ∑ t ∈ p.times, c t ≤ δ

def cost : ℝ := ∑ t ∈ p.times, ‖p.jump t‖

def diffCost (q : History ν) (s : ℝ) : ℝ :=
  ‖p.u s - q.u s‖ + ∑ t ∈ (p.times ∪ q.times) with s ≤ t, ‖p.jump t - q.jump t‖

def Eligible (a : X) (k : ℕ) (δ : ℝ) : Prop :=
  p.Sol ∧ ‖p.u 0 - a‖ < δ ∧ p.Budget k δ

/-- Preliminary conclusion used in the detection argument. -/
def Around (C : ℝ) (e : Event) : Prop :=
  p.life = e.1 ∧ Envelope C e.1 e.2 p.vel

/-- Finite lifespan and unique singular site, with speed bounds even on both
traces and bounds on both states at zero. -/
def Both (C : ℝ) (e : Event) : Prop :=
  FirstSingularity C p.life p.vel e ∧
  Envelope C e.1 e.2 p.velOut ∧
  ‖p.u 0‖ ≤ C ∧ ‖p.out 0‖ ≤ C

/-- Compare events for histories differing only late; actually, all that's
needed is equal incoming state at a reached time `s`, and at zero even this
isn't needed. Relative scaling: `H` on the time scale, `√H` for distances;
thus measure speeds in units of `1 / √H`. -/
def Late (q : History ν) (K γ : ℝ) (e e' : Event) : Prop :=
  ∀ s ∈ Ico (0 : ℝ) (min e.1 e'.1), (s = 0 ∨ p.u s = q.u s) →
    let H := min e.1 e'.1 - s
    |e.1 - e'.1| + ‖e.2 - e'.2‖ ^ 2 ≤ K * H * (Real.sqrt H * p.diffCost q s) ^ γ

end History

def Stable (ν : ℝ) (a : X) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ δ > 0, ∃ C > 0,
    (∀ p : History ν, p.Eligible a k δ → ∃ e, p.Both C e) ∧
    ∃ K > 0, ∃ γ > 0, ∀ (p q : History ν) (e e' : Event),
      p.Eligible a k δ → p.Both C e → q.Eligible a k δ → q.Both C e' →
      p.Late q K γ e e'

/-- Three balls as in `StableFirstSingularities`; additionally `Stable` at the same
center (so take smaller radii, using H³ → L∞). -/
def StableFirstSingularities : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ N : ℕ,
    ∃ (a : Sobolev 3 R3) (a' : Leb ⊤ R3) (a'' : Leb 3 R3),
      Solenoidal a ∧ ContDiff ℝ ∞ a ∧ HasCompactSupport (a : R3 → R3) ∧
      HasVanishingMoments N a ∧ a' =ᵐ[volume] a ∧ a'' =ᵐ[volume] a ∧
      Stable ν a' ∧
      ∃ C > 0, StableInH3 ν C a ∧ StableInSup ν C a' ∧ StableInL3 ν a''

theorem StableFirstSingularities.mainResult (h : StableFirstSingularities) :
    StableCascade.StableFirstSingularities := by
  intro ν hν N
  obtain ⟨a, b, c, ha, sa, ca, ma, hb, hc, _, rest⟩ := h ν hν N
  exact ⟨a, b, c, ha, sa, ca, ma, hb, hc, rest⟩

end StableCascade.Jump

end

end OAI.MathematicalPhysics.NavierStokes
