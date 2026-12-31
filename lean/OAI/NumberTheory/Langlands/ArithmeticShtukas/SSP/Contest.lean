module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Prize
public import OAI.NumberTheory.Langlands.Stock.Step

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
# Sensor contest

Readings on pins, with two release levels (k and p). Here E.epoch,
E.prime, E.lag, E.year are frame indices (E for Encore). Just the geometry
of the iteration is fixed.

See `Race.Source` and `Race.Matches`: these, together with silence on
recovered tuples, are the scalar hypotheses we ask for. The SSP provides
a `Prize` with `Race.Wins`: for **any** suitable pricing(panel at table),
the pattern emerges.

`Race` only remembers scores at each prime. No pricing on those intermediate
stations is needed here. A choice of geometry gives a race.
-/

open Filter Topology
open scoped Ac

structure RaceFrames where
  epoch : Type
  prime : Type
  lag : Type
  year : Type
  sF : UFrame epoch
  pF : UFrame prime
  kF : UFrame lag
  yF : UFrame year

namespace RaceFrames

variable (E : RaceFrames)

abbrev Cup := Σ _ : E.lag, E.year
abbrev Field := Σ _ : E.prime, E.Cup

/-- Each prime. -/
def cupF := E.kF.bind fun _ => E.yF
/-- The whole field of samples before pinning. -/
def fieldF := E.pF.bind fun _ => E.cupF

abbrev Head (Δ : Type) := Σ _ : E.epoch, Σ _ : Δ, E.prime
abbrev Table (Δ : Type) := Σ _ : E.Head Δ, E.Cup

variable {Δ : Type} (D : UFrame Δ)

def headF : UFrame (E.Head Δ) :=
  E.sF.bind fun _ => D.bind fun _ => E.pF

def tableF : UFrame (E.Table Δ) :=
  (E.headF D).bind fun _ => E.cupF

end RaceFrames

variable {Λ : Type} {E : RaceFrames} {H : Ac.{0}} [Tensor H] {Ω : Store.{0}} {V : Stock H Ω}

/-- Score cards after each prime. The external sensors are indexed
by `Λ`. Inputs for one prime are tuples annual across the remaining
indices of the cup. -/
abbrev Race (Λ : Type) (E : RaceFrames) {H : Ac.{0}} [Tensor H] {Ω : Store.{0}}
    (V : Stock H Ω) :=
  E.prime → (Λ → E.Cup → Shelf V) → Score

namespace Race

variable (q : Race Λ E V)

/-- All band-integrated low readings vanish here. -/
def Silent (p : E.prime) (x : Λ → E.Cup → Shelf V) : Prop :=
  (q p x).2 = 0

variable [Finite Λ]

/-- Source panels at each sampled lag. -/
def Source : Prop :=
  ∃ (K a : ℝ), 0 < a ∧
    ∀ᶠ p in E.pF.f,
      ∃ R : E.lag → Panel Λ (E.year → Shelf V),
        (∀ᶠ k in E.kF.f, (R k).Active K a) ∧
        ∀ x, Tendsto (fun k => (R k).score (fun l y => x l ⟨k,y⟩)) E.kF.f (𝓝 (q p x))

end Race

variable [Serre.Available.{0}] [Abel H] [Measured H] [TensorMeasured H]

abbrev Session {I : Type} (U : UFrame I) (V : Stock H Ω) (v : V.F.Scales 1) :=
  Stock.Step U (fun _ => V) (fun _ => v)

def entry {I : Type} {U : UFrame I} {v : V.F.Scales 1} (t : Session U V v)
    (x : I → Shelf V) : Shelf t.stock :=
  (U.ranked _).map (t.stock.F (tUnit _)) (t.stock.F (tUnit _)) x

namespace Race

variable [Finite Λ] (q : Race Λ E V)
  {Δ : Type} {D : UFrame Δ} {v : V.F.Scales 1} {t : Session (E.tableF D) V v}

/-- Scores at the table trace from the prime cards. -/
def Matches (p : Panel Λ (Shelf t.stock)) : Prop :=
  ∀ x : Λ → E.Table Δ → Shelf V,
    Tendsto (fun i => q i.2.2 (fun l j => x l ⟨i,j⟩)) (E.headF D).f
      (𝓝 (p.score (fun l => entry t (x l))))

variable {K : Ac.{0}} [Tensor K] {X : Stock K (Depot E.sF Ω)} [X.Sound]
  {g : Gate X t.stock} {core : Ω.Region}

/-- Any matching panel with a PP comparison exhibits the pin pattern. -/
def Wins (p : Prize Λ g (fun i => i.1.1) core) : Prop :=
  ∀ P, (∃ k, Panel.Capped P k) → P.price.Regular →
    Matches (t := t) q P → g.Equalizes core P → p.Pattern P

end Race

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
