module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Toll

/-!
# AV Peel: one step

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Real

variable (s : Shore K)

/-- Everything assumed of the gauges during peeling, at one site s. -/
structure Rig (C : ℝ) extends s.Warm where
  two : 2 ≤ C
  R : Rates K
  valid : R.Valid
  lit : s.film.Lit R
  mono : Monotone s.X
  fee : ℝ
  lowFee : fee ≤ C
  swatch : Swatch s.D.E s.D.b s.X s.m fee s.low
  pack : ℝ
  positive : 0 ≤ pack
  lowPack : pack ≤ C
  reliable : s.Reliable pack

/-- Log-radius r, cost c, on fixed box t. -/
structure Holds (t : ℕ →₀ Pole K) (r c : ℝ) (z : s.A) : Prop where
  radius : 0 ≤ r
  force : s.D.E.Force c (fun m => m • z ∈ s.low t (exp r))

structure Stage (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] extends Port K, Toll

variable (p : Stage K) (C h : ℝ)

/-- Stage p ready for use at absolute x depth h and rig constant C. -/
structure Safe : Prop extends s.Fit p.toPort, p.toToll.Fair where
  covers : C * s.vol p.t / exp p.tick ≤ p.pay
  nn : 0 ≤ h
  long : p.f + h ≤ p.ℓ

/-- Advance condition from p to the next q.
Smaller fee; seam trimmed sufficiently. -/
structure Next (q : Stage K) : Prop where
  lower : q.f ≤ p.f
  slack : ∃ b : ℝ≥0, q.F = b • p.F ∧ (p.f+h)/p.ℓ + b < 1
  radius : p.out C ≤ q.r
  cost : p.total ≤ q.c

/-- End condition. Target box t. At fee zero.
Y-width target fits in bay of x width h. -/
structure Dock (t : ℕ →₀ Pole K) : Prop where
  free : p.f = 0
  high : s.High t
  cut : ∃ g : ℝ, (h/p.ℓ) * p.F.moment ≤ g ∧
    t = p.t - Finsupp.single s.x (coin K p.q (p.ℓ - h))
            - Finsupp.single s.y (coin K p.q g)

/-- Budget so far: can force a cheap congruent section. -/
def Carry (y : s.A) : Prop :=
  s.D.E.Force p.c (fun m => ∃ z : s.A, s.Cheap p.f (exp p.r) z ∧
    z - m • y ∈ s.J p.f h p.F)

variable {s C}

/-- A new batch to be packed. Even after previously spent moves,
we can still pack it with estimates. In particular we don't assume
that previous Pack relations respect moves. -/
structure Ready (g : s.Rig C) (r c : ℝ) (x : s.A) : Prop where
  loc : x ∈ s.W p.f 0
  deliver : ∀ ⦃P⦄, s.Service p.toPort g.pack P → ∀ m : s.D.E.M,
    ∃ v, P (m • x) v ∧ s.Holds p.t r c v

/-- One contribution. -/
abbrev Single (g : s.Rig C) :=
  Ready p g (p.room + C*p.tick) p.pay

/-- A batch for this step. -/
abbrev Batch (g : s.Rig C) :=
  Ready p g (p.r + C*p.tick) (p.many*p.pay)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
