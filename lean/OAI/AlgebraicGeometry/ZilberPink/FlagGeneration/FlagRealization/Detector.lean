module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TangentResidue
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcInput
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.HodgeDetectors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Detection
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests

/-!
# Detector families and their tangent probes
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine)

open Period Availability Nonstandard Transport

variable [Tangent.Current]

section
variable {n : Type} [DecidableEq n] [Fintype n]
variable (X : SystemData) (Y : HodgeEstimate n)

structure DetectorSystem where
  j : Pass X.X.H Y.hall
  π : (Y.c.panel.pull j).Map X.X.V
  dec : DecidableEq Y.ι
  t : Y.ι

namespace DetectorSystem
variable {X Y} (L : DetectorSystem X Y)
/-- The distinguished direction. -/
abbrev direction : Y.ι → ℂ :=
  letI := L.dec; Pi.single L.t 1

/-- Connection evaluation at a plot. -/
abbrev velocity (g : Plot X.X.H) : Matrix n n ℂ := Y.V.boundaryEval (L.j.plot g)

/-- Residue pulled to the target function ring. -/
abbrev center : Matrix n n X.X.H.A := pulledResidue L.j Y.V

structure Scans (m : ℕ) : Prop where
  nz : Y.c.N ≠ 0
  epi : L.π.Epi
  kill : L.π.β * Y.c.N = 0
  scalarTest (s) : letI := L.dec; GeometricDetection.ScalarTest m L.t Y.c (L.j.lift s) (L.π.β.map (algebraMap ℚ ℂ))
end DetectorSystem
end

variable [M : World] [Arith M]

abbrev Test (S : Scale) (X : InternalSystem) := Derivation ℚ S.K S.K → ★(Plot X.X.H)

variable {S : Scale} {X : InternalSystem}

def Through (x : Head X) (g : Test S X) : Prop :=
  ∀ D, ☆((⬡(g D)).pt 0 = x) ∧ DirectionData S.K.subtype X D (tplace X x)
    ✧(sight ⬡(g D) ∘ X.X.coord)

def Accepted (x : Head X) (g : Test S X) (a : ★X.X.H.A) : Prop :=
  ∃ z : S.K, ☆(X.X.H.eval x a) = z ∧
    ∀ D, ☆(sight ⬡(g D) a) = D z

def Plain (q : ★ℚ) : Prop := ∃ z : ℚ, (z : ★ℚ) = q

variable [AutWorld M] [TwoAdic M]

variable {n : Ix} [Finite n.E]

/-- Arcs used at a detector, with a distinguished slope. -/
structure TestFamily (S : Scale) (Y : EstimateFamily n) (j' : S.Pick → Y.Step)
    (A : Coeff S.K n.E) (a : Y.Slope)
    (F : ModuleFlag S.K n.E) (G : S.K → ModuleFlag S.K⸨X⸩ n.E) : Prop where
  cue (c) : ∃ b W, Y.ArcInput S j' b W ∧ W.F = G c
  one : ∃ W, Y.ArcInput S j' a W ∧ W.F = G 1
  zero : G 0 = F.vecScale (algebraMap _ _)
  double : Doubles G
  griff (c D) : (G c).Griff (covL A D)

structure Packet (x : Head X) (j : S.Pick → Jump X) (g : Test S X)
    (d m : ℕ)
    (Y : EstimateFamily n) (L : ★(DetectorSystem X Y)) (j' : S.Pick → Y.Step)
    (e : ℕ)
    (A : Coeff S.K n.E) (C : Matrix n.E n.E S.K)
    (F : ModuleFlag S.K n.E) (G : S.K → ModuleFlag S.K⸨X⸩ n.E) : Prop where
  scans : ☆(L.Scans ⬡((m : ★ℕ)))
  jumps (p) : ☆(⬡(j' p) = (⬡(j p)).pass L.j)

  N (r s : n.E) : Plain ☆(Y.c.N r s)
  betti (r : X.rank.E) (s : n.E) : Plain ☆(L.π.β r s)
  deRham (r : X.rank.E) (s : n.E) : Accepted x g ✧(L.π.dR r s)

  accept (r s : n.E) : Accepted x g ✧(L.center r s)
  res : C.map S.K.subtype = asMat ℂ _ _ ✧(L.center.map (X.X.H.eval x))
  conn (D) : (A D).map S.K.subtype = asMat ℂ _ _ ✧(L.velocity ⬡(g D))

  cert : ∃ y, Y.Cert S e y j'
  arcs : TestFamily S Y j' A ✧(L.direction) F G
  log : m = 0 → IsNilpotent C → ∀ c : S.K, ∃ a W, Y.ArcInput S j' a W ∧
    W.F = (F.vecScale (algebraMap _ _)).map
      (IsNilpotent.exp ((logLine c : S.K⸨X⸩) • castL C))

  sharp : m = 0 → Y.Sharp
  cheap : m = 0 → e ≤ d
  low : m = 0 → ∀ p, LowJump X S.k (j p) → Y.ReturnEstimates S (Y.landing (j' p))

def HasPacket (x : Head X) (j : S.Pick → Jump X) (g : Test S X) (d m : ℕ) : Prop :=
  ∃ (n : Ix) (_ : Finite n.E) (Y : EstimateFamily n),
    ∃ L j' e A C F G, Packet x j g d m Y L j' e A C F G

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
