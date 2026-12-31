module

public import OAI.Analysis.Langlands.Age.Laws
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.NumberTheory.Langlands.BlochKato.Bend
public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace

/-!
# Energy readout

Ordinary spectral and exceptional ray readouts for an engine test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open EN Lab _root_.MeasureTheory TimeGroup
open scoped RealInnerProductSpace

/-- Ray set of an experiment. -/
structure Fan where
  primes : Finset Nat.Primes
  mesh : Mesh

/-- Tilt choices for an experiment. -/
abbrev Tilts (G : Type) (F : Fan) (L : Lottery) (A : Lab finiteKit) :=
  L → (p : F.primes) → Bend G F.mesh p A

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit} {F : Fan} {L : Lottery}

/-- Energy sensor. -/
structure Pickup (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (F : Fan) (L : Lottery) where
  f : Age G
  curve : L → (p : F.primes) → PhasePair G p → Curve F.mesh

/-- Integrated tilt bill (twice cost). -/
def Tilts.bill (t : Tilts G F L A) : ℝ :=
  L.avg fun k => ∑ p : F.primes, (t k p).bill

namespace Pickup

variable (v : Pickup G F L)

/-- Total sensor energy charge. -/
def charge (B : Surface G) : ℝ :=
  ‖B.score.vec v.f‖ ^ 2 + L.avg fun k =>
    ∑ p : F.primes, ∫ z, (v.curve k p z).pair (v.curve k p z) ∂legMeasure G p

/-- Exceptional sensor reading on ray fields. -/
def read (h : L → (p : F.primes) → F.mesh.Index → PhasePair G p → ℝ) : ℝ :=
  L.avg fun k => ∑ p : F.primes, ∑ j,
    ∫ z, h k p j z * (v.curve k p z).curv j ∂legMeasure G p

structure Valid (B : Surface G) (t : Tilts G F L A) : Prop where
  test : B.score.Test v.f
  meas (k p j) : Measurable fun z => (v.curve k p z).curv j
  bounded : ∃ C, ∀ k p z j, |(v.curve k p z).curv j| ≤ C
  supported (k p z) : z ∉ (t k p).active → v.curve k p z = 0

end Pickup

namespace Engine

variable (E : Engine B) (P : Plan E.remote A)

/-- Eligibility of tilts for the plan. -/
structure Allows (t : Tilts G F P.both A) : Prop where
  good : ∀ p ∈ F.primes, p ∈ B.good
  valid (k p) : (t k p).Valid E.X.rate (P.cell k).s

/-- Effective intercept after tilt costs. -/
def net (t : Tilts G F P.both A) := E.cost P - t.bill / 2

/-- Thermal relative readout of a spectral sensor. -/
def spectral (s : Script B.D A) (f : Age G) (x : State E.X A) : ℝ :=
  ∫ z, Age.rt z * E.Jrel s x z * B.score.K f z ∂kappa G

/-- Pull ordinary model interactions to a ray, with contact factors. -/
def pull (s : Script B.D A) (x : State E.X A) (p) (r : ℝ) (z : PhasePair G p) : ℝ :=
  E.Jaxis false s x p z.1 + r * E.Jaxis true s x p z.2 +
  ∑ᶠ n, B.contact z (.leg n) r * E.Jrel s x (phaseLeg (B.phi p) n z)

/-- Thermal discrepancy of a tilted ray (considered on the active region). -/
def discrepancy (s : Script B.D A) {p : Nat.Primes} {M : Mesh}
    (t : Bend G M p A) (x : State E.X A) (j : M.Index) (z : PhasePair G p) : ℝ :=
  (E.ray p j).J x (t.target j z) z - E.pull s x p j z

/-- Free part of a sensor reading. -/
def background (v : Pickup G F L) (x : State E.X A) : ℝ :=
  ⟪E.w 0 x, B.score.vec v.f⟫ +
    v.read (fun _ p j => E.dark p j x)

/-- Thermal part of a sensor reading. -/
def signal (t : Tilts G F P.both A) (v : Pickup G F P.both)
    (x : State E.X A) : ℝ :=
  E.spectral P.rel v.f x + v.read (fun k p => E.discrepancy (P.cell k).s (t k p) x)

end Engine
end OAI.NumberTheory.Langlands.BlochKato

/-!
# Energy engine laws (P9)

Trace laws (reserve, stability and box energy) for a Hilbert-valued transverse
field. At a fixed plan and tilt, what matters about this field is what one can
test for: ordinary and ray sensor readouts.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open EN Lab _root_.MeasureTheory TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (E : Engine B)

open scoped RealInnerProductSpace

/-- Energy field law. -/
def Field {A} (P : Plan E.remote A) {F : Fan} (t : Tilts G F P.both A) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (W : State E.X A → H),
    HS.Trace (E.obj P) W (E.net P t) ∧
    ∀ v : Pickup G F P.both, v.Valid B t →
      ∃ u, ‖u‖ ^ 2 ≤ v.charge B ∧
      ∀ x ∈ (E.free A).dom, ⟪W x, u⟫ = E.background v x + E.signal P t v x

/-- Engine energy laws. -/
structure Energy : Prop where
  ordinary {A} (P : Plan E.remote A) (h : P.Valid) :
    HS.Trace (E.obj P) (E.w P.rel) (E.cost P)
  spectral {A} {s : Script B.D A} (hs : s.Valid) {x} (hx : x ∈ (E.free A).dom)
      {f} (hf : B.score.Test f) :
    ⟪E.w s x - E.w 0 x, B.score.vec f⟫ = E.spectral s f x
  field {A} (P : Plan E.remote A) (h : P.Valid)
      {F : Fan} (t : Tilts G F P.both A) (ht : E.Allows P t) :
    E.Field P t
  dark {p} (hp : p ∈ B.good) {r} (hr : 0 < r) {A} {x}
      (hx : x ∈ (E.free A).dom) : Integrable (E.dark p r x) (legMeasure G p)

/-- Additional split estimates for the free transverse readings. -/
structure Background : Prop where
  spectral {A A' C} {x y a b}
      (hx : ((E.free A).mix 1 1).SlopeLe x a) (hy : ((E.free A').mix 1 1).SlopeLe y b)
      (e : Gate (A.prod A') C) :
    dist (E.w 0 (push e (x ⊗ₑ y))) (E.w 0 (push e (x ⊗ₑ 0))) ≤ 100 * b * dist y 0
  dark {p} (hp : p ∈ B.good) {r} (hr : 0 < r) {A A' C} {x y a b}
      (hx : ((E.free A).mix 1 1).SlopeLe x a) (hy : ((E.free A').mix 1 1).SlopeLe y b)
      (e : Gate (A.prod A') C) :
    (∫ z, |E.dark p r (push e (x ⊗ₑ y)) z - E.dark p r (push e (x ⊗ₑ 0)) z| ∂legMeasure G p)
      ≤ 100 * Real.sqrt r * logPrime p * b * dist y 0

/-- Full hypotheses at engine level for energy consumers at replica completion. -/
structure Sound : Prop extends E.Works where
  energy : E.Energy
  background : E.Background

end OAI.NumberTheory.Langlands.BlochKato.Engine
