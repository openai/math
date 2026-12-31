module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.Revenue
public import OAI.NumberTheory.Langlands.BlochKato.Assay.Book
public import OAI.NumberTheory.Langlands.UFrame.SpotRates

/-!
# A phasewise response criterion

The needed derivative hypotheses for the flat assay are on *increments*
of thermal responses on the chart. Here we express sufficient conditions
at the level of individual observed densities via `Rates` in spot calculus.
Together with `Loaded.revenue`, the criterion gives tube and budget
conclusions from a lower bound on total net plus rewards minus charges;
the stage rewards are the explicit `Logbook.signal` integrals.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open Filter EN Lab TimeGroup
open scoped Topology RealInnerProductSpace

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (U : UFrame I) (E : ∀ i, Engine (B i))
  {L : Bool → Lottery}
  (p : ∀ i, Pad (E i).remote (A i) L)
  (c : ∀ i, Chart (E i).X (A i) V)
  (W : ∀ i, Logbook (G i) L V)
  {F : Fan}
  (T : ∀ i, Tilts (G i) F (joint L) (A i))
  (D : ∀ i, Raybook (G i) L F V)

/-- Ordinary phasewise hypotheses. Relative rates taken on the full time
group. -/
structure Records (S : Scene) : Prop where
  fits : ∃ C, ∀ᶠ i in U.f, S.Fits C (p i) (W i)
  rel : U.Rates (fun i => kappa (G i)) (fun x i z =>
      (E i).Jrel (p i).rel ((c i).pt x) z - (E i).Jrel (p i).rel ((c i).pt 0) z)
    (fun i => (W i).rel)
  axis (j k q) : U.Rates (fun i => phaseMeasure (G i) q) (fun x i z =>
      (E i).Jaxis j ((p i).axis j k) ((c i).pt x) q z -
      (E i).Jaxis j ((p i).axis j k) ((c i).pt 0) q z)
    (fun i => (W i).axis j k q)

/-- Tilted phasewise hypotheses. Take zero thermal target off the active
set if needed to meet this everywhere. -/
def RayRates : Prop :=
  ∀ k (q : F.primes) (j : F.mesh.Index), U.Rates (fun i => legMeasure (G i) q)
    (fun x i z =>
      ((E i).ray q j).J ((c i).pt x) ((T i k q).target j z) z -
      ((E i).ray q j).J ((c i).pt 0) ((T i k q).target j z) z)
    (fun i => D i k q j)

/-- Ordinary conclusions. Note: optimization setup not needed here or
for earnings; use the `core` and `valid` hypotheses directly. -/
def Logs : Prop :=
  ∃ g, Path U E (fun i => (p i).plan) c g ∧
    ∀ j x, Tendsto (fun i => (W i).ordinary j x) U.f (𝓝 ⟪g j,x⟫)

/-- Earnings conclusions. -/
def Tickets (S : Scene) : Prop :=
  ∀ s : ∀ i, Pickup (G i) F (joint L),
    (∀ᶠ i in U.f, (s i).Valid (B i) (T i)) →
    (∃ C, ∀ᶠ i in U.f, ∀ k q z j, |((s i).curve k q z).curv j| ≤ C) →
    (∃ C, ∀ᶠ i in U.f, S.KBound (B i) C (s i).f) →
    ∀ x, Earns U E (fun i => (p i).plan) c T s x
      (fun i => (W i).signal (B i) (D i) (s i) x)

class Criterion : Prop where
  records {I V : Type} {G : I → Type}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, T2Space (G i)]
    {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {U : UFrame I} {E : ∀ i, Engine (B i)} {L}
    {p : ∀ i, Pad (E i).remote (A i) L}
    {c : ∀ i, Chart (E i).X (A i) V}
    {W : ∀ i, Logbook (G i) L V} {S : Scene}
    (core : ∀ᶠ i in U.f, (E i).CoreLaw)
    (valid : ∀ᶠ i in U.f, (p i).plan.Valid)
    (records : Records U E p c W S) :
    Logs U E p c W ∧
      ∀ {F : Fan} {T : ∀ i, Tilts (G i) F (joint L) (A i)} {D},
        (∀ᶠ i in U.f, (E i).Allows (p i).plan (T i)) →
        RayRates U E c T D → Tickets U E p c W T D S

end OAI.NumberTheory.Langlands.BlochKato.Assay
