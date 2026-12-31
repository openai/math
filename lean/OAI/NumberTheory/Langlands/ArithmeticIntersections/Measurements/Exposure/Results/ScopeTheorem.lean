module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Packet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Install
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Synchronize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Stack.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Leaf.Leaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Landmarks

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

set_option autoImplicit false
open Vertical _root_.MeasureTheory Digit
open scoped ENNReal

/-- Price results with aperture semantics. -/
structure Results [Engine] [VerticalSystem] : Prop where
  law : VerticalSystem.Law
  venue : VenueAPI
  upgrades : ResidentAPI
  digits : DigitLaws
  tests : TestAPI

  copying : CopyingTheorem

  synchronization {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N]
      [Finite L] [Finite X] [Nonempty L] {D : Stage p N (.fixed L)}
      (u : World D) {x : L → X} {t : ℝ} (_ : Bits u.Holds (0,t) x)
      (a : Apt N) {r : Reading p X} (_ : r.Valid) {q} (_ : q ≠ 0) :
    (scene u).profile a t x r q = direct u a t x r q

  /-- Price formula for a countable digit list on an octave
  (and the observation is managed if the price is finite). -/
  stack {p : ℕ} [Fact p.Prime] {N D I : Type} [Nontrivial N]
      [AddCommGroup D] [Finite D] [PPower p D] [Countable I]
      (c : LocalScene p N) (a : Apt N) (t : ℝ)
      (B : Stack p D I) (o : Copy.Octave p)
      (_ : ∀ i, ∀ q ∉ o.band, B.f i q = 0) :
    ((B.request a t).exactObs c).val.price = B.cut.bill ∧
    (Finite I → (∀ i, (∫⁻ q, B.f i q ∂Λ Plane) < ∞) → B.cut.bill < ∞) ∧
    (B.cut.bill < ∞ → (B.request a t).Managed)

  /-- Pattern pricing (box, activated, pure records). -/
  prices : RunPricing

  /-- Packets on one symbol: standalone price, additions, interchangeability. -/
  packets {p : ℕ} [Fact p.Prime] {N D I : Type} [Nontrivial N]
      [AddCommGroup D] [Finite D] [PPower p D] [Finite I]
      (c : LocalScene p N) (P : I → Parcel p D) (a : Apt N)
      (A : Reel.Axes p D) (o : Copy.Octave p) :
    Show.Conclusion c P a A o

  /-- Building block: arbitrary joint displacement list, vertical record,
  one test there (applying prices gives exact and incremental price results
  also for finite joins). -/
  leaf {p : ℕ} [Fact p.Prime] {N X D : Type} [Nontrivial N]
      [Finite X] [Nonempty X] [Finite D]
      (c : LocalScene p N) (a : Apt N) (G : Game p X D) (_ : G.Valid)
      (b : Leaf) (_ : Leaf.Valid G b) :
    G.Run c a ((Leaf.request G b a).exactObs c) b.g b.j b.g ∧
    (Leaf.request G b a).Managed

  /-- Finite lists with individually finite costs over record support. -/
  manages {p : ℕ} [Fact p.Prime] {N X I J : Type} [Nontrivial N] [Finite X]
      [Finite I] [Finite J] (R : Request p N X I J) (_ : R.Fair) :
    R.Managed

  /-- Observation meaning (works also with larger alphabets). -/
  meaning {p : ℕ} [Fact p.Prime] {N X I J : Type} [Nontrivial N] [Finite X]
      [Finite J] (R : Request p N X I J) (_ : R.Managed) :
    (∀ c : LocalScene p N, Resident c (R.exactObs c)) ∧
    (∀ {L : Type} [Finite L] [Nonempty L] (w : Window p N)
      (s : w.State L) (x : L → X),
      w.Free s (w.pull x (fun n => R.exactObs (w.c n))) ↔ R.Agrees (w.spectrum s) x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
