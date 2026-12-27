module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Probe


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

open CategoryTheory Limits Filter Topology

variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- Phase splitting, indexed by Borel sets. -/
structure Spin (l : C → ℝ) (p : Nat.Primes) (X : C) where
  proj : Set (Phase p) → End X
  univ : proj Set.univ = 1
  compl {s} : MeasurableSet s → proj (sᶜ) = 1 - proj s
  inter {s t} : MeasurableSet s → MeasurableSet t → proj (s ∩ t) = proj s * proj t
  countable (s : ℕ → Set (Phase p)) : (∀ n, MeasurableSet (s n)) → Monotone s →
    Tendsto (fun n => l (imageSubobject ((proj (⋃ i, s i) - proj (s n)).asHom)))
      atTop (𝓝 0)
  null {s} : ¬MeasurableSet s → proj s = 0

variable {l : C → ℝ} {p : Nat.Primes} {G : Grid (End X)}

/-- Compatibility with a reading.
On each prediction region, z minus the predicted bit has stable rank zero;
z minus the opposite bit is invertible (extend by identity outside). -/
def Spin.Reads (S : Spin l p X) (z : End X) (B : Bool → Set (Phase p)) : Prop :=
  (∀ s, Commute z (S.proj s)) ∧
  ∀ b,
    let e := S.proj (B b)
    Tendsto (fun n : ℕ => l (imageSubobject (((z - b.toNat) ^ n * e).asHom))) atTop (𝓝 0)
      ∧ IsUnit ((z - (1 - (b.toNat : End X))) * e + (1 - e))

/-- Probes on one pair test positive for q. -/
def Approves [Calculus (End X)] (p : Nat.Primes) (W : Weft G) (P : G.Pair)
    (q : Phase p) : Prop :=
  ∀ (Z : Probe) (b), q ∈ Z.predict p P b → IsUnit (Z.run W P - (1 - (b.toNat : End X)))

/-- Covariance and uniqueness: on any objects (in this category), phase splittings
that respect a separating family of probes are intertwined by any map intertwining
the probes. Separating: any two distinct phases give opposite predictions for
some probe. For predictions we use just a pair of open sets. -/
def Determinacy (l : C → ℝ) (p : Nat.Primes) : Prop :=
  ∀ {Y Y' : C} (S : Spin l p Y) (T : Spin l p Y') (f : Y ⟶ Y'),
    (∀ q q' : Phase p, q ≠ q' →
      ∃ B : Bool → Set (Phase p), (∀ b, IsOpen (B b)) ∧
        (∃ b, q ∈ B b ∧ q' ∈ B (!b)) ∧
        ∃ y y', S.Reads y B ∧ T.Reads y' B ∧ y.asHom ≫ f = f ≫ y'.asHom) →
    ∀ s, (S.proj s).asHom ≫ f = f ≫ (T.proj s).asHom

/-- Transitivity at each representative. -/
def Weft.TransitiveAt [Calculus (End X)] (W : Weft G) (p : Nat.Primes)
    (q : Phase p) : Prop :=
  ∀ h : ℝ, 0 < h → phase p h = q → W.Transitive h

/-- Loss (and expansion under the energy bound) on one phase.
At least p+1 axes. -/
def Excellent [Calculus (End X)] (l : C → ℝ) (p : Nat.Primes)
    (W : Weft G) (q : Phase p) : Prop :=
  ∀ {I : Type} (_ : Fin ((p : ℕ) + 1) ↪ I) (F : G.Frame I)
    (B : ℝ) (K : Colors p W F B) (e : Bool ↪ I) (r : ℝ),
    0 < r → phase p r = q → (K.paint e r).Primitive l B

/-- Abundant colorings around a triangle, of high energy at the width r
on the x→z edge. -/
def Abundant [Calculus (End X)] (l : C → ℝ) (p : Nat.Primes)
    (W : Weft G) (T : G.Frame Tri) (r : ℝ) : Prop :=
  ∀ b : ℝ, ∃ (I : Type) (_ : Fin ((p : ℕ) + 1) ↪ I) (F : G.Frame I)
    (t : Tri ↪ I) (B : ℝ) (K : Colors p W F B),
    b ≤ B ∧ F.along t = T ∧ (K.paint (xz.trans t) r).Strong l B

/-- Lift to any object mapping to X with no nonzero direct summand in the kernel,
provided the probes lift, commuting for disjoint pairs. The splitting in the lift
is again specified by compatibility with predictions. Thus the projection maps
commute with passage to X (`Determinacy`). -/
def Liftable [Calculus (End X)] (l : C → ℝ) (p : Nat.Primes) (W : Weft G) : Prop :=
  ∀ {Y : C} (f : Y ⟶ X),
    (∀ e : End Y, e * e = e → e.asHom ≫ f = 0 → e = 0) →
    ∀ Z' : G.Pair → Probe → End Y,
      (∀ P Z, (Z' P Z).asHom ≫ f = f ≫ (Z.run W P).asHom) →
      (∀ P Q : G.Pair, Disjoint (Set.range P.axis) (Set.range Q.axis) →
        ∀ U V, Commute (Z' P U) (Z' Q V)) →
      ∃ T : Spin l p Y, ∀ P Z, T.Reads (Z' P Z) (Z.predict p P)

/-- Loss on a band of phases. -/
def StrongBand [Calculus (End X)] (W : Weft G) (S : Spin l p X) : Prop :=
  ∀ {I : Type} (_ : Fin ((p : ℕ) + 1) ↪ I) (F : G.Frame I)
    (B : ℝ) (K : Colors p W F B) (e : Bool ↪ I) (r R : ℝ),
    0 < r → r ≤ R →
    let E := S.proj (phase p '' Set.Icc r R)
    Loss (F.along e) ((K.paint e r).mask * diagonal (fun _ => E)) (B * R / (p : ℝ))

/-- Resolution by phase. -/
structure Signals [Calculus (End X)] (W : Weft G) (S : Spin l p X) : Prop where
  central (s) (P) (x) : x ∈ G.reg P → Commute (S.proj s) x
  bicommutant (s) (x) : (∀ P, ∀ y ∈ G.reg P, Commute x y) → Commute (S.proj s) x
  reads (P : G.Pair) (Z : Probe) : S.Reads (Z.run W P) (Z.predict p P)
  open_prediction (P : G.Pair) (Z : Probe) (b) : IsOpen (Z.predict p P b)
  separates (P : G.Pair) {q q' : Phase p} :
    q ≠ q' → ∃ Z : Probe, q ∈ Z.predict p P false ∧ q' ∈ Z.predict p P true
  concentration (P : G.Pair) (q : Phase p) :
    S.proj {q} = 1 ↔ Approves p W P q
  transitive (q) : W.TransitiveAt p q → S.proj {q} = 1
  lifts : Liftable l p W
  determination : Determinacy l p

/-- Resolution by phase, with the loss and expansion properties. -/
structure Tuned [Calculus (End X)] (W : Weft G) (S : Spin l p X) : Prop extends
    Signals W S where
  pure (q) : S.proj {q} = 1 → Excellent l p W q
  band : StrongBand W S

/-- Primitive phase theorem, for a given grid. Total cuts exist uniquely.
In the calibrated case with rescaling we get the phase splitting.
Also the transitivity variant without those hypotheses;
and the turn from abundant energy on an excellent phase back to transitivity. -/
structure Verdict (l : C → ℝ) (p : Nat.Primes) [Calculus (End X)]
    (G : Grid (End X)) : Prop where
  total : G.HasTotal
  phase_exists (W : Weft G) (tune : Tuning p W) : ∃ S : Spin l p X, Tuned W S
  pure_transitive (W : Weft G) (q : Phase p) : W.TransitiveAt p q → Excellent l p W q
  turns (W : Weft G) (T : G.Frame Tri) (h : ℝ) : 0 < h →
    Excellent l p W (phase p h) → Abundant l p W T ((p : ℝ) * h) → W.Turns T h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
