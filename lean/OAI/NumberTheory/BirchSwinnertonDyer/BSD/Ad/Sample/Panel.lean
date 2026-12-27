module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Scenes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CallLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Panels

Intermediate form of a distance experiment. Four points come from one generator,
under four gates. Compare centered midpoints. `Panel.charge` is the distance
that the row tests recover from these four endpoints.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

open CAT H.Row H2 ProbabilityTheory

/-- Four endpoints from one generator. -/
structure Panel (p : Place) where
  A : Slot
  [liveA : Live A]
  sheet : p.Sheet A
  seed : (d : Draw p) → Cloud d.ambient.env A
  G : Corner → Mat A A Poly
  u : (d : Draw p) → Corner → Gate d.ambient.env A A

attribute [instance] Panel.liveA

/-- Centered Gaussian pair. -/
def NormalPair {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
    (x y : X) : Prop :=
  disp x y = gaussianReal 0 (dist x y ^ 2).toNNReal

variable {p : Place} {ι : Type*}

namespace Panel
variable (P : Panel p)

def point (d : Draw p) (i : Corner) := (P.seed d).act (P.u d i).change

/-- Distance between centered midpoints. -/
def charge (d : Draw p) :=
  dist (mid (P.point d .sl) (P.point d .sr)).core
    (mid (P.point d .tl) (P.point d .tr)).core

structure Realizes (d : Draw p) (r : ℝ) : Prop where
  admit : (d.ambient.env.gen P.sheet.gen).Admitted
  seed_eq : Cloud.ofProg (d.ambient.env.gen P.sheet.gen) = P.seed d
  normal : NormalPair 0 (P.seed d)
  dist_le : dist 0 (P.seed d) ≤ r
  agrees (i) : Agrees p (P.G i) d.g d.z (P.u d i).change
  cost (i) : p.Cost (P.u d i).change.mat r
  inverse (i) : p.Cost (P.u d i).change.inv r

structure Bounded (F : Frame ι) (C : ℝ) : Prop where
  rated : p.Rated P.A
  rate_le : p.rate P.A ≤ C * F.M
  slim (n) : Nat.card (P.sheet.rack n).box.I = Nat.card (P.A n)
  affordable (i) : Affordable p F.K (P.G i) (C * F.M)
  realizes (d i) : F.On d i → P.Realizes d (C * F.R)

def test (F : Frame ι) (t : Term) (d : Draw p) :=
  t.bill (P.point d) F.R

end Panel

namespace Scene

variable (S : Scene ι)

def InBudget (P : ℕ → Panel p) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in S.U, (P n).Bounded (S.frame n) C

def query (P : ℕ → Panel p) (t : Term) (n) :=
  (P n).test (S.frame n) t

end Scene

/-- One-frame reading assertion, with controlled loss coefficient. -/
def Readable (p : Place) (ι : Type*) :=
  ∀ (C : ℝ) (_ : 0 < C) (t : Term), ∃ D : ℝ, 0 < D ∧
    ∀ (F : Frame ι) (_ : F.Valid) (P : Panel p), P.Bounded F C →
      F.Reads (P.test F t) (D * F.M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
