module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Ruby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well

/-!
# Actual UV coupon charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Emission Cuisine Tide Oasis Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {I : Type}

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {U : UFrame I}

/-- Draws point responses for one axis at any actual trajectory.
No relation between different requests is included as data. -/
abbrev Chart {p : Nat.Primes} {l : S.Scope p} (P : Lander.Plate l E s)
    (x : Well l a U s) (W : I → ℝ) (j : ℕ) :=
  Ruby (fun i => (x.T i).venue) j → Radian (P.film.years W)

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {P : Lander.Plate l E s} {j : ℕ} {G : Face} {W : I → ℝ}

/-- Point yaw service, including the *pullback* compatibility with yearly wax cuts. -/
structure Ruby.Wins (tag : KH.Tag o P) (x : Well l a U s) (σ : Bay G)
    (d : Ruby (fun i => (x.T i).venue) j) (r : Radian (P.film.years W)) : Prop extends
    r.OK U x.m (P.buttons W) σ S.clock.totalDim where
  cents : r.cents = d.rent
  pre {w A n} : σ.Wide w → OrdMark (x.m.station U G) w A n →
    ∀ (k : ∀ i, o.Cuts S (KH.wordAt (x.m i) (A i))),
    KH.WaxYears x.d x.T d.f d.q k →
    Tendsto (fun i =>
      rdist (KH.preHigh (P := P) (x.m i) (W i) (r.t i) r.b (A i))
        (tag (x.m i) (W i) (A i) (k i)) /
          (x.m.station U G).unit n i) U.f (𝓝 0)

def Chart.Valid (tag : KH.Tag o P) {x : Well l a U s} (g : Dial l a) (σ : Bay G)
    (c : Chart P x W j) : Prop :=
  ∀ d, Ruby.Valid d g U → Ruby.Wins tag x σ d (c d)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
