module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dispatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Print
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API

/-!
# Camera office along a task

Both strict hub thresholds, full-layout. No tiling issued here,
only paid upon presentation of a collar.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open Mountain Clearance
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}

open MeasureTheory

variable [Db.Law]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)

def Room.Printer (a : Room K r) (x y : Panel) (d : ℕ) (c : TariffCard) (τ : Mountain.Task (Jordan μ))
    (g : a.Allowance (Jordan μ)) : Prop :=
  ∀ q, Plaid.Collar τ.mask q →
    Camera.Press a.port a.recd x.F y.F (big r)
      (Cache.Open (x.strait y d c τ).left)
      (Cache.Open (x.strait y d c τ).right)
      g.recipe q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
