module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Ride
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Assemble


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open _root_.CategoryTheory CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open SharedCat Motion

theorem route (D : Chamber W Motion.Place.cost)
    {k : ℤ} (F : D.Fleet k) {X : D.PointX} {p : PMor k X X} (seed : Seed X p)
    (hmix : ∀ i, Nonempty (F.Meet X p i))
    (T : ∀ j, F.Link j) (hn : ∀ j, F.Sunk j (T j)) (hsnake : ∀ j, F.Snakes j (T j))
    (test : WalkTest W) (hrun : ∀ R : Ray W, test R.t R.G → F.Runs T R)
    (m : ℤ) (hm : m ≤ k-9) :
    Nonempty (Pack (seed.aim m (by omega)) (D.S aux) (D.S Finset.univ) test (D.p aux)) := by
  exact assemble D F seed hmix T hn hsnake test m hm (fun t G hg =>
    F.walks T hn t G (fun _ => hrun _ hg))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
