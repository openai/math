module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Hull
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Taxi
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Mixer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Assembling raw columns
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}
namespace Arena
variable {C D : Ac.{0}} [Abel C] [Abel D] {J : Type} [Fintype J]
open LatticeModifications.PIT

@[instance_reducible]
def fleet (x : J → Arena C n) : Arena C n where
  obj v := bipro (fun j => (x j).obj v)
  edge v w g := bipro.map (fun j => (x j).edge v w g)
  hi v := Sb.prodPi (fun j => (x j).hi v)
  lo v := Sb.prodPi (fun j => (x j).lo v)

@[instance_reducible]
def fly (F : AF C D) (x : Arena C n) : Arena D n where
  obj v := F (x.obj v)
  edge v w g := F.map (x.edge v w g)
  hi v := F.sub (x.hi v)
  lo v := F.sub (x.lo v)

theorem fleet_cost (x : J → Arena C n) (k : ℕ) (ℓ : Length C ℝ) :
    (fleet x).cost ℓ k ≤ ∑ j, (x j).cost ℓ k := by
  let F := (Mixer.id J C).fuse
  have cp {X : J → C} (S : ∀ j, Sb (X j)) :
      (F.link X).Cut S (Sb.prodPi S) := by
    have e := (Mixer.id J C).cut S
    change F.cut S = Sb.prodPi (fun j => (AF.id _).sub (S j)) at e
    simpa [e] using F.cut_cut S
  let c : Taxi F x (fleet x) := {
    seat _ := F.link _
    edges _ _ _ := F.arrow_map _
    roof _ := cp _
    floor _ := cp _ }
  have d (t) :
      ℓ ((fleet x).gauge k t) = ∑ j, ℓ ((x j).gauge k t) :=
    (ℓ.iso (c.gauge_iso k t).some).symm.trans (ℓ.apply_bipro _)
  rw [cost,funext d]
  exact shortage_sum _

theorem fly_gauge {F : AF C D} (h : F.Exact) (x : Arena C n) (k) (t) :
    Nonempty (IsoA (F (x.gauge k t)) ((x.fly F).gauge k t)) := by
  have cp {X : C} (S : Sb X) :
      ((Fuse.single h).link (fun _ => X)).Cut (fun _ => S) (F.sub S) := by
    rw [← Fuse.single_cut h (fun _ => S)]
    exact (Fuse.single h).cut_cut _
  let c : Taxi (Fuse.single h) (fun _ => x) (x.fly F) := {
    seat _ := (Fuse.single h).link _
    edges _ _ _ := (Fuse.single h).arrow_map _
    roof _ := cp _
    floor _ := cp _ }
  exact c.gauge_iso k t

theorem fly_cost {F : AF C D} (h : F.Exact) {ℓ : Length C ℝ} {m : Length D ℝ}
    {a : ℝ} (ha : 0 ≤ a) (scale : ∀ X, m (F X) = a * ℓ X)
    (x : Arena C n) (k) : (x.fly F).cost m k = a * x.cost ℓ k := by
  unfold cost
  rw [← shortage_mul _ ha]
  exact congrArg shortage (funext fun t =>
    (m.iso (fly_gauge h x k t).some).symm.trans (scale _))

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
