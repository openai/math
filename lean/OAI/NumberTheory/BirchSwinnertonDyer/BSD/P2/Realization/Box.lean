module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Observable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportSensors

/-!
## Observable sensors. Support certificate for rectangular presentations
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization

open Box P3.CoeffMod P3.Support

variable (R : Realization) [R.World] (m : ℕ) [NeZero m] {S : Set ℝ}

theorem observable_bot (S : Set ℝ) : R.Observable m S ⊥ := by
  exact R.sensor_bot m S

theorem observable_rect (D : R.Rect) (hD : D.live ⊆ S) :
    R.Observable m S (R.labels D (cyc m)) := by
  exact R.sensor_rect m D hD

theorem observable_jet (D : R.Rect) (hD : D.live ⊆ S) {i : ℝ} (hi : i ∈ S)
    (p tag a x t) :
    R.Observable m S ((R.jet D i p tag a x t).up.group R.q.up (cyc m)) := by
  exact R.sensor_jet m D hD hi p tag a x t

theorem reduce_loop_mem {u : Route ℝ Pole} (h : IsLoop R.ref u) (hs : u.live ⊆ S) :
    R.reduce m (R.loop h) ∈ R.finiteSupport m S := by
  change (R.relations m S).Admits (R.reduce m (R.loop h)).coeHom
  rw [R.reduce_loop]
  exact R.admit_loop_of_observable_bot (R.observable_bot m S) h hs

theorem supported_impl : R.rep.Supported R.palette := by
  intro S u h hs
  exact R.Asupport_of_all (fun _ _ => R.reduce_loop_mem _ h hs)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
