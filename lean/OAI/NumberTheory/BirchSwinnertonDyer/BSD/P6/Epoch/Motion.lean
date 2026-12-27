module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.BeamInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Inflate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Warm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Safety

/-!
# Motion equivariance

* `shiny` for plasma with all covered rays, ink `pal`.
* `safe_port`: equivariance on positive prefix D for
  spectator extension.

See also `gleam` in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.BeamInk`.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory Gear Motion

variable (e : Epoch) {s t z : Finset ℝ}

theorem shiny (hs : e.Zone s) (q : ℝ → ℝ) :
    Shiny (e.plasma hs q) (e.pal hs q) horizon (fun _ => e.R.b) := by
  exact shiny_impl e hs q

theorem shiny_spark (hs : e.Zone s) (k q) :
    Shiny (e.spark hs k q) (fun _ _ _ => True) horizon (fun _ => e.R.b) := by
  exact shiny_spark_impl e hs k q

variable {q r : ℝ → ℝ} {p : Motion.Place → End e.R.W.arch}
variable (g : e.Grows s Docking.plate q t Docking.plate r p)
variable (d : SplitZone s z t)
variable (R : Ray e.R.W.arch) (h : e.Covers R.G t)
variable (v : R.Wire (d.zoneR g.zone).air)

theorem safe_port (hv : R.Inside v) (A : Short s) :
    R.Safe (e.region t)
      (R.extend (g.adds _ d) (e.beam R (h.mono g.sub) q A).on v)
      (e.beam R h r (g.lift A)).on
      ((e.region t).read (e.port_forward Bgt.orb_plasma Bgt.orb_plasma g A)) := by
  exact safe_port_impl e g d R h v hv A

theorem safe_port_inv (hv : R.Inside v) (A : Short s) :
    R.Safe (e.region t)
      (e.beam R h r (g.lift A)).on
      (R.extend (g.adds _ d) (e.beam R (h.mono g.sub) q A).on v)
      ((e.region t).read (e.port_forward_inv Bgt.orb_plasma Bgt.orb_plasma g A)) :=
  Ray.safe_read_inv _
    (e.port_forward Bgt.orb_plasma Bgt.orb_plasma g A) _
    (e.safe_port g d R h v hv A)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
