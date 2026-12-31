module
import OAI.NumberTheory.Langlands.DG.CofiberPost

public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Ride
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.PriceCost

/-!
# Smoke of a ride on representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem.Bay

open CategoryTheory DGCat Filter


open Topology arrow

variable {I : Type} {U : UFrame I} [RoofLaw] [BUP.Law] [U.CI]
variable {b c : Bay U}

/-- Cost comparison for arrows. -/
lemma Ride.smoke (r : b.Ride c arrow) {X V} (t : b.Tickets X V) :
    Tendsto (fun i => (c.P i).cost (year (r.ground.ob X).arr i)) U.f
      (𝓝 (c.price.cost (r.low.ob V).arr)) := by
  let a := r.ground.ob X
  let d := r.low.ob V
  have s : c.Tickets ((cofiber _).h.obj a) ((cofiber _).h.obj d) :=
    ⟨(compare_enh c.sail).choose.app a ≪≫
      (cofiber _).h.mapIso (r.costs t).some ≪≫
      ((compare_enh c.arch).choose.app d).symm⟩
  rw [c.price.cost_eq (cofiber_tri d)]
  refine s.mass.congr' ?_
  filter_upwards [tri_year (cofiber_tri a)] with i e using ((c.P i).cost_eq e).symm

end OAI.NumberTheory.Langlands.DG.Stem.Bay
