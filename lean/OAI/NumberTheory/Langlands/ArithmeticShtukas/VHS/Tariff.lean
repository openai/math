module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Placard

/-!
# Fee continuity and compatibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open LatticeModifications Clearance Stereo Supply Latitude Mountain

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  (b : Spark g) (ι : Bool)


open Filter _root_.Topology

lemma continuous_charge (a : ℚ) : Continuous (charge b ι a) :=
  continuous_iff_continuousAt.mpr fun q =>
    g.clock.tendsto_fee (ys := fun _ => b.colors)
      (fun _ => (g.clock.speed_pos _ _).ne') (fun _ _ => tendsto_const_nhds)
      (fun c _ => (Rat.continuous_coe_real.tendsto _).comp <| (continuous_apply c).tendsto q)

lemma continuous_fee (a : ℚ) (m : Worth.Mask g.setup) :
    Continuous (fun q => fee b ι a q m) :=
  continuous_const.mul (continuous_charge b ι a)

/-- Budget per query. -/
lemma fee_budget (a : ℚ) : fee b ι a = fun q => Almanac.budget (charge b ι a q) := by
  funext q m
  rw [fee, Worth.mass, inf_idem]
  exact mul_comm _ (charge b ι a q)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
