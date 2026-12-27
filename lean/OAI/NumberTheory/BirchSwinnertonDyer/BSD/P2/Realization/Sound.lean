module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorSystem.Sound

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Soundness of the length tests
-/

namespace BSD.P2.Realization

open Log

variable (R : Realization)

theorem complete_plot : Complete R.plot R.rankA := by
  exact R.W.complete_plotA R.W_dim

theorem tests_sound : R.tests.Sound R.plot R.palette R.rankA where
  len_eq := R.tests_len
  unit m := R.len_test_unit _ m.property
  measures := R.tests_measures
  complete := R.complete_plot
  closed _ := R.palette_closed _

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
