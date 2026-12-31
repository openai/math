module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Pressurized
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.SectionClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.Pump.Build
import OAI.NumberTheory.Langlands.BlochKato.Cart.FreeClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.BlendClosure
import OAI.NumberTheory.Langlands.BlochKato.OpticsClosure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open scoped Section.Closed
attribute [local instance]
  stabilizeAPI replicaAPI
  Section.Fam.SweepAPI.proved
attribute [local instance]
  replicaGradesAPI repEyeAPI Cart.freeAPI

theorem powerAPI : PowerAPI := by
  have : Pump.ChargeAPI := by constructor <;> infer_instance
  have : Pump.VentAPI := by constructor <;> infer_instance
  have : Pump.RackAPI := by constructor <;> infer_instance
  have : Pump.Stack := by constructor <;> infer_instance
  exact Pump.pressurized

end OAI.NumberTheory.Langlands.BlochKato.Kit
