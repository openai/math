module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cool
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each

import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Home
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chill
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Gloaming
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
import OAI.NumberTheory.Langlands.TelemetryPalette
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure

/-!
# A cool half day
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

public theorem cool [Zenith] :
    ∀ᶠ t in season, t.Each fun x => Cool (g := t.g) t.W.street.Q x.a := by
  filter_upwards [comfort, serves, hired, enamel, dusk] with t lag sv hr en dusk p b e
  refine Cool.of_chill (lag p b e) ?_
  intro c f j le slots M _
  obtain ⟨ε, pos, small⟩ := Service.margin c
  have h := t.g.postage_pos M
  refine ⟨t.g.postage M * ‖b.paint t.g.setup‖ / ε ^ (t.g.clock.totalDim/2),
    div_nonneg (mul_nonneg h.le (norm_nonneg (b.paint t.g.setup))) (pow_nonneg pos.le _), ?_⟩
  intro d hd
  obtain ⟨_,lit⟩ := dusk _ (t.W.scope d hd)
  obtain ⟨_,tab⟩ := en p d hd
  obtain ⟨_,_,_,_,_,_⟩ := Closure.wt_basis ((t.W.scope d hd).roster Unit)
  have eq : ‖b.weight (t.W.scope d hd)‖ = ‖b.paint t.g.setup‖ :=
    (congrArg norm (Basic.read_paint (t.W.scope d hd) b).symm).trans
      ((t.W.scope d hd).norm_read _)
  open scoped Staff in
  exact lit.chill (hr p d hd) tab (sv p d hd) le slots .direct
    (b.weight (t.W.scope d hd)) pos small
    (congrArg (fun x => t.g.postage M * x / ε ^ (t.g.clock.totalDim/2)) eq).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
