module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Returns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rendering
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Transport

/-!
# Transfer of transport to the leg model

Transport in the ordinary case uses mixed pin inversion
(`MixPin`), proved by slice comparison with the leg model.
Reprinting that ordinary operation gives `transport` on the leg model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

variable {C : Context} (W : WX C)

theorem transport : W.station.Transport := by
  exact {
    tranSign a j k c d e w P he hf hp hc hd :=
      reprintWorks (W := W) (Station.Transport.tranSign a j k c d e w P he hf hp hc hd) }

instance : W.station.Transport := W.transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
