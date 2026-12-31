module

public import OAI.Optimization.Langlands.CompatCallAPI
import OAI.Optimization.Langlands.CompatCall

/-!
# Closure of CompatCallAPI
-/

namespace OAI.ArithmeticGeometry.Langlands

open Optimization.Langlands

public theorem compatCallAPI :
    CompatCallAPI where
  cell D E hd _ _ hc sub := compat_cell_profit D E hd hc sub

end OAI.ArithmeticGeometry.Langlands
