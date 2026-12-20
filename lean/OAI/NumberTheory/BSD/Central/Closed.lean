module
public import OAI.NumberTheory.BSD.C16.EPS
import OAI.NumberTheory.BSD.RADCOM

set_option autoImplicit false

public theorem OAI.NumberTheory.BSD.Closed.eps : OAI.NumberTheory.BSD.EPS where
  exact_order E hE L hL a _ horder :=
    OAI.NumberTheory.BSD.RADCOM.independent E hE L hL a horder.ge
