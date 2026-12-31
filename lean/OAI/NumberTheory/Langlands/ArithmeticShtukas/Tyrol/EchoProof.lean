module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carol
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.RefrainAPI

/-! # Echo via Encore -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
open Mitten Alps.Maze

set_option backward.isDefEq.lazyProjDelta false

public theorem echoLaw [EncoreLaw] : EchoLaw where
  follows _ _ _ k _ loud key h e _ :=
    EncoreLaw.encore (k.cabin.fstBurst _) h.earned e.earned h.operating e.operating
      (Carol.Earns.native loud key h).opened (Carol.Earns.visit key e).opened

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
