module

public import OAI.NumberTheory.Langlands.BlochKato.Actuator.Locality
public import OAI.NumberTheory.Langlands.BlochKato.Square.Gated

/-!
# External gate action from exact actuator

Split file to allow independent Studio theory over packets, without
arithmetic imports.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet

abbrev Actuator.gated {S : Space} (a : Actuator S) (h : a.Exact) : Square.Gated S where
  gate := a.act
  one x := a.act_one x
  mul c d {_} x := a.act_mul c d x
  len c {_} x := a.len_act c x
  conj g c d he {_} x := a.conj_act g c d he x
  rename := h
  local_gate {_} hs {_ _} hx c hc := a.local_act hs hx c hc

end OAI.NumberTheory.Langlands.BlochKato
