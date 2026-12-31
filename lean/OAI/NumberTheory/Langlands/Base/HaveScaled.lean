module

public import OAI.NumberTheory.Langlands.Base.TransportAPI
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalECAPI.ReversalECClosure
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.TransportClosure
import OAI.NumberTheory.Langlands.Ribbon.Closure

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

public theorem haveScaled : HaveScaled := by
  let := separationTransport
  let := ReversalECAPI.proved
  let := OC.baseAPI
  let := OC.transport
  let := Ribbon.api
  constructor
  intro B D h c
  have := h.valid
  obtain ⟨_,e⟩ := B.exists_ec
  obtain ⟨_,r⟩ := e.ribbon
  have o := B.ordinary.scale r c
  exact good (OC.BaseAPI.regular o) (ReversalECAPI.scale e c) (h.separatesAbove.scale c) o

end OAI.NumberTheory.Langlands.Base
