module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PassLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BuildReturn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Captain.Valid

/-! # Producing the Mega realization -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Arith

public theorem theory_of [Space.ULExists] [LimitsAPI] [DiagonalAPI] [LimitSpecAPI] :
    Theory := by
  constructor
  intro I U _ h R _ W O hw
  obtain ⟨T, ⟨Q⟩⟩ := Space.exists_ul U (fun _ => O.space) h
  obtain ⟨S,L,s,l,_,_,_,_,_⟩ := LimitsAPI.trim (frame U) (fun _ => R)
  obtain ⟨m, ⟨d⟩⟩ := DiagonalAPI.wide l.widen
  have := l.ambient
  have ha := l.widen.ambient
  obtain ⟨c⟩ := Captain.exists_captain d hw
  have v := c.valid O Q hw
  refine ⟨c.model O Q hw, Q, d.refinable, ⟨v,ha,d.strong,?_⟩,
    c.flight.realizes O Q hw c.br.arrayUL_relaxes, ?_⟩
  · rintro p ⟨e,_⟩
    obtain ⟨_,g,-⟩ := LimitSpecAPI.spec (d.place rfl) (fun _ => e)
    exact ⟨_,g⟩
  · intros; rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
