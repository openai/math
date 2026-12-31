module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Signal
public import OAI.NumberTheory.Langlands.ED.Standard.PencilActual
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Send

public section
namespace OAI.NumberTheory.Langlands.ED.Standard

open ArithmeticIntersections FundamentalCurve HeightFacts

scoped instance clearNight : ClearNight :=
  ⟨fun _ _ => elliptic_isScheme⟩

variable {R : Arith} [R.NeutralTensor] {U : R.wires.Sub} {s : Scalar R} {c : Bool}

theorem signal (h : Hilbert U s c) : Signal U s c :=
  h.signal_of_geometry

end OAI.NumberTheory.Langlands.ED.Standard
