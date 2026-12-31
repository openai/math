module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Matches.Places
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArtinLaw

public section

namespace OAI.NumberTheory.Langlands.Base.Preserves

open ArithmeticIntersections Arith

theorem tape_matches [HaveCanSpec]
    {B C : Base} [B.Valid] [C.Valid]
    {m : Map B.R C.R} (h : B.Preserves C m) (hs : m.Strong) :
    m.Matches B.P C.P Set.univ :=
  ⟨hs, B.valid_P, C.valid_P, fun _ => h.place _ _⟩

end OAI.NumberTheory.Langlands.Base.Preserves
