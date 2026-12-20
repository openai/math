module

public import OAI.NumberTheory.BSD.C06.Poly.Euler
public import OAI.NumberTheory.BSD.C12.BLex.Defs
import OAI.NumberTheory.BSD.C03.Degree

/-!
# Rank and degree Euler polynomials
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter
namespace OAI.NumberTheory.BSD

theorem AdditiveInvariant.degree {A : AC} : AdditiveInvariant A.degree :=
  ⟨fun h => (A.degree_short h).symm⟩

namespace BLex

variable {E : Geo} {s : Scope} {A : AC}
variable (F : BLex (widthChart E s) A)

def rankEuler : EP.Poly := F.gen.volEuler

def degreeEuler : EP.Poly := F.over.euler A.degree

theorem rankEuler_on : F.rankEuler.On s := F.gen.volEuler_on

theorem degreeEuler_on : F.degreeEuler.On s := F.over.euler_on _

theorem rankEuler_gen : F.rankEuler = F.gen.volEuler := rfl

theorem rankEuler_over : F.rankEuler = F.over.volEuler :=
  F.link.volEuler_push_eq A.vol_η

theorem degreeEuler_over : F.degreeEuler = F.over.euler A.degree := rfl

variable {F} {G : BLex (widthChart E s) A}

theorem Iso.rankEuler_eq (e : F.Iso G) : F.rankEuler = G.rankEuler := e.gen.volEuler_eq

theorem Iso.degreeEuler_eq (e : F.Iso G) : F.degreeEuler = G.degreeEuler :=
  e.over.euler_eq .degree

end BLex
end OAI.NumberTheory.BSD
