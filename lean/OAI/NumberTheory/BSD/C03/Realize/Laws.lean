module

public import OAI.NumberTheory.BSD.C03.Realize.Raw
public import OAI.NumberTheory.BSD.Cat.SeedDist

/-!
# Input for realization, structural laws

Last ingredient: the structural isomorphisms have full local credit on
corresponding lattice expressions. All seed arrows have height-zero graphs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Classical OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.BSD.Realize.Raw

variable {V : Type} {ν : V → ℝ} (R : Raw ν)

class Laws : Prop extends R.Base where
  h_graph {x y} (f : x ⟶ₚ y) : R.h _ (R.graph f) = 0

  prodComm {x y v} (a : R.Lat x v) (b : R.Lat y v) :
    R.Carries (R.P.prodComm x y)
      (R.latProd a b) (R.latProd b a)
  prodAssoc {x y z v} (a : R.Lat x v) (b : R.Lat y v) (c : R.Lat z v) :
    R.Carries (R.P.prodAssoc x y z)
      (R.latProd (R.latProd a b) c) (R.latProd a (R.latProd b c))

  associator {x y z v} (a : R.Lat x v) (b : R.Lat y v) (c : R.Lat z v) :
    R.Carries (R.P.associator x y z)
      (R.latTens (R.latTens a b) c) (R.latTens a (R.latTens b c))
  unitLeft {x v} (a : R.Lat x v) :
    R.Carries (R.P.unitLeft x) (R.latTens 0 a) a
  unitRight {x v} (a : R.Lat x v) :
    R.Carries (R.P.unitRight x) (R.latTens a 0) a
  braid {x y v} (a : R.Lat x v) (b : R.Lat y v) :
    R.Carries (R.P.braid x y) (R.latTens a b) (R.latTens b a)

  distL {x y z v} (a : R.Lat x v) (b : R.Lat y v) (c : R.Lat z v) :
    R.Carries (R.P.distL x y z)
      (R.latTens a (R.latProd b c)) (R.latProd (R.latTens a b) (R.latTens a c))
  distR {x y z v} (a : R.Lat x v) (b : R.Lat y v) (c : R.Lat z v) :
    R.Carries (R.P.distR x y z)
      (R.latTens (R.latProd a b) c) (R.latProd (R.latTens a c) (R.latTens b c))

end OAI.NumberTheory.BSD.Realize.Raw
