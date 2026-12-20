module

public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.C03.Coord.Local

/-!
# Local realization of a horizontal packet

At a bare place over a finite prime p we can use jet coordinates adapted
to p. Applies without good reduction or reduction-distinctness assumptions
(one site).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz
open ShaFiniteness Stage RankCircuits RankCircuits.EC Lit

class PktPlaceAPI : Prop where
  jet_localCost {E : Geo} {w : ℚ} (hw : 0 < w) {F : Amb} [NumberField F] {P : Pt}
      (hP : P ∈ Defined E F) {p : Nat.Primes} {R : Region ⊤} (hR : R ≤ .rat p) (r : ℝ) :
    (jet E w F P p r).LocalCost R 0
  jet_lmap_surjective {A : AC} [A.Tensor] (C : A.Coord ⊤) [C.HasPlaces] {E : Geo} {w : ℚ}
      (hw : 0 < w) {F : Amb} [NumberField F] {P : Pt} (hP : P ∈ Defined E F)
      {p : Nat.Primes} {R : Region ⊤} (hR : R ≤ .rat p) (t r : ℝ) :
    Function.Surjective (C.lmap R t (jet E w F P p r))
  sp_pkt {A : AC} [A.Tensor] (C : A.Coord ⊤) [C.HasPlaces] {E : Geo} {w : ℚ}
      (hw : 0 < w) {F : Amb} [NumberField F] {P : Pt} (hP : P ∈ Defined E F)
      {p : Nat.Primes} {R : Region ⊤} (hR : R ≤ .rat p) (t r : ℝ) :
    (C.here R).sp t (Z C w) (OrderDual.ofDual (pkt C E w P r)) =
      (C.lmap R t (jet E w F P p r)).ker

export PktPlaceAPI (jet_localCost jet_lmap_surjective sp_pkt)

end OAI.NumberTheory.BSD.Horiz
