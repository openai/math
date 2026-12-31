module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ThresholdIso

/-!
# Entry between unary palettes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open _root_.CategoryTheory

namespace Matinee

variable [Theme.GrowLaw] (h : H.Matinee D U q d) (l : D.BasicLaw)
include h l

lemma inc_passport (hi : H.At d n x i) (hj : H.At d n y j)
    (a : x ≤ y) (t : i.tempo ≤ j.tempo) :
    (H.hub D x.shape i).Passport (H.hub D y.shape j) (x.shape.route y.shape) 1
      (H.inc D d x y i j) :=
  (h.pair hi.pal hj.pal a).entry_passport l
    (h.expand hi.pal.eligible hj.pal.eligible a hi.apt) hj.apt t

lemma inc_iso (p : D.Plus) (hi : H.At d n x i) (hj : H.At d n y j)
    (a : x ≤ y) (t : i.tempo = j.tempo) :
    IsIso (H.inc D d x y i j) :=
  (h.pair hi.pal hj.pal a).entry_iso l p
    (h.expand hi.pal.eligible hj.pal.eligible a hi.apt) hj.apt t

end Matinee

end Gov

end OAI.NumberTheory.Langlands.ArithmeticShtukas
