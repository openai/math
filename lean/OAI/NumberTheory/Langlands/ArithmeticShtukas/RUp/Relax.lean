module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Retreat

/-!
# Appointment and arrow under retreat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {q : Fuel} {c e : County g K I}
variable {x y : Ramp g.clock I} {A : Face} {i j : R.Pad U}

namespace RUp

variable (h : RUp R q)
include h

lemma stretch (hx : c.Eligible U x) (ne : A.Nonempty) (sub : A ⊆ x.shape)
    (u : c.Retreat e) :
    R.Stretch U (R.rPatch c x) (R.rPatch e x) A x.shape x.shape :=
  (h.noon hx.ok).permits (h.noon (u.ok hx.ok))
    (h.charter.drop (Eventually.of_forall u.drops) _)
    hx.toVariegated (u.eligible hx).toVariegated ne sub

lemma retreat (hx : c.Eligible U x) (hi : R.RApt c x i) (u : c.Retreat e) :
    R.RApt e x i :=
  (h.stretch hx hx.nonempty (by rfl) u).fits hi

lemma walk_retreat [Serre.Available.{0}] [Theme.GrowLaw] {D : Depot L} (l : D.BasicLaw)
    (hx : c.Eligible U x) (ne : A.Nonempty) (sub : A ⊆ x.shape)
    (hi : (R.rPatch c x).Apt A x.shape i)
    (hj : (R.rPatch c x).Apt A x.shape j)
    (t : i.tempo ≤ j.tempo) (u : c.Retreat e) :
    D.walk (R.years I) (R.rPatch c x) A x.shape i j =
      D.walk (R.years I) (R.rPatch e x) A x.shape i j :=
  (h.stretch hx ne sub u).walk l hi hj t

end RUp

end OAI.NumberTheory.Langlands.ArithmeticShtukas
