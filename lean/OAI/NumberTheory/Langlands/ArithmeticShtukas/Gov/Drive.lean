module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RushBridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Subway

/-!
# County connection driver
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

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {q : Fuel} {c e : County g K I}
variable {x y : Palette g.clock U} {n : ℕ} {A : Face} {i j : R.Pad U}

namespace Gov

structure Drive (R : RGov g K L) (D : Depot L) (q : Fuel) : Prop extends RUp R q where
  rush {I : Type} {U : UFrame I} {c : County g K I} :
    c.OK U → R.RushHour D U q c.district

namespace Drive

variable {D : Depot L} [Theme.GrowLaw] (h : R.Drive D q)
include h

lemma through_drop (ok : c.OK U) (u : c.Retreat e) (hi : R.At c.district n x i)
    (hj : R.At c.district n y j) (t : i.tempo ≤ j.tempo) :
    R.through D c.district n x y i j = R.through D e.district n x y i j := by
  rw [(h.rush ok).through_eq hi hj t,
    (h.rush (u.ok ok)).through_eq (h.at_retreat u hi) (h.at_retreat u hj) t]
  exact ((h.rush ok).valid n).travel_mono ((h.rush (u.ok ok)).valid n) (h.sub u)
    hi.platform_apt hj.platform_apt t

lemma inc_drop (ok : c.OK U) (u : c.Retreat e) (hi : R.At c.district n x i)
    (hj : R.At c.district n y j) (le : x ≤ y) (t : i.tempo ≤ j.tempo) :
    R.inc D c.district x y i j = R.inc D e.district x y i j := by
  rw [← (h.rush ok).through_inc hi hj le t, h.through_drop ok u hi hj t]
  exact (h.rush (u.ok ok)).through_inc (h.at_retreat u hi) (h.at_retreat u hj) le t

end Drive
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
