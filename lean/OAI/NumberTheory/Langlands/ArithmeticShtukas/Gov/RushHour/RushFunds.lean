module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RushBridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court

/-!
# Funds at stationary palette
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

open _root_.CategoryTheory Travel

variable {a b c : H.Stop U}

namespace RushHour

variable [Theme.GrowLaw] (h : H.RushHour D U q d)
include h

lemma passport_self (hi : H.At d n x i) (hj : H.At d n x j) (t : i.tempo ≤ j.tempo) :
    (H.hub D x.shape i).Passport (H.hub D x.shape j) (.id _) 1
      (H.through D d n x x i j) := by
  rw [h.through_inc hi hj le_rfl t, h.inc_walk hj]
  exact (h.full hi.pal.eligible).passport h.basic hi.apt hj.apt t

lemma funds_self (hi : H.At d n x i) (hj : H.At d n x j) (t : i.tempo ≤ j.tempo)
    {u w M} (hw : w ∈ (orth x.shape).ctube) (f : (H.hub D x.shape j).Funds w M u) :
    (H.hub D x.shape i).Funds w M ((H.through D d n x x i j).pull u) := by
  simpa only [mul_one] using
    f.pull_quotes (F := H.through D d n x x i j) ((h.passport_self hi hj t).quotes hw)

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
