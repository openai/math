module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.There
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.ByRoad

/-!
# Witness of horizontal movement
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

variable {t : Tempo U}

lemma road (hi : H.Here d n t x i) (hj : H.Here d n t y j) :
    H.ByRoad D d n x y i j (H.through D d n x y i j) := by
  refine h.there (fun x i y j => H.ByRoad D d n x y i j (H.through D d n x y i j))
    ?_ ?_ ?_ hi hj
  · intro x y i j a b le
    have iso := h.journey_iso a b
    rw [h.journey_inc a b le] at iso ⊢
    exact .inc a.toAt b.toAt le (a.sync b) iso
  · intro x y i j a b u
    have := h.journey_iso a b
    rw [h.journey_rev a b]
    exact u.symm
  · intro x y z i j k a b c u v
    rw [← h.journey_comp a b c]
    exact u.trans v

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
