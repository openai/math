module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Farm.Ride
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Through = stationary travel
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

lemma through_eq (hi : H.At d n x i) (hj : H.At d n y j) (t : i.tempo ≤ j.tempo) :
    H.through D d n x y i j = H.travel D d n (H.platform x i) (H.platform y j) :=
  Theme.Farm.ride_eq (γ := ⊤) (h.valid n) hi.platform_apt hj.platform_apt t

lemma through_id (hi : H.At d n x i) :
    H.through D d n x x i i = 𝟙 _ := by
  rw [h.through_eq hi hi le_rfl]
  exact (h.valid n).travel_id hi.platform_apt

@[reassoc]
lemma through_comp {k} (hi : H.At d n x i) (hj : H.At d n y j) (hk : H.At d n z k)
    (t : i.tempo ≤ j.tempo) (u : j.tempo ≤ k.tempo) :
    H.through D d n x y i j ≫ H.through D d n y z j k = H.through D d n x z i k := by
  rw [h.through_eq hi hj t, h.through_eq hj hk u, h.through_eq hi hk (t.trans u)]
  exact (h.valid n).travel_comp hi.platform_apt hj.platform_apt hk.platform_apt t u

lemma through_iso (hi : H.At d n x i) (hj : H.At d n y j) (t : i.tempo = j.tempo) :
    IsIso (H.through D d n x y i j) := by
  rw [h.through_eq hi hj t.le]
  exact (h.valid n).travel_iso hi.platform_apt hj.platform_apt t

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
