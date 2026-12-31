module

public import OAI.NumberTheory.Langlands.ChargePull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.There

/-!
# Pull through the horizontal connection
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

lemma kiosk {Z : Type*} [AddCommGroup Z]
    (Y : ∀ (x : Palette g.clock U) (i : H.Pad U), (H.hub D x.shape i).C.Obj → Z)
    (charge : ∀ {x i}, H.Here d n t x i → IsCharge (C := (H.hub D x.shape i).C.triCat) (Y x i))
    (edge : ∀ {x y i j}, H.Here d n t x i → H.Here d n t y j → x ≤ y →
      (H.inc D d x y i j).pull (Y y j) = Y x i)
    (hi : H.Here d n t x i) (hj : H.Here d n t y j) :
    (H.through D d n x y i j).pull (Y y j) = Y x i := by
  refine h.there (fun x i y j => (H.through D d n x y i j).pull (Y y j) = Y x i)
    ?_ ?_ ?_ hi hj
  · intro x y i j a b le
    rw [h.journey_inc a b le]
    exact edge a b le
  · intro x y i j a b u
    rw [← u, ← (charge b).pull_comp, h.journey_cancel b a, (charge b).pull_id]
  · intro x y z i j k a b c u v
    rw [← h.journey_comp a b c, (charge c).pull_comp, v, u]

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
