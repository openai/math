module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Here
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RushBridge

/-!
# Through rules on a fixed tempo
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

lemma journey_iso (hi : H.Here d n t x i) (hj : H.Here d n t y j) :
    IsIso (H.through D d n x y i j) :=
  h.through_iso hi.toAt hj.toAt (hi.sync hj)

lemma journey_inc (hi : H.Here d n t x i) (hj : H.Here d n t y j) (le : x ≤ y) :
    H.through D d n x y i j = H.inc D d x y i j :=
  h.through_inc hi.toAt hj.toAt le (hi.sync hj).le

@[reassoc]
lemma journey_comp {k} (hi : H.Here d n t x i) (hj : H.Here d n t y j) (hk : H.Here d n t z k) :
    H.through D d n x y i j ≫ H.through D d n y z j k = H.through D d n x z i k :=
  h.through_comp hi.toAt hj.toAt hk.toAt (hi.sync hj).le (hj.sync hk).le

@[reassoc]
lemma journey_cancel (hi : H.Here d n t x i) (hj : H.Here d n t y j) :
    H.through D d n x y i j ≫ H.through D d n y x j i = 𝟙 _ := by
  rw [h.journey_comp hi hj hi, h.through_id hi.toAt]

lemma journey_rev (hi : H.Here d n t x i) (hj : H.Here d n t y j) :
    letI := h.journey_iso hi hj
    H.through D d n y x j i = inv (H.through D d n x y i j) := by
  have := h.journey_iso hi hj
  exact IsIso.eq_inv_of_hom_inv_id (h.journey_cancel hi hj)

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
