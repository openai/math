module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RushTraffic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushWalk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushTile
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# The through journey on comparable palettes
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

lemma through_inc (hi : H.At d n x i) (hj : H.At d n y j) (le : x ≤ y)
    (t : i.tempo ≤ j.tempo) :
    H.through D d n x y i j = H.inc D d x y i j := by
  have v := h.valid n
  let N := i.name + j.name + 1
  have e : (H.platform x i).name ≠ N := by change i.name ≠ _; omega
  have f : N ≠ (H.platform y j).name := by change _ ≠ j.name; omega
  obtain ⟨_, _, _, s, u⟩ :=
    v.valid.via_hybrid hi.platform_apt hj.platform_apt t hi.pal le_rfl le e f
  have hb := flat_at s.tgt
  rw [h.through_eq hi hj t]
  exact (v.travel_comp s.src s.tgt u.tgt s.step.1 u.step.1).symm.trans <|
    (congrArg₂ (· ≫ ·) (h.tile_platform hi hb s) (h.tile_platform hb hj u)).trans
      (h.inc_two hi hb hj le s.step.1 u.step.1)

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
