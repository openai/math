module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RushBridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.ByRoad

/-!
# Palettes roads are holonomy-free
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


lemma byRoad_info {f} (r : H.ByRoad D d n x y i j f) :
    H.At d n x i ∧ H.At d n y j ∧ i.tempo = j.tempo ∧
      f = H.through D d n x y i j := by
  induction r with
  | inc a b l t _ => exact ⟨a, b, t, (h.through_inc a b l t.le).symm⟩
  | trans _ _ h1 h2 =>
    obtain ⟨a, b, t, rfl⟩ := h1
    obtain ⟨-, c, u, rfl⟩ := h2
    exact ⟨a, c, t.trans u, h.through_comp a b c t.le u.le⟩
  | symm _ h1 =>
    obtain ⟨a, b, t, rfl⟩ := h1
    refine ⟨b, a, t.symm, ?_⟩
    rw [IsIso.inv_eq_of_hom_inv_id]
    exact (h.through_comp a b a t.le t.ge).trans (h.through_id a)

lemma byRoad_eq {f g} (r : H.ByRoad D d n x y i j f) (s : H.ByRoad D d n x y i j g) :
    f = g :=
  (h.byRoad_info r).2.2.2.trans (h.byRoad_info s).2.2.2.symm

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
