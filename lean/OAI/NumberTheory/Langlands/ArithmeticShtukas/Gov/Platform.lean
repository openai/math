module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Through
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Inc

/-!
# Palette farm stations and the sector view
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



namespace Gov

open _root_.CategoryTheory Travel

variable {a b c : H.Stop U}

abbrev realm (H : Gov g W L) (U : UFrame I) (d : District g W I) (n : ℕ) :=
  H.bureau.realm U d n

abbrev flat (H : Gov g W L) (a : H.Stop U) : H.Pad U :=
  ⟨a.pal.shape, a.tempo, a.name, a.data⟩

lemma flat_apt (h : (H.realm U d n).Apt a) {A : Face} (sub : A ⊆ a.pal.shape) :
    (H.bureau.patch d a.pal.toRamp).Apt A a.pal.shape (H.flat a) :=
  ⟨⟨⟨sub, le_rfl⟩, h.valid, h.time, fun _ t => by
    rw [Finset.mem_singleton.mp t]
    exact ⟨_, ⟨sub, le_rfl⟩, le_rfl, rfl⟩, h.top⟩, h.works⟩

lemma flat_at (h : (H.realm U d n).Apt a) : H.At d n a.pal (H.flat a) :=
  ⟨h.pal, flat_apt h (subset_refl _)⟩

namespace At

variable (h : H.At d n x i)
include h

lemma face_eq : i.pal = x.shape :=
  le_antisymm h.apt.pal.2 h.apt.pal.1

lemma flat_eq : H.flat (H.platform x i) = i := by
  change (⟨x.shape, _, _, _⟩ : H.Pad U) = i
  rw [← h.face_eq]

lemma platform_apt : (H.realm U d n).Apt (H.platform x i) := by
  have t := h.apt
  rw [← h.flat_eq] at t
  exact ⟨⟨h.pal, t.valid, t.time, fun _ s => by
    rw [Finset.mem_singleton.mp s]
    exact ⟨x, h.pal, le_rfl, rfl⟩, t.top⟩, t.works⟩

lemma lower_apt (sub : A ⊆ x.shape) :
    (H.bureau.patch d x.toRamp).Apt A x.shape i := by
  rw [← h.flat_eq]
  exact flat_apt h.platform_apt sub

end At
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
