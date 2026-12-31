module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Partitions

/-! # Gather packet subgroups along a partition -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Band.Tree

variable {R : Type} [CommRing R] {A : Spectrum R} {I : Band}
variable {X Y : Band → AddSubgroup R}

def gather (X : Band → AddSubgroup R) : {I : Band} → Tree I → AddSubgroup R
  | _, tip I => X I
  | _, fork _ l h => gather X l ⊔ gather X h

theorem gather_le {t : Tree I} {W : AddSubgroup R} (h : t.Every (fun J => X J ≤ W)) :
    t.gather X ≤ W := by
  induction t with
  | tip => exact h
  | fork _ _ _ ih jh => rw [gather]; exact sup_le (ih h.1) (jh h.2)

theorem gather_mono {t : Tree I} (h : t.Every (fun J => X J ≤ Y J)) :
    t.gather X ≤ t.gather Y := by
  induction t with
  | tip => exact h
  | fork _ _ _ ih jh => rw [gather, gather]; exact sup_le_sup (ih h.1) (jh h.2)

theorem gather_sup (t : Tree I) (X Y : Band → AddSubgroup R) :
    t.gather (fun J => X J ⊔ Y J) = t.gather X ⊔ t.gather Y := by
  induction t with
  | tip => rfl
  | fork _ _ _ ih jh =>
    simp only [gather, ih, jh]
    exact sup_sup_sup_comm ..

theorem gather_part {t : Tree I} (h : t.Every (fun J => X J ≤ A.part J)) :
    t.gather X ≤ A.part I :=
  gather_le (h.mono fun _ hJ e => e.trans (A.part_mono hJ))

theorem gather_mem_of_every {x : R} {t : Tree I}
    (h : t.Every (fun J => A.slice J x ∈ X J)) :
    A.slice I x ∈ t.gather X := by
  induction t with
  | tip => exact h
  | fork s _ _ ih jh =>
    rw [gather, A.slice_split s]
    exact AddSubgroup.add_mem_sup (ih h.1) (jh h.2)

theorem gather_every {x : R} {t : Tree I}
    (h : t.Every (fun J => X J ≤ A.part J)) (hx : x ∈ t.gather X) :
    t.Every (fun J => A.slice J x ∈ X J) := by
  induction t generalizing x with
  | tip I =>
    change X I ≤ A.part I at h
    change A.slice I x ∈ X I
    rw [A.mem_part.mp (h hx)]
    exact hx
  | @fork _ L H s l k ih jh =>
    rw [gather] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    have ym := A.below_of_mem_part (gather_part h.1 hy)
    have zm := A.above_of_mem_part (gather_part h.2 hz)
    constructor
    · refine (ih h.1 hy).mono (fun J hJ e => ?_)
      rw [map_add, A.slice_zero_of_above (zm.mono (hJ.2.trans s.mid.le)), add_zero]
      exact e
    · refine (jh h.2 hz).mono (fun J hJ e => ?_)
      rw [map_add, A.slice_zero_of_below (ym.mono (s.mid.le.trans hJ.1)), zero_add]
      exact e

theorem gather_inf {t : Tree I}
    (h : t.Every (fun J => X J ≤ A.part J)) (k : t.Every (fun J => Y J ≤ A.part J)) :
    t.gather (fun J => X J ⊓ Y J) = t.gather X ⊓ t.gather Y := by
  apply le_antisymm
  · exact le_inf (gather_mono (t.every fun _ _ => inf_le_left))
      (gather_mono (t.every fun _ _ => inf_le_right))
  intro x hx
  rw [← A.mem_part.mp (gather_part h hx.1)]
  exact gather_mem_of_every ((gather_every h hx.1).and (gather_every k hx.2))

end OAI.NumberTheory.Langlands.BlochKato.TP.Band.Tree
