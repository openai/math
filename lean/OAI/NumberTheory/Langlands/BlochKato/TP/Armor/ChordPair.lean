module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-!
# Ringing criterion for two edges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

/-- Forest regularity input. -/
def Backed (F : Fabric R (Paint K)) : Prop :=
  ∀ ⦃C⦄, Forest (shortRoad K) C → F.Reg C

lemma Backed.ringing (h : Backed F) {C D : Set (Paint K)} {T}
    (ht : LoomTree (shortRoad K) T D) (hs : C ⊆ D) : Ringing F C := by
  intro x g hg
  rw [tack_eq]
  have hm : 0 ≤ Pole.pin K g := by
    rw [← map_zero (Pole.pin K), Pole.pin_le_pin]; exact hg
  by_cases hz : Pole.pin K g = 0
  · rw [hz, map_zero]
    exact (Waive.zero F C).monic
  exact h (ht.forest_insert_mark x hm) (Set.mem_insert ..)
    (hs.trans (Set.subset_insert ..)) (fun hb => ht.mark_notMem x hz (hs hb))

variable {u v : ℕ} {f : Seam K}

private lemma pair₁ (h : Backed F) (hxy : x ≠ y) (huv : u ≠ v)
    (hy : y ∉ ({u,v} : Finset ℕ)) (he : Neat e) (hf : Neat f) :
    Ringing F {seam x y e, seam u v f} := by
  have ht : LoomTree (P := Pole K) (shortRoad K) {u,v} {seam u v f} :=
    LoomTree.edge huv hf.nonneg hf.compact hf.flip.compact
  by_cases hx : x ∈ ({u,v} : Finset ℕ)
  · exact h.ringing (ht.insert_seam hx hy he.nonneg he.compact he.flip.compact) (le_refl _)
  have ht' := ht.insert_seam (Finset.mem_insert_self u _) hx he.nonneg he.compact he.flip.compact
  have hy' : y ∉ insert x ({u,v} : Finset ℕ) := by rw [Finset.mem_insert]; exact not_or.mpr ⟨Ne.symm hxy, hy⟩
  apply h.ringing (ht'.insert_seam (Finset.mem_insert_self x _) hy'
    he.nonneg he.compact he.flip.compact)
  exact Set.insert_subset_insert (Set.subset_insert ..)

lemma Backed.pair (h : Backed F) (hxy : x ≠ y) (huv : u ≠ v)
    (hne : ({x,y} : Finset ℕ) ≠ {u,v}) (he : Neat e) (hf : Neat f) :
    Ringing F {seam x y e, seam u v f} := by
  by_cases hy : y ∈ ({u,v} : Finset ℕ)
  · have hx : x ∉ ({u,v} : Finset ℕ) := by
      intro hx
      apply hne
      exact Finset.eq_of_subset_of_card_le (by simp [hx,hy,Finset.insert_subset_iff])
        (by simp [hxy,huv])
    rw [← Seam.seam_flip y x e]
    exact pair₁ h (Ne.symm hxy) huv hx he.flip hf
  · exact pair₁ h hxy huv hy he hf


lemma Backed.chain (h : Backed F) {z} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (he : Neat e) (hf : Neat f) :
    Ringing F {seam y z f, seam x y e} :=
  h.pair hyz hxy (fun w => (by simp [hxy,hxz] : x ∉ ({y,z} : Finset ℕ))
    (by rw [w]; simp)) hf he

lemma Backed.edge (h : Backed F) (hxy : x ≠ y) (he : Neat e) :
    Ringing F {seam x y e} :=
  h.ringing (LoomTree.edge hxy he.nonneg he.compact he.flip.compact) (le_refl _)

