module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.RelativeCoordinates
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberLower

/-!
# Boxes and amplitude inequalities
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

namespace Family

namespace Layout

variable (F : Layout) {r : ℕ}

def box (Y : Set (F.Ambient r)) (Z : Set F.X) : Set (F.Ambient (r+1)) :=
  F.prev ⁻¹' Y ∩ F.top ⁻¹' Z

variable {Y : Set (F.Ambient r)} {Z : Set F.X} {U V : Set (F.Ambient (r+1))}

lemma push_mem {u : F.Ambient r} {z : F.X} (hu : u ∈ Y) (hz : z ∈ Z) :
    F.push u z ∈ F.box Y Z := by simp [box,hu,hz]

lemma box_image : F.box Y Z = (fun p => F.push p.1 p.2) '' (Y ×ˢ Z) := by
  ext u
  constructor
  · intro hu
    exact ⟨(F.prev u,F.top u), hu, F.push_prev_top u⟩
  · rintro ⟨p,h,rfl⟩; exact F.push_mem h.1 h.2

lemma zi_box (hy : ZI Y) (hz : ZI Z) : ZI (F.box Y Z) := by
  rw [F.box_image]; exact (hy.prod hz).image F.imm_push.morph

lemma dim_box (hy : Y.Nonempty) (hz : Z.Nonempty) : dimZ (F.box Y Z) = dimZ Y + dimZ Z := by
  rw [F.box_image,F.imm_push.dimZ_image,dimZ_prod hy hz]

lemma prev_box (hz : Z.Nonempty) : F.prev '' F.box Y Z = Y := by
  obtain ⟨z,hz⟩ := hz
  exact (image_subset_iff.mpr inter_subset_left).antisymm
    (fun u hu => ⟨_,F.push_mem hu hz,F.prev_push u z⟩)

lemma top_box (hy : Y.Nonempty) : F.top '' F.box Y Z = Z := by
  obtain ⟨u,hu⟩ := hy
  exact (image_subset_iff.mpr inter_subset_right).antisymm
    (fun z hz => ⟨_,F.push_mem hu hz,F.top_push u z⟩)

abbrev room (r : ℕ) := F.T.space r (F.extra r)

lemma gain_prev (hs : F.T.Spec) (hu : ZI U) (hv : ZI V)
    (h : U ⊆ V) (h' : V ⊆ F.room (r+1)) :
    (F.T.amp (F.prev '' V) : ℤ) - F.T.amp (F.prev '' U) ≤ (F.T.amp V : ℤ) - F.T.amp U := by
  have k := hs.gain Fin.succ (Fin.succ_injective _)
    (hu.image F.T.morph_fst) (hv.image F.T.morph_fst) (image_mono h)
    (image_subset_iff.mpr h')
  rw [image_image,image_image] at k
  simp only [Tile.amp,image_image]
  exact k

lemma gain_top (hs : F.T.Spec) (hu : ZI U) (hv : ZI V)
    (h : U ⊆ V) (h' : V ⊆ F.room (r+1)) :
    (F.T.amp (F.top '' V) : ℤ) - F.T.amp (F.top '' U) ≤ (F.T.amp V : ℤ) - F.T.amp U := by
  have k := hs.gain (fun _ : Fin 1 => 0) (fun _ _ _ => Subsingleton.elim ..)
    (hu.image F.T.morph_fst) (hv.image F.T.morph_fst) (image_mono h)
    (image_subset_iff.mpr h')
  rw [image_image,image_image] at k
  simp only [Tile.amp,image_image]
  exact k
