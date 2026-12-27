module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Fade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval

/-!
# Removal and ghost

One can forget all leaves except for the leaf to be removed and
its attachment, without changing the removal map on the band,
using the critical-coordinate ghost.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch

open _root_.CategoryTheory CategoryTheory Ribbon

variable {C : Context} {b : Branch} {X Y : Ribbon}
variable {s : Set ℝ}

lemma Fits.target_away (h : b.Fits X Y) (i) (hi : i ≠ b.leaf) :
    X.target i = Y.target i := by
  have e : i ∈ X.leaves ↔ i ∈ Y.leaves := by rw [h.leaves]; simp [hi]
  by_cases hy : i ∈ Y.leaves
  · rw [target_leaf _ (e.mpr hy),target_leaf _ hy,h.spoke _ (Y.mem_leaves.mp hy)]
  · rw [target_off _ (e.not.mpr hy),target_off _ hy,h.width_away _ hi]

lemma Fits.patch_base_away (h : b.Fits X Y) (p s i) (hi : i ≠ b.leaf) :
    (X.patch p s).base i = (Y.patch p s).base i := by
  by_cases e : i ∈ s
  · rw [X.patch_base_in p e,Y.patch_base_in p e,h.base_away _ hi]
  · rw [X.patch_base_out p e,Y.patch_base_out p e,h.base_away _ hi,
      h.target_away _ hi,h.width_away _ hi]

lemma Fits.patch (h : b.Fits X Y) (p) (hl : b.leaf ∈ s) :
    b.Fits (X.patch p s) (Y.patch p s) :=
  h.rebase _ _ (h.patch_base_away p s) (patch_base_in _ p hl) (patch_base_in _ p hl)

lemma Fits.ghost (h : b.Fits X Y) (v) (hl : b.leaf ∈ s) (hk : b.hook ≠ Y.star.root → b.hook ∈ s) :
    b.Fits (X.ghost v s) (Y.ghost v s) :=
  (h.patch _ hl).keep s hl hk

namespace Run

lemma patch (h : b.Run C X Y) (p) (hl : b.leaf ∈ s) : b.Run C (X.patch p s) (Y.patch p s) :=
  ⟨h.toFits.patch p hl,h.src.patch ..,h.tgt.patch ..⟩

lemma ghost (h : b.Run C X Y) (v) (hl : b.leaf ∈ s) (hk : b.hook ≠ Y.star.root → b.hook ∈ s) :
    b.Run C (X.ghost v s) (Y.ghost v s) :=
  ⟨h.toFits.ghost v hl hk,h.src.ghost ..,h.tgt.ghost ..⟩

lemma res_patch (h : b.Run C X Y) (p) (hl : b.leaf ∈ s) :
    remove C (X.patch p s) (Y.patch p s) b ≫ res C (Y.patch p s) Y =
      res C (X.patch p s) X ≫ remove C X Y b :=
  Ride.reset ⟨h.patch p hl,h, X.patch_base_in p hl, Y.patch_base_in p hl⟩
    (Reset.patch ..).symm (Reset.patch ..).symm

lemma res_ghost (h : b.Run C X Y) (v) (hl : b.leaf ∈ s) (hk : b.hook ≠ Y.star.root → b.hook ∈ s) :
    remove C (X.ghost v s) (Y.ghost v s) b ≫ res C (Y.ghost v s) Y =
      res C (X.ghost v s) X ≫ remove C X Y b := by
  have g := h.ghost v hl hk
  have p := h.patch v.spare hl
  have r : b.Ride C _ _ _ _ := ⟨g,p,rfl,rfl⟩
  rw [← ((Restrict.keep _ _).link g.src p.src).comp
    ((Reset.patch ..).symm.link p.src h.src),
    ← ((Restrict.keep _ _).link g.tgt p.tgt).comp
    ((Reset.patch ..).symm.link p.tgt h.tgt)]
  rw [← Category.assoc,r.restrict (.keep ..) (.keep ..),
      Category.assoc,h.res_patch _ hl,Category.assoc]

lemma ghost_same (h : b.Run C X Y) (v) (hl : b.leaf ∈ s) (hk : b.hook ≠ Y.star.root → b.hook ∈ s) :
    ((remove C (X.ghost v s) (Y.ghost v s) b).localMap v).Same
      ((remove C X Y b).localMap v) :=
  (h.src.ghost_eq v s).square (h.tgt.ghost_eq v s) <| by
    rw [← Wide.Hom.localMap_comp,← Wide.Hom.localMap_comp,h.res_ghost v hl hk]

end Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch
