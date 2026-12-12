module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Box
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberComponent

/-!
# Slack drop
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

namespace Family

namespace Layout

variable (F : Layout) {r : ℕ}

/-- Suppose V contains Y × Z, but this box is *not* a component over Y.
Work with a component U that strictly contains the box. Its projection
to the new coordinate enlarges Z within the fiber problem, so defect
strictly increases there. Compare via the chain

  Y × Z ⊆ U ⊆ V

using the gain inequalities first on the new coordinate, then on all
the previous coordinates. The fiber dimension inequality lets us
translate the amplitude gains into defect gains. -/
lemma drop (hs : F.T.Spec) {Y : Set (F.Ambient r)} {R Z : Set F.X}
    {V : Set (F.Ambient (r+1))}
    (hy : ZI Y) (hz : F.T.Opt R Z) (hv : ZI V) (hc : ZLC V) (hv' : V ⊆ F.room (r+1))
    (hb : F.box Y Z ⊆ V) (hr : V ∩ F.prev ⁻¹' Y ⊆ F.top ⁻¹' R)
    (hn : ¬ Comp (V ∩ F.prev ⁻¹' Y) (F.box Y Z)) :
    F.T.defectZ (F.box Y Z) - F.T.defectZ V <
      F.T.defectZ Y - F.T.defectZ (F.prev '' V) := by
  have ib := F.zi_box hy hz.irr
  obtain ⟨U,c,hU⟩ := ib.exists_comp (subset_inter hb inter_subset_left)
  have uv := c.subset.trans inter_subset_left
  have up := c.subset.trans inter_subset_right
  have w := c.zi.image F.morph_top

  have p : F.prev '' U = Y := by
    refine (image_subset_iff.mpr up).antisymm ?_
    rw [← F.prev_box (Y := Y) hz.nonempty]
    exact image_mono hU
  have s : Z ⊂ F.top '' U := by
    constructor
    · rw [← F.top_box (Z := Z) hy.nonempty]
      exact image_mono hU
    · intro e
      have eq := hU.antisymm (subset_inter up (image_subset_iff.mp e))
      exact hn (eq.symm ▸ c)
  have lt := hz.ltZ w (image_subset_iff.mpr (c.subset.trans hr)) s

  have g₁ := F.gain_top hs ib c.zi hU (uv.trans hv')
  rw [F.top_box hy.nonempty] at g₁
  have g₂ := F.gain_prev hs c.zi hv uv hv'
  rw [p] at g₂

  have d₁ : dimZ U ≤ dimZ Y + dimZ (F.top '' U) := by
    rw [← F.dim_box hy.nonempty w.nonempty]
    exact dimZ_mono (subset_inter up (image_subset_iff.mp subset_rfl))
  have d₂ := F.morph_prev.dimZ_comp_preimage hc hv c
  rw [p] at d₂

  unfold Tile.defectZ at lt ⊢
  rw [F.dim_box hy.nonempty hz.nonempty]
  omega
