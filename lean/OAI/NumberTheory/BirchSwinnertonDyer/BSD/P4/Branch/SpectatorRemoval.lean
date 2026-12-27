module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.SpectatorRibbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RemovalImpl

/-!
# Branch removal with plain spectators

Geometry and exterior product formula.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Branch
open Ribbon P2

variable {C : Context} {X X' Y Y' : Ribbon} {D D' : C.R.Rect}
  {b : Branch} {s : Set ℝ}

namespace Fits

theorem more (r : b.Fits X X') (h : More C X D Y) (h' : More C X' D Y') :
    b.Fits Y Y' where
  toCover := by rw [h.star,h'.star]; exact r.toCover
  valid := r.valid
  width := by rw [h.width_leaf r.leaf_mem]; exact r.width
  coeff := h.coeff.trans (r.coeff.trans h'.coeff.symm)
  base_away i hi := by rw [h.base,h'.base,r.base_away i hi]
  base_le := h.base_le h' r.base le_rfl _

theorem moreMatch (r : b.Fits X X') (h : More C X D Y) (h' : More C X' D Y') :
    b.MatchLeaf Y Y' X X' where
  x := h.of_mem (.inl r.toCover.leaf_X.1)
  y := by simp [h'.base,h.d_off (.inl r.toCover.leaf_X.1)]

theorem moreFee (r : b.Fits X X') (h : More C X D Y) (h' : More C X' D Y') :
    b.fee Y Y' = b.fee X X' :=
  (r.moreMatch h h').fee h'.root (by rw [h'.star]; simp)

theorem crop (r : b.Fits Y Y') (C : Context) (hs : b.leaf ∈ s) :
    b.Fits (Y.crop C s) (Y'.crop C s) := by
  refine r.rebase _ _ (fun i hi => ?_) (base_crop_mem _ _ hs) (base_crop_mem _ _ hs)
  by_cases e : i ∈ s <;> simp [e,r.base_away i hi]

theorem fringe (r : b.Fits Y Y') (hy : Y.Valid C) (hy' : Y'.Valid C) (hs : b.leaf ∈ s) :
    Y.fringe C s = Y'.fringe C s :=
  fringe_eq hy hy' (fun i hi => r.base_away i (ne_of_mem_of_not_mem hs hi).symm)

/-- Exterior formula for removing a branch. -/
theorem moves (r : b.Fits X X') (h : More C X D Y) (h' : More C X' D Y') :
    h.Moves h' (𝟙 _) (Ribbon.remove C X X' b) (Ribbon.remove C Y Y' b) := by
  exact r.moves_impl h h' (r.more h h') (r.moreMatch h h')

theorem moves_eq (r : b.Fits X X') (h : More C X D Y) (h' : More C X' D' Y') (e : D = D') :
    h.Moves h' (Box.inc C.specs e.le) (Ribbon.remove C X X' b) (Ribbon.remove C Y Y' b) := by
  subst D'
  rw [Box.inc_id]
  exact r.moves h h'

theorem moves_crop (r : b.Fits Y Y') (hy : Y.Valid C) (hy' : Y'.Valid C)
    (hs : (Y.star.face : Set ℝ) ⊆ s) (hs' : (Y'.star.face : Set ℝ) ⊆ s) :
    (hy.more hs).Moves (hy'.more hs') (Box.inc C.specs (fringe_le hy hy' r.base s))
      (Ribbon.remove C _ _ b) (Ribbon.remove C _ _ b) := by
  have hl := hs r.toCover.leaf_X.1
  exact (r.crop C hl).moves_eq _ _ (r.fringe hy hy' hl)

end Fits

namespace Applies

theorem more (r : b.Applies X X') (h : More C X D Y) (h' : More C X' D Y') :
    b.Applies Y Y' :=
  (r.fits.more h h').applies (by rw [h.base,h'.base,r.base])

theorem crop (r : b.Applies Y Y') (C : Context) (hs : b.leaf ∈ s) :
    b.Applies (Y.crop C s) (Y'.crop C s) :=
  (r.fits.crop C hs).applies (by simp [hs,r.base])

end Applies
end BSD.P4.Branch

end OAI.NumberTheory.BirchSwinnertonDyer
