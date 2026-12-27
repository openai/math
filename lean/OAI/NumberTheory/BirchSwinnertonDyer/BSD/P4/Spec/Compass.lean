module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI

/-!
# Choosing the compass
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open Common

/-- The Gaussian circle. -/
def compass : Compass menu where
  north := iQbar
  point := qbarComplex_iQbar
  circle := Primary.tate.gauss
  axis := ()
  unique x := by cases x; rfl
  act p g := by
    change Coeff.tate.gauss.act p g () () = _
    split
    · next hg =>
        rw [Coeff.gauss_act_mem _ _ hg, Coeff.tate_act_apply]
        rfl
    · next hg =>
        rw [Coeff.gauss_act_notMem _ _ hg, Matrix.neg_apply, Coeff.tate_act_apply]
        rfl
  entry S hs p hp := by
    apply (Entry.tate S p hp).gauss
    intro h
    have := hs p hp
    rw [h, Nat.cast_ofNat] at this
    exact this.not_ge ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
      (by unfold horizon; norm_num))

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
