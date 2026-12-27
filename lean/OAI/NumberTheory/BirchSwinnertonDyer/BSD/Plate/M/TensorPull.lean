module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Symmetry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCupAssoc

/-!
# Betti tensor formula in M
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

variable {X Y Z U : Obj} {a i j : ℤ}

lemma pull_braid {x y} (hx : X.BQ.Deg i x) (hy : Y.BQ.Deg j y) :
    (braid Y X).pull (X.bqCross Y x y) = tw (i*j) (Y.bqCross X y x) := by
  rw [braid,pull_m]
  exact Dia.cupAlong_comm_deg _ _ _ _ hx hy

lemma Deg.pull_wl {f : M Y Z} (hf : f.Par a) (X) (x y) :
    (X ◁ᵐ f).pull (X.bqCross Z x y) =
      X.bqCross Y (X.BQ.par a x) (f.pull y) := by
  induction hf using Deg.induction with
  | zero => simp
  | add _ _ _ _ h k => simp [h,k]
  | pure b c f hf ha =>
    induction x using DG.induction with
    | add _ _ h k => simp [h,k]
    | deg i x hx =>
      induction y using DG.induction with
      | add _ _ h k => simp [h,k]
      | deg j y hy =>
        rw [wl_eq,pull_comp,pull_comp,pull_braid hx hy,map_tw,pull_wr,map_tw,
            pull_braid (hf.pull_deg hy) hx]
        rw [add_mul,tw_add_apply,mul_comm j,tw_tw,hx.par, ← sg_act, sg_mul_congr ha rfl, sg_act]
        simp

lemma Deg.pull_tensor {g : M Y Z} (hg : g.Par a) (f : M X U) (x y) :
    (f ⊠ᵐ g).pull (U.bqCross Z x y) =
      X.bqCross Y (f.pull (U.BQ.par a x)) (g.pull y) := by
  rw [M.tensor,pull_comp,hg.pull_wl,pull_wr]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
