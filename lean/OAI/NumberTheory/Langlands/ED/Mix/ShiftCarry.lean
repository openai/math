module

public import OAI.NumberTheory.Langlands.ED.Mix.Cylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
import OAI.NumberTheory.Langlands.ED.Mix.AmbientBobbin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFBasic


/-! # Twists are invisible on cylinder cuts -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R S T : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}
  {m : AddMap R S} {n : AddMap S T} {M : m.Mover F G} {N : n.Mover G H}


private theorem transport {X X' Y Y' : R.Bundle}
    (hx : X = X') (hy : Y = Y')
    {f : Mor X.obj Y.obj} {f' : Mor X'.obj Y'.obj} (h : HEq f f') :
    HEq (X.map Y f) (X'.map Y' f') := by
  cases hx
  cases hy
  cases h
  rfl

private theorem moves (X : R.Bundle) (P) :
    (M.seq N).gen X P = n.g.map (M.gen X P) ≫ₐ N.gen (m.bundle X) P := by
  unfold AddMap.Mover.gen
  erw [← n.bundle_map, ← Bundle.map_seq]
  exact eq_of_heq (transport (m.seq_bundle n _) (congrArg (fun A => A.tensor (H.bundle P))
    (m.seq_bundle n X)) .rfl)

theorem carry_seq (X : R.Bundle) (P) (a) :
    carry (M.seq N) X P a = carry N (m.bundle X) P (carry M X P a) := by
  unfold carry
  erw [moves, m.exactG.seq_sub, n.exactG.sub_push, Mor.seq_push]

variable (v : Place R) (c : ℝ)

private theorem cancel (X Y : R.Bundle) :
    ((X.tensor Y).shift v c).map ((X.shift v c).tensor Y) (tSwapRight ..).hom = aid _ := by
  unfold Bundle.shift
  rw [Bundle.map_from_reframe]
  rw [show (tSwapRight X.obj Y.obj (v.lineBundle c).obj).hom =
    (tSwapRight ..).hom ≫ₐ aid _ ⊗ₐ aid _ by simp]
  erw [Bundle.map_seq _ ((X.tensor (v.lineBundle c)).tensor Y), map_swap, Bundle.map_tensor,
    Bundle.map_to_reframe, Bundle.map_aid, Bundle.map_aid, Mor.aid_seq, tSwapRight_unit,
    IsoA.inv_hom]
  rfl

theorem carry_shift (X : R.Bundle) (P : W) (a) :
    carry (v.shiftMover c F) X P a = a := by
  have i : (v.shiftMover c F).gen X P = aid _ := by
    unfold AddMap.Mover.gen
    refine Eq.trans ?_ (cancel v c X (F.bundle P))
    exact eq_of_heq (transport (v.addShift_bundle c _) (congrArg
      (fun A => A.tensor (F.bundle P)) (v.addShift_bundle c X)) .rfl)
  erw [carry, i, Mor.aid_push, AF.id_sub]

end OAI.NumberTheory.Langlands.ED.Mix
