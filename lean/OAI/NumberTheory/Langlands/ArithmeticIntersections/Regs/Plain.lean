module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveRank
public import OAI.NumberTheory.Langlands.ClearRank
public import OAI.NumberTheory.Langlands.IsRankSub.RankSubspace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# All clear cuts as a passive alphabet rack

The canonical `Regs.plain` rack for a given register system,
with an exact `Mount` onto its image in the arithmetic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
open scoped Ac
open GaloisReciprocity Arith

variable {R : Arith} (r : Regs finiteKit.groupoid R) {A B : Alphabet}

private theorem d_le_iso (X Y : R.Bundle) (e : IsoA X.inB Y.inB) (x) :
    X.d x ≤ Y.d ((R.gen.map e.hom).push x) := by
  refine iSup₂_le ?_
  rintro u rfl
  have h := Y.deg_le_d_fiber ((R.obj.iso e).hom.push u)
  rw [R.deg_push_of_monic (R.obj.iso e).hom_monic, X.fiber_push Y] at h
  exact h

private theorem d_le_tensor (X : R.Bundle) (x : X.Cut) (A : Alphabet) :
    X.d x ≤ (X.tensor (r.tile A)).d (x.tensor ⊤) := by
  refine iSup₂_le ?_
  rintro u rfl
  have h := (X.tensor (r.tile A)).deg_le_d_fiber (u.tensor ⊤)
  rw [X.fiber_tensor, Bundle.fiber_top] at h
  refine le_trans ?_ h
  apply EReal.coe_le_coe_iff.mpr
  rw [Sb.tensor_top]
  refine le_trans ?_ (R.deg_range_of_monic
    ((R.exact_right (r.tile A).obj).map_monic u.incl_monic)).ge
  change _ ≤ R.deg (u.obj ⊗ₒ (r.tile A).obj)
  rw [R.deg_tensor_right, ← (r.tile A).rank_eq_rk, rank_tile,
    show R.deg (r.tile A).obj = 0 from (r.neutral A).deg]
  simp

theorem pass_clear (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) {x} (h : (r.tile A).Clear x) :
    (r.tile B).Clear (r.pass p x) := by
  apply ((r.neutral B).nonpos _).antisymm
  obtain ⟨D, f, rfl⟩ := p.exists_gate
  rw [pass_trans, pass_gate, pass_left]
  exact le_trans h.ge ((d_le_tensor r _ _ D).trans
    ((d_le_iso _ (r.tile (A.prod D)) (r.mulIso A D).toIsoA _).trans
      (d_le_iso _ _ (r.iso f).toIsoA _)))

variable [Coherent R]

/-- Canonical passive rack: all clear cuts in the arithmetic. -/
@[instance_reducible] def plain : Static where
  rank := 1
  rank_spec := Or.inr rfl
  Cut A := (r.neutral A).isRankSub_clear.Space
  rk_top A := r.rk_tile_top A
  push p x := ⟨r.pass p x.val, r.pass_clear p x.mem⟩
  push_refl x := IsRankSub.Space.ext (r.pass_refl x.val)
  push_trans p q x := IsRankSub.Space.ext (r.pass_trans p q x.val)
  rk_push p x := r.rk_pass p x.val
  push_top p := IsRankSub.Space.ext (r.pass_top p)
  push_bot p := IsRankSub.Space.ext (r.pass_bot p)
  push_inf p x y := IsRankSub.Space.ext (r.pass_inf p x.val y.val)
  push_sup p x y := IsRankSub.Space.ext (r.pass_sup p x.val y.val)
  rank_eq := rfl
  indep h x y := r.rk_pass_indep h x.val y.val

/-- The canonical representation in the arithmetic. -/
@[instance_reducible] def mount : Mount r.plain R where
  r := r
  trait x := x.val

theorem valid_mount : r.mount.Valid where
  top := rfl
  bot := rfl
  sup _ _ := rfl
  inf _ _ := rfl
  rk_trait _ := rfl
  clear x := x.mem
  push _ _ := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
