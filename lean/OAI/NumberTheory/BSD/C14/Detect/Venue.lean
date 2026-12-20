module

public import OAI.NumberTheory.BSD.C14.Detect.Quote
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
import OAI.NumberTheory.BSD.C14.Cost.Sector
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor

/-!
# Sector pricing supplies the interpolation venue
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] [A.Ambient] [AC.BarePlace.EvalGap]
  {ι : Type} [Fintype ι] {v : A.Place} {t : ℝ} {Z Y D : A.Bundle}

public theorem venue (b : Blocks Z.DCut ι) (hv : v.n = 1) (ht : 0 < t)
    (hb : (⨆ i, v.dspec t Z (b.block i)) = ⊤)
    (pz : 0 < Z.rank) (zn : Z.Neutral)
    (py : 0 < Y.rank) (yn : Y.Neutral)
    (pd : 0 < D.rank) (dn : D.Neutral) :
    Nonempty (Venue v t Z Y D b.block) := by
  let B := Y ⊗ᵦ D
  have pb : 0 < B.rank := by rw [Y.rank_tens]; exact mul_pos py pd
  have bn := yn.tens dn
  let P (x : ι → B.DCut) (r : ℝ) : Prop :=
    (∀ i, B.DGood (x i)) ∧ sectorPrice v t Z B b x ≤ r
  have nn {x : ι → B.DCut} (g : ∀ i, B.DGood (x i)) :
      0 ≤ sectorPrice v t Z B b x :=
    (liftPrice_nonneg v ht.le (zn.tens bn) _).trans (liftPrice_le_sectorPrice v Z B b ht.le bn g)
  have const {x K} (g : B.DGood x) (h : B.fee x ≤ K * B.rank) :
      P (fun _ => x) (4*K/t) :=
    ⟨fun _ => g, sectorPrice_const_le v Z B b hv ht pz pb zn g h⟩
  have free {x} (g : B.DGood x) (h : B.fee x = 0) : P (fun _ => x) 0 := by
    simpa only [mul_zero, zero_div] using const (K := 0) g (by rw [zero_mul, h])
  have sort {x r y s} (h : P x r) (k : P y s) :
      P (x ⊓ y) (r+s) ∧ P (x ⊔ y) (r+s) := by
    have m := (sectorPrice_submod v Z B b hv ht hb h.1 k.1).trans (add_le_add h.2 k.2)
    have i : ∀ z, B.DGood ((x ⊓ y) z) := fun z => (h.1 z).inf (k.1 z)
    have j : ∀ z, B.DGood ((x ⊔ y) z) := fun z => (h.1 z).sup (k.1 z)
    exact ⟨⟨i, (le_add_of_nonneg_right (nn j)).trans m⟩,
      ⟨j, (le_add_of_nonneg_left (nn i)).trans m⟩⟩
  refine ⟨{
    P := P
    mono h l := ⟨h.1, h.2.trans l⟩
    bot := free B.dgood_bot B.fee_bot
    top := free B.dgood_top (B.fee_top.trans bn.mass_zero)
    meet h k := (sort h k).1
    join h k := (sort h k).2
    out h := (liftPrice_le_sectorPrice v Z B b ht.le bn h.1).trans h.2
    seed hp h := ⟨fun i => (h i).1,
      (sectorPrice_le v Z B b ht pz pb (fun i => (h i).2)).trans (add_le_add hp le_rfl)⟩
    left g h := const (g.tens D.dgood_top) ?_
    right g h := const (Y.dgood_top.tens g) ?_
    length := ?_
  }⟩
  · rw [Y.fee_tens_top D g, dn.mass_zero, mul_zero, add_zero, Y.rank_tens, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h pd.le
  · rw [Y.fee_top_tens D g, yn.mass_zero, zero_mul, zero_add, Y.rank_tens, mul_left_comm _ Y.rank]
    exact mul_le_mul_of_nonneg_left h py.le
  · intro x l hl
    change _ ≤ len (Z.dmix B b x)
    rw [Z.len_dmix, ← show ∑ i, len (b.block i) = Z.rank from b.mass.trans DCut.len_top,
      Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (DCut.len_nonneg _)

end OAI.NumberTheory.BSD.C14.Detect
