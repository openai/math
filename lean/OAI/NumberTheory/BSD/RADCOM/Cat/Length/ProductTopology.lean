module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.HeckeWeil.AR.GapSum

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Cut
open OAI.NumberTheory.HeckeWeil.AR

/-!
# Continuity of rectangle product on the global cut lattice

Fiberwise gap identities imply Lipschitz bounds for external products by
decomposing cuts into fibers.
-/

variable {C : Sheet} [C.Length]

private theorem len_expand_aux (U : C.Cut) {s} (h : U.support ⊆ s) :
    len U = ∑ x ∈ s, len (U ⊓ x.full) :=
  (Length.charge C).eq_sum_subset h

private theorem gap_expand_aux (U V : C.Cut) :
    gap U V = ∑ x ∈ U.support, gap (U ⊓ x.full) (V ⊓ x.full) := by
  rw [gap_eq, len_expand_aux U (Finset.Subset.refl _),
      len_expand_aux (U ⊓ V) (support_mono (show U ⊓ V ≤ U from inf_le_left)),
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [gap_eq, inf_inf_inf_comm U x.full V, inf_idem]

private theorem lift_gap_mul (b : C.Cut → C.Cut → C.Cut)
    (hmono : ∀ ⦃U V W Z⦄, U ≤ V → W ≤ Z → b U W ≤ b V Z)
    (hL : ∀ s : Finset C.Ob, ∀ f W, b (s.sup f) W = s.sup (fun i => b (f i) W))
    (hR : ∀ s : Finset C.Ob, ∀ f U, b U (s.sup f) = s.sup (fun i => b U (f i)))
    (h : ∀ ⦃X Y : C.Ob⦄ ⦃U V W⦄, U ≤ X.full → V ≤ X.full → W ≤ Y.full →
      gap (b U W) (b V W) = gap U V * len W)
    (U V W) : gap (b U W) (b V W) ≤ gap U V * len W := by
  rw [gap_expand_aux U V, Finset.sum_mul]
  have eU := hL U.support (fun i => U ⊓ i.full) W
  rw [sup_inf_full_of_subset (Finset.Subset.refl _)] at eU
  rw [eU]
  refine (gap_sup_sum ..).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [len_expand_aux W (Finset.Subset.refl _), Finset.mul_sum]
  have eW := hR W.support (fun i => W ⊓ i.full) (U ⊓ x.full)
  rw [sup_inf_full_of_subset (Finset.Subset.refl _)] at eW
  rw [eW]
  refine (gap_sup_sum ..).trans (Finset.sum_le_sum fun y _ => ?_)
  have e := h (show U ⊓ x.full ≤ x.full from inf_le_right)
    (show V ⊓ x.full ≤ x.full from inf_le_right)
    (show W ⊓ y.full ≤ y.full from inf_le_right)
  exact le_trans (gap_anti_right _ (hmono inf_le_left inf_le_left)) e.le

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

public theorem gap_mul_right_le (U V W : C.Cut) :
    gap (U*W) (V*W) ≤ gap U V * len W :=
  lift_gap_mul (· * ·)
    (fun _ _ _ _ h g => mul_le_mul' h g)
    finset_sup_mul (fun s f U => mul_finset_sup U s f)
    (fun _ _ _ _ _ => gap_mul_right) ..

public theorem gap_mul_left_le (U V W : C.Cut) :
    gap (U*V) (U*W) ≤ len U * gap V W := by
  rw [mul_comm]
  exact lift_gap_mul (fun x y => y * x)
    (fun _ _ _ _ h g => mul_le_mul' g h)
    (fun s f U => mul_finset_sup U s f) finset_sup_mul
    (fun _ _ _ _ _ h g i => (gap_mul_left i h g).trans (mul_comm ..)) V W U

public theorem len_mul_le (U V : C.Cut) : len (U*V) ≤ len U * len V := by
  simpa [gap_eq] using gap_mul_right_le U ⊥ V

public theorem gap_mul_mul_le (U V W Z : C.Cut) :
    gap (U*V) (W*Z) ≤ gap U W * len V + len W * gap V Z :=
  (gap_triangle _ (W*V) _).trans (add_le_add (gap_mul_right_le ..) (gap_mul_left_le ..))

public theorem dist_mul_right_le (U V W : C.Cut) :
    dist (U*W) (V*W) ≤ dist U V * len W := by
  rw [dist_eq, d1_eq, dist_eq, d1_eq, add_mul]
  exact add_le_add (gap_mul_right_le ..) (gap_mul_right_le ..)

public theorem dist_mul_left_le (U V W : C.Cut) :
    dist (U*V) (U*W) ≤ len U * dist V W := by
  rw [dist_eq, d1_eq, dist_eq, d1_eq, mul_add]
  exact add_le_add (gap_mul_left_le ..) (gap_mul_left_le ..)

public theorem dist_mul_mul_le (U V W Z : C.Cut) :
    dist (U*V) (W*Z) ≤ dist U W * len V + len W * dist V Z :=
  (dist_triangle _ (W*V) _).trans (add_le_add (dist_mul_right_le ..) (dist_mul_left_le ..))

public instance : ContinuousMul C.Cut where
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun z => dist_mul_mul_le z.1 z.2 p.1 p.2) ?_
    have h : Continuous (fun z : C.Cut × C.Cut =>
        dist z.1 p.1 * len z.2 + len p.1 * dist z.2 p.2) :=
      ((continuous_fst.dist continuous_const).mul
        (len_lipschitz.continuous.comp continuous_snd)).add
        (continuous_const.mul (continuous_snd.dist continuous_const))
    simpa using h.tendsto p

end OAI.NumberTheory.BSD.RADCOM.Sheet.Cut
