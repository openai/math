module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Motion
public import OAI.NumberTheory.Langlands.EN.Flips.Flip
public import OAI.NumberTheory.Langlands.EN.SwapDefs
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid.Consistency

/-!
# Splitting for states fixed by spare-axis partial flips

Replacement for the splitting argument in Paper 1. Once a consistent
family is fixed under almost all partial flips on register A, bisecting
at a spare axis turns this symmetry into a partial swap at half time.
The ambient partial swap splitting (`SwapSplit`) therefore applies at
every time. The resulting factors are themselves consistent, and
saturation now gives splitting among selected states. This verifies
the flip criterion; no quantitative splitting assertion needed.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Lab Filter EN

variable {K L : LabelKit} {R : Grid K L} {G : Geo L} {H : Geo K}
  {A B : Lab K}

namespace Selector

variable (S : Selector R G H)

public theorem axis_neBot : (cocountable : Filter Axis).NeBot := by
  have : Uncountable Axis := by
    rw [uncountable_iff_forall_not_surjective]
    intro f hf
    obtain ⟨n, h⟩ := hf (fun n => !(f n n))
    have h' : f n n = !(f n n) := congrFun h n
    cases he : f n n <;> simp [he] at h'
  constructor
  intro h
  have hn : ∅ ∈ (cocountable : Filter Axis) := by rw [h]; trivial
  rw [mem_cocountable, Set.compl_empty] at hn
  exact Set.not_countable_univ hn

variable (R) in
private theorem conjugate (i : Axis) (t : Time) (A B : Lab K) :
    let m := (R.part t.half).mul A B
    let e := (m.prod m).trans (R.combine (.half i t) (A.prod B))
    e.trans (R.flipLeft i t A B) = (swapFirst ..).trans e := by
  apply Gate.ext
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Gate.trans_apply, Gate.prod_apply]
  erw [R.combine_pair, R.combine_pair, R.flipLeft_mul i t, R.flip_spec]

private theorem at_half (hs : SwapSplit G) (i : Axis) (t : Time)
    (x : State H (A.prod B))
    (h : (S.motion i).left x = x)
    (ht : push (R.combine (.half i t) (A.prod B))
      (S.rep t.half x ⊗ₑ S.rep t.half x) = S.rep t x) :
    ∃ a b, S.rep t.half x = push ((R.part t.half).mul A B) (a ⊗ₑ b) := by
  let m := (R.part t.half).mul A B
  let e := (m.prod m).trans (R.combine (.half i t) (A.prod B))
  obtain ⟨y, hy⟩ := push_surjective m (S.rep t.half x)
  have he : push e (y ⊗ₑ y) = S.rep t x := by
    rw [push_trans, push_prod, hy]
    exact ht
  have hsw : push (swapFirst ..) (y ⊗ₑ y) = y ⊗ₑ y := by
    apply push_injective e
    erw [← push_trans, ← conjugate R i t A B, push_trans,
      he, ← S.rep_left, h]
  obtain ⟨a, b, rfl⟩ := hs y hsw
  exact ⟨a, b, hy.symm⟩

private theorem rep_split (hs : SwapSplit G)
    (x : State H (A.prod B))
    (h : ∀ᶠ i in cocountable, (S.motion i).left x = x) :
    ∀ t, ∃ a b, S.rep t x = push ((R.part t).mul A B) (a ⊗ₑ b) := by
  have := axis_neBot
  obtain ⟨i, hi, hhalf⟩ := (h.and (Slice.tests_half (S.consistent x))).exists
  have surj : Function.Surjective Time.half :=
    fun t => ⟨⟨t.val * 2, mul_pos t.property (by norm_num)⟩,
      Subtype.ext (mul_div_cancel_right₀ _ (by norm_num))⟩
  intro t
  obtain ⟨t, rfl⟩ := surj t
  exact S.at_half hs i t x hi (hhalf t)

private theorem split_of_fixed (hs : SwapSplit G)
    (x : State H (A.prod B))
    (h : ∀ᶠ i in cocountable, (S.motion i).left x = x) :
    IsSplit x := by
  choose f g e using S.rep_split hs x h
  have hr : R.Consistent f ∧ R.Consistent g := by
    rw [← R.consistent_tens_iff, ← show (fun t => S.rep t x) = _ from funext e]
    exact S.consistent x
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := S.extract x f g hr.1 hr.2 e
  refine ⟨a, b, S.injective ⟨1, one_pos⟩ ?_⟩
  rw [e, S.rep_tens, ha, hb]

/-- The spare-axis motions form a flip family, assuming the ambient
geometry has partial swap splitting. -/
public theorem flips (hs : SwapSplit G) : Flips cocountable S.motion where
  lawful := S.lawful
  compatible := S.compatible
  involution := S.motion_sq
  commute := S.motion_comm
  dense _ x := subset_closure (S.eventually_whole x)
  split := S.split_of_fixed hs

end Selector
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
