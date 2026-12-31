module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-!
# Triangularity

Proof variant of price:pairs:triangular. We prove a stronger statement,
the two-sided rank-nullity bound, still for arbitrary thermal rank axioms,
using a bootstrap on the worst multiplicative constant. As in manuscript we
extract diagonal blocks of tensor powers; tensor square already suffices.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Rank
open scoped Ac NNReal

variable {C : Ac} [Tensor C]
variable {X Y Z W : C}

private theorem zero_left (f : Mor X Y) : (0 : Mor Z W) ⊗ₐ f = 0 := by
  have := add_tMap (0 : Mor Z W) 0 f
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

private theorem zero_right (f : Mor X Y) : f ⊗ₐ (0 : Mor Z W) = 0 := by
  have := tMap_add f (0 : Mor Z W) 0
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

private def Bound (r : Rank C) (b : ℝ≥0) : Prop :=
  ∀ ⦃X Y Z W : C⦄ (j : Mor X Y) (f : Mor Y Z) (p : Mor Z W),
    j ≫ₐ f ≫ₐ p = 0 → r.val (j ≫ₐ f) + r.val (f ≫ₐ p) ≤ b * r.val f

private theorem Bound.gain {r : Rank C} {b} (h : Bound r b)
    (j : Mor X Y) (f : Mor Y Z) (p : Mor Z W) (hp : j ≫ₐ f ≫ₐ p = 0) :
    let x := r.val (j ≫ₐ f)
    let y := r.val (f ≫ₐ p)
    b * x ^ 2 + (x*y + y*x + y ^ 2) ≤ b * (b * r.val f ^ 2) := by
  let q := bip.lift (Z ◁ₐ p) (p ▷ₐ Z)
  let m := f ⊗ₐ f ≫ₐ q
  have h₁ := h (j ⊗ₐ j) (f ⊗ₐ f) q (by
    apply bip.ext_in <;>
      simp only [q, Mor.seq_assoc, bip.lift_fst, bip.lift_snd, ← tMap_seq, hp,
        zero_left, zero_right, Mor.zero_seq])
  let i := bip.desc (j ▷ₐ Y) (Y ◁ₐ j)
  let s : Mor (bip (Z ⊗ₒ W) (W ⊗ₒ Z)) _ := bip.fst ≫ₐ p ▷ₐ W
  have last : m ≫ₐ s = (f ≫ₐ p) ⊗ₐ (f ≫ₐ p) := by
    simp only [m, s, q, Mor.seq_assoc, bip.lift_fst_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq]
  have h₂ := h i m s (by
    rw [last]
    apply bip.ext_out <;>
      simp only [i, bip.inl_desc_seq, bip.inr_desc_seq, ← tMap_seq, hp, zero_left,
        zero_right, Mor.seq_zero])
  have first : i ≫ₐ m = bip.map ((j ≫ₐ f) ⊗ₐ (f ≫ₐ p)) ((f ≫ₐ p) ⊗ₐ (j ≫ₐ f)) := by
    apply bip.ext_out <;> apply bip.ext_in <;>
      simp [i, m, q, ← tMap_seq, hp, zero_left, zero_right]
  rw [first, last, r.block, r.mul, r.mul, r.mul] at h₂
  rw [← tMap_seq, r.mul, r.mul] at h₁
  dsimp only
  rw [pow_two, pow_two, pow_two]
  exact le_trans (add_le_add le_rfl h₂)
    (by rw [← mul_add]; exact mul_le_mul_right h₁ b)

private def tests (r : Rank C) : Set (ℝ≥0 × ℝ≥0) :=
  {z | ∃ (X Y Z W : C) (j : Mor X Y) (f : Mor Y Z) (p : Mor Z W) (t : ℝ≥0),
    j ≫ₐ f ≫ₐ p = 0 ∧ t * r.val f ≤ 1 ∧
    z = (t * r.val (j ≫ₐ f), t * r.val (f ≫ₐ p))}

private theorem bound (r : Rank C) : Bound r 1 := by
  have h : tests r ⊆ Set.Icc (0,0) (1,1) := by
    rintro _ ⟨_,_,_,_, j,f,p,t, _, ht, rfl⟩
    exact ⟨⟨zero_le, zero_le⟩,
      le_trans (mul_le_mul_right (r.seq_right j f) _) ht,
      le_trans (mul_le_mul_right (r.seq_left f p) _) ht⟩
  have ne : (tests r).Nonempty := by
    refine ⟨_, 0,0,0,0,0,0,0,0, ?_, ?_, rfl⟩
    · rw [Mor.zero_seq]
    · rw [zero_mul]; exact zero_le
  obtain ⟨⟨x,y⟩, hz, max⟩ :=
    (isCompact_Icc.closure_of_subset h).exists_isMaxOn ne.closure
      (continuous_fst.add continuous_snd).continuousOn
  let b := x+y
  have hb : Bound r b := by
    intro _ _ _ _ j f p hp
    by_cases hr : r.val f = 0
    · rw [hr, mul_zero, ← add_zero (0 : ℝ≥0)]
      exact add_le_add ((r.seq_right _ _).trans_eq hr) ((r.seq_left _ _).trans_eq hr)
    · let t := (r.val f)⁻¹
      have a : t * r.val (j ≫ₐ f) + t * r.val (f ≫ₐ p) ≤ b :=
        max (subset_closure ⟨_,_,_,_,j,f,p,t,hp,(inv_mul_cancel₀ hr).le,rfl⟩)
      rw [← mul_add] at a
      rw [mul_comm]
      exact (inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hr)).mp a
  have improved : closure (tests r) ⊆
      {z | b * z.1 ^ 2 + (z.1*z.2 + z.2*z.1 + z.2 ^ 2) ≤ b * b} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    rintro _ ⟨_,_,_,_, j,f,p,t,hp,ht,rfl⟩
    simp only [Set.mem_ofPred]
    calc
      _ = t ^ 2 * (b * r.val (j ≫ₐ f) ^ 2 +
          (r.val (j ≫ₐ f)*r.val (f ≫ₐ p) +
           r.val (f ≫ₐ p)*r.val (j ≫ₐ f) + r.val (f ≫ₐ p) ^ 2)) := by ring
      _ ≤ t ^ 2 * (b * (b * r.val f ^ 2)) :=
        mul_le_mul_right (hb.gain j f p hp) _
      _ = (t * r.val f) ^ 2 * (b * b) := by ring
      _ ≤ 1 * (b * b) := mul_le_mul_left (pow_le_one₀ zero_le ht) _
      _ = _ := one_mul _
  have bx : b * x ^ 2 ≤ 1 * x ^ 2 := by
    apply le_of_add_le_add_right
    exact (improved hz).trans_eq (by dsimp [b]; ring)
  have lt : b ≤ 1 := by
    by_cases hx : x = 0
    · dsimp only [b]
      rw [hx, zero_add]
      exact (closure_minimal h isClosed_Icc hz).2.2
    exact le_of_mul_le_mul_right bx (pow_pos (pos_iff_ne_zero.mpr hx) _)
  intro _ _ _ _ j f p hp
  exact le_trans (hb j f p hp) (mul_le_mul_left lt _)

/-- A rank-nullity inequality. -/
public theorem split_le (r : Rank C) (j : Mor X Y) (f : Mor Y Z) (p : Mor Z W)
    (h : j ≫ₐ f ≫ₐ p = 0) :
    r.val (j ≫ₐ f) + r.val (f ≫ₐ p) ≤ r.val f :=
  (bound r j f p h).trans_eq (one_mul _)

/-- Sylvester triangular inequality. -/
public theorem triangular (r : Rank C) (f : Mor (bip X Y) (bip Z W))
    (h : bip.inl ≫ₐ f ≫ₐ bip.snd = 0) :
    r.val (bip.inl ≫ₐ f ≫ₐ bip.fst) + r.val (bip.inr ≫ₐ f ≫ₐ bip.snd) ≤ r.val f := by
  rw [← Mor.seq_assoc]
  exact le_trans (add_le_add (r.seq_left _ _) (r.seq_right _ _)) (r.split_le _ _ _ h)

end OAI.NumberTheory.Langlands.BlochKato.Price.Rank
