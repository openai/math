module

public import OAI.NumberTheory.HeckeWeil.AR.ConeCost
public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Submodular cone costs

For a submodular cone cost affine with fixed slope under shifts,
sorting with an anchor retains sum of costs: by cone addition.
This applies to negative-pairing costs too, so the slack
in HN support splits as well. In particular calibration (zero slack)
survives clipping.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

section
variable {X : Type*} [Lattice X] {f g : X → WithTop ℝ}

lemma Submod.add (hf : Submod f) (hg : Submod g) : Submod (fun x => f x + g x) := by
  intro x y
  rw [add_add_add_comm, add_add_add_comm (f x)]
  exact add_le_add (hf ..) (hg ..)

lemma Submod.mul (hf : Submod f) {c : ℝ} (hc : 0 ≤ c) : Submod (fun x => ↑c * f x) := by
  intro x y
  rw [← WT.mul_add, ← WT.mul_add]
  exact WT.mul_le hc (hf x y)

lemma submod_coe {f : X → ℝ} :
    Submod (fun x => ↑(f x)) ↔ ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y := by
  simp only [Submod, ← WithTop.coe_add, WithTop.coe_le_coe]

end

section
variable {X : Type*} [WBTCone X]

lemma submod_neg_pair (p : X) : Submod (fun x => ↑(-pair x p : ℝ)) :=
  submod_coe.mpr (fun x y => by linarith [pair_supermod x y p])

/-- A submodularity-type condition implies the HN optimizers are ordered. -/
lemma ConeCost.hn_le {f g : X → WithTop ℝ} (hf : ConeCost f) (hg : ConeCost g)
    (h : ∀ x y, f (x ⊓ y) + g (x ⊔ y) ≤ f x + g y) :
    hn f ≤ hn g := by
  have w := (add_le_add (hf.support _) (hg.support _)).trans (h (hn f) (hn g))
  rw [hf.value, hg.value, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at w
  apply inf_eq_left.mp
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  linarith [size_sq_sort (hn f) (hn g), dist_sq_eq (hn f ⊓ hn g) (hn f),
    dist_sq_eq (hn f ⊔ hn g) (hn g), sq_nonneg (dist (hn f ⊔ hn g) (hn g))]

end

variable {X : Type*} [BTCone X] {f g : X → WithTop ℝ}

lemma btCost_neg_pair (p : X) : BTCost (fun x => ↑(-pair x p : ℝ)) :=
  ⟨neg_pair_cost p, submod_neg_pair p, -len p, fun x t => by
    rw [pair_shift_left, mul_neg, neg_add, WithTop.coe_add]⟩

namespace BTCost
variable (hf : BTCost f)
include hf

lemma add (hg : BTCost g) : BTCost (fun x => f x + g x) := by
  refine ⟨hf.toConeCost.add hg.toConeCost, hf.submod.add hg.submod, ?_⟩
  obtain ⟨a, ha⟩ := hf.shift
  obtain ⟨b, hb⟩ := hg.shift
  exact ⟨a + b, fun x t => by rw [ha, hb, mul_add, WithTop.coe_add, add_add_add_comm]⟩

lemma mul {c : ℝ} (hc : 0 ≤ c) : BTCost (fun x => ↑c * f x) := by
  refine ⟨hf.toConeCost.mul hc, hf.submod.mul hc, ?_⟩
  obtain ⟨a, ha⟩ := hf.shift
  exact ⟨c * a, fun x t => by rw [ha, WT.mul_add, mul_left_comm t, WithTop.coe_mul c]⟩

lemma shift_value (x : X) (t : ℝ) :
    f (AR.shift x t) = f x + ↑(-(t * len (hn f)) : ℝ) := by
  obtain ⟨a, ha⟩ := hf.shift
  have h (t) : f (anchor t) = ↑(t * a : ℝ) := by rw [anchor, ha, hf.zero, zero_add]
  rw [ha, hf.toConeCost.len_hn h, mul_neg, neg_neg]

lemma anchor_value (t : ℝ) : f (anchor t) = ↑(-(t * len (hn f)) : ℝ) := by
  rw [anchor, hf.shift_value, hf.zero, zero_add]

lemma split (x : X) (t : ℝ) :
    f (x ⊓ anchor t) + f (x ⊔ anchor t) = f x + f (anchor t) := by
  apply (hf.submod ..).antisymm
  have h := hf.cadd (x ⊓ anchor t) (x ⊔ anchor t)
  rw [cadd_sort, cadd_anchor, hf.shift_value, ← hf.anchor_value] at h
  exact h

end BTCost

lemma pair_split (x : X) (t : ℝ) (p : X) :
    pair (x ⊓ anchor t) p + pair (x ⊔ anchor t) p = pair x p + pair (anchor t) p := by
  have h := (btCost_neg_pair p).split x t
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at h
  linarith

namespace BTCost

/-- Equality in support. -/
def Calibrated (f : X → WithTop ℝ) (x : X) : Prop :=
  f x = ↑(-pair x (hn f) : ℝ)

variable (hf : BTCost f)
include hf

lemma calibrated_hn : Calibrated f (hn f) := by
  rw [Calibrated, hf.value, pair_self]

lemma calibrated_anchor (t : ℝ) : Calibrated f (anchor t) := by
  rw [Calibrated, hf.anchor_value, pair_comm, pair_anchor]

lemma calibrated_shift {x} (hx : Calibrated f x) (t : ℝ) : Calibrated f (AR.shift x t) := by
  rw [Calibrated, hf.shift_value, hx, pair_shift_left, neg_add, WithTop.coe_add]

lemma calibrated_dil {x} (hx : Calibrated f x) (t : ℝ) : Calibrated f (dil t x) := by
  rcases le_total 0 t with ht | ht
  · rw [Calibrated, hf.homog ht, hx, pair_dil_left ht, ← mul_neg, WithTop.coe_mul]
  · rw [Calibrated, dil_nonpos ht, pair_zero_left, hf.zero, neg_zero, WithTop.coe_zero]

lemma calibrated_split {x} (hx : Calibrated f x) (t : ℝ) :
    Calibrated f (x ⊓ anchor t) ∧ Calibrated f (x ⊔ anchor t) := by
  have h := hf.split x t
  rw [hx, hf.calibrated_anchor t, ← WithTop.coe_add, ← neg_add, ← pair_split,
    neg_add, WithTop.coe_add] at h
  constructor
  · exact le_antisymm ((WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp
      ((add_le_add le_rfl (hf.support _)).trans_eq h)) (hf.support _)
  · exact le_antisymm ((WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp
      ((add_le_add (hf.support _) le_rfl).trans_eq h)) (hf.support _)

lemma calibrated_clip {x} (hx : Calibrated f x) (a b : ℝ) :
    Calibrated f (clip x a b) :=
  (hf.calibrated_split (hf.calibrated_split hx b).1 a).2

lemma isClosed_calibrated : IsClosed {x | Calibrated f x} := by
  have h (x : X) : Calibrated f x ↔ f x ≤ ↑(-pair x (hn f) : ℝ) :=
    ⟨le_of_eq, fun hx => hx.antisymm (hf.support _)⟩
  simp_rw [h]
  exact hf.lsc.isClosed_epigraph.preimage (continuous_id.prodMk
    (WithTop.continuous_coe.comp (continuous_id.pair continuous_const).neg))

end BTCost

end OAI.NumberTheory.HeckeWeil.AR
