module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree

/-!
# Tilting by cut intersections

Add a finite sum of intersection lengths (nonnegative weights). This is
enough for flags (together with the price parameter on slope calls).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

/-- Finite list of weighted targets. -/
abbrev Tilt (X : Type*) := List (X × ℝ≥0)

namespace Tilt

def via {X Y : Type*} (p : Tilt X) (f : X → Y) : Tilt Y :=
  p.map fun i ↦ (f i.1, i.2)

def weight {X : Type*} (p : Tilt X) : ℝ :=
  (p.map fun i ↦ (i.2 : ℝ)).sum

def score (p : Tilt X) (x : X) :=
  (p.map fun i ↦ (i.2 : ℝ) * size (x ⊓ i.1)).sum


section
variable {E F G : Type*} (p q : Tilt E) (i : E × ℝ≥0) (f : E → F) (g : F → G)

@[simp] theorem via_id : p.via id = p := by simp [via]
@[simp] theorem via_nil : via [] f = [] := rfl
@[simp] theorem via_cons : via (i::p) f = (f i.1,i.2) :: p.via f := rfl
@[simp] theorem via_append : via (p ++ q) f = p.via f ++ q.via f := by simp [via]
theorem via_via : (p.via f).via g = p.via (g ∘ f) := by simp [via,Function.comp_def]

@[simp] theorem weight_nil : weight ([] : Tilt E) = 0 := rfl
@[simp] theorem weight_cons : weight (i::p) = i.2 + p.weight := by simp [weight]
@[simp] theorem weight_append : weight (p ++ q) = p.weight + q.weight := by simp [weight]
@[simp] theorem weight_via : (p.via f).weight = p.weight := by simp [weight,via,Function.comp_def]
theorem weight_nonneg : 0 ≤ p.weight := by
  induction p with
  | nil => simp
  | cons i p ih => exact (weight_cons p i).symm ▸ add_nonneg i.2.coe_nonneg ih

end

variable (p q : Tilt X) (x y : X) (i : X × ℝ≥0)

@[simp] theorem score_nil : score [] x = 0 := rfl
@[simp] theorem score_cons : score (i::p) x = i.2 * size (x ⊓ i.1) + p.score x := by simp [score]
@[simp] theorem score_append : score (p ++ q) x = p.score x + q.score x := by simp [score]
@[simp] theorem score_bot : p.score ⊥ = 0 := by induction p <;> simp_all

theorem score_sub_le : p.score x - p.score y ≤ p.weight * dirDist x y := by
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [score_cons, score_cons, weight_cons]
    have : size (x ⊓ i.1) - size (y ⊓ i.1) ≤ dirDist x y :=
      (size_sub_le_dirDist ..).trans (dirDist_inf_right_le ..)
    linarith only [ih, mul_le_mul_of_nonneg_left this i.2.coe_nonneg]

theorem score_mono : Monotone p.score := by
  intro x y h
  simpa [dirDist_eq_zero.mpr h] using p.score_sub_le x y

theorem score_nonneg : 0 ≤ p.score x := p.score_bot ▸ p.score_mono bot_le

theorem score_continuous : Continuous p.score := by
  induction p with
  | nil => exact continuous_const
  | cons i p ih =>
    simp only [show score (i::p) = _ from funext fun x ↦ score_cons p x i]
    exact ((continuous_size.comp (LengthLattice.lip_inf_right _).continuous).const_mul _).add ih

theorem supermodular : p.score x + p.score y ≤ p.score (x ⊓ y) + p.score (x ⊔ y) := by
  induction p with
  | nil => simp
  | cons i p ih =>
    simp only [score_cons]
    rw [add_add_add_comm, ← mul_add, add_add_add_comm _ (score _ (x ⊓ y)), ← mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ i.2.coe_nonneg) ih
    rw [← size_inf_add_size_sup]
    exact add_le_add (size_mono (le_inf (inf_le_inf inf_le_left inf_le_left)
      (inf_le_of_left_le inf_le_right))) (size_mono <| sup_le
        (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl))

end Tilt

namespace Degree

variable (D : Degree X) (p q : Tilt X)

/-- Add tilt. -/
def tilt : Degree X :=
  D.adjust id continuous_id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) D.rat_top
    p.score p.score_continuous ⟨_, fun _ ↦ p.score_mono le_top⟩ p.supermodular (by simp)

theorem tilt_apply (x : X) : D.tilt p x = D x + p.score x := rfl

@[simp] theorem tilt_rat (x : X) : (D.tilt p).Rat x ↔ D.Rat x := by
  rw [Rat, tilt_apply, WithBot.add_ne_bot, and_iff_left WithBot.coe_ne_bot]
  rfl

variable {D} in
theorem Rat.tilt {x : X} (hx : D.Rat x) : (D.tilt p).Rat x :=
  (D.tilt_rat p _).mpr hx

theorem tilt_val {x : X} (hx : D.Rat x) : (D.tilt p).val x = D.val x + p.score x := by
  rw [← WithBot.coe_eq_coe, (hx.tilt p).coe, tilt_apply, WithBot.coe_add, hx.coe]

@[simp] theorem tilt_nil : D.tilt [] = D := by ext; simp [tilt_apply]

theorem tilt_tilt : (D.tilt p).tilt q = D.tilt (p ++ q) := by
  ext
  rw [tilt_apply, tilt_apply, tilt_apply, Tilt.score_append, WithBot.coe_add, add_assoc]

end Degree
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
