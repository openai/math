module

public import OAI.NumberTheory.HeckeWeil.AR.Busemann
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Charges for solar maps

Charge pairs a source direction and a target point via the Busemann
pairing with the corresponding ray in target. In particular, concavity
in target point, homogeneity in source direction, Lipschitz four-point
bound, and a lower bound at solar images by the source pairing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)

namespace IsSolar
include hR

lemma speed (x : X) : AR.size (hR.dir x 1) = AR.size x := by
  rw [hR.dir_one, hR.size]

lemma tendsto_pair (x : X) (z : Y) :
    Tendsto (fun t : ℝ => pair (R (dil t x)) z / t) atTop (𝓝 (charge R x z)) :=
  tendsto_pair_apply (hR.dir x) z

lemma pair_le_charge (x y : X) : pair x y ≤ charge R x (R y) := by
  apply ge_of_tendsto (hR.tendsto_pair ..)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [le_div_iff₀ ht, mul_comm, ← pair_dil_left ht.le]
  exact hR.le_pair ..

lemma charge_le_pair (x : X) (z : Y) : charge R x z ≤ pair (R x) z := by
  simpa [hR.rayPair_dir] using (rayPair_sandwich (hR.dir x) z zero_le_one).1

lemma charge_self (x : X) : charge R x (R x) = AR.size x ^ 2 := by
  simpa [hR.rayPair_dir, hR.size] using rayPair_self (hR.dir x) zero_le_one

lemma abs_charge (x : X) (z : Y) :
    |charge R x z| ≤ AR.size x * AR.size z := by
  simpa [hR.rayPair_dir, hR.size] using abs_rayPair (hR.dir x) z

lemma charge_zero_left (z : Y) : charge R 0 z = 0 := by simpa using hR.abs_charge 0 z
lemma charge_zero_right (x : X) : charge R x 0 = 0 := rayPair_origin (hR.dir x)

lemma four_point_charge (x y : X) (z w : Y) :
    charge R x z + charge R y w - charge R y z - charge R x w ≤ dist x y * dist z w := by
  apply le_of_tendsto ((((hR.tendsto_pair ..).add (hR.tendsto_pair ..)).sub
    (hR.tendsto_pair ..)).sub (hR.tendsto_pair ..))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← add_div, ← sub_div, ← sub_div, div_le_iff₀ ht, mul_comm _ t, ← mul_assoc,
    ← dist_dil ht.le]
  exact (four_point ..).trans (mul_le_mul_of_nonneg_right (hR.dist_le ..) dist_nonneg)

lemma abs_charge_sub_left (x y : X) (z : Y) :
    |charge R x z - charge R y z| ≤ dist x y * AR.size z := by
  rw [abs_le', neg_sub]
  constructor
  · simpa [hR.charge_zero_right, dist_origin] using hR.four_point_charge x y z 0
  · rw [dist_comm]
    simpa [hR.charge_zero_right, dist_origin] using hR.four_point_charge y x z 0

lemma abs_charge_sub_right (x : X) (z w : Y) :
    |charge R x z - charge R x w| ≤ AR.size x * dist z w := by
  simpa [hR.rayPair_dir, hR.size] using abs_rayPair_sub (hR.dir x) z w

lemma charge_dil {s : ℝ} (hs : 0 ≤ s) (x : X) (z : Y) :
    charge R (dil s x) z = s * charge R x z := by
  rcases hs.eq_or_lt with he | hs
  · rw [← he, dil_zero_left, hR.charge_zero_left, zero_mul]
  apply tendsto_nhds_unique_of_eventuallyEq (hR.tendsto_pair ..)
    (((hR.tendsto_pair ..).comp (Tendsto.atTop_mul_const' hs tendsto_id)).const_mul s)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp
  rw [← dil_mul ht.le hs.le, div_mul_eq_div_div, mul_div_cancel₀ _ hs.ne']

lemma charge_chord (x : X) (z w : Y) (u : I) :
    (1 - (u : ℝ)) * charge R x z + u * charge R x w ≤ charge R x (chord z w u) :=
  rayPair_chord (hR.dir x) ..

/-- Flowing toward y increases charge against x by at least the rate `pair x y`. -/
lemma charge_flow_ge (x y : X) (z : Y) {s : ℝ} (hs : 0 ≤ s) :
    charge R x z + s * pair x y ≤ charge R x (flow (hR.dir y) z s) :=
  rayPair_flow_ge (hR.dir x) _
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
      rw [hR.rayPair_dir, hR.dir_apply, ← pair_dil_right ht]
      exact hR.pair_le_charge ..) z hs

lemma charge_flow (x : X) (z : Y) {s : ℝ} (hs : 0 ≤ s) :
    charge R x (flow (hR.dir x) z s) = charge R x z + s * AR.size x ^ 2 := by
  rw [← hR.rayPair_dir, rayPair_flow _ _ hs, hR.speed]

end IsSolar
end

lemma tendsto_charge_of_ray
    {ι : Type*} {l : Filter ι}
    {X : ι → Type*} {Y : ι → Type*} [∀ i, Cone (X i)] [∀ i, Cat (Y i)]
    {R : ∀ i, X i → Y i} (hR : ∀ i, IsSolar (R i))
    {x : ∀ i, X i} {z : ∀ i, Y i}
    {A B : Type*} [Cone A] [Cat B] {S : A → B} (hS : IsSolar S) {a : A} {b : B}
    (hv : Tendsto (fun i => size (x i)) l (𝓝 (size a)))
    (hd : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => dist (R i (dil t (x i))) (z i)) l (𝓝 (dist (S (dil t a)) b))) :
    Tendsto (fun i => charge (R i) (x i) (z i)) l (𝓝 (charge S a b)) := by
  have h : Tendsto (fun i => size ((hR i).dir (x i) 1)) l (𝓝 (size (hS.dir a 1))) := by
    simpa only [IsSolar.speed]
  have H := tendsto_rayPair_of_ray (x := z) (a := b) h
    (fun t ht => by simp only [IsSolar.dir_apply]; exact hd t ht)
  simpa only [IsSolar.rayPair_dir] using H

section
variable {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)
include hR

lemma IsSolar.tendsto_charge {ι : Type*} {l : Filter ι} {f : ι → X} {g : ι → Y} {x z}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun i => charge R (f i) (g i)) l (𝓝 (charge R x z)) :=
  tendsto_charge_of_ray (fun _ => hR) hR hf.size fun _ _ =>
    ((hR.continuous.tendsto _).comp (tendsto_const_nhds.dil hf)).dist hg

lemma IsSolar.continuous_charge {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => charge R (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    hR.tendsto_charge hf.continuousAt hg.continuousAt

end

lemma IsSolar.charge_cone {X Y : Type*} [Cone X] [Cone Y] {R : X → Y} (hR : IsSolar R)
    (x : X) (z : Y) : charge R x z = pair (R x) z := by
  rw [← hR.rayPair_dir, rayPair_cone, hR.dir_one]

@[simp] lemma charge_id {X : Type*} [Cone X] (x z : X) :
    charge id x z = pair x z := isSolar_id.charge_cone ..

section
variable {X Y : Type*} [AxialCone X] [Axial Y] {R : X → Y} (hR : AxialSolar R)
include hR

lemma AxialSolar.charge_shift_right (x : X) (z : Y) (s : ℝ) :
    charge R x (AR.shift z s) = charge R x z + s * AR.len x := by
  rw [← hR.rayPair_dir, rayPair_shift, hR.dir_one, hR.len]

lemma AxialSolar.charge_shift_left (x : X) (z : Y) (s : ℝ) :
    charge R (AR.shift x s) z = charge R x z + s * AR.len z := by
  apply tendsto_nhds_unique_of_eventuallyEq (hR.tendsto_pair ..)
    ((hR.tendsto_pair ..).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dil_shift ht.le, hR.shift, pair_shift_left, add_div, mul_assoc, mul_div_cancel_left₀ _ ht.ne']

end

end OAI.NumberTheory.HeckeWeil.AR
