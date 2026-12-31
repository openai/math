module

public import OAI.NumberTheory.Langlands.EN.Replication
public import OAI.NumberTheory.Langlands.CAT0Mean
import OAI.NumberTheory.Langlands.MeanProduct
import OAI.NumberTheory.Langlands.EN.Motion.MotionKit
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Orbit barycenter

Commutation with tensor shuffle. Also, the orbit barycenter is the metric
projection onto the fixed locus.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.RepGroup

open Geometry.Langlands

open Lab

variable {K : LabelKit} {V : Type} {W : World K V}
  (R : RepGroup W) (p : RefSite V)
  {A B C D : Lab K}

local notation "St" => State (W.geo p)

lemma center_min (x y : St (A.prod B)) :
    ∑ g : R, dist (R.center p x) ((R.act g p).left x) ^ 2 ≤
      ∑ g : R, dist y ((R.act g p).left x) ^ 2 := by
  let E (z : St (A.prod B)) := ∑ g : R, dist z ((R.act g p).left x) ^ 2
  obtain ⟨z, hz⟩ := exists_isGeoMean (geoWeights_one Finset.univ_nonempty)
    (fun g => (R.act g p).left x)
  exact (Classical.epsilon_spec (p := fun a => ∀ b, E a ≤ E b) ⟨z, fun b => by
    simpa only [geoEnergy, one_mul, E] using hz.min b⟩) y

lemma mean_center (x : St (A.prod B)) :
    IsGeoMean Finset.univ (fun _ => 1) (fun g => (R.act g p).left x) (R.center p x) :=
  isGeoMean_of_min (geoWeights_one Finset.univ_nonempty) fun y => by
    simpa only [geoEnergy, one_mul] using R.center_min p x y


lemma center_shuffle (x : St (A.prod B)) (y : St (C.prod D)) :
    R.center p (push (.shuffle ..) (x ⊗ₑ y)) =
      push (.shuffle ..) (R.center p x ⊗ₑ R.center p y) := by
  refine (R.mean_center p _).unique ?_
  let f := fun z : WithLp 2 (St (A.prod B) × St (C.prod D)) =>
    push (.shuffle ..) (z.fst ⊗ₑ z.snd)
  have hf : Isometry f := isometry_iff_dist_eq.mpr fun a b =>
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <| by
      rw [dist_push, dist_tens_sq, dist_sq_prodLp]
  exact (((R.mean_center p x).prod (R.mean_center p y)).map hf).congr
    fun g _ _ => ((R.lawful g p).left_shuffle x y).symm

lemma act_center (x : St (A.prod B)) (g : R) :
    (R.act g p).left (R.center p x) = R.center p x := by
  symm
  refine (R.mean_center p x).eq_of_le ?_
  apply le_of_eq
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun i => ?_
  simp only [Equiv.coe_mulLeft, map_mul, Pi.mul_apply, Motion.mul_left, (R.lawful g p).dist_left]


lemma proj_center (x : St (A.prod B)) :
    IsGeoProj {z | ∀ g : R, (R.act g p).left z = z} x (R.center p x) := by
  let e := ∑ _ : R, (1:ℝ)
  have hpos : 0 < e := (R.mean_center p x).weights.pos
  have H (z) (hz : ∀ g : R, (R.act g p).left z = z) :
      geoEnergy Finset.univ (fun _ => 1) (fun g => (R.act g p).left x) z =
      e * dist x z ^ 2 := by
    unfold e
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    have := (R.lawful g p).dist_left z x
    rw [hz] at this
    rw [this, dist_comm z]
  exact ⟨R.act_center p x, fun z hz => by
    apply (mul_le_mul_iff_right₀ hpos).mp
    simpa only [H _ (R.act_center p x), H z hz, mul_add] using (R.mean_center p x).variance z⟩

lemma dist_center_le (x z : St (A.prod B)) {r : ℝ}
    (h : ∀ g : R, dist ((R.act g p).left x) z ≤ r) :
    dist (R.center p x) z ≤ r := by
  have m := R.mean_center p x
  apply (mul_le_mul_iff_right₀ m.weights.pos).mp
  refine (m.dist_le (isGeoMean_const m.weights z)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) zero_le_one

end OAI.NumberTheory.Langlands.EN.RepGroup
