module

public import OAI.NumberTheory.Langlands.ConeDefs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.Geometry.Langlands.CAT0ConvexCompactness
import OAI.NumberTheory.Langlands.CAT0Projection
import Mathlib.Tactic.LinearCombination

/-!
# Transporting pairing lower bounds

* Through a contraction fixing zero, tested against points that do not
  change radius. No homogeneity required.
* Through a round trip (translation by an endpoint, then by an opposite).
* Improving a point against all directions that already pair nonnegatively
  with all tests.

Used for calibration (P7 Period).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands Langlands

open Metric

variable {X Y : Type*} [MetricSpace Y] [Zero Y]

private def halfspaces (p : X → Prop) (f : X → Y) (b : X → ℝ) : Set Y :=
  {z | ∀ x, p x → b x ≤ pairing z (f x)}

private theorem closed_halfspaces (p : X → Prop) (f : X → Y) (b : X → ℝ) :
    IsClosed (halfspaces p f b) := by
  simp only [halfspaces, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_id.pairing continuous_const)

private theorem convex_halfspaces [CAT0Cone Y] (p : X → Prop) (f : X → Y) (b : X → ℝ) :
    GeoConvex (halfspaces p f b) := by
  intro z hz w hw t ht ht' x hx
  refine le_trans ?_ (pairing_interp_ge _ _ _ ht ht')
  have ht'' := sub_nonneg.mpr ht'
  linear_combination (1 - t) * hz x hx + t * hw x hx

variable [MetricSpace X] [Zero X]

/-- Through a contraction fixing zero. Pairings increase against the
images of radius-preserved points, after transforming the tester.
No homogeneity needed. -/
theorem exists_pairing_push [CAT0Cone X] [CAT0Cone Y] [CompleteSpace Y]
    {f : X → Y} (hf : ∀ x x', dist (f x) (f x') ≤ dist x x') (h₀ : f 0 = 0)
    (z : X) :
    ∃ w : Y, dist w 0 ≤ dist z 0 ∧
      ∀ x, dist (f x) 0 = dist x 0 → pairing z x ≤ pairing w (f x) := by
  let p x := dist (f x) 0 = dist x 0
  let K (ε : Set.Ioi (0 : ℝ)) : Set Y :=
    closedBall 0 (dist z 0) ∩ halfspaces p f (fun x => pairing z x - ε.1)
  let o : Set.Ioi (0 : ℝ) := ⟨1, by simp⟩
  have km : Monotone K := fun _ _ h _ h' =>
    ⟨h'.1, fun x hx => (sub_le_sub_left (Subtype.coe_le_coe.mpr h) _).trans (h'.2 x hx)⟩
  have ne (ε : Set.Ioi (0 : ℝ)) : (K ε).Nonempty := by
    let t := ε.1 / (dist z 0 ^ 2 + 1)
    have ht : 0 < t := div_pos ε.2 (by positivity)
    let z' := dilate t z
    refine ⟨dilate t⁻¹ (f z'), ?_, ?_⟩
    · rw [mem_closedBall, dist_dilate_zero _ (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht]
      simpa [z', h₀, dist_dilate_zero _ ht.le] using hf z' 0
    intro x hx
    have H := pow_le_pow_left₀ dist_nonneg (hf z' x) 2
    rw [dist_sq_eq (f z') _, dist_sq_eq z' x, (show _ = _ from hx),
      pairing_dilate z _ ht.le, dist_dilate_zero z ht.le] at H
    have htε : t * dist z 0 ^ 2 ≤ ε.1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans
        (div_mul_cancel₀ _ (by positivity : dist z 0 ^ 2 + 1 ≠ 0)).le
    rw [pairing_dilate _ _ (inv_nonneg.mpr ht.le), le_inv_mul_iff₀ ht]
    have he : 0 < ε.1 := ε.2
    linear_combination H / 2 + t / 2 * htε +
      (sq_nonneg (dist (f z') 0)) / 2 + t / 2 * he.le
  obtain ⟨w, hw⟩ := geoCompact_directed K
    (fun _ => isClosed_closedBall.inter (closed_halfspaces ..))
    (fun _ => (geoConvex_closedBall ..).inter (convex_halfspaces ..))
    ⟨o, isBounded_closedBall.subset Set.inter_subset_left⟩
    (fun i j => ⟨min i j, km (min_le_left ..), km (min_le_right ..)⟩)
    ne
  exact ⟨w, (hw o).1, fun x hx => le_of_forall_pos_le_add fun _ he =>
    sub_le_iff_le_add.mp ((hw ⟨_, he⟩).2 x hx)⟩

/-- A successful round trip along `u` with opposite `v`: catches all
tests transported with no radius loss. -/
structure PairTrip (u v z w : X) : Prop where
  radius : dist w 0 ≤ dist z 0
  test {x y} : coneAdd (coneAdd x u) v = y → dist x 0 = dist y 0 →
    pairing z x ≤ pairing w y

variable [CAT0Cone X] {u v z w : X}

theorem PairTrip.fixed (h : PairTrip u v z w)
    {x} (hx : ConeParallel u v x) :
    pairing z x ≤ pairing w x :=
  h.test hx.cancel rfl

variable [CompleteSpace X]

theorem ConeOpposite.exists_pairTrip (h : ConeOpposite u v) (z : X) :
    ∃ w, PairTrip u v z w := by
  obtain ⟨w, hw, ht⟩ := exists_pairing_push (f := fun x => coneAdd (coneAdd x u) v)
    (fun x x' => by
      simpa using (dist_coneAdd_le _ _ _ _).trans
        (add_le_add_left (dist_coneAdd_le x u x' u) (dist v v)))
    (by simpa using h.add_eq)
    z
  refine ⟨w, hw, ?_⟩
  rintro x _ rfl hx
  exact ht _ hx.symm

/-- Minimum norm yields a better point: nonnegative against every
direction nonnegative against each of the designated tests. -/
theorem exists_better (p : X → Prop) (z : X) :
    ∃ w, dist w 0 ≤ dist z 0 ∧
      (∀ x, p x → pairing z x ≤ pairing w x) ∧
      ∀ y, (∀ x, p x → 0 ≤ pairing y x) → 0 ≤ pairing w y := by
  let s := halfspaces p id (pairing z)
  have hz : z ∈ s := fun _ _ => le_rfl
  let w := geoProj s 0
  have hw : IsGeoProj s 0 w :=
    (convex_halfspaces ..).isGeoProj (closed_halfspaces ..).isComplete ⟨_, hz⟩ _
  refine ⟨w, by simpa only [dist_comm (0 : X)] using hw.min hz, hw.mem, ?_⟩
  intro y hy
  have hmem : coneAdd w y ∈ s := fun x hx =>
    (hw.mem x hx).trans ((le_add_of_nonneg_right (hy x hx)).trans (pairing_coneAdd_ge ..))
  have h := hw.obtuse _ hmem
  have hd : dist w (coneAdd w y) = dist y 0 := by
    simpa using dist_coneAdd_flow w y (le_refl 0) zero_le_one
  rw [dist_comm 0 w, hd, dist_comm 0 (coneAdd w y), ← pairing_self, ← pairing_self,
    ← pairing_self, pairing_coneAdd_self] at h
  linear_combination h / 2

end OAI.NumberTheory.Langlands
