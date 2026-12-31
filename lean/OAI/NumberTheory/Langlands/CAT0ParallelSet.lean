module

public import OAI.NumberTheory.Langlands.CAT0ConeTranslation
public import OAI.NumberTheory.Langlands.ConeDefs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Parallel set of a line in a cone

As in Paper 7 (Lemma eff:13:Line, Lemma FS:words:translation), it and
its transverse slice are closed convex subcones. Either endpoint sums
associatively with the parallel set. The full metric splitting is in
the file `ConeLine`.
-/

public section

namespace OAI.NumberTheory.Langlands

open Langlands

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {x y u v : X}

lemma IsGeoCone.geoConvex {s : Set X} (hs : IsGeoCone s) : GeoConvex s := by
  intro x hx y hy t ht ht'
  rw [interp_eq_sector x y ht ht']
  exact hs.add_mem (hs.dilate_mem _ hx) (hs.dilate_mem _ hy)

namespace ConeOpposite

omit [CAT0Cone X] in
lemma add_eq (h : ConeOpposite u v) : coneAdd u v = 0 := h

lemma symm (h : ConeOpposite u v) : ConeOpposite v u := (coneAdd_comm _ _).trans h.add_eq

lemma sum_le (h : ConeOpposite u v) (x : X) : pairing x u + pairing x v ≤ 0 := by
  rw [pairing_comm x u, pairing_comm x v]
  exact (pairing_coneAdd_ge ..).trans (by rw [h.add_eq, zero_pairing])

lemma parallel_left (h : ConeOpposite u v) : ConeParallel u v u :=
  ⟨h, by rw [← pairing_coneAdd_left, h.add_eq, zero_pairing]⟩

lemma parallel_right (h : ConeOpposite u v) : ConeParallel u v v :=
  ⟨h, by rw [pairing_comm v u, ← pairing_coneAdd_right, h.add_eq, zero_pairing]⟩

lemma pairing_eq (h : ConeOpposite u v) : pairing u v = -pairing u u :=
  eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.parallel_left.eq)

lemma pairing_self_eq (h : ConeOpposite u v) : pairing u u = pairing v v := by
  rw [← neg_inj, ← h.pairing_eq, ← h.symm.pairing_eq, pairing_comm]

lemma radius_eq (h : ConeOpposite u v) : dist u 0 = dist v 0 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pairing_self, ← pairing_self]
  exact h.pairing_self_eq

lemma dist_eq (h : ConeOpposite u v) : dist u v = 2 * dist u 0 := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg zero_le_two dist_nonneg)).mp
  rw [dist_sq_eq, ← h.radius_eq, h.pairing_eq, pairing_self]
  ring

lemma of_dist_eq (he : dist u 0 = dist v 0) (hd : dist u v = 2 * dist u 0) :
    ConeOpposite u v := by
  rw [ConeOpposite, ← dist_eq_zero, ← sq_eq_zero_iff, ← pairing_self, pairing_coneAdd_self,
    pairing_self, pairing_self, pairing, hd, he]
  ring

lemma smul (h : ConeOpposite u v) (a : ℝ) : ConeOpposite (dilate a u) (dilate a v) := by
  rw [ConeOpposite, ← dilate_clamp, ← dilate_clamp a v,
    ← dilate_coneAdd _ _ (le_max_right ..), h.add_eq, dilate_zero]

end ConeOpposite

namespace ConeParallel

lemma symm (hx : ConeParallel u v x) : ConeParallel v u x :=
  ⟨hx.opp.symm, by rw [add_comm, hx.eq]⟩

omit [CAT0Cone X] in
lemma pairing_right (hx : ConeParallel u v x) : pairing x v = -pairing x u := by
  linear_combination hx.eq

lemma smul (hx : ConeParallel u v x) (a : ℝ) : ConeParallel u v (dilate a x) := by
  refine ⟨hx.opp, ?_⟩
  rw [← dilate_clamp, pairing_dilate _ _ (le_max_right ..), pairing_dilate _ _ (le_max_right ..),
    ← mul_add, hx.eq, mul_zero]

lemma smul_ends (hx : ConeParallel u v x) (a : ℝ) :
    ConeParallel (dilate a u) (dilate a v) x := by
  refine ⟨hx.opp.smul a, ?_⟩
  rw [← dilate_clamp, ← dilate_clamp a v,
    pairing_dilate_right _ _ (le_max_right ..), pairing_dilate_right _ _ (le_max_right ..),
    ← mul_add, hx.eq, mul_zero]

lemma pairing_add (hx : ConeParallel u v x) (hy : ConeParallel u v y) :
    pairing (coneAdd x y) u = pairing x u + pairing y u := by
  apply le_antisymm _ (pairing_coneAdd_ge ..)
  linear_combination hx.opp.sum_le (coneAdd x y) + pairing_coneAdd_ge x y v - hx.eq - hy.eq

lemma add (hx : ConeParallel u v x) (hy : ConeParallel u v y) :
    ConeParallel u v (coneAdd x y) := by
  refine ⟨hx.opp, ?_⟩
  rw [hx.pairing_add hy, hx.symm.pairing_add hy.symm]
  linear_combination hx.eq + hy.eq

lemma flat (hx : ConeParallel u v x) (hy : ConeParallel u v y) : FlatTriangle x y u :=
  .of_pairing_coneAdd (hx.pairing_add hy)

lemma translate (hx : ConeParallel u v x) : ConeParallel u v (coneAdd x u) :=
  hx.add hx.opp.parallel_left

lemma cancel (hx : ConeParallel u v x) : coneAdd (coneAdd x u) v = x := by
  rw [(hx.flat hx.opp.parallel_right).swap_right.assoc, hx.opp.add_eq, coneAdd_zero]

omit [CAT0Cone X] in
lemma transverse (hx : ConeParallel u v x) (hu : pairing x u = 0) : ConeTransverse u v x :=
  ⟨hx.opp, hu, by rw [hx.pairing_right, hu, neg_zero]⟩

end ConeParallel

namespace ConeTransverse

lemma symm (hx : ConeTransverse u v x) : ConeTransverse v u x :=
  ⟨hx.opp.symm, hx.right, hx.left⟩

omit [CAT0Cone X] in
lemma parallel (hx : ConeTransverse u v x) : ConeParallel u v x :=
  ⟨hx.opp, by rw [hx.left, hx.right, add_zero]⟩

lemma smul (hx : ConeTransverse u v x) (a : ℝ) : ConeTransverse u v (dilate a x) :=
  (hx.parallel.smul a).transverse
    (by rw [← dilate_clamp, pairing_dilate _ _ (le_max_right ..), hx.left, mul_zero])

lemma smul_ends (hx : ConeTransverse u v x) (a : ℝ) :
    ConeTransverse (dilate a u) (dilate a v) x :=
  (hx.parallel.smul_ends a).transverse
    (by rw [← dilate_clamp, pairing_dilate_right _ _ (le_max_right ..), hx.left, mul_zero])

lemma add (hx : ConeTransverse u v x) (hy : ConeTransverse u v y) :
    ConeTransverse u v (coneAdd x y) :=
  (hx.parallel.add hy.parallel).transverse
    (by rw [hx.parallel.pairing_add hy.parallel, hx.left, hy.left, add_zero])

end ConeTransverse

omit [CAT0Cone X] in
lemma ConeOpposite.parallel_zero (h : ConeOpposite u v) : ConeParallel u v 0 := ⟨h, by simp⟩

omit [CAT0Cone X] in
lemma ConeOpposite.transverse_zero (h : ConeOpposite u v) : ConeTransverse u v 0 :=
  h.parallel_zero.transverse (zero_pairing _)

lemma ConeOpposite.parallel_cone (h : ConeOpposite u v) :
    IsGeoCone {x | ConeParallel u v x} where
  zero_mem := h.parallel_zero
  add_mem _ _ := ConeParallel.add
  dilate_mem a _ hx := ConeParallel.smul hx a

lemma ConeOpposite.transverse_cone (h : ConeOpposite u v) :
    IsGeoCone {x | ConeTransverse u v x} where
  zero_mem := h.transverse_zero
  add_mem _ _ := ConeTransverse.add
  dilate_mem a _ hx := ConeTransverse.smul hx a

variable {ι : Type*} [TopologicalSpace ι] {f g k : ι → X}

lemma isClosed_coneOpposite (hf : Continuous f) (hg : Continuous g) :
    IsClosed {i | ConeOpposite (f i) (g i)} :=
  isClosed_eq (hf.coneAdd hg) continuous_const

lemma isClosed_coneParallel (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    IsClosed {i | ConeParallel (f i) (g i) (k i)} := by
  convert (isClosed_coneOpposite hf hg).inter
    (isClosed_eq ((hk.pairing hf).add (hk.pairing hg)) (continuous_const (y := 0))) using 1
  ext
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

lemma isClosed_coneTransverse (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    IsClosed {i | ConeTransverse (f i) (g i) (k i)} := by
  convert (isClosed_coneOpposite hf hg).inter
    ((isClosed_eq (hk.pairing hf) (continuous_const (y := 0))).inter
      (isClosed_eq (hk.pairing hg) (continuous_const (y := 0)))) using 1
  ext
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

lemma isClosed_parallel (u v : X) : IsClosed {x | ConeParallel u v x} :=
  isClosed_coneParallel continuous_const continuous_const continuous_id

lemma isClosed_transverse (u v : X) : IsClosed {x | ConeTransverse u v x} :=
  isClosed_coneTransverse continuous_const continuous_const continuous_id

end OAI.NumberTheory.Langlands
