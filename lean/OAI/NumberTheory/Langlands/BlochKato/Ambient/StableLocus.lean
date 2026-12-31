module

public import OAI.NumberTheory.Langlands.BlochKato.Ambient.Law.StableParallel
public import OAI.NumberTheory.Langlands.BlochKato.Ambient.Stabilize
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# The supported parallel locus

Evaluation of the stabilized geometry will be an isometry onto this
closed convex set. Here we show the set properties, tensor and slide
operations on the locus, and deduce the cone property of a stabilization
when the ambient is a cone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Ambient

open Langlands

open Langlands.ArithmeticIntersections.Packet Langlands.Mark Langlands.EN

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
variable {M : Ambient X} {s t : Set Wire} {x x' y y' : X}

/-- Supported parallel locus. -/
def locus (M : Ambient X) (s : Set Wire) : Set X :=
  {x | On s x ∧ M.Parallel s x}

namespace Law

variable (h : M.Law)
include h

theorem isClosed_holds (s) : IsClosed {x : X | Holds s x} := by
  simp only [Holds, Supports, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter (fun g => isClosed_iInter
    (fun _ => isClosed_eq (h.isometry_sym g).continuous continuous_id'))).inter
    (isClosed_iInter (fun c => isClosed_iInter
      (fun _ => isClosed_eq (h.isometry_circuit c).continuous continuous_id')))

theorem pairing_tensor (d : Disjoint s t) (hx : On s x) (hx' : On s x')
    (hy : On t y) (hy' : On t y') :
    pairing (M.tensor x y) (M.tensor x' y') = pairing x x' + pairing y y' := by
  have zs := h.zero_on hx.1
  have zt := h.zero_on hy.1
  rw [pairing, ← h.tensor_zero zs, h.dist_tensor hx zs hy zt d,
    h.dist_tensor hx' zs hy' zt d, h.dist_tensor hx hx' hy hy' d, pairing, pairing]
  ring

theorem pairing_tensor_line (d : Disjoint s t) (hx : On s x) (hy : On t y) (a) :
    pairing (M.tensor x y) (M.line (s ∪ t) a) =
      pairing x (M.line s a) + pairing y (M.line t a) := by
  rw [h.line_tensor _ hx.1 hy.1 d]
  exact h.pairing_tensor d hx (h.line_on _ hx.1) hy (h.line_on _ hy.1)

theorem tensor_mem (d : Disjoint s t) (hx : x ∈ M.locus s) (hy : y ∈ M.locus t) :
    M.tensor x y ∈ M.locus (s ∪ t) := by
  refine ⟨h.tensor_on hx.1 hy.1 d, fun a => ?_⟩
  rw [h.pairing_tensor_line d hx.1 hy.1, h.pairing_tensor_line d hx.1 hy.1,
    add_add_add_comm, hx.2, hy.2, add_zero]

section

variable [CAT0 X] [CompleteSpace X]

theorem isClosed_locus (hs : IsReg s) : IsClosed (M.locus s) := by
  simp only [locus, On, hs, true_and, h.parallel_iff hs, Set.ofPred_and]
  exact (h.isClosed_holds _).inter (isClosed_geoParallel _)

theorem line_mem (hs : IsReg s) (a) : M.line s a ∈ M.locus s :=
  ⟨h.line_on _ hs, h.parallel_line hs _⟩

theorem zero_mem (hs : IsReg s) : 0 ∈ M.locus s := by
  rw [← h.line_zero hs]
  exact h.line_mem hs _

theorem convex_locus (hs : IsReg s) : GeoConvex (M.locus s) := by
  rintro x ⟨⟨_, xs, xc⟩, xp⟩ y ⟨⟨_, ys, yc⟩, yp⟩ a ha ha'
  refine ⟨⟨hs, fun g hg => ?_, fun c hc => ?_⟩, ?_⟩
  · simpa only [xs g hg, ys g hg] using (h.isometry_sym g).interp x y a
  · simpa only [xc c hc, yc c hc] using (h.isometry_circuit c).interp x y a
  · rw [h.parallel_iff hs] at xp yp ⊢
    exact (h.isGeoLine hs).convex_parallel xp yp ha ha'

theorem dist_slide (hs : IsReg s) (hx : M.Parallel s x) (hy : M.Parallel s y) (a) :
    dist (slide (M.line s) x a) y ^ 2 = dist x y ^ 2 +
      2 * a * (pairing x (M.line s 1) - pairing y (M.line s 1)) +
      a ^ 2 * dist (M.line s 1) 0 ^ 2 := by
  rw [h.parallel_iff hs] at hx hy
  rw [(h.isGeoLine hs).dist_slide_sq hx hy, ← Tits.busemann_sub _ 0, h.line_zero hs,
    h.pairing_of_geoParallel hs hx, h.pairing_of_geoParallel hs hy]
  ring

theorem parallel_slide (hs : IsReg s) (hx : M.Parallel s x) (a) :
    M.Parallel s (slide (M.line s) x a) := by
  rw [h.parallel_iff hs] at hx ⊢
  exact (h.isGeoLine hs).parallel_slide hx a

theorem slide_map (hs : IsReg s) (ht : IsReg t) {f : X → X} (hf : Isometry f)
    (e : ∀ b, f (M.line s b) = M.line t b)
    (hx : M.Parallel s x) (a) :
    f (slide (M.line s) x a) = slide (M.line t) (f x) a := by
  have z : f 0 = 0 := by rw [← h.line_zero hs, e, h.line_zero ht, h.line_zero hs]
  have D : dist (M.line t 1) 0 = dist (M.line s 1) 0 := by
    calc
      _ = dist (f (M.line s 1)) (f 0) := by rw [e, z]
      _ = _ := hf.dist_eq ..
  have P (y) (b) : pairing (f y) (M.line t b) = pairing y (M.line s b) := by
    rw [pairing, ← e, ← z, hf.dist_eq, hf.dist_eq, hf.dist_eq]
    rfl
  have T {y} (hy : M.Parallel s y) : M.Parallel t (f y) := fun b => by rw [P, P, hy]
  symm
  have hy := h.parallel_slide hs hx a
  rw [← dist_eq_zero, ← sq_eq_zero_iff, h.dist_slide ht (T hx) (T hy),
    hf.dist_eq, P, P, D, ← h.dist_slide hs hx hy, dist_self]
  norm_num

theorem slide_mem (hx : x ∈ M.locus s) (a) : slide (M.line s) x a ∈ M.locus s := by
  obtain ⟨⟨hs, xs, xc⟩, xp⟩ := hx
  refine ⟨⟨hs, fun g hg => ?_, fun c hc => ?_⟩, h.parallel_slide hs xp a⟩
  · simpa only [xs g hg] using h.slide_map hs hs (h.isometry_sym g)
      (fun b => (h.line_on b hs).2.1 g hg) xp a
  · simpa only [xc c hc] using h.slide_map hs hs (h.isometry_circuit c)
      (fun b => (h.line_on b hs).2.2 c hc) xp a

theorem slide_tensor (d : Disjoint s t)
    (hx : x ∈ M.locus s) (hy : y ∈ M.locus t) (a) :
    slide (M.line (s ∪ t)) (M.tensor x y) a =
      M.tensor (slide (M.line s) x a) (slide (M.line t) y a) := by
  have hs := hx.1.1
  have ht := hy.1.1
  have hx' := h.slide_mem hx a
  have hy' := h.slide_mem hy a
  have R : dist (M.line (s ∪ t) 1) 0 ^ 2 =
      dist (M.line s 1) 0 ^ 2 + dist (M.line t 1) 0 ^ 2 := by
    simpa only [← h.line_tensor _ hs ht d, h.tensor_zero (h.zero_on hs)] using
      h.dist_tensor (h.line_on 1 hs) (h.zero_on hs) (h.line_on 1 ht) (h.zero_on ht) d
  rw [← dist_eq_zero, ← sq_eq_zero_iff,
    h.dist_slide (hs.union ht) (h.tensor_mem d hx hy).2 (h.tensor_mem d hx' hy').2,
    h.dist_tensor hx.1 hx'.1 hy.1 hy'.1 d, R,
    h.pairing_tensor_line d hx.1 hy.1, h.pairing_tensor_line d hx'.1 hy'.1,
    mul_add, add_sub_add_comm, mul_add, add_add_add_comm (dist _ _ ^ 2), add_add_add_comm,
    ← h.dist_slide hs hx.2 hx'.2, ← h.dist_slide ht hy.2 hy'.2, dist_self, dist_self]
  norm_num

end

theorem dilate_mem [CAT0Cone X] (hx : x ∈ M.locus s) {a} (ha : 0 ≤ a) :
    dilate a x ∈ M.locus s := by
  obtain ⟨⟨hs, xs, xc⟩, xp⟩ := hx
  refine ⟨⟨hs, fun g hg => ?_, fun c hc => ?_⟩, fun b => ?_⟩
  · simpa only [xs g hg] using (h.isometry_sym g).dilate (h.zero_sym g) a x
  · simpa only [xc c hc] using (h.isometry_circuit c).dilate (h.zero_circuit c) a x
  · rw [pairing_dilate _ _ ha, pairing_dilate _ _ ha, ← mul_add, xp, mul_zero]

end Law

theorem IsStabilization.isCone [CAT0Cone X] {G : Geo finiteKit}
    {r : ∀ {A : Lab finiteKit}, Place A → State G A → X}
    (h : M.IsStabilization G r) (hm : M.Law) : IsCone G where
  cone A := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (Place A))
    refine (Isometry.of_dist_eq (h.dist_eval p)).catCone_of_dilate
      (h.zero A p) (fun x _ ha => ?_)
    have hx := hm.dilate_mem ⟨h.on p x, h.parallel p x⟩ ha
    exact h.surj A p _ hx.1.2 hx.2

end OAI.NumberTheory.Langlands.BlochKato.Ambient
