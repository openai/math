module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Algebra and naturality of the Weyl decomposition
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

set_option autoImplicit false
sb_fix_matrix

public section

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {m n : ℕ} {r s : ℕ∞ω}

/-- Inverse cancellation, useful e.g. as a contraction rule for `tensor_ring`
together with symmetry rules for the metric and its inverse. -/
lemma inv_mul_delta {g : Mat n n} (hg : g.det ≠ 0) (i j : Fin n) :
    ∑ k, g⁻¹ i k * g k j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply, mat_inv_mul hg, Matrix.one_apply]

section
variable (g p q : Mat n n)

lemma kulkarni_comm : kulkarni g p = kulkarni p g := by
  funext i j k l
  unfold kulkarni
  tensor_ring

lemma kulkarni_add : kulkarni g (p + q) = kulkarni g p + kulkarni g q := by
  funext i j k l
  simp only [kulkarni, Matrix.add_apply, Pi.add_apply]
  tensor_ring
lemma kulkarni_sub : kulkarni g (p - q) = kulkarni g p - kulkarni g q := by
  funext i j k l
  simp only [kulkarni, Matrix.sub_apply, Pi.sub_apply]
  tensor_ring

lemma kulkarni_smul (c : ℝ) : kulkarni g (c • p) = c • kulkarni g p := by
  funext i j k l
  simp only [kulkarni, Matrix.smul_apply, Pi.smul_apply]
  tensor_ring

lemma smul_kulkarni (c : ℝ) : kulkarni (c • g) p = c • kulkarni g p := by
  rw [kulkarni_comm, kulkarni_smul, kulkarni_comm]

lemma kulkarni_zero : kulkarni g 0 = 0 := by
  funext i j k l
  simp [kulkarni]

lemma eval4_kulkarni (a b c d : V n) :
    eval4 (kulkarni g p) a b c d =
      bil g a c * bil p b d + bil p a c * bil g b d -
      bil g a d * bil p b c - bil p a d * bil g b c := by
  simp only [eval4, kulkarni, bil, Matrix.mulVec, dotProduct]
  tensor_ring

lemma pull4_kulkarni (A : Mat n m) :
    pull4 (kulkarni g p) A = kulkarni (pull g A) (pull p A) := by
  funext i j k l
  rw [pull4, eval4_kulkarni]
  simp only [kulkarni, pull_apply]

lemma sub_pull4 (R S : T4 n) (A : Mat n m) :
    pull4 (R - S) A = pull4 R A - pull4 S A := by
  funext i j k l
  simp only [pull4, eval4, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
lemma kulkarni_skew_left (i j k l : Fin n) :
    kulkarni g p i j k l = -kulkarni g p j i k l := by
  unfold kulkarni
  tensor_ring

lemma kulkarni_skew_right (i j k l : Fin n) :
    kulkarni g p i j k l = -kulkarni g p i j l k := by
  unfold kulkarni
  tensor_ring

variable {g p}

lemma kulkarni_swap (hg : g.IsSymm) (hp : p.IsSymm) (i j k l : Fin n) :
    kulkarni g p i j k l = kulkarni g p k l i j := by
  unfold kulkarni
  tensor_ring [hg.apply, hp.apply]

lemma kulkarni_bianchi (hg : g.IsSymm) (hp : p.IsSymm) (i j k l : Fin n) :
    kulkarni g p i j k l + kulkarni g p i k l j + kulkarni g p i l j k = 0 := by
  unfold kulkarni
  tensor_ring [hg.apply, hp.apply]

end

section Trace
variable {g : Mat 4 4}

/-- Ricci trace of a pure Kulkarni–Nomizu product. -/
lemma kulkarni_trace (hs : g.IsSymm) (hd : g.det ≠ 0) (p : Mat 4 4) (j l : Fin 4) :
    ∑ k, ∑ i, g⁻¹ k i * kulkarni g p i j k l =
      2 * p j l + g j l * ∑ i, ∑ k, g⁻¹ i k * p i k := by
  unfold kulkarni
  tensor_ring! [hs.apply, hs.inv.apply, inv_mul_delta hd]
/-- Recover a tensor from its Kulkarni–Nomizu product by taking traces:
the Schouten projection. In particular, if the product has vanishing
Ricci trace then the tensor vanishes. -/
lemma kulkarni_extract (hs : g.IsSymm) (hd : g.det ≠ 0) (p : Mat 4 4) (j l : Fin 4) :
    let T a b := ∑ k, ∑ i, g⁻¹ k i * kulkarni g p i a k b
    p j l = (T j l - (∑ a, ∑ b, g⁻¹ a b * T a b) / 6 * g j l) / 2 := by
  simp only [kulkarni_trace hs hd]
  tensor_ring! [hs.apply, hs.inv.apply, inv_mul_delta hd]

lemma eq_zero_of_kulkarni_trace (hs : g.IsSymm) (hd : g.det ≠ 0) {p : Mat 4 4}
    (h : ∀ j l, ∑ k, ∑ i, g⁻¹ k i * kulkarni g p i j k l = 0) : p = 0 := by
  ext j l
  rw [kulkarni_extract hs hd p j l]
  simp [h]

end Trace

lemma Extensions.ContDiffAt.kulkarni {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g p : E → Mat n n} {x : E}
    (hg : ContDiffAt ℝ r g x) (hp : ContDiffAt ℝ r p x) :
    ContDiffAt ℝ r (fun y => kulkarni (g y) (p y)) x := by
  simp only [SmoothBranching.kulkarni, contDiffAt_pi]
  intro i j k l
  have g' := contDiffAt_matrix.mp hg
  have p' := contDiffAt_matrix.mp hp
  exact ((((g' ..).mul (p' ..)).add ((p' ..).mul (g' ..))).sub ((g' ..).mul (p' ..))).sub
    ((p' ..).mul (g' ..))

namespace Coord
variable {g g' : V 4 → Mat 4 4} {x : V 4}

lemma schouten_congr (hg : g =ᶠ[𝓝 x] g') : schouten g x = schouten g' x := by
  unfold schouten
  rw [hg.self_of_nhds, ricci_congr hg, scalar_congr hg]

lemma weyl_congr (hg : g =ᶠ[𝓝 x] g') : weyl g x = weyl g' x := by
  unfold weyl
  rw [hg.self_of_nhds, riemann_congr hg, schouten_congr hg]

lemma schouten_const (A : Mat 4 4) : schouten (fun _ => A) = 0 := by
  funext x
  simp [schouten, ricci_const, scalar_const]

lemma weyl_const (A : Mat 4 4) : weyl (fun _ => A) = 0 := by
  funext x
  simp [weyl, riemann_const, schouten_const, kulkarni_zero]

lemma schouten_smul {c : ℝ} (hc : c ≠ 0) (g : V 4 → Mat 4 4) :
    schouten (c • g) = schouten g := by
  funext x
  simp only [schouten, ricci_smul hc, scalar_smul hc, Pi.smul_apply, smul_smul, smul_eq_mul]
  rw [div_mul_eq_mul_div, mul_right_comm, inv_mul_cancel₀ hc, one_mul]

lemma weyl_smul {c : ℝ} (hc : c ≠ 0) (g : V 4 → Mat 4 4) :
    weyl (c • g) = c • weyl g := by
  funext x
  simp only [weyl, riemann_smul hc, schouten_smul hc, Pi.smul_apply, smul_kulkarni, smul_sub]
namespace IsMetricAt
open SmoothBranching.Extensions

lemma schouten_contDiffAt (hg : IsMetricAt r g x) (hs : s + 2 ≤ r) :
    ContDiffAt ℝ s (schouten g) x :=
  (contDiffAt_const (c := (1 / 2 : ℝ))).smul ((hg.ricci_contDiffAt hs).sub
    (((hg.scalar_contDiffAt hs).div_const 6).smul
      (hg.contDiffAt.of_le (le_self_add.trans hs))))

lemma weyl_contDiffAt (hg : IsMetricAt r g x) (hs : s + 2 ≤ r) :
    ContDiffAt ℝ s (weyl g) x :=
  (hg.riemann_contDiffAt hs).sub
    ((hg.contDiffAt.of_le (le_self_add.trans hs)).kulkarni (hg.schouten_contDiffAt hs))

lemma trace_schouten (hg : IsMetricAt r g x) :
    ∑ i, ∑ j, (g x)⁻¹ i j * schouten g x i j = scalar g x / 6 := by
  simp only [schouten, Matrix.smul_apply, Matrix.sub_apply, scalar]
  tensor_ring! [hg.isSymm.apply, inv_mul_delta hg.det_ne]

lemma ricci_schouten (hg : IsMetricAt r g x) :
    ricci g x = (2 : ℝ) • schouten g x + (∑ i, ∑ j, (g x)⁻¹ i j * schouten g x i j) • g x := by
  rw [hg.trace_schouten, schouten, smul_smul]
  norm_num

lemma ricci_eq_kulkarni (hg : IsMetricAt r g x) (j l : Fin 4) :
    ricci g x j l = ∑ k, ∑ i, (g x)⁻¹ k i * kulkarni (g x) (schouten g x) i j k l := by
  rw [hg.ricci_schouten, kulkarni_trace hg.isSymm hg.det_ne]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm _ (g x j l)]
lemma trace_weyl (hg : IsMetricAt r g x) (j l : Fin 4) :
    ∑ k, ∑ i, (g x)⁻¹ k i * weyl g x i j k l = 0 := by
  simp only [weyl, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← ricci_eq hg.det_ne, hg.ricci_eq_kulkarni, sub_self]

lemma schouten_eq_iff (hg : IsMetricAt r g x) (Λ : ℝ) :
    schouten g x = (Λ / 6) • g x ↔ ricci g x = Λ • g x := by
  constructor
  · intro h
    rw [hg.ricci_schouten, h]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply]
    tensor_ring! [hg.isSymm.apply, inv_mul_delta hg.det_ne]
  · intro h
    ext i j
    simp only [schouten, scalar, h, Matrix.smul_apply, Matrix.sub_apply]
    tensor_ring! [hg.isSymm.apply, inv_mul_delta hg.det_ne]

variable [CurvatureAPI]

lemma isSymm_schouten (hg : IsMetricAt 2 g x) :
    (schouten g x).IsSymm :=
  (hg.isSymm_ricci.sub (hg.isSymm.smul _)).smul _

lemma weyl_skew_left (hg : IsMetricAt 2 g x) (i j k l : Fin 4) :
    weyl g x i j k l = -weyl g x j i k l := by
  simp only [weyl, Pi.sub_apply]
  rw [hg.riemann_skew_left, kulkarni_skew_left, neg_sub, neg_sub_neg]
lemma weyl_skew_right (hg : IsMetricAt 2 g x) (i j k l : Fin 4) :
    weyl g x i j k l = -weyl g x i j l k := by
  simp only [weyl, Pi.sub_apply]
  rw [hg.riemann_skew_right, kulkarni_skew_right, neg_sub, neg_sub_neg]

lemma weyl_swap (hg : IsMetricAt 2 g x) (i j k l : Fin 4) :
    weyl g x i j k l = weyl g x k l i j := by
  simp only [weyl, Pi.sub_apply]
  rw [hg.riemann_swap, kulkarni_swap hg.isSymm hg.isSymm_schouten]

lemma weyl_bianchi (hg : IsMetricAt 2 g x) (i j k l : Fin 4) :
    weyl g x i j k l + weyl g x i k l j + weyl g x i l j k = 0 := by
  simp only [weyl, Pi.sub_apply, sub_add_sub_comm, hg.bianchi,
    kulkarni_bianchi hg.isSymm hg.isSymm_schouten, sub_self]

variable {f : V 4 → V 4}

lemma schouten_pullback (hg : IsMetricAt 2 g (f x))
    (hf : ContDiffAt ℝ 3 f x) (hn : (jacmat f x).det ≠ 0) :
    schouten (Coord.pullback f g) x = Coord.pullback f (schouten g) x := by
  rw [schouten, hg.ricci_pullback hf hn, hg.scalar_pullback hf hn]
  simp only [Coord.pullback, schouten, smul_pull, sub_pull]

lemma weyl_pullback (hg : IsMetricAt 2 g (f x))
    (hf : ContDiffAt ℝ 3 f x) (hn : (jacmat f x).det ≠ 0) :
    weyl (Coord.pullback f g) x = pull4 (weyl g (f x)) (jacmat f x) := by
  unfold weyl
  rw [hg.riemann_pullback hf hn, hg.schouten_pullback hf hn, sub_pull4, pull4_kulkarni]
  rfl

end IsMetricAt
end Coord

namespace Mfd
variable (M : Mfd 4) {g g' : M → Mat 4 4} {x : M}

lemma schouten_eq (g : M → Mat 4 4) (x : M) :
    M.schouten g x = (1 / 2 : ℝ) • (M.ricci g x - (M.scalar g x / 6) • g x) := by
  rw [schouten, Coord.schouten, inChart_center]; rfl

lemma weyl_eq (g : M → Mat 4 4) (x : M) :
    M.weyl g x = M.riemann g x - kulkarni (g x) (M.schouten g x) := by
  rw [weyl, Coord.weyl, inChart_center]; rfl

lemma schouten_flat (g : V 4 → Mat 4 4) : (flat 4).schouten g = Coord.schouten g := by
  funext x
  rw [schouten, inChart_flat]; rfl

lemma weyl_flat (g : V 4 → Mat 4 4) : (flat 4).weyl g = Coord.weyl g := by
  funext x
  rw [weyl, inChart_flat]; rfl

lemma schouten_congr (hg : g =ᶠ[𝓝 x] g') : M.schouten g x = M.schouten g' x := by
  rw [schouten_eq, schouten_eq, M.ricci_congr hg, M.scalar_congr hg, hg.self_of_nhds]

lemma weyl_congr (hg : g =ᶠ[𝓝 x] g') : M.weyl g x = M.weyl g' x := by
  rw [weyl_eq, weyl_eq, M.riemann_congr hg, M.schouten_congr hg, hg.self_of_nhds]

namespace IsMetricAt
variable {M}
lemma trace_weyl (hg : M.IsMetricAt r g x) (j l : Fin 4) :
    ∑ k, ∑ i, (g x)⁻¹ k i * M.weyl g x i j k l = 0 := by
  simpa only [inChart_center] using! hg.coord.trace_weyl j l

lemma schouten_eq_iff (hg : M.IsMetricAt r g x) (Λ : ℝ) :
    M.schouten g x = (Λ / 6) • g x ↔ M.ricci g x = Λ • g x := by
  simpa only [inChart_center] using! hg.coord.schouten_eq_iff Λ

variable [CurvatureAPI]

lemma isSymm_schouten (hg : M.IsMetricAt 2 g x) : (M.schouten g x).IsSymm :=
  hg.coord.isSymm_schouten

lemma weyl_skew_left (hg : M.IsMetricAt 2 g x) (i j k l : Fin 4) :
    M.weyl g x i j k l = -M.weyl g x j i k l :=
  hg.coord.weyl_skew_left ..

lemma weyl_skew_right (hg : M.IsMetricAt 2 g x) (i j k l : Fin 4) :
    M.weyl g x i j k l = -M.weyl g x i j l k :=
  hg.coord.weyl_skew_right ..

lemma weyl_swap (hg : M.IsMetricAt 2 g x) (i j k l : Fin 4) :
    M.weyl g x i j k l = M.weyl g x k l i j :=
  hg.coord.weyl_swap ..

lemma weyl_bianchi (hg : M.IsMetricAt 2 g x) (i j k l : Fin 4) :
    M.weyl g x i j k l + M.weyl g x i k l j + M.weyl g x i l j k = 0 :=
  hg.coord.weyl_bianchi ..

section
variable {N : Mfd 4} {f : M → N} {h : N → Mat 4 4}
lemma schouten_pullback (hh : N.IsMetricAt 2 h (f x))
    (hf : CdAt M N 3 f x) (hn : (jac M N f x).det ≠ 0) :
    M.schouten (M.pullback N f h) x = M.pullback N f (N.schouten h) x := by
  rw [schouten_eq, hh.ricci_pullback hf hn, hh.scalar_pullback hf hn]
  simp only [Mfd.pullback, schouten_eq, smul_pull, sub_pull]

lemma weyl_pullback (hh : N.IsMetricAt 2 h (f x))
    (hf : CdAt M N 3 f x) (hn : (jac M N f x).det ≠ 0) :
    M.weyl (M.pullback N f h) x = pull4 (N.weyl h (f x)) (jac M N f x) := by
  rw [weyl_eq, weyl_eq, hh.riemann_pullback hf hn, hh.schouten_pullback hf hn,
    sub_pull4, pull4_kulkarni]
  rfl

end

variable {e : OpenPartialHomeomorph M (V 4)}

lemma schouten_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat 4) M 3 e.symm (e x)) :
    Coord.schouten (M.inChart g e) (e x) = M.inChart (M.schouten g) e (e x) := by
  rw [Coord.schouten, hg.ricci_inChart he hx hd, hg.scalar_inChart he hx hd]
  simp only [Mfd.inChart, Mfd.pullback, e.left_inv hx, schouten_eq, sub_pull, smul_pull]

lemma weyl_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat 4) M 3 e.symm (e x)) :
    Coord.weyl (M.inChart g e) (e x) = pull4 (M.weyl g x) (jac (flat 4) M e.symm (e x)) := by
  rw [Coord.weyl, hg.riemann_inChart he hx hd, hg.schouten_inChart he hx hd,
    weyl_eq, sub_pull4, pull4_kulkarni]
  simp only [Mfd.inChart, Mfd.pullback, e.left_inv hx]

end IsMetricAt
end Mfd

end -- public section

/-!
## Dimension-four algebra

An exterior-algebra fact useful both for Weyl's kernel test and for
closure from divergence. On double forms in bidegree (2,3) in dimension
four, trace is injective. This is because the trace of wedge with the
identity (adjoint to trace), on trace-free double forms, is dimension minus
total degree; which here is negative.
-/

noncomputable section
section
namespace DoubleForm

local notation "I" => Fin 4
local notation "δ" i:arg j:arg => (if i = j then (1 : ℝ) else 0)

variable (A : I → I → I → I → I → ℝ)

-- Wedge in the second group

def D (i j k a b c d : I) :=
  δ i a * A j k b c d - δ i b * A j k a c d +
    δ i c * A j k a b d - δ i d * A j k a b c

def L (i j k a b c d : I) :=
  D A i j k a b c d + D A j k i a b c d + D A k i j a b c d

lemma cyclic (i j k a b c d : I) :
    L A i j k a b c d = L A j k i a b c d := by
  unfold L
  ac_rfl

variable (left : ∀ i j a b c, A i j a b c = -A j i a b c)
  (right : ∀ i j a b c, A i j a b c = -A i j b a c)
  (rot : ∀ i j a b c, A i j a b c = A i j b c a)
  (tr : ∀ j b c, ∑ i, A i j i b c = 0)

include rot in
lemma shift (i j k a b c d : I) :
    L A i j k a b c d = -L A i j k b c d a := by
  unfold L D
  tensor_ring [rot]

include left right rot tr in
lemma trace (j k b c d : I) :
    ∑ i, L A i j k i b c d = -A j k b c d := by
  unfold L D
  tensor_ring [left, right, rot, tr]

include rot in
lemma adjoint :
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, ∑ d, L A i j k a b c d ^ 2 =
      12 * ∑ j, ∑ k, ∑ b, ∑ c, ∑ d, A j k b c d * ∑ i, L A i j k i b c d := by
  conv_lhs =>
    enter [2, i, 2, j, 2, k, 2, a, 2, b, 2, c, 2, d]
    rw [pow_two]
    lhs
    unfold L D
  tensor_ring [rot, cyclic A, shift A rot]
include left right rot tr in
/-- A trace-free double form in bidegree (2,3) in dimension four vanishes.
Use mixed variance for the trace (one group of indices up, one down). -/
public theorem trace_free_23 (i j a b c : I) : A i j a b c = 0 := by
  by_contra h
  have hneg : 12 * (∑ j, ∑ k, ∑ b, ∑ c, ∑ d, A j k b c d * ∑ i, L A i j k i b c d) < 0 := by
    simp only [trace A left right rot tr, mul_neg, ← pow_two,
      Finset.sum_neg_distrib, neg_lt_zero]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨j, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨b, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨c, Finset.mem_univ _, sq_pos_of_ne_zero h⟩
  rw [← adjoint A rot] at hneg
  exact (not_le.mpr hneg) (by positivity)
/-- Kernel test for a trace-free endomorphism of bivectors (e.g. Weyl).
If its square has nonzero trace, the first-index kernel is trivial.
No normal form, or null/non-null distinction, is needed.

If `z` is in the kernel, wedge it on the second group. The result is
trace-free so zero by dimension. Contracting gives the test. -/
public theorem kernel_test (R : I → I → I → I → ℝ)
    (up : ∀ i j k l, R i j k l = -R j i k l)
    (dn : ∀ i j k l, R i j k l = -R i j l k)
    (tr : ∀ j l, ∑ i, R i j i l = 0)
    (hK : ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * R k l i j ≠ 0)
    (z : I → ℝ)
    (ker : ∀ j k l, ∑ i, z i * R i j k l = 0) :
    z = 0 := by
  let A i j a b c := z a * R i j b c + z b * R i j c a + z c * R i j a b
  have van : ∀ i j a b c, A i j a b c = 0 := by
    apply trace_free_23 <;> intros <;> unfold A
    · tensor_ring [up]
    · tensor_ring [dn]
    · tensor_ring
    · tensor_ring [dn, tr, ker]
  funext a
  apply (mul_eq_zero.mp _).resolve_right hK
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, A i j a k l * R k l i j := by
      unfold A
      tensor_ring [up, ker]
    _ = 0 := by simp only [van, zero_mul, Finset.sum_const_zero]

end DoubleForm
end

/-! ### Full differential Bianchi interface -/

@[expose] public section

open Coord

/-- Covariant derivative of a rank-four covariant tensor. -/
def Coord.nabla4 {n : ℕ} (g : V n → Mat n n) (T : V n → T4 n) (x : V n)
    (m i j k l : Fin n) :=
  pd m T x i j k l - ∑ a, (christ g x a m i * T x a j k l +
    christ g x a m j * T x i a k l +
    christ g x a m k * T x i j a l +
    christ g x a m l * T x i j k a)

class BianchiAPI : Prop where
  differential_bianchi {n : ℕ} {g : V n → Mat n n} {x : V n}
    (hg : IsMetricAt 3 g x) (i j k l m : Fin n) :
    nabla4 g (riemann g) x m i j k l + nabla4 g (riemann g) x k i j l m +
      nabla4 g (riemann g) x l i j m k = 0

namespace Coord.IsMetricAt
export BianchiAPI (differential_bianchi)
end Coord.IsMetricAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
