module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIFGScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDistFlow

/-!
# Diamond tree: interior (bulk) and wall terms

For the tree computation (ADS), direct metric route.
We work on patches in the good domain. The actual form decomposes into
a **bulk** term computed from a particular solution, and **wall**
terms accounting for the correction to normal solutions.

* The bulk term is a distribution over the simultaneous conservation
  sheet; here we sum over branches. There are derivatives through order
  two in the radial momentum variable.
* The wall terms are supported on tangential momentum conservation.
  They use the wall response multiplier at an internal momentum,
  applied between the two vertices (no radial conservation required).

The constants need not be tracked here since we calibrate later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory Plane
open scoped CartVolume

/-- We work on patches in the good domain; we take tensor amplitudes
compactly supported there. -/
structure Patch (a b c d : GravOsc) : Prop where
  ha : Test Set.univ a
  hb : Test Set.univ b
  hc : Test Set.univ c
  hd : Test Set.univ d
  sub : ((tsupport a ×ˢ tsupport b) ×ˢ (tsupport c ×ˢ tsupport d)) ⊆ good
  nonempty : ((tsupport a ×ˢ tsupport b) ×ˢ (tsupport c ×ˢ tsupport d)).Nonempty

structure PairPatch (a b : GravOsc) : Prop where
  ha : Test {x | rad x ≠ 0} a
  hb : Test {x | rad x ≠ 0} b
  sub : (tsupport a ×ˢ tsupport b) ⊆ {C | Clear C}

section

variable [AlgAPI]

def bulkTerm (φ : Quad → ℂ) : ℂ :=
  ∑ e : Branch, ∑ j ∈ Finset.range 3,
    deltaD fault (0, 1) j (fun X ↦ coeff (j+2) e X * φ (quadFlips e X))

def edge (a b : GravOsc) : V 3 → CM 3 :=
  pushD (fun C : Pr ↦ tang C.1 - tang C.2)
    (fun C ↦ (a C.1 * conj (b C.2)) • vertex false true C)

def wall (a b c d : GravOsc) : ℂ :=
  ∫ p, dot (edge a b p) (response p (edge c d (-p)))

def wallTerm : Quartic :=
  fun a b c d ↦ wall a c b d + wall b c a d

end

/-- The decomposition. -/
class BulkAPI [AlgAPI] [SecNorm] : Prop where
  decomp : ∃ cb cw : ℂ, ∀ ⦃a b c d⦄, Patch a b c d →
    actualB a b c d = cb * bulkTerm (tile (tensor a b) (tensor c d)) +
      cw * wallTerm a b c d
  integrable {a b c d} : PairPatch a b → PairPatch c d →
    Integrable fun p ↦ dot (edge a b p) (response p (edge c d (-p)))

/-! ## Patch restrictions -/

variable {a b c d : GravOsc}

theorem Good.clear {X} (h : Good X) {i j} (hne : i ≠ j) : Clear (leg i X, leg j X) :=
  ⟨h.rad_ne i, h.rad_ne j, h.transverse hne⟩

namespace Patch

theorem mk_good (h : Patch a b c d) {w x y z}
    (hw : w ∈ tsupport a) (hx : x ∈ tsupport b)
    (hy : y ∈ tsupport c) (hz : z ∈ tsupport d) :
    Good ((w, x), y, z) :=
  h.sub ⟨⟨hw, hx⟩, ⟨hy, hz⟩⟩

theorem first (h : Patch a b c d) : Test {x | rad x ≠ 0} a :=
  let ⟨_, hz⟩ := h.nonempty
  h.ha.on_tsupport.mono fun _ hx ↦ (h.mk_good hx hz.1.2 hz.2.1 hz.2.2).rad_ne 0

theorem second (h : Patch a b c d) : Test {x | rad x ≠ 0} b :=
  let ⟨_, hz⟩ := h.nonempty
  h.hb.on_tsupport.mono fun _ hx ↦ (h.mk_good hz.1.1 hx hz.2.1 hz.2.2).rad_ne 1

theorem third (h : Patch a b c d) : Test {x | rad x ≠ 0} c :=
  let ⟨_, hz⟩ := h.nonempty
  h.hc.on_tsupport.mono fun _ hx ↦ (h.mk_good hz.1.1 hz.1.2 hx hz.2.2).rad_ne 2

theorem fourth (h : Patch a b c d) : Test {x | rad x ≠ 0} d :=
  let ⟨_, hz⟩ := h.nonempty
  h.hd.on_tsupport.mono fun _ hx ↦ (h.mk_good hz.1.1 hz.1.2 hz.2.1 hx).rad_ne 3

theorem pair12 (h : Patch a b c d) : PairPatch a b :=
  let ⟨_, hz⟩ := h.nonempty
  ⟨h.first, h.second, fun _ hx ↦
    (h.mk_good hx.1 hx.2 hz.2.1 hz.2.2).clear (i := 0) (j := 1) (by decide)⟩

theorem pair13 (h : Patch a b c d) : PairPatch a c :=
  let ⟨_, hz⟩ := h.nonempty
  ⟨h.first, h.third, fun _ hx ↦
    (h.mk_good hx.1 hz.1.2 hx.2 hz.2.2).clear (i := 0) (j := 2) (by decide)⟩

theorem pair14 (h : Patch a b c d) : PairPatch a d :=
  let ⟨_, hz⟩ := h.nonempty
  ⟨h.first, h.fourth, fun _ hx ↦
    (h.mk_good hx.1 hz.1.2 hz.2.1 hx.2).clear (i := 0) (j := 3) (by decide)⟩

theorem pair23 (h : Patch a b c d) : PairPatch b c :=
  let ⟨_, hz⟩ := h.nonempty
  ⟨h.second, h.third, fun _ hx ↦
    (h.mk_good hz.1.1 hx.1 hx.2 hz.2.2).clear (i := 1) (j := 2) (by decide)⟩

theorem pair24 (h : Patch a b c d) : PairPatch b d :=
  let ⟨_, hz⟩ := h.nonempty
  ⟨h.second, h.fourth, fun _ hx ↦
    (h.mk_good hz.1.1 hx.1 hz.2.1 hx.2).clear (i := 1) (j := 3) (by decide)⟩

theorem pair34 (h : Patch a b c d) : PairPatch c d :=
  let ⟨_, hz⟩ := h.nonempty
  ⟨h.third, h.fourth, fun _ hx ↦
    (h.mk_good hz.1.1 hz.1.2 hx.1 hx.2).clear (i := 2) (j := 3) (by decide)⟩

theorem test (h : Patch a b c d) : Test good (tile (tensor a b) (tensor c d)) :=
  ((h.ha.on_tsupport.tensor_mul h.hb.on_tsupport).tensor_mul
    (h.hc.on_tsupport.tensor_mul h.hd.on_tsupport).conj).mono h.sub

end Patch

namespace Plane

theorem test_quad {φ : Quad → ℂ} (h : Test good φ) (e : Branch) :
    Test good (fun X ↦ φ (quadFlips e X)) :=
  (h.pre (ortho_quadFlips e).equiv).mono fun X (hx : Good (quadFlips e X)) ↦ by
    change Good X
    simpa only [quadFlips_quadFlips] using hx.mirror e

theorem test_coeff [AlgAPI] {φ : Quad → ℂ} (h : Test good φ) (j : ℕ) (e : Branch) :
    Test good (fun X ↦ coeff j e X * φ (quadFlips e X)) :=
  (test_quad h e).mul_left (fun _ hx ↦ smooth_coeff j e hx)

/-! ## Vertex and edge -/

theorem plane_A_phys (o e : Bool) (x : V 4) :
    (plane o e (mirror e x)).A =
      ((plane o e (mirror e x)).b ^ 3)⁻¹ • zsq (mirror o x) := by
  rw [plane_A, ← mirror_xor]
  have : ((e ^^ o) ^^ e) = o := by cases e <;> cases o <;> rfl
  rw [this]

private theorem leg_phase (o e : Bool) (x : V 4) (t : ℝ) :
    let l := plane o e (mirror e x)
    plane o e (mirror e (Spin.phase t x)) =
      (l.k, l.b, cis (signAct o t) ^ 4 • l.A) := by
  have hk : (plane o e (mirror e (Spin.phase t x))).k = (plane o e (mirror e x)).k := by
    simp only [plane_k, tang_mirror, tang_phase]
  have hb : (plane o e (mirror e (Spin.phase t x))).b = (plane o e (mirror e x)).b := by
    simp only [plane_b, rad_mirror, rad_phase]
  dsimp only
  apply Leg.ext
  · exact hk
  · exact hb
  change _ = cis _ ^ 4 • (plane o e (mirror e x)).A
  rw [plane_A_phys, hb, plane_A_phys, mirror_phase, zsq_phase, smul_comm]

theorem vertex_phase [AlgAPI] (t : ℝ × ℝ) (C : Pr) :
    vertex false true (phases t C) = cis (4 * (t.1 - t.2)) • vertex false true C := by
  rw [vertex, wallMatrix, wallMatrix, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [phases]
  rw [leg_phase, leg_phase, AlgAPI.solve_smul, ← mul_pow, ← cis_add, ← cis_nat_mul]
  rfl

def side (o p : Bool) (C : Pr) : V 3 :=
  negate o (tang C.1) + negate p (tang C.2)

theorem side_flips (o p : Bool) (e : Signs) (C : Pr) :
    side o p (flips e C) = side o p C := by
  simp only [side, flips, tang_mirror]

private theorem minkSq_negate (o : Bool) (k : V 3) : minkSq (negate o k) = minkSq k := by
  cases o
  · rfl
  · rw [negate_true, minkSq, (bil_mink.left _).map_neg, (bil_mink.right _).map_neg, neg_neg]
    rfl

theorem Clear.side_ne {C : Pr} (h : Clear C) (o p : Bool) : side o p C ≠ 0 := by
  intro he
  have he' := eq_neg_of_add_eq_zero_left he
  apply h.transverse.rad_ne
  rw [← sq_eq_sq_iff_abs_eq_abs, ← neg_inj, ← minkSq_tang, ← minkSq_tang,
    ← minkSq_negate o, he', ← negate_true, minkSq_negate, minkSq_negate]

theorem Clear.side_timelike {C : Pr} (h : Clear C) (o : Bool) : minkSq (side o o C) < 0 := by
  rw [side, ← (lin_negate o).map_add, minkSq_negate]
  have hp : 0 < Complex.normSq (bracket C.1 C.2) :=
    Complex.normSq_pos.mpr h.transverse.plain
  exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _))
    ((minkSq_tang_add ..).trans_lt (neg_neg_of_pos hp))

theorem test_amp {U} {a : GravOsc} (h : Test U a) (o : Bool) : Test U (amp o a) := by
  cases o
  · exact h
  · exact h.conj

/-- Amplitude of a pair in physical variables. -/
def dyad (o p : Bool) (a b : GravOsc) : PairFn :=
  tensor (amp o a) (amp p b)

variable [AlgAPI]

def vertexAmp (o p : Bool) (a b : GravOsc) (C : Pr) : CM 3 :=
  dyad o p a b C • vertex o p C

/-- Like `edge`, but for any in/out types. -/
def link (o p : Bool) (a b : GravOsc) : V 3 → CM 3 :=
  pushD (side o p) (vertexAmp o p a b)

theorem link_edge (a b : GravOsc) : link false true a b = edge a b := rfl

end Plane

namespace PairPatch

theorem test' (h : PairPatch a b) (o p : Bool) :
    Test (tsupport a ×ˢ tsupport b) (dyad o p a b) :=
  (test_amp h.ha.on_tsupport o).tensor_mul (test_amp h.hb.on_tsupport p)

theorem test (h : PairPatch a b) (o p : Bool) :
    Test {C | Clear C} (dyad o p a b) :=
  (h.test' ..).mono h.sub

theorem test_vertex [AlgAPI] (h : PairPatch a b) (o p : Bool) :
    Test {C | Clear C} (vertexAmp o p a b) :=
  (h.test o p).smul_right (fun _ hx ↦ smooth_vertex o p hx)

end PairPatch

namespace Plane

theorem isOpen_clear : IsOpen {C | Clear C} := by
  rw [isOpen_iff_mem_nhds]
  intro C h
  change Clear C at h
  filter_upwards [isOpen_transverse.mem_nhds h.transverse,
    (isOpen_ne_fun (qua_rad.continuous.comp continuous_fst) continuous_const).mem_nhds h.fst,
    (isOpen_ne_fun (qua_rad.continuous.comp continuous_snd) continuous_const).mem_nhds h.snd]
    with X h₁ h₂ h₃
  exact ⟨h₂, h₃, h₁⟩

theorem pair_fst (o p : Bool) (C : Pr) : (pairMom o p C).1 = side o p C := by
  cases o <;> cases p <;> rfl

theorem sub_fault : Submerses good fault :=
  ⟨isOpen_good, qua_fault.contDiff.contDiffOn, fun _ ↦ surj_fault⟩

theorem sub_pairMom (o p : Bool) : Submerses {C | Clear C} (pairMom o p) :=
  ⟨isOpen_clear, (qua_pairMom ..).contDiff.contDiffOn, fun _ h ↦
    surj_pairMom (Clear.transverse h).plain o p⟩

theorem sub_side (o p : Bool) : Submerses {C | Clear C} (side o p) := by
  let L := ContinuousLinearMap.fst ℝ (V 3) ℝ
  have h : Submerses Set.univ L :=
    ⟨isOpen_univ, L.contDiff.contDiffOn, fun _ _ ↦ by rw [L.fderiv]; exact fun y ↦ ⟨(y, 0), rfl⟩⟩
  have e : side o p = L ∘ (pairMom o p) := funext fun _ ↦ (pair_fst ..).symm
  rw [e]
  exact h.comp (sub_pairMom ..) (Set.mapsTo_univ ..)

end Plane

variable [AlgAPI] [SchAPI]

namespace PairPatch

theorem test_link_image (h : PairPatch a b) (o p : Bool) :
    Test (side o p '' (tsupport a ×ˢ tsupport b)) (link o p a b) :=
  have hv : Test (tsupport a ×ˢ tsupport b) (vertexAmp o p a b) :=
    (h.test' ..).smul_right (fun _ hx ↦ smooth_vertex o p (h.sub hx))
  ((sub_side ..).test_push (h.test_vertex ..)).mono (Set.image_mono hv.sub)

theorem test_link (h : PairPatch a b) (o p : Bool) : Test {k | k ≠ 0} (link o p a b) := by
  refine (h.test_link_image o p).mono ?_
  rintro _ ⟨_, hx, rfl⟩
  exact Clear.side_ne (h.sub hx) o p

theorem test_edge (h : PairPatch a b) : Test {k | k ≠ 0} (edge a b) :=
  h.test_link false true

theorem test_link_like (h : PairPatch a b) (o : Bool) :
    Test {k | minkSq k < 0} (link o o a b) := by
  refine (h.test_link_image ..).mono ?_
  rintro _ ⟨_, hx, rfl⟩
  exact Clear.side_timelike (h.sub hx) o

theorem link_symm (h : PairPatch a b) (o p : Bool) (k) :
    (link o p a b k).IsSymm := by
  let L := (transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℂ).toLinearMap.toContinuousLinearMap
  have e : (fun C => L (vertexAmp o p a b C)) = vertexAmp o p a b := by
    funext C
    change (vertexAmp o p a b C)ᵀ = _
    rw [vertexAmp, transpose_smul, (vertex_symm ..).eq]
  have post := (sub_side o p).push_post (h.test_vertex o p) L
  rw [e] at post
  exact congrFun post.symm k

theorem edge_symm (h : PairPatch a b) (k) : (edge a b k).IsSymm :=
  h.link_symm false true k

end PairPatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
