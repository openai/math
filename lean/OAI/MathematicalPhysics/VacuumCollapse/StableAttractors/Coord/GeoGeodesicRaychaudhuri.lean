module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoLorentzComplete -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Expansion of a parametrized null hypersurface

We work in adapted parameters `(generator time, angle)` (all locally ℝ-valued), the time
vector spanning the kernel of the induced metric. We get geodesics automatically, albeit
in a non-affine parameter. We derive Raychaudhuri in this same convenient gauge: lowercase
`expansion` is tr χ and χ itself is defined kinematically as half the time derivative of
the section metric. Derivatives up to e.g. a starting section make sense by unique tangent
data; the metric pullback need only be null within this set. Finally under null convergence,
a net gain of area density along a generator implies strictly positive initial expansion.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions
open scoped Est TensRing

open _root_.Function Set _root_.Filter Topology

variable (G : X 4 → Mat 4) (F : X 3 → X 4)

def sectionGram (x : X 3) : Mat 2 := (pullMetric F G x).slice

def nullChi (x : X 3) : Mat 2 := (2 : ℝ)⁻¹ • pd 0 (sectionGram G F) x

def expansion (x : X 3) : ℝ := (sectionGram G F x).trace (nullChi G F x)

def inaffinity (x : X 3) : ℝ :=
  let v := pd 0 F x
  (v ⬝ᵥ D G F (axis (X 3) 0) (pd 0 F) x) / (v ⬝ᵥ v)

/-- The first parameter direction generates, and the other two give a section. -/
structure NullSlice (x : X 3) : Prop where
  ne : pd 0 F x ≠ 0
  normal : ∀ i, (G (F x)).bil (pd 0 F x) (pd i F x) = 0
  pos : (sectionGram G F x).PosDef

variable {G F} {x : X 3} {S : Set (X 3)}

-- begin internal

open Mat

-- end internal

lemma NullSlice.of_injective (hl : IsLorentz (G (F x)))
    (hn : ∀ i, (G (F x)).bil (pd 0 F x) (pd i F x) = 0)
    (hi : Injective (fderiv ℝ F x)) :
    NullSlice G F x := /-impl-/ by
  have ne : pd 0 F x ≠ 0 := by
    rw [pd, ← map_zero (fderiv ℝ F x)]
    exact fun e => by simpa using congrFun (hi e) 0
  refine ⟨ne, hn, ?_⟩
  unfold sectionGram pullMetric
  apply (slice_pos_iff (hl.symm.pull (jac F x))).mpr
  intro v hv h0
  rw [pull_bil]
  by_contra! hz
  have orth : (G (F x)).bil (pd 0 F x) ((jac F x).mv v) = 0 := by
    unfold bil at hn
    simp only [bil, mv_apply, jac_apply]
    tens_ring [hn]
  obtain ⟨a, ha⟩ := hl.ortho_causal (hn 0).le hz ne orth
  rw [jac_mv, pd, ← map_smul] at ha
  obtain rfl := hi ha
  have ha : a = 0 := by simpa using h0
  exact hv (by simp [ha])

/-! ## Screen algebra

If `A` has columns in the orthogonal complement of a null vector,
and has nonsingular two-by-two Gram matrix `γ`, then we can expand any
orthogonal vector in screen coordinates modulo the null direction.
-/

structure Screen (g : Mat 4) (v : X 4) (A : Mat 4 2) (γ : Mat 2) : Prop where
  metric : g.IsMetric
  ne : v ≠ 0
  null : g.bil v v = 0
  orth : (A.tp.mm g).mv v = 0
  gram : g.pull A = γ
  gramMetric : γ.IsMetric

namespace Screen

variable {g : Mat 4} {v : X 4} {A : Mat 4 2} {γ : Mat 2}

-- begin internal

private lemma orth_mv (h : Screen g v A γ) (y : X 2) : g.bil v (A.mv y) = 0 := by
  rw [h.metric.symm.bil, bil_eq_dot, dotProduct_comm, ← dot_tp_mv, ← mm_mv, h.orth, dotProduct_zero]

private lemma decompose (h : Screen g v A γ) (u : X 4) (hu : g.bil v u = 0) :
    ∃ a : ℝ, u = a • v + A.mv (γ.inv.mv ((A.tp.mm g).mv u)) := by
  let n := g.inv.mv v
  have ne : g.bil v n ≠ 0 := by
    rw [h.metric.bil_inv_mv_right]
    exact dotProduct_self_eq_zero.not.mpr h.ne
  let B : X 4 →ₗ[ℝ] X 4 :=
    { toFun := fun x => x 0 • n + (X.tail x 0 • v + A.mv (X.tail (X.tail x)))
      map_add' := by
        intros
        simp only [Pi.add_apply, add_smul, X.tail_add, mv_add]
        abel
      map_smul' := by intros; simp [smul_add, smul_smul] }
  have red (x) (hx : g.bil v (B x) = 0) :
      x 0 = 0 ∧ B x = X.tail x 0 • v + A.mv (X.tail (X.tail x)) ∧
      γ.inv.mv ((A.tp.mm g).mv (B x)) = X.tail (X.tail x) := by
    have hz : x 0 = 0 := by
      simpa [B, bil_add_right, h.null, h.orth_mv, ne] using hx
    have bx : B x = X.tail x 0 • v + A.mv (X.tail (X.tail x)) := by simp [B, hz]
    refine ⟨hz, bx, ?_⟩
    have e : (A.tp.mm g).mm A = γ := by simpa [pull, mm_assoc] using h.gram
    rw [bx, mv_add, mv_smul, h.orth, smul_zero, zero_add, ← mm_mv _ A, e,
      inv_mv_mv h.gramMetric.det]
  have hi : Injective B := by
    rw [injective_iff_map_eq_zero B]
    intro x hx
    obtain ⟨hz, bx, tx⟩ := red x (by simp [hx])
    have tz : x.tail.tail = 0 := by simpa [hx] using tx.symm
    have sz : x.tail 0 = 0 := by simpa [hx, tz, h.ne] using bx.symm
    exact X.ext_tail hz (X.ext_tail sz tz)
  obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective hi u
  obtain ⟨_, bx, tx⟩ := red x hu
  exact ⟨x.tail 0, by rw [tx]; exact bx⟩

private lemma pair (h : Screen g v A γ) {x y : X 4}
    (hx : g.bil v x = 0) (hy : g.bil v y = 0) :
    g.bil x y = γ.inv.bil ((A.tp.mm g).mv x) ((A.tp.mm g).mv y) := by
  obtain ⟨a, e⟩ := h.decompose y hy
  nth_rw 1 [h.metric.symm.bil, e]
  rw [bil_add_left, bil_smul_left, hx, smul_zero, zero_add, bil_eq_dot, bil_eq_dot,
    dotProduct_comm, ← dot_tp_mv, ← mm_mv A.tp, dotProduct_comm]

-- Trace an endomorphism on the screen instead of the whole space. Subtract its
-- screen projection: the remainder maps into span(v) and annihilates it.

private lemma trace (h : Screen g v A γ) (T : Mat 4) (hv : T.mv v = 0)
    (hT : ∀ u, g.bil v (T.mv u) = 0) :
    T.tr = γ.trace ((A.tp.mm g).mm (T.mm A)) := by
  let C := A.tp.mm g
  let B := γ.inv.mm C
  let P := A.mm (B.mm T)
  let U := T - P
  have uv : U.mv v = 0 := by simp [U, P, sub_mv, mm_mv, hv]
  have hu : U.tr = 0 := by
    have rank1 (j : Fin 4) : ∃ a : ℝ, ∀ i, U i j = a * v i := by
      obtain ⟨a, e⟩ := h.decompose _ (hT (axis _ j))
      have eu : U.mv (axis _ j) = a • v := by
        simp only [U, P, B, sub_mv, mm_mv]
        exact sub_eq_iff_eq_add.mpr e
      exact ⟨a, fun i => by rw [← mv_axis_apply U j i, eu]; rfl⟩
    choose a ha using rank1
    have hz : U.tr • v = 0 := by
      rw [← uv]
      funext i
      simp only [tr, mv_apply, Pi.smul_apply, ha]
      tens_ring
    exact (smul_eq_zero.mp hz).resolve_right h.ne
  have e : U.tr = T.tr - P.tr := by simp [tr, U, Finset.sum_sub_distrib]
  rw [sub_eq_zero.mp (e.symm.trans hu)]
  change P.tr = γ.trace (C.mm (T.mm A))
  unfold P B tr Mat.trace mm
  tens_ring [h.gramMetric.symm.inv]

-- end internal

lemma trace_curv {x : X 4} (h : Screen (G x) v A γ) (hg : MetricAt 2 G x) :
    γ.trace (fun i j => (G x).bil ((curvOp G x v (A.tp i)).mv v) (A.tp j)) =
      -(ric G x).bil v v := /-impl-/ by
  rw [← tidalOp_tr, h.trace _ (tidalOp_self ..) (tidalOp_orth hg v)]
  simp_rw [← tidalOp_mv]
  unfold Mat.trace bil mv mm tp
  tens_ring [hg.isMetric.symm, h.gramMetric.symm.inv]

end Screen

/-! ## The pregeodesic equation -/

-- begin internal

private def tangents (F : X 3 → X 4) (x : X 3) : Mat 4 2 :=
  fun i j => pd j.succ F x i

private lemma sectionGram_eq (i j : Fin 2) :
    sectionGram G F x i j = (G (F x)).bil (pd i.succ F x) (pd j.succ F x) :=
  pullMetric_apply _ _ _ _ _

private lemma section_reg {k : ℕ∞} (hg : MetricAt k G (F x)) (hf : CAt (k+1) F x) :
    CAt k (sectionGram G F) x := by
  have : sectionGram G F =
      fun y i j => (G (F y)).bil (pd i.succ F y) (pd j.succ F y) :=
    funext fun _ => funext fun _ => funext fun _ => sectionGram_eq _ _
  rw [this]
  est [hg.reg]

private structure SliceAt (G : X 4 → Mat 4) (F : X 3 → X 4) (k : ℕ∞)
    (S : Set (X 3)) (x : X 3) : Prop where
  metric : MetricAt k G (F x)
  reg : CAt (k+1) F x
  unique : UniqueDiffOn ℝ S
  mem : x ∈ S
  slice : ∀ y ∈ S, NullSlice G F y

private def dd (G : X 4 → Mat 4) (F : X 3 → X 4) (i j : Fin 3) :=
  D G F (axis (X 3) i) (pd j F)

private lemma SliceAt.at_x {k : ℕ∞} (h : SliceAt G F k S x) :
    NullSlice G F x := h.slice _ h.mem

private lemma tangent_bil (u : X 4) (i : Fin 2) :
    ((tangents F x).tp.mm (G (F x))).mv u i = (G (F x)).bil (pd i.succ F x) u := by
  unfold tangents mv mm tp bil
  tens_ring

private lemma SliceAt.screen {k : ℕ∞} (h : SliceAt G F k S x) :
    Screen (G (F x)) (pd 0 F x) (tangents F x) (sectionGram G F x) := by
  refine ⟨h.metric.isMetric, h.at_x.ne, h.at_x.normal 0, ?_, ?_, h.at_x.pos.isMetric⟩
  · funext i
    rw [tangent_bil, h.metric.isMetric.symm.bil, h.at_x.normal]
    rfl
  · funext i j
    rw [sectionGram_eq]
    exact (bil_col _ (tangents F x) i j).symm

private lemma SliceAt.pd_congr {k : ℕ∞} (h : SliceAt G F k S x)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) {f g : X 3 → E} (hf : CAt 1 f x) (hg : CAt 1 g x)
    (he : f =ᶠ[𝓝[S] x] g) : pd i f x = pd i g x := by
  have hu := h.unique _ h.mem
  unfold pd
  rw [← hf.diff1.fderivWithin hu, he.fderivWithin_eq (he.self_of_nhdsWithin h.mem),
    hg.diff1.fderivWithin hu]

private lemma SliceAt.dd_symm (h : SliceAt G F 1 S x) (i j : Fin 3) :
    dd G F i j x = dd G F j i x :=
  D_symm h.reg h.metric _ _

private lemma SliceAt.pd_pair (h : SliceAt G F 1 S x) (i : Fin 3)
    {Y Z : X 3 → X 4} (hy : CAt 1 Y x) (hz : CAt 1 Z x) :
    pd i (fun y => (G (F y)).bil (Y y) (Z y)) x =
      (G (F x)).bil (D G F (axis _ i) Y x) (Z x) +
      (G (F x)).bil (Y x) (D G F (axis _ i) Z x) :=
  D_bil (h.reg.diff (by decide)) hy.diff1 hz.diff1 h.metric _

private lemma SliceAt.weingarten (h : SliceAt G F 1 S x) (i j : Fin 3) :
    (G (F x)).bil (dd G F i 0 x) (pd j F x) =
      -(G (F x)).bil (pd 0 F x) (dd G F i j x) := by
  rw [eq_neg_iff_add_eq_zero, dd, dd,
    ← h.pd_pair i (h.reg.pd 0 le_rfl) (h.reg.pd j le_rfl)]
  rw [h.pd_congr i (g := fun _ => 0) _ (.const 0)]
  · simp
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    exact (h.slice y hy).normal j
  · est [h.metric.reg, h.reg]

private lemma SliceAt.dd_orth (h : SliceAt G F 1 S x) (i : Fin 3) :
    (G (F x)).bil (pd 0 F x) (dd G F i 0 x) = 0 := by
  have e := h.weingarten i 0
  rw [h.screen.metric.symm.bil] at e
  linarith only [e]

private lemma SliceAt.accel (h : SliceAt G F 1 S x) :
    dd G F 0 0 x = inaffinity G F x • pd 0 F x := by
  have e : ((tangents F x).tp.mm (G (F x))).mv (dd G F 0 0 x) = 0 := by
    funext i
    rw [tangent_bil, h.screen.metric.symm.bil, h.weingarten, h.dd_symm, h.dd_orth, neg_zero]
    rfl
  obtain ⟨a, ha⟩ := h.screen.decompose _ (h.dd_orth 0)
  rw [e, mv_zero, mv_zero, add_zero] at ha
  have hk : inaffinity G F x = a := by
    change (pd 0 F x ⬝ᵥ dd G F 0 0 x) / _ = _
    rw [ha, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ (dotProduct_self_eq_zero.not.mpr h.screen.ne)]
  rw [hk]
  exact ha

-- end internal

lemma pregeodesic (hg : MetricAt 1 G (F x)) (hf : CAt 2 F x)
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (hn : ∀ y ∈ S, NullSlice G F y) :
    D G F (axis (X 3) 0) (pd 0 F) x = inaffinity G F x • pd 0 F x := /-impl-/
  SliceAt.accel (S := S) ⟨hg, hf, hu, hx, hn⟩

/-! ## Evolution of χ and its trace -/

-- begin internal

private lemma SliceAt.chi (h : SliceAt G F 1 S x) (i j : Fin 2) :
    nullChi G F x i j = (G (F x)).bil (dd G F i.succ 0 x) (pd j.succ F x) := by
  simp only [nullChi, Pi.smul_apply, smul_eq_mul,
    ← pd_mat_entry _ (section_reg h.metric h.reg).diff1,
    sectionGram_eq, h.pd_pair 0 (h.reg.pd i.succ le_rfl) (h.reg.pd j.succ le_rfl)]
  rw [← dd, ← dd, h.screen.metric.symm.bil (pd i.succ F x), h.dd_symm 0, h.dd_symm 0,
    h.weingarten, h.weingarten, h.dd_symm j.succ]
  ring

private lemma SliceAt.screen_component (h : SliceAt G F 1 S x) (i : Fin 2) :
    ((tangents F x).tp.mm (G (F x))).mv (dd G F i.succ 0 x) = nullChi G F x i :=
  funext fun _ => by rw [tangent_bil, h.chi, h.screen.metric.symm.bil]

private lemma SliceAt.low (h : SliceAt G F 2 S x) : SliceAt G F 1 S x :=
  ⟨h.metric.lower (by decide), h.reg.lower (by decide), h.unique, h.mem, h.slice⟩

private lemma SliceAt.ev (h : SliceAt G F 1 S x) :
    ∀ᶠ y in 𝓝[S] x, SliceAt G F 1 S y := by
  filter_upwards [eventually_mem_nhdsWithin,
    h.reg.continuousAt.continuousWithinAt.eventually (h.metric.ev (by simp)),
    (h.reg.ev (by simp)).filter_mono nhdsWithin_le_nhds] with y hy hmy hf
  exact ⟨hmy, hf, h.unique, hy, h.slice⟩

private lemma SliceAt.dd_reg (h : SliceAt G F 2 S x) (i j : Fin 3) :
    CAt 1 (dd G F i j) x :=
  D_reg (h.reg.lower (by decide)) (h.reg.pd j le_rfl) h.metric _

private lemma SliceAt.chi_reg (h : SliceAt G F 2 S x) : CAt 1 (nullChi G F) x := by
  unfold nullChi
  est [section_reg h.metric h.reg]

private lemma SliceAt.dd_pair_reg (h : SliceAt G F 2 S x) (i j : Fin 3) :
    CAt 1 (fun y => (G (F y)).bil (dd G F i 0 y) (pd j F y)) x := by
  est [h.metric.reg, h.reg, h.dd_reg i 0]

-- D_i(κV) tested against e_j gives κχ_ij, since V is normal; we can even avoid ∂κ.

private lemma SliceAt.d_accel (h : SliceAt G F 2 S x) (i j : Fin 2) :
    (G (F x)).bil (D G F (axis _ i.succ) (dd G F 0 0) x) (pd j.succ F x) =
      inaffinity G F x * nullChi G F x i j := by
  have he := h.pd_congr i.succ (h.dd_pair_reg 0 j.succ) (.const 0) (by
    filter_upwards [h.low.ev] with y hy
    rw [hy.accel, bil_smul_left, hy.at_x.normal, smul_zero])
  rw [h.low.pd_pair _ (h.dd_reg 0 0) (h.low.reg.pd j.succ le_rfl),
    h.low.accel, bil_smul_left, smul_eq_mul, ← dd,
    pd_const] at he
  rw [h.low.chi, h.low.weingarten, mul_neg]
  exact eq_neg_iff_add_eq_zero.mpr he

private def chiSquare (γ χ : Mat 2) : Mat 2 :=
  fun i j => γ.inv.bil (χ i) (χ j)

private def tidal (G : X 4 → Mat 4) (F : X 3 → X 4) (x : X 3) : Mat 2 :=
  fun i j => (G (F x)).bil
    ((curvOp G (F x) (pd 0 F x) (pd i.succ F x)).mv (pd 0 F x)) (pd j.succ F x)

-- Differentiate χ_ij = g(D_i V, e_j) along the generator. Commuting costs curvature;
-- the product term g(D_i V, D_j V) reduces to a pair on the screen.

private lemma SliceAt.evolution (h : SliceAt G F 2 S x) :
    pd 0 (nullChi G F) x =
      inaffinity G F x • nullChi G F x + tidal G F x +
        chiSquare (sectionGram G F x) (nullChi G F x) := by
  funext i j
  have comm : D G F (axis _ 0) (dd G F i.succ 0) x =
      D G F (axis _ i.succ) (dd G F 0 0) x +
      (curvOp G (F x) (pd 0 F x) (pd i.succ F x)).mv (pd 0 F x) := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact D_comm (h.reg.lower (by decide)) (h.reg.pd 0 le_rfl) h.metric _ _
  rw [← pd_mat_entry _ h.chi_reg.diff1,
    h.pd_congr _ _ (h.dd_pair_reg i.succ j.succ)
      (h.low.ev.mono fun _ hy => hy.chi i j),
    h.low.pd_pair _ (h.dd_reg i.succ 0) (h.low.reg.pd j.succ le_rfl),
    comm, bil_add_left, h.d_accel, ← dd, h.low.dd_symm 0,
    h.screen.pair (h.low.dd_orth _) (h.low.dd_orth _),
    h.low.screen_component, h.low.screen_component]
  · rfl
  · est [h.chi_reg]

private lemma pd_trace (γ χ : X 3 → Mat 2) (hg : CAt 1 γ x) (hc : CAt 1 χ x)
    (hm : (γ x).IsMetric) (he : pd 0 γ x = (2 : ℝ) • χ x) :
    pd 0 (fun y => (γ y).trace (χ y)) x = (γ x).trace (pd 0 χ x) - 2 * (γ x).pair (χ x) (χ x) := by
  have mg := Moves.of_diff (v := axis _ 0) hg.diff1
  have mc := Moves.of_diff (v := axis _ 0) hc.diff1
  unfold pd Mat.trace
  have dne := hm.det
  open scoped PathEst in
  have e := variation (fun y => ∑ i, ∑ j, (γ y).inv i j * χ y i j) x (axis _ 0)
  unfold pd at he
  rw [e.velocity, he]
  simp only [dInv, mm_apply, pair, Pi.neg_apply, Pi.smul_apply]
  tens_ring [hm.symm.inv]

private lemma trace_sq (γ χ : Mat 2) :
    γ.trace (chiSquare γ χ) = γ.pair χ χ := by
  unfold Mat.trace chiSquare bil pair
  tens_ring

private lemma pd_section : pd 0 (sectionGram G F) x = (2 : ℝ) • nullChi G F x := by
  rw [nullChi, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

-- end internal

lemma raychaudhuri (hg : MetricAt 2 G (F x)) (hf : CAt 3 F x)
    (hu : UniqueDiffOn ℝ S) (hx : x ∈ S) (hn : ∀ y ∈ S, NullSlice G F y) :
    pd 0 (expansion G F) x =
      inaffinity G F x * expansion G F x -
      (sectionGram G F x).pair (nullChi G F x) (nullChi G F x) -
      (ric G (F x)).bil (pd 0 F x) (pd 0 F x) := /-impl-/ by
  have h : SliceAt G F 2 S x := ⟨hg, hf, hu, hx, hn⟩
  have tt : (sectionGram G F x).trace (tidal G F x) = -(ric G (F x)).bil (pd 0 F x) (pd 0 F x) :=
    h.screen.trace_curv hg
  unfold expansion
  rw [pd_trace _ _ (section_reg h.low.metric h.low.reg) h.chi_reg h.screen.gramMetric pd_section,
    h.evolution, trace_add, trace_add, trace_smul, tt, trace_sq]
  ring

lemma pd_det_sectionGram (hg : MetricAt 1 G (F x)) (hf : CAt 2 F x)
    (hn : NullSlice G F x) :
    pd 0 (fun x => (sectionGram G F x).det) x =
      2 * expansion G F x * (sectionGram G F x).det := /-impl-/ by
  rw [pd_det _ (section_reg hg hf).diff1 hn.pos.det, pd_section]
  simp only [tr, mm_apply, Pi.smul_apply, expansion, Mat.trace]
  tens_ring [hn.pos.symm.inv]

/-! ## Application to area growth -/

-- begin internal

private lemma stays_nonpos {s t : ℝ} {θ dθ κ : ℝ → ℝ} (hκ : ContinuousOn κ (Icc s t))
    (hd : ∀ r ∈ Icc s t, HasDerivAt θ (dθ r) r)
    (hle : ∀ r ∈ Icc s t, dθ r ≤ κ r * θ r) (hθ : θ s ≤ 0) :
    ∀ r ∈ Icc s t, θ r ≤ 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hκ
  have hc : ContinuousOn θ (Icc s t) :=
    fun _ hr => (hd _ hr).continuousAt.continuousWithinAt
  intro r hr
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let B x := ε * Real.exp ((M+1)*(x-r))
  have bpos x : 0 < B x := by unfold B; positivity
  have bd x : HasDerivAt B ((M+1) * B x) x := by
    unfold B
    refine ((((hasDerivAt_id' x).sub_const r).const_mul (M+1)).exp.const_mul ε).congr_deriv ?_
    ring
  have z : θ r ≤ B r := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := dθ) hc
      (fun _ hx => (hd _ (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (hθ.trans (bpos s).le) (B' := fun x => (M+1)*B x) bd ?_ hr
    intro x hx he
    have hx' := Ico_subset_Icc_self hx
    apply (hle x hx').trans_lt
    rw [he]
    exact mul_lt_mul_of_pos_right ((hM ⟨x, hx', rfl⟩).trans_lt (lt_add_one _)) (bpos x)
  simpa [B] using z

private lemma pair_nonneg {n : ℕ} {γ : Mat n} (h : γ.PosDef) (χ : Mat n) : 0 ≤ γ.pair χ χ := by
  rw [← pair_pull (A := γ.chol.inv) _ _ _ (by simpa using h.det_chol_pos.ne'), h.pull_chol_inv]
  simp only [pair, Mat.inv_one, Mat.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma SliceAt.expansion_reg (h : SliceAt G F 2 S x) : CAt 1 (expansion G F) x := by
  unfold expansion Mat.trace
  est [section_reg h.low.metric h.low.reg, h.chi_reg]
  exact h.screen.gramMetric.det

private lemma SliceAt.κ_reg (h : SliceAt G F 2 S x) : CAt 1 (inaffinity G F) x := by
  unfold inaffinity
  simp only
  est [h.reg]
  · exact h.dd_reg 0 0
  exact dotProduct_self_eq_zero.not.mpr h.screen.ne

-- end internal

lemma pd_det_sectionGram_pos {s t : ℝ} {z : X 2}
    (hst : s ≤ t) (hu : UniqueDiffOn ℝ S) (hx : ∀ r ∈ Icc s t, X.cons r z ∈ S)
    (hn : ∀ y ∈ S, NullSlice G F y)
    (hg : ∀ r ∈ Icc s t, MetricAt 2 G (F (X.cons r z)))
    (hf : ∀ r ∈ Icc s t, CAt 3 F (X.cons r z))
    (hr : ∀ r ∈ Icc s t, let x := X.cons r z; 0 ≤ (ric G (F x)).bil (pd 0 F x) (pd 0 F x))
    (hi : (sectionGram G F (X.cons s z)).det < (sectionGram G F (X.cons t z)).det) :
    0 < pd 0 (fun x => (sectionGram G F x).det) (X.cons s z) := /-impl-/ by
  let q := fun r => X.cons r z
  have h r (he : r ∈ Icc s t) : SliceAt G F 2 S (q r) :=
    ⟨hg r he, hf r he, hu, hx r he, hn⟩
  let θ := expansion G F
  let κ := inaffinity G F
  let d := fun x => (sectionGram G F x).det
  have dpos r he : 0 < d (q r) := (h r he).at_x.pos.det_pos
  have hd r he : pd 0 d (q r) = 2 * θ (q r) * d (q r) :=
    pd_det_sectionGram (h r he).low.metric (h r he).low.reg (h r he).at_x
  have hs := left_mem_Icc.mpr hst
  rw [hd s hs]
  suffices hp : 0 < θ (q s) from mul_pos (by positivity) (dpos s hs)
  by_contra! h0
  have hθ : ∀ r ∈ Icc s t, θ (q r) ≤ 0 := by
    refine stays_nonpos (dθ := pd 0 θ ∘ q) (κ := κ ∘ q) ?_ ?_ ?_ h0
    · exact fun r he => ((h r he).κ_reg.continuousAt.comp
        (X.hasDerivAt_time r z).continuousAt).continuousWithinAt
    · exact fun r he => (h r he).expansion_reg.diff1.along_time
    · intro r he
      exact (raychaudhuri (hg r he) (hf r he) hu (hx r he) hn).trans_le
        ((sub_le_self _ (hr r he)).trans (sub_le_self _ (pair_nonneg (h r he).at_x.pos _)))
  have ha : AntitoneOn (d ∘ q) (Icc s t) := by
    have diff r (he : r ∈ Icc s t) : HasDerivAt (d ∘ q) (pd 0 d (q r)) r := by
      have reg : CAt 1 d (q r) := by
        unfold d
        est [section_reg (h r he).low.metric (h r he).low.reg]
      exact reg.diff1.along_time
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => pd 0 d (q r))
      (convex_Icc _ _) (fun _ he => (diff _ he).continuousAt.continuousWithinAt)
      (fun _ he => (diff _ (interior_subset he)).hasDerivWithinAt) ?_
    intro r hr'
    have he := interior_subset hr'
    rw [hd _ he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hθ r he)) (dpos r he).le
  exact hi.not_ge (ha hs (right_mem_Icc.mpr hst) hst)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord
