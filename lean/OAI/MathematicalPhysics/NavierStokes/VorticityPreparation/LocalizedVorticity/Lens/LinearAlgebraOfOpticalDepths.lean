module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Frame
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import Mathlib.Analysis.Calculus.MeanValue
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Linear algebra of optical depths

Normalize the input axes of a winding map (scale matrix in that
frame). Elementary Lipschitz estimates on normalized variations
and derivatives of the inverse; replication lemma to copy optics
through periodization; rank-one approximation of point-spread
covariance in the heat regime.
-/

open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Lens
open scoped FastVector

namespace Depth

variable {q : Depth}

/-! ## Depth scales and diagonal maps -/

lemma Ordered.pos_e (h : q.Ordered) : 0 < q.e := h.pos.trans_le h.le_e
lemma Ordered.pos_m (h : q.Ordered) : 0 < q.m := zero_lt_one.trans_le h.one_le
lemma Ordered.e_le_m (h : q.Ordered) : q.e ≤ q.m := h.le_one.trans h.one_le

@[simp] lemma scale_zero : q.scale 0 = q.d := rfl
@[simp] lemma scale_one : q.scale 1 = q.e := rfl
@[simp] lemma scale_two : q.scale 2 = q.m := rfl

lemma Ordered.le_scale (h : q.Ordered) (i) : q.d ≤ q.scale i := by
  fin_cases i
  · exact le_rfl
  · exact h.le_e
  · exact h.le_e.trans h.e_le_m

lemma Ordered.pos_scale (h : q.Ordered) (i) : 0 < q.scale i := h.pos.trans_le (h.le_scale i)

lemma Ordered.scale_le (h : q.Ordered) (i) : q.scale i ≤ q.m := by
  fin_cases i
  · exact h.le_e.trans h.e_le_m
  · exact h.e_le_m
  · exact le_rfl

/-! ## Depth normalization -/

lemma stretch_apply (q : Depth) (x : R3) :
    q.stretch x = q.axes (matDiag (fun i => (q.scale i)⁻¹) x) := rfl

@[simp] lemma stretch_unitVec (q : Depth) (i) :
    q.stretch (unitVec i) = (q.scale i)⁻¹ • q.axes (unitVec i) := by
  simp [stretch_apply, matDiag_unitVec]

lemma normalize_eq (q : Depth) (x : R3) :
    q.normalize x = matDiag q.scale (q.axes.symm x) := rfl

@[simp] lemma normalize_apply (q : Depth) (x : R3) (i) :
    q.normalize x i = q.scale i * q.axes.symm x i := matDiag_apply ..

namespace Ordered

variable (h : q.Ordered)
include h

lemma normalize_stretch_apply (x : R3) : q.normalize (q.stretch x) = x := by
  ext i
  simp [stretch_apply, (h.pos_scale i).ne']

lemma stretch_normalize_apply (x : R3) : q.stretch (q.normalize x) = x := by
  apply q.axes.symm.injective
  ext i
  simp [stretch_apply, (h.pos_scale i).ne']

lemma normalize_mul_stretch : q.normalize * q.stretch = 1 :=
  ContinuousLinearMap.ext h.normalize_stretch_apply

lemma stretch_mul_normalize : q.stretch * q.normalize = 1 :=
  ContinuousLinearMap.ext h.stretch_normalize_apply

lemma norm_normalize : ‖q.normalize‖ ≤ q.m := by
  refine q.normalize.opNorm_le_bound h.pos_m.le (fun x => ?_)
  rw [normalize_eq, ← q.axes.symm.norm_map x]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_matDiag_le fun i => by
    rw [Real.norm_eq_abs, abs_of_pos (h.pos_scale i)]
    exact h.scale_le i) _

lemma norm_stretch : ‖q.stretch‖ ≤ q.d⁻¹ := by
  refine q.stretch.opNorm_le_bound (inv_nonneg.mpr h.pos.le) (fun x => ?_)
  rw [stretch_apply, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.le_of_opNorm_le _ (norm_matDiag_le fun i => by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (h.pos_scale i)]
    exact (inv_le_inv₀ (h.pos_scale i) h.pos).mpr (h.le_scale i)) _

lemma det_stretch_axes : q.stretch.det = q.axes.toLinearMap.det := by
  rw [stretch, ← ContinuousLinearMap.mul_def, mat_det_mul, det_matDiag, Fin.prod_univ_three]
  change q.axes.toLinearMap.det * (q.d⁻¹ * q.e⁻¹ * q.m⁻¹) = q.axes.toLinearMap.det
  rw [← mul_inv, ← mul_inv, h.det, inv_one, mul_one]

end Ordered

/-! ## Normalized Jacobians -/

lemma ninv_eq (q : Depth) (F : Motion) (t x) :
    q.ninv F t x = q.normalize * F.B t x := rfl

lemma njac_eq (q : Depth) (F : Motion) (t x) :
    q.njac F t x = F.D t x * q.stretch := rfl

lemma smooth_ninv (q : Depth) (F : Motion) (t : ℝ) : ContDiff ℝ ∞ (q.ninv F t) :=
  (contDiff_const (c := q.normalize)).mul
    (F.smooth_B.comp ((contDiff_const (c := t)).prodMk contDiff_id))

namespace Ordered

variable (h : q.Ordered) (F : Motion) (t : ℝ) (x : R3)
include h

lemma stretch_mul_ninv : q.stretch * q.ninv F t x = F.B t x := by
  rw [ninv_eq, ← mul_assoc, h.stretch_mul_normalize, one_mul]

lemma njac_mul_normalize : q.njac F t x * q.normalize = F.D t x := by
  rw [njac_eq, mul_assoc, h.stretch_mul_normalize, mul_one]

lemma ninv_mul_njac : q.ninv F t x * q.njac F t x = 1 := by
  rw [ninv_eq, njac_eq, mul_assoc, ← mul_assoc _ (F.D t x), F.B_mul_D, one_mul,
    h.normalize_mul_stretch]

lemma njac_mul_ninv : q.njac F t x * q.ninv F t x = 1 := by
  rw [ninv_eq, ← mul_assoc, h.njac_mul_normalize, F.D_mul_B]

end Ordered

variable {F G : Motion} {t u P : ℝ} {A : Set R3}

lemma preconditioned
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}
    {L N : Mat 3 3} (e : ∀ z, L (N z) = z)
    (ha : Convex ℝ A) (hf : ∀ x ∈ A, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ A, ‖(fderiv ℝ f x).comp L‖ ≤ P)
    {x y} (hx : x ∈ A) (hy : y ∈ A) :
    ‖f x - f y‖ ≤ P * ‖N (x - y)‖ := by
  have hc : Convex ℝ (L ⁻¹' A) := ha.linear_preimage L.toLinearMap
  have hs (z) (hz : z ∈ A) : N z ∈ L ⁻¹' A := by simpa only [mem_preimage, e]
  simpa only [Function.comp_apply, e, map_sub] using
    hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => ((hf (L z) hz).hasFDerivAt.comp z L.hasFDerivAt).hasFDerivWithinAt)
      (fun z hz => hb (L z) hz) (hs y hy) (hs x hx)

lemma Ordered.lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E}
    (hq : q.Ordered) (ha : Convex ℝ A) (hf : Differentiable ℝ f)
    (hb : ∀ x ∈ A, ‖(fderiv ℝ f x).comp q.stretch‖ ≤ P)
    {x y} (hx : x ∈ A) (hy : y ∈ A) :
    ‖f x - f y‖ ≤ P * ‖q.normalize (x - y)‖ :=
  preconditioned hq.stretch_normalize_apply ha (fun _ _ => hf _) hb hx hy

/-- Lipschitz control in the normalized coordinates. -/
lemma Basic.ninv_sub (h : q.Basic P A F t) (hq : q.Ordered) (ha : Convex ℝ A)
    {x y} (hx : x ∈ A) (hy : y ∈ A) :
    ‖q.ninv F t x - q.ninv F t y‖ ≤ P * ‖q.normalize (x - y)‖ :=
  hq.lip ha ((smooth_ninv ..).differentiable (by simp)) h.dni hx hy

lemma Ordered.scale_le_e (h : q.Ordered) {i : Fin 3} (hi : i ≠ 2) :
    q.scale i ≤ q.e := by
  fin_cases i
  · exact h.le_e
  · exact le_rfl
  · exact (hi rfl).elim

lemma Ordered.coord_scale (h : q.Ordered) (i) (x : R3) :
    |q.normalize x i| ≤ q.scale i * ‖x‖ := by
  rw [normalize_apply, abs_mul, abs_of_pos (h.pos_scale i)]
  exact mul_le_mul_of_nonneg_left
    ((PiLp.norm_apply_le _ _).trans_eq (q.axes.symm.norm_map x)) (h.pos_scale i).le

lemma Ordered.normalize_lateral (h : q.Ordered) (x : R3)
    (hx : q.axes.symm x 2 = 0) : ‖q.normalize x‖ ≤ q.e * ‖x‖ := by
  rw [← q.axes.symm.norm_map x]
  refine norm_le_mul_of_coords h.pos_e.le (fun i => ?_)
  simp only [Real.norm_eq_abs]
  rw [normalize_apply, abs_mul, abs_of_pos (h.pos_scale i)]
  by_cases hi : i = 2
  · simp [hi, hx]
  · exact mul_le_mul_of_nonneg_right (h.scale_le_e hi) (abs_nonneg _)

lemma Basic.nj (h : q.Basic P A F t) (x : R3) (hx : x ∈ A) : ‖q.njac F t x‖ ≤ P :=
  (h.jac_jet x hx 0).norm_le

lemma Basic.ni (h : q.Basic P A F t) (x : R3) (hx : x ∈ A) : ‖q.ninv F t x‖ ≤ P :=
  (h.inv_jet x hx 0).norm_le

lemma Basic.lateral (h : q.Basic P A F t) (hq : q.Ordered) (ha : Convex ℝ A)
    {x y} (hx : x ∈ A) (hy : y ∈ A) (hz : q.axes.symm x 2 = q.axes.symm y 2) :
    ‖q.ninv F t x - q.ninv F t y‖ ≤ P * (q.e * ‖x - y‖) :=
  (h.ninv_sub hq ha hx hy).trans (mul_le_mul_of_nonneg_left
    (hq.normalize_lateral _ (by simp [hz]))
    ((norm_nonneg _).trans (h.ni x hx)))

open scoped Topology

lemma B_eq_of_germ {x : R3} (h : F t =ᶠ[𝓝 x] G u) : F.B t x = G.B u x := by
  rw [← Motion.inverse_D, ← Motion.inverse_D, Motion.D, Motion.D, h.fderiv_eq]

end Depth

/-! ## Copying and transferring frame estimates -/

section
open Set Filter
open scoped Topology

/-- A local piece of the new map is the old one, translated. -/
def Replica (F : Motion) (t : ℝ) (G : Motion) (s : ℝ) (x a : R3) : Prop :=
  G s =ᶠ[𝓝 x] (fun z => F t (a + z) - a)

/-- The copy around a label; we allow a translation by `a`.
Copy in **both** directions on large balls (for use with warp
estimates). The `far` criterion says that physical distances
to the active set do not decrease when copying. -/
structure Tile (F : Motion) (t : ℝ) (G : Motion) (s : ℝ) (x a : R3)
    (A : Set R3) : Prop where
  fwd : EqOn (G s) (fun z => F t (a + z) - a) (ball x 2)
  bwd : EqOn (G.symm s) (fun z => F.symm t (a + z) - a) (ball (G s x) 2)
  far : ∀ y ∈ A, dist (F t (a + x)) (F t y) ≤ dist (G s x) (G s y)

/-- The whole new map is copied this way, with no change within `A`. -/
structure Tiling (F : Motion) (t : ℝ) (G : Motion) (s : ℝ) (A : Set R3) : Prop where
  core : ∀ x ∈ A, Tile F t G s x 0 A
  all (x) : ∃ a, Tile F t G s x a A

variable {q : Depth} {P Q : ℝ}
  {A A' U : Set R3} {F G : Motion} {t s : ℝ}

namespace Replica

variable {x a : R3}

lemma val (h : Replica F t G s x a) :
    G s x = F t (a + x) - a :=
  EventuallyEq.eq_of_nhds h

lemma dgerm (h : Replica F t G s x a) :
    G.D s =ᶠ[𝓝 x] (fun z => F.D t (a + z)) := by
  filter_upwards [EventuallyEq.fderiv (𝕜 := ℝ) h] with z hz
  rw [fderiv_sub_const, fderiv_comp_add_left] at hz
  exact hz

lemma D (h : Replica F t G s x a) :
    G.D s x = F.D t (a + x) :=
  h.dgerm.eq_of_nhds

lemma bgerm (h : Replica F t G s x a) :
    G.B s =ᶠ[𝓝 x] (fun z => F.B t (a + z)) := by
  filter_upwards [h.dgerm] with z hz
  rw [← Motion.inverse_D, hz, Motion.inverse_D]

lemma B (h : Replica F t G s x a) :
    G.B s x = F.B t (a + x) :=
  h.bgerm.eq_of_nhds

lemma db (h : Replica F t G s x a) :
    fderiv ℝ (G.B s) x = fderiv ℝ (F.B t) (a + x) :=
  h.bgerm.fderiv_eq.trans (fderiv_comp_add_left (f := F.B t) a)

end Replica

lemma Tile.replica {x a} (h : Tile F t G s x a A) : Replica F t G s x a :=
  mem_of_superset (ball_mem_nhds x (by norm_num : (0 : ℝ) < 2)) (fun _ hz => h.fwd hz)

lemma Tiling.of_eq (he : G s = F t) : Tiling F t G s A := by
  have tile (x) : Tile F t G s x 0 A := by
    constructor <;> simp [EqOn, he, Motion.symm_eq_of_eq he]
  exact ⟨fun x _ => tile x, fun x => ⟨0, tile x⟩⟩

lemma Tiling.eqOn (c : Tiling F t G s U) : EqOn (G s) (F t) U := by
  intro x hx
  rw [(c.core x hx).replica.val, zero_add, sub_zero]

namespace Depth

/-- Copy geometric bounds from locally matched points. For each
active point, require it to be copied from an active point, and all
other points copied so as not to decrease physical distances to it.
These choices may depend on the active point. -/
lemma Basic.replicate (h : q.Basic P A F t) (hq : q.Ordered) (hle : P ≤ Q)
    (any : ∀ x, ∃ a, Replica F t G s x a)
    (active : ∀ y ∈ A', ∃ b, Replica F t G s y b ∧ b + y ∈ A ∧
      ∀ x, ∃ a, Replica F t G s x a ∧
        ‖F t (a + x) - F t (b + y)‖ ≤ ‖G s x - G s y‖) :
    q.Basic Q A' G s := by
  have hm := mul_le_mul_of_nonneg_right hle (zero_le_one.trans hq.one_le)
  have hd := div_le_div_of_nonneg_right hm hq.pos.le
  have hn : F.B t 0 * F.D t 0 ≠ 0 := (F.B_mul_D t 0).trans_ne one_ne_zero
  have hp := (norm_pos_iff.mpr (right_ne_zero_of_mul hn)).trans_le (h.fwd 0)
  have hr := inv_anti₀ hp hm
  choose a ha using any
  choose b copy hb range using active
  have nj (x) (hx : x ∈ A') :
      q.njac G s =ᶠ[𝓝 x] (fun z => q.njac F t (b x hx + z)) := by
    filter_upwards [(copy x hx).dgerm] with z hz
    rw [njac, njac, hz]
  have ni (x) (hx : x ∈ A') :
      q.ninv G s =ᶠ[𝓝 x] (fun z => q.ninv F t (b x hx + z)) := by
    filter_upwards [(copy x hx).bgerm] with z hz
    rw [ninv, ninv, hz]
  refine {
    fwd x := (ha x).D ▸ (h.fwd _).trans hm
    bwd x := (ha x).B ▸ (h.bwd _).trans hm
    cond x := (ha x).D ▸ (ha x).B ▸ (h.cond _).trans hd
    dbwd x := (ha x).db ▸ (h.dbwd _).trans hd
    dni x hx := ?_
    cone x y hy i := ?_
    jac_jet x hx k := (((h.jac_jet _ (hb x hx) k).shift.congr (nj x hx)).shrink hr).weaken hle
    inv_jet x hx k := (((h.inv_jet _ (hb x hx) k).shift.congr (ni x hx)).shrink hr).weaken hle }
  · rw [(ni x hx).fderiv_eq, fderiv_comp_add_left]
    exact (h.dni _ (hb x hx)).trans hle
  · obtain ⟨_, hx, hfar⟩ := range y hy x
    rw [hx.B, (ni y hy).eq_of_nhds, hx.D, (copy y hy).D]
    have nonneg : 0 ≤ max 1 (q.scale i) := by positivity
    exact (h.cone _ _ (hb y hy) i).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hd nonneg)
        (by simpa only [dist_eq_norm_sub] using hfar) dist_nonneg
        (mul_nonneg nonneg (div_nonneg (hp.le.trans hm) hq.pos.le)))

lemma Basic.copy (h : q.Basic P A F t) (hq : q.Ordered) (hle : P ≤ Q)
    (hA : A' ⊆ A) (hU : A' ⊆ U) (c : Tiling F t G s U) :
    q.Basic Q A' G s :=
  h.replicate hq hle (fun x => (c.all x).imp fun _ => Tile.replica)
    fun y hy => ⟨0, (c.core y (hU hy)).replica, by
      rw [zero_add]
      exact ⟨hA hy, fun x => (c.all x).imp fun _ h =>
        ⟨h.replica, by simpa only [dist_eq_norm_sub] using h.far y (hU hy)⟩⟩⟩

lemma Basic.weakenFrame (h : q.Basic P A F t) (hq : q.Ordered) (hle : P ≤ Q)
    (hA : A' ⊆ A) (he : G s = F t) : q.Basic Q A' G s :=
  h.copy hq hle hA .rfl (.of_eq he)

end Depth

end

namespace Depth
variable {q : Depth} {F : Motion} {t P : ℝ} {A : Set R3}

variable {p : Cell} {side : (R3 → R3) → Prop}

lemma View.basic {k : Kind} (h : q.View p k P A F t side) (hk : k ≠ .shear) :
    q.Basic P A F t := by
  obtain ⟨B, C, -, -, hb, hc, he⟩ := h.factor
  rw [hc.trivial hk, image_id] at hb
  rw [hc.trivial hk] at he
  exact hb.weakenFrame h.safe.toOrdered le_rfl Subset.rfl he

lemma Safe.heat_of_weak (h : q.Safe p .weak P) : q.Safe p .heat P :=
  { h with
    round := by simp
    shear_m := by simp
    quad_m := by simp
    heat_m := fun _ => h.heat_m (Or.inr rfl)
    heat_d := fun _ => h.heat_d (Or.inr rfl)
    heat_e := fun _ => h.heat_e (Or.inr rfl)
    weak_d := by simp }

lemma View.heat_of_weak (h : q.View p .weak P A F t side) : q.View p .heat P A F t side :=
  { h with
    safe := h.safe.heat_of_weak
    dbwd_shear := by simp
    factor := by
      obtain ⟨B, C, sb, sc, hb, hc, he⟩ := h.factor
      exact ⟨B, C, sb, sc, hb, { hc with trivial := fun _ => hc.trivial (by decide) }, he⟩ }

end Depth

end VorticityPreparation.LocalizedVorticity.Lens

/-! ## Rank-one approximation

Point spread in label coordinates, given a normalized inverse and
the stretching depth. Both the packet lens calibration and the
purifier calibration use this to estimate diffusion by that along a
single axis. Here the denominator `V` can also incorporate an
additional unit length in the radially calibrated coordinates.
-/

namespace VorticityPreparation.LocalizedVorticity.Lens.Heat
open scoped FastVector

def col (i : Fin 3) : Mat 3 3 →L[ℝ] R3 := ContinuousLinearMap.apply ℝ R3 (unitVec i)

def row (i) := (col i).comp (transpCLM ℝ)

lemma col_le (i) (M : Mat 3 3) : ‖col i M‖ ≤ ‖M‖ := norm_column_le M i

lemma row_le (i) (M : Mat 3 3) : ‖row i M‖ ≤ ‖M‖ := by
  exact (col_le i (transp M)).trans (norm_transp M).le

lemma norm_col (i) : ‖col i‖ ≤ 1 := norm_apply_unitVec_le ..

lemma norm_row (i) : ‖row i‖ ≤ 1 :=
  (row i).opNorm_le_bound zero_le_one fun M => (row_le i M).trans (one_mul _).symm.le

variable {J M : Mat 3 3}

lemma dot_row (i) (v) : dot (row i M) v = M v i := by
  change dot (transp M _) v = _
  rw [dot_transp, dot_unitVec_left]

lemma dual (e : M * J = 1) (i j) :
    dot (row i M) (col j J) = unitVec (𝕜 := ℝ) j i := by
  rw [dot_row, show col j J = J (unitVec j) from rfl, ← mul_apply_eq_comp, e]; rfl

lemma product (e : M * J = 1) (i) : 1 ≤ ‖row i M‖ * ‖col i J‖ := by
  simpa [dual e] using norm_dot_le (row i M) (col i J)

lemma axes_dot (O : Axes) (i) (v : R3) :
    dot (O (unitVec i)) v = O.symm v i := by
  rw [dot_eq_inner, O.inner_map_eq_flip, ← dot_eq_inner, dot_unitVec_left]

def pole (O : Axes) : Mat 3 3 := outer (O (unitVec 0)) (O (unitVec 0))

lemma norm_pole (O) : ‖pole O‖ ≤ 1 := by
  exact (norm_outer_le ..).trans (by rw [O.norm_map, norm_unitVec, one_mul])

def weight (v : ℝ) (M : Mat 3 3) : ℝ :=
  ‖v • row 0 M‖ ^ 2

lemma weight_eq (v) : weight v M = v ^ 2 * ‖row 0 M‖ ^ 2 := by
  rw [weight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma weight_lower {v S} (e : M * J = 1) (hj : ‖J‖ ≤ S) :
    (v / S) ^ 2 ≤ weight v M := by
  rw [weight_eq, div_pow, ← sq_abs v]
  pay [product e 0, hj, col_le 0 J]

lemma weight_upper {v S} (hm : ‖M‖ ≤ S) : weight v M ≤ (v * S) ^ 2 := by
  rw [weight_eq, mul_pow, ← sq_abs v]
  pay [row_le 0 M, hm]

def size (V : ℝ) (q : Depth) : ℝ :=
  V⁻¹ * q.d⁻¹

variable {V : ℝ} {q : Depth}

lemma size_pos (hV : 0 < V) (hq : q.Ordered) : 0 < size V q := by unfold size; pay [hV, hq.pos]

/-- `Y` label noise matrix with normalized inverse `M`. -/
structure Spread (V : ℝ) (q : Depth) (M Y : Mat 3 3) : Prop extends q.Ordered where
  posV : 0 < V
  eqn : Y = V⁻¹ • (q.stretch * M)

namespace Spread

variable {Y : Mat 3 3} (s : Spread V q M Y)
include s

lemma size_positive : 0 < size V q := size_pos s.posV s.toOrdered

lemma norm_le : ‖Y‖ ≤ size V q * ‖M‖ := by
  rw [s.eqn, norm_smul]
  unfold size
  pay [norm_mul_le q.stretch M, s.norm_stretch, s.posV, s.pos]

lemma component (v : R3) (i) :
    q.axes.symm (Y v) i = (V⁻¹ * (q.scale i)⁻¹) * M v i := by
  rw [s.eqn, smul_apply, mul_apply_eq_comp, Depth.stretch_apply]
  simp [mul_assoc]

lemma axes (v : R3) (i) :
    dot (q.axes (unitVec i)) (Y v) = (V⁻¹ * (q.scale i)⁻¹) * dot (row i M) v := by
  rw [dot_row, axes_dot, s.component]

lemma transp_axes (i) :
    transp Y (q.axes (unitVec i)) = (V⁻¹ * (q.scale i)⁻¹) • row i M := by
  ext j
  rw [← dot_unitVec_right _ j, dot_transp, s.axes,
    ← dot_smul_left, dot_unitVec_right]

lemma column (e : M * J = 1) (i) :
    Y (col i J) = (V⁻¹ * (q.scale i)⁻¹) • q.axes (unitVec i) := by
  rw [s.eqn, show col i J = J (unitVec i) from rfl, smul_apply, mul_apply_eq_comp,
    ← mul_apply_eq_comp M, e, one_apply_eq_self, Depth.stretch_unitVec, smul_smul]

lemma cov {S} (hm : ‖M‖ ≤ S) : ‖Y * transp Y‖ ≤ (size V q * S) ^ 2 := by
  pay [norm_mul_le Y (transp Y), norm_transp Y, s.norm_le, s.size_positive, hm]

/-- Other rows besides the first are smaller (in absolute terms;
used with the safety constraint on `q.e`). -/
private lemma other_rows :
    ‖Y - outer (q.axes (unitVec 0)) (size V q • row 0 M)‖ ≤
      (V⁻¹ * q.e⁻¹) * ‖M‖ := by
  have hV := s.posV
  have he := s.pos_e
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply, outer_apply, dot_smul_left, dot_row,
    ← q.axes.symm.norm_map, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply,
    mul_assoc]
  have hc : 0 ≤ V⁻¹ * q.e⁻¹ := by positivity
  refine (norm_le_mul_of_coords (y := M v) hc ?_).trans
    (mul_le_mul_of_nonneg_left (M.le_opNorm v) hc)
  intro i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, s.component,
    unitVec_apply, Real.norm_eq_abs]
  split
  · subst i
    rw [size, Depth.scale_zero, mul_one, sub_self, abs_zero]
    exact mul_nonneg hc (abs_nonneg _)
  · rename_i hi
    have hei : q.e ≤ q.scale i := by
      fin_cases i
      · exact (hi rfl).elim
      · exact le_rfl
      · exact s.e_le_m
    rw [mul_zero, sub_zero, abs_mul, abs_of_pos
      (mul_pos (inv_pos.mpr hV) (inv_pos.mpr (s.pos_scale i)))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (s.pos_scale i) he).mpr hei) (by positivity)) (abs_nonneg _)

end Spread

private lemma gram_error {A B : Mat 3 3} {c d : ℝ}
    (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) (hd : ‖A - B‖ ≤ d) :
    ‖A * transp A - B * transp B‖ ≤ 2 * c * d := by
  have : transp A - transp B = transp (A - B) :=
    ((transpCLM ℝ : Mat 3 3 →L[ℝ] Mat 3 3).map_sub A B).symm
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A * transp B) _).trans ?_
  rw [← mul_sub, ← sub_mul, this, two_mul, add_mul]
  apply add_le_add
  · exact (norm_mul_le _ _).trans (mul_le_mul ha ((norm_transp _).trans_le hd)
      (norm_nonneg _) ((norm_nonneg _).trans ha))
  · rw [mul_comm c]
    exact (norm_mul_le _ _).trans (mul_le_mul hd ((norm_transp _).trans_le hb)
      (norm_nonneg _) ((norm_nonneg _).trans hd))

private lemma gram_rank (a b : R3) :
    outer a b * transp (outer a b) = ‖b‖ ^ 2 • outer a a := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [transp_outer, mul_apply_eq_comp, outer_apply, outer_apply, smul_apply, outer_apply,
    dot_smul_right, dot_self, smul_smul, mul_comm]

lemma Spread.error {Y} (s : Spread V q M Y) {S M' D}
    (hm : ‖M‖ ≤ S) (hm' : ‖M'‖ ≤ S) (d : ‖M - M'‖ ≤ D) :
    ‖Y * transp Y - weight (size V q) M' • pole q.axes‖ ≤
      2 * (size V q * S) * (size V q * D + (V⁻¹ * q.e⁻¹) * S) := by
  rw [weight, pole, ← gram_rank]
  let v := q.axes (unitVec 0)
  let x m := size V q • row 0 m
  have main {m S'} (h : ‖m‖ ≤ S') : ‖outer v (x m)‖ ≤ size V q * S' := by
    refine (norm_outer_le ..).trans ?_
    unfold v x
    rw [LinearIsometryEquiv.norm_map, norm_unitVec, norm_smul]
    pay [row_le 0 m, h, s.size_positive]
  refine gram_error ?_ (main hm') ?_
  · exact s.norm_le.trans (mul_le_mul_of_nonneg_left hm s.size_positive.le)
  · rw [add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (outer v (x M)) _).trans
      (add_le_add (by pay [s.other_rows, hm, s.posV, s.pos_e]) ?_)
    change ‖outerCLM ℝ v (x M) - outerCLM ℝ v (x M')‖ ≤ _
    unfold x
    rw [← map_sub, ← smul_sub, ← map_sub, outerCLM_apply]
    exact main d

end VorticityPreparation.LocalizedVorticity.Lens.Heat

end

end OAI.MathematicalPhysics.NavierStokes
