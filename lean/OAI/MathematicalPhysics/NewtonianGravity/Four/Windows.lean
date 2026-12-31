module

public import OAI.MathematicalPhysics.NewtonianGravity.Admissible
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Experiment
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure
import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dichotomy
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Disintegration
import OAI.MathematicalPhysics.NewtonianGravity.Volumes

/-!
# Computable windows

A detector tests the **entire** position or **entire** velocity vector for membership in
a product of bounded intervals. We use open intervals, as in Paper V.

Parts of Paper IV §2 on faces and finite detector windows. Single time, full vectors.

* Nullity of boundary at fixed time — in particular can switch to closed windows, as in
  Paper IV — for cubes (`Faces.ae_cube`) or lab rectangles (`Faces.ae_rect`).
* Computability of bounded-window probabilities: `Detection.comp_cube`,
  `Detection.comp_rect`. We work on admissible levels as in Paper V (no radial binary
  exception), absolutely continuous probability law, oracle computing masses and law.
  Times and windows may vary; no compact bounds on these parameters are needed.
* The compactified path itself (`Detection.comp_compactPath`) uniformly in masses,
  launch (ordinary, no collision end) and time.

Ingredients: effective ordinary flow, invariant volume and almost-sure absence of
collision ends (Paper I), a tangent argument for threshold faces, virial no-return
(open escape certificate for position and velocity).
-/

noncomputable section

open MeasureTheory Set

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

variable {N d : ℕ}

@[expose] public section

/-! ## Geometry -/

section Geometry

variable (l u : Config (Fin N) d) (r : ℝ)

def openRect : Set (Config (Fin N) d) :=
  {q | ∀ i k, q i k ∈ Ioo (l i k) (u i k)}

def closedRect : Set (Config (Fin N) d) :=
  {q | ∀ i k, q i k ∈ Icc (l i k) (u i k)}

lemma openRect_subset_closedRect : openRect l u ⊆ closedRect l u :=
  fun _ h i k => Ioo_subset_Icc_self (h i k)

private lemma continuous_coord (i : Fin N) (k : Fin d) :
    Continuous (fun q : Config (Fin N) d => q i k) :=
  (PiLp.continuous_apply _ _ k).comp (continuous_apply i)

lemma isOpen_openRect : IsOpen (openRect l u) := by
  simp only [openRect, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    isOpen_Ioo.preimage (continuous_coord i k)

lemma isClosed_closedRect : IsClosed (closedRect l u) := by
  simp only [closedRect, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun k =>
    isClosed_Icc.preimage (continuous_coord i k)

lemma norm_le_of_mem_closedRect {l u q : Config (Fin N) d} (h : q ∈ closedRect l u) :
    ‖q‖ ≤ ‖u - l‖ + ‖l‖ := by
  refine (norm_le_norm_sub_add q l).trans (add_le_add ?_ le_rfl)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    le_trans ?_ (norm_le_pi_norm (u - l) i)
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  change |q i k - l i k| ≤ |u i k - l i k|
  rw [abs_of_nonneg (sub_nonneg.mpr (h i k).1)]
  exact (sub_le_sub (h i k).2 le_rfl).trans (le_abs_self _)

lemma isCompact_closedRect : IsCompact (closedRect l u) :=
  (isCompact_closedBall (0 : Config (Fin N) d) (‖u - l‖ + ‖l‖)).of_isClosed_subset
    (isClosed_closedRect l u) (fun _ h => mem_closedBall_zero_iff.mpr (norm_le_of_mem_closedRect h))

def rectConst : Config (Fin N) d :=
  fun _ => WithLp.toLp 2 fun _ => r

def cube : Set (Config (Fin N) d) :=
  openRect (rectConst (-r)) (rectConst r)

def closedCube : Set (Config (Fin N) d) :=
  closedRect (rectConst (-r)) (rectConst r)

lemma mem_cube {q : Config (Fin N) d} : q ∈ cube r ↔ ∀ i k, |q i k| < r :=
  forall_congr' fun _ => forall_congr' fun _ => abs_lt.symm

lemma mem_closedCube {q : Config (Fin N) d} : q ∈ closedCube r ↔ ∀ i k, |q i k| ≤ r :=
  forall_congr' fun _ => forall_congr' fun _ => abs_le.symm

lemma mem_cube_of_norm_lt {q : Config (Fin N) d} (h : ‖q‖ < r) : q ∈ cube r :=
  (mem_cube r).mpr fun i k =>
    ((PiLp.norm_apply_le _ k).trans (norm_le_pi_norm q i)).trans_lt h

lemma cube_mono {r s : ℝ} (h : r ≤ s) :
    (cube r : Set (Config (Fin N) d)) ⊆ cube s :=
  fun _ hq => (mem_cube s).mpr fun i k => ((mem_cube r).mp hq i k).trans_le h

lemma isOpen_cube : IsOpen (cube r : Set (Config (Fin N) d)) :=
  isOpen_openRect _ _

lemma isCompact_closedCube : IsCompact (closedCube r : Set (Config (Fin N) d)) :=
  isCompact_closedRect _ _

end Geometry

/-! ## Detector probabilities -/

section

variable (m : Mass (Fin N)) (μ : Measure (Phase (Fin N) d)) (t : ℝ)

/-- Position detector, open rectangle. Non-survival is a miss. -/
def detectRectPos (l u : Config (Fin N) d) : ℝ :=
  μ.real {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).1 ∈ openRect l u}

/-- Velocity detector, open rectangle. -/
def detectRectVel (l u : Config (Fin N) d) : ℝ :=
  μ.real {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).2 ∈ openRect l u}

/-- Joint detector, open rectangles. -/
def detectRectBoth (l u l' u' : Config (Fin N) d) : ℝ :=
  μ.real {z | z ∈ (m.vf d).source t ∧
    ((m.vf d).flow t z).1 ∈ openRect l u ∧ ((m.vf d).flow t z).2 ∈ openRect l' u'}

/-- Position detector, open cube. -/
def detectPos (r : ℝ) : ℝ :=
  μ.real {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).1 ∈ cube r}

/-- Velocity detector, open cube. -/
def detectVel (r : ℝ) : ℝ :=
  μ.real {z | z ∈ (m.vf d).source t ∧ ((m.vf d).flow t z).2 ∈ cube r}

/-- Joint detector, open cubes. -/
def detectBoth (r u : ℝ) : ℝ :=
  μ.real {z | z ∈ (m.vf d).source t ∧
    ((m.vf d).flow t z).1 ∈ cube r ∧ ((m.vf d).flow t z).2 ∈ cube u}

end

end

local notation "Q" => Config (Fin N) d
local notation "P" => Phase (Fin N) d

namespace Faces

open scoped FastNormed FastBox FastVolume

variable (m : Mass (Fin N)) (l : Level d) {z : Phase (Fin N) d} {a b : ℝ}

def Tangent (z w : P) : Prop :=
  fderiv ℝ (m.integrals l) z w = 0

lemma ae_stationary (g : P → ℝ) (c : ℝ) :
    ∀ᵐ z ∂m.vol l, ContDiffAt ℝ 1 g z → g z = c →
      ∀ w, Tangent m l z w → fderiv ℝ g z w = 0 :=
  (Measure.ae_smul_measure_le (m.scaling d)) (ae_restrict_of_ae
    (ae_fiberVol_deriv_eq_zero (m.integrals l) l.value g c))

lemma ae_flat (L : P →L[ℝ] ℝ) (c : ℝ) :
    ∀ᵐ z ∂m.vol l, L z = c → ∀ w, Tangent m l z w → L w = 0 := by
  refine (ae_stationary m l L c).mono fun z h => ?_
  rw [L.fderiv] at h
  exact h L.contDiff.contDiffAt

def A (z : P) : ℝ := m.H z + m.K z.2

def B (z : P) : ℝ := m.pairing z.1 z.2

def Y (z : P) (a b : ℝ) : P :=
  (b • z.1, a • z.1 - b • z.2)

lemma map_Y {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Q →L[ℝ] F) :
    L (Y z a b).2 = a • L z.1 - b • L z.2 := by
  dsimp only [Y]; rw [L.map_sub, L.map_smul, L.map_smul]

/-! ### Tangent directions -/

lemma A_eq : A m z = m.pairing z.2 z.2 - m.U z.1 := by
  rw [A, Mass.H, sub_add_eq_add_sub, ← two_mul, Mass.two_mul_K]
  rfl

lemma pairing_v (e : a * B m z = b * A m z) :
    m.pairing z.2 (Y z a b).2 = b * -m.U z.1 := by
  rw [map_Y, m.pairing_comm z.2 z.1, ← B, smul_eq_mul, smul_eq_mul, e, ← mul_sub,
    A_eq, sub_right_comm, sub_self, zero_sub]

lemma dH (hz : z ∈ ordinary) (e : a * B m z = b * A m z) :
    fderiv ℝ m.H z (Y z a b) = 0 := by
  rw [m.fderiv_H_apply hz, pairing_v m e]
  dsimp only [Y]
  rw [ContinuousLinearMap.map_smul, m.pairing_comm, m.pairing_accel, smul_eq_mul, sub_self]

lemma dJ : fderiv ℝ m.J z (Y z a b) = 0 := by
  rw [m.fderiv_J_apply, map_Y (m.form wedge z.1), m.form_wedge_self, smul_zero]
  dsimp only [Y]
  rw [(m.form _).map_smul, smul_apply, zero_sub, add_neg_cancel]

lemma proj_zero {cm : V d × V d} (e : l.isLab = false → cm = 0) :
    l.proj (cm, 0, 0) = 0 := by
  cases l
  · rfl
  · rfl
  · rfl
  all_goals rw [e rfl]; rfl

lemma tangent {m : Mass (Fin N)} {l : Level d} (h : Setup m d)
    (hz : z ∈ m.locus l) (e : a * B m z = b * A m z) :
    Tangent m l z (Y z a b) := by
  rw [Tangent, m.fderiv_integrals_apply l hz.2, m.fderiv_trunk_apply hz.2, dH m hz.2 e, dJ]
  refine proj_zero l fun hl => ?_
  have := h.nontrivial
  obtain ⟨hq, hv⟩ := h.pos.com_eq_zero.mp (m.com_of_mem_locus l hz hl)
  rw [h.pos.com_eq_zero, map_Y, hq, hv, smul_zero, smul_zero, sub_self]
  dsimp only [Y]
  rw [ContinuousLinearMap.map_smul, hq, smul_zero]
  exact ⟨rfl, rfl⟩

/-! ### Derivatives along these directions -/

lemma smoothB : ContDiffAt ℝ 1 (B m) z :=
  m.pairing.isBoundedBilinearMap.contDiff.contDiffAt

lemma dB : fderiv ℝ (B m) z (Y z a b) = a * m.inertia z.1 := by
  unfold B
  rw [(m.pairing.isBoundedBilinearMap.hasFDerivAt z).fderiv]
  change m.pairing z.1 (Y z a b).2 + m.pairing (b • z.1) z.2 = _
  rw [map_Y, m.pairing.map_smul, smul_apply, sub_add_cancel]
  rfl

lemma smoothA (hz : z ∈ ordinary) : ContDiffAt ℝ 1 (A m) z :=
  (m.contDiffAt_H hz).add ((m.contDiff_K.comp contDiff_snd).contDiffAt)

lemma dA (hz : z ∈ ordinary) (e : a * B m z = b * A m z) :
    fderiv ℝ (A m) z (Y z a b) = b * -m.U z.1 := by
  have hk := m.contDiff_K.differentiable one_ne_zero z.2
  unfold A
  have hd : DifferentiableAt ℝ (fun z => m.K z.2) z := hk.comp z differentiableAt_snd
  rw [fderiv_fun_add (m.differentiableAt_H hz) hd,
    fderiv_fun_comp z hk differentiableAt_snd, fderiv_snd]
  change fderiv ℝ _ _ _ + fderiv ℝ m.K z.2 (Y z a b).2 = _
  rw [dH m hz e, zero_add, m.fderiv_K_apply, pairing_v m e]

lemma product_rule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (L : E →L[ℝ] ℝ) (c : ℝ) (v : E) :
    fderiv ℝ (fun y => f y * L y - c * g y) x v =
      (f x * L v + L x * fderiv ℝ f x v) - c * fderiv ℝ g x v := by
  have df := hf.differentiableAt one_ne_zero
  have dg := hg.differentiableAt one_ne_zero
  rw [fderiv_fun_sub (df.fun_mul L.differentiableAt) (dg.const_mul c),
    fderiv_fun_mul df L.differentiableAt, fderiv_const_mul dg, L.fderiv]
  rfl

/-! ### Nondegeneracy -/

variable {m}

lemma ae_B (h : Setup m d) : ∀ᵐ z ∂m.vol l, B m z ≠ 0 := by
  have := h.nontrivial
  filter_upwards [m.ae_mem_locus l, ae_stationary m l (B m) 0] with z hz flat
  intro e
  have t := tangent (a := 1) (b := 0) h hz (by rw [e, mul_zero, zero_mul])
  have H := flat (smoothB m) e _ t
  rw [dB, one_mul] at H
  exact (h.pos.inertia_pos (regularConfig_ne_zero hz.2)).ne' H

lemma det_pos (h : Setup m d) (hz : z ∈ ordinary) (hb : B m z ≠ 0) :
    let a := A m z
    let b := B m z
    0 < a * (a * m.inertia z.1 - b * b) - b * (b * -m.U z.1) := by
  have := h.nontrivial
  intro a b
  let w := (Y z a b).2
  have hv : m.pairing z.2 w = b * -m.U z.1 := pairing_v m (mul_comm _ _)
  have hw : w ≠ 0 := by
    intro e
    rw [e, ContinuousLinearMap.map_zero] at hv
    exact mul_ne_zero hb (neg_ne_zero.mpr (h.pos.U_pos hz).ne') hv.symm
  have hq : m.pairing z.1 w = a * m.inertia z.1 - b * b := map_Y (m.pairing z.1)
  rw [← hq, ← hv, m.pairing_comm z.1, m.pairing_comm z.2]
  exact (h.pos.inertia_pos hw).trans_eq (map_Y (m.pairing w))

lemma nonsingular {a b c x v i : ℝ} (hc : c ≠ 0)
    (h : 0 < a * (a * i - b * b) - b * v)
    (h₁ : a * x - c * b = 0)
    (h₂ : a * (b * x) + x * v - c * (a * i) = 0) : False := by
  apply mul_ne_zero h.ne' hc
  linear_combination (a * b + v) * h₁ - a * h₂

/-! ### Linear faces -/

open ContinuousLinearMap

lemma ae_linear_launch (h : Setup m d) (L : Q →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ z ∂m.vol l, L z.1 ≠ c ∧ L z.2 ≠ c := by
  let X : P →L[ℝ] ℝ := L.comp (fst ..)
  let V : P →L[ℝ] ℝ := L.comp (snd ..)
  let G (z : P) := A m z * X z - c * B m z
  filter_upwards [m.ae_mem_locus l, ae_B l h,
    ae_flat m l X c, ae_flat m l V c, ae_stationary m l G 0]
    with z hz hb flatX flatV flatG
  let a := A m z
  let b := B m z
  let y := Y z a b
  have e : a * B m z = b * A m z := mul_comm _ _
  have hy := tangent h hz e
  have dx : X y = b * X z := L.map_smul b z.1
  constructor
  · intro hx
    have hh : b * X z = 0 := dx.symm.trans (flatX hx _ hy)
    exact mul_ne_zero hb (show X z ≠ 0 from hx ▸ hc) hh
  · intro hv
    -- First tangency: velocity reading is stationary, i.e. G=0.
    have h₁ : a * X z - c * b = 0 := by
      have dv : V y = a * X z - b * L z.2 := map_Y L
      rw [mul_comm c, ← hv, ← dv]
      exact flatV hv _ hy
    -- Second tangency: G is stationary.
    have sA := smoothA m hz.2
    have sB := smoothB (z := z) m
    have sG : ContDiffAt ℝ 1 G z :=
      (sA.mul X.contDiff.contDiffAt).sub (contDiffAt_const.mul sB)
    have h₂ := (product_rule sA sB X c y).symm.trans (flatG sG h₁ _ hy)
    rw [dx, dA m hz.2 e, dB] at h₂
    exact nonsingular hc (det_pos h hz.2 hb) h₁ h₂

/-! ### Cartesian rectangles -/

def coord (i : Fin N) (j : Fin d) : Q →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (proj i)

lemma ae_coord (h : Setup m d) {c : ℝ} (hc : c ≠ 0) (i : Fin N) (j : Fin d) :
    ∀ᵐ z ∂m.vol l, z.1 i j ≠ c ∧ z.2 i j ≠ c :=
  ae_linear_launch l h (coord i j) hc

variable (m) in
lemma ae_lab (c : ℝ) (i : Fin N) (j : Fin d) :
    ∀ᵐ z ∂m.vol .lab, z.1 i j ≠ c ∧ z.2 i j ≠ c := by
  let X : P →L[ℝ] ℝ := (coord i j).comp (fst ..)
  let V : P →L[ℝ] ℝ := (coord i j).comp (snd ..)
  filter_upwards [ae_flat m .lab X c, ae_flat m .lab V c] with z hx hv
  let y : P := (rectConst 1, rectConst 1)
  have hy : Tangent m .lab z y := by
    unfold Tangent
    exact Subsingleton.elim _ _
  exact ⟨fun e => one_ne_zero (hx e y hy), fun e => one_ne_zero (hv e y hy)⟩

lemma rect (lo hi : Q)
    (hl : ∀ i j, ∀ᵐ z ∂m.vol l, z.1 i j ≠ lo i j ∧ z.2 i j ≠ lo i j)
    (hu : ∀ i j, ∀ᵐ z ∂m.vol l, z.1 i j ≠ hi i j ∧ z.2 i j ≠ hi i j) :
    ∀ᵐ z ∂m.vol l, (z.1 ∈ closedRect lo hi → z.1 ∈ openRect lo hi) ∧
      (z.2 ∈ closedRect lo hi → z.2 ∈ openRect lo hi) := by
  simp only [← ae_all_iff] at hl hu
  filter_upwards [hl, hu] with z lfz ufz
  constructor
  · exact fun h i j => ⟨(h i j).1.lt_of_ne (lfz i j).1.symm, (h i j).2.lt_of_ne (ufz i j).1⟩
  · exact fun h i j => ⟨(h i j).1.lt_of_ne (lfz i j).2.symm, (h i j).2.lt_of_ne (ufz i j).2⟩

lemma cube_zero {q : Q} (hq : q ∈ closedCube 0) : q = 0 := by
  ext i j
  exact abs_nonpos_iff.mp ((mem_closedCube _).mp hq i j)

lemma ae_cube_launch (h : Setup m d) (r : ℝ) :
    ∀ᵐ z ∂m.vol l, (z.1 ∈ closedCube r → z.1 ∈ cube r) ∧
      (z.2 ∈ closedCube r → z.2 ∈ cube r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have := h.nontrivial
    filter_upwards [m.ae_mem_locus l, ae_B l h] with z hz hb
    constructor
    · exact fun e => (regularConfig_ne_zero hz.2 (cube_zero e)).elim
    · intro e
      rw [B, cube_zero e, ContinuousLinearMap.map_zero] at hb
      exact (hb rfl).elim
  · exact rect l (rectConst (-r)) (rectConst r)
      (ae_coord l h (neg_ne_zero.mpr hr)) (ae_coord l h hr)

lemma transport (h : Setup m d) (t : ℝ) {p : P → Prop} (hp : ∀ᵐ z ∂m.vol l, p z) :
    ∀ᵐ z ∂m.vol l, z ∈ (m.vf d).source t → p ((m.vf d).flow t z) := by
  simp only [ae_iff, Classical.not_imp]
  change m.vol l (_ ∩ (m.vf d).flow t ⁻¹' {z | ¬ p z}) = 0
  rw [(h.pos.carries_flow l t).measure_preimage]
  exact measure_mono_null inter_subset_right (ae_iff.mp hp)

end Faces

/-! ### Face nullity at any time -/

namespace Faces

variable {m : Mass (Fin N)}

public theorem ae_linear (h : Setup m d) (l : Level d) (t : ℝ) {c : ℝ} (hc : c ≠ 0)
    (L : Q →L[ℝ] ℝ) :
    ∀ᵐ z ∂m.vol l, z ∈ (m.vf d).source t →
      L ((m.vf d).flow t z).1 ≠ c ∧ L ((m.vf d).flow t z).2 ≠ c :=
  transport l h t (ae_linear_launch l h L hc)

public theorem ae_cube (h : Setup m d) (l : Level d) (t r : ℝ) :
    ∀ᵐ z ∂m.vol l, z ∈ (m.vf d).source t →
      let w := (m.vf d).flow t z
      (w.1 ∈ closedCube r → w.1 ∈ cube r) ∧ (w.2 ∈ closedCube r → w.2 ∈ cube r) :=
  transport l h t (ae_cube_launch l h r)

public theorem ae_rect (h : Setup m d) (t : ℝ) (l u : Q) :
    ∀ᵐ z ∂m.vol .lab, z ∈ (m.vf d).source t →
      let w := (m.vf d).flow t z
      (w.1 ∈ closedRect l u → w.1 ∈ openRect l u) ∧
        (w.2 ∈ closedRect l u → w.2 ∈ openRect l u) :=
  transport .lab h t (rect .lab l u
    (fun i j => ae_lab _ _ i j) (fun i j => ae_lab _ _ i j))

end Faces

/-! ## The no-return certificate

This follows the “Compactified paths” proof, using its virial estimate
in the lab frame throughout. At an earlier surviving time, test that inertia exceeds
an explicit threshold depending on the target horizon, norm bound and initial data.
-/

namespace Detection

variable (m : Mass (Fin N))
variable {o : Oracle}

def bound (z : P) (u r : ℝ) : ℝ :=
  max (2 * (m.inertia z.1 + |m.H z| * u ^ 2))
    (max (r ^ 2) (32 * u ^ 2 * (r ^ 2 / 2)))

def large (s : Side) (z : P) (u r : ℝ) : Prop :=
  ∃ t, ∃ _ : z ∈ (m.vf d).source (s.time t), 0 < t ∧ t < u ∧
    bound m z u r < m.inertia ((m.vf d).flow (s.time t) z).1

/-- No-return certificate: in the absence of collision ends, guaranteed on non-survival,
and on survival certifies missing the norm-ball of radius `r` (position and velocity).
See `safe_escape`. -/
public def escape (z : P) (t r : ℝ) : Prop :=
  large m .future z t r ∨ large m .past z (-t) r

variable {m}

lemma comp_large (s : Side) :
    Comp o (fun m : Mass (Fin N) => large (d := d) m s) := by
  unfold large bound
  effective
  · exact fun x => (Mass.vf _ d).mem_dom x.property
  · exact fun _ => two_ne_zero
  · exact fun x => x.property

public lemma comp_escape : Comp o (@escape N d) := by
  have hf := comp_large (o := o) (N := N) (d := d) .future
  have hp := comp_large (o := o) (N := N) (d := d) .past
  unfold escape
  effective

variable {z : Phase (Fin N) d} {u r : ℝ} {s : Side}

lemma inertia_le (h : Setup m d) {q : Q} (hq : ‖q‖ ≤ r) : m.inertia q ≤ r ^ 2 := by
  apply (h.pos.inertia_le q).trans
  rw [h.total, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hq 2

lemma misses (h : Setup m d) (hl : large m s z u r)
    (hu : z ∈ (m.vf d).source (s.time u)) :
    r < ‖((m.vf d).flow (s.time u) z).1‖ ∧ r < ‖((m.vf d).flow (s.time u) z).2‖ := by
  obtain ⟨t, -, ht, htu, hb⟩ := hl
  rw [bound, max_lt_iff, max_lt_iff] at hb
  obtain ⟨h₁, h₂⟩ := h.pos.no_return ht.le htu.le le_rfl hu hb.1.le
  constructor
  · exact lt_of_not_ge fun e => hb.2.1.not_ge (h₁.trans (inertia_le h e))
  · refine lt_of_not_ge fun e => hb.2.2.not_ge (h₁.trans (h₂.trans ?_))
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (inertia_le h e) zero_le_two)
      (mul_nonneg (by norm_num) (sq_nonneg _))

open Filter

lemma large_of_not_source (h : Setup m d) (hz : z ∈ ordinary) (hc : ¬ m.Collision s z)
    (hu : 0 ≤ u) (hn : z ∉ (m.vf d).source (s.time u)) : large m s z u r := by
  have := h.nontrivial
  have hl : (m.vf d).life s z ≠ ⊤ :=
    fun e => hn ((m.vf d).life_top_iff.mp e u hu)
  have ha : m.Anomalous s z :=
    Or.inr ((h.pos.collision_or_explosive hz hl).resolve_left hc)
  have hi : Tendsto (fun t => m.inertia ((m.vf d).flow (s.time t) z).1)
      ((m.vf d).endFilter s z) atTop := by
    simp only [← h.pos.radius_sq]
    exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (ha.tendsto_radius h.pos)
  obtain ⟨t, hb, ht, hm⟩ := ((hi.eventually (eventually_gt_atTop (bound m z u r))).and
    ((m.vf d).eventually_time_mem_times s hz)).exists
  have ht' := ((m.vf d).time_mem_times_of_finite hl ht.le).mp hm
  have htu : t < u :=
    ht'.trans_le (not_lt.mp fun e => hn (((m.vf d).time_mem_times_of_finite hl hu).mpr e))
  exact ⟨t, hm, ht, htu, hb⟩

variable {l : Level d}

/-- Ordinary launch, no collision end. -/
@[expose] public def safe (m : Mass (Fin N)) (z : P) :=
  Setup m d ∧ z ∈ ordinary ∧ ∀ s, ¬m.Collision s z

public lemma ae_safe (h : Setup m d) (hl : m.Admissible l) :
    ∀ᵐ z ∂m.vol l, safe m z := by
  have ends' := endsVolume (by rw [Fintype.card_fin]; exact h.count) h.dim h.pos hl
  filter_upwards [m.ae_mem_locus l, ends'.ae_not_collision] with z hz hc
  exact ⟨h, hz.2, hc⟩

public lemma safe_escape (hs : safe m z) (t r : ℝ) :
    (z ∉ (m.vf d).source t → escape m z t r) ∧
    (escape m z t r → z ∈ (m.vf d).source t →
      r < ‖((m.vf d).flow t z).1‖ ∧ r < ‖((m.vf d).flow t z).2‖) := by
  obtain ⟨h, hz, hc⟩ := hs
  constructor
  · intro hn
    rcases le_total 0 t with ht | ht
    · exact Or.inl (large_of_not_source h hz (hc _) ht hn)
    · refine Or.inr (large_of_not_source h hz (hc _) (neg_nonneg.mpr ht) ?_)
      rwa [Side.time_past, neg_neg]
  · rintro (h' | h')
    · exact misses h h'
    · simpa only [Side.time_past, neg_neg] using misses h h'

/-! ## Pricing bounded windows

A hit is semidecidable (survive, then test strict inequalities).
On survival, being outside the *closed* window also has a semitest. That prices misses
from below up to the missing contribution from non-survival; to include that contribution,
add the no-return certificate as another way to recognize misses.
-/

section Decides

variable {X Z : Type} [Rep X] [Rep Z] [MeasurableSpace Z]

/-- An effectively open event with a complementary semitest up to nullity,
uniformly in parameters `X`. -/
@[expose] public def Decides (o : Oracle) (ν : Measure Z) (f : X → Set Z) : Prop :=
  Comp o f ∧ ∃ g : X → Set Z, Comp o g ∧ ∀ x, ∀ᵐ z ∂ν, z ∉ g x ↔ z ∈ f x

variable {ν μ : Measure Z} {f f' : X → Set Z}

public lemma Decides.inter (h : Decides o ν f) (h' : Decides o ν f') :
    Decides o ν (fun x => f x ∩ f' x) := by
  obtain ⟨cf, g, cg, hg⟩ := h
  obtain ⟨cf', g', cg', hg'⟩ := h'
  refine ⟨?_, (fun x => g x ∪ g' x), ?_, fun x => ?_⟩
  · change Comp o (fun x => {z | z ∈ f x ∧ z ∈ f' x})
    effective
  · change Comp o (fun x => {z | z ∈ g x ∨ z ∈ g' x})
    effective
  · filter_upwards [hg x, hg' x] with z e e'
    rw [mem_union, not_or, e, e', mem_inter_iff]

public lemma Decides.comp {Y : Type} [Rep Y] {p : Y → X} (h : Decides o ν f) (hp : Comp o p) :
    Decides o ν (fun y => f (p y)) := by
  obtain ⟨cf, g, cg, hg⟩ := h
  exact ⟨cf.comp hp, _, cg.comp hp, fun y => hg (p y)⟩

public lemma Decides.price [TopologicalSpace Z] [TopRep Z] [OpensMeasurableSpace Z]
    [IsProbabilityMeasure μ] (h : Decides o ν f) (hac : μ ≪ ν) (hμ : Comp o μ) :
    Comp o (fun x => μ.real (f x)) := by
  obtain ⟨cf, g, cg, hg⟩ := h
  refine Comp.of_cuts (hμ.lower_measureReal cf) ?_
  have cg' : Comp o (fun x => (g x)ᶜᶜ) := by simp only [compl_compl]; exact cg
  refine (hμ.upper_measureReal (s := fun x => (g x)ᶜ) cg').congr fun x =>
    congrArg upper (measureReal_congr ?_)
  exact hac.ae_le ((hg x).mono fun _ e => propext e)

end Decides

lemma in_rect : Comp o (openRect (N := N) (d := d)) := by
  unfold openRect
  simp only [mem_Ioo]
  effective

def outside (lo hi q : Q) : Prop := q ∉ closedRect lo hi

lemma out_rect : Comp o (outside (N := N) (d := d)) := by
  unfold outside
  simp only [closedRect, mem_ofPred, mem_Icc, not_forall, not_and_or, not_le]
  effective

@[expose] public def read : Bool → P → Q
  | false => Prod.fst
  | true => Prod.snd

variable {X : Type} [Rep X] {lo hi : X → Config (Fin N) d}

@[expose] public def FaceCondition (m : Mass (Fin N)) (l : Level d) (lo hi : X → Q) : Prop :=
  ∀ (t : ℝ) (x : X), ∀ᵐ z ∂m.vol l, z ∈ (m.vf d).source t →
    let w := (m.vf d).flow t z
    (w.1 ∈ closedRect (lo x) (hi x) → w.1 ∈ openRect (lo x) (hi x)) ∧
    (w.2 ∈ closedRect (lo x) (hi x) → w.2 ∈ openRect (lo x) (hi x))

public lemma channel (h : Setup m d) (hl : m.Admissible l)
    (hm : Comp o m) (clo : Comp o lo) (chi : Comp o hi)
    (faces : FaceCondition m l lo hi) (b : Bool) :
    Decides o (m.vol l) (fun p : ℝ × X =>
      {z | z ∈ (m.vf d).source p.1 ∧
        read b ((m.vf d).flow p.1 z) ∈ openRect (lo p.2) (hi p.2)}) := by
  let r x := ‖hi x - lo x‖ + ‖lo x‖
  have ce := (comp_escape (d := d)).app hm
  have ci := in_rect (N := N) (d := d) (o := o)
  have co := out_rect (N := N) (d := d) (o := o)
  have cb : Comp o (read (N := N) (d := d) b) := by
    cases b
    · exact Comp.prod_fst
    · exact Comp.prod_snd
  refine ⟨?_, (fun p => {z |
    escape m z p.1 (r p.2) ∨
    ∃ _ : z ∈ (m.vf d).source p.1,
      outside (lo p.2) (hi p.2) (read b ((m.vf d).flow p.1 z))}), ?_, ?_⟩
  · simp only [← exists_prop]
    effective
    exact fun p => p.property
  · unfold r
    effective
    exact fun p => p.property
  · rintro ⟨t, x⟩
    filter_upwards [ae_safe h hl, faces t x] with z hs₀ flat
    have good := safe_escape hs₀ t (r x)
    simp only [outside, exists_prop, not_or, not_and, not_not]
    constructor
    · rintro ⟨ne, hit⟩
      have hs := not_not.mp (mt good.1 ne)
      refine ⟨hs, ?_⟩
      cases b
      · exact (flat hs).1 (hit hs)
      · exact (flat hs).2 (hit hs)
    · rintro ⟨hs, hit⟩
      have hit' := openRect_subset_closedRect _ _ hit
      refine ⟨fun e => ?_, fun _ => hit'⟩
      have big := good.2 e hs
      have small := norm_le_of_mem_closedRect hit'
      cases b
      · exact big.1.not_ge small
      · exact big.2.not_ge small

lemma prices (h : Setup m d) (hl : m.Admissible l)
    {μ : Measure P} [IsProbabilityMeasure μ] (hac : μ ≪ m.vol l)
    (hm : Comp o m) (hμ : Comp o μ)
    (clo : Comp o lo) (chi : Comp o hi) (faces : FaceCondition m l lo hi) :
    Comp o (fun t x => detectRectPos m μ t (lo x) (hi x)) ∧
    Comp o (fun t x => detectRectVel m μ t (lo x) (hi x)) ∧
    Comp o (fun t x y => detectRectBoth m μ t (lo x) (hi x) (lo y) (hi y)) := by
  have pos := channel h hl hm clo chi faces false
  have vel := channel h hl hm clo chi faces true
  refine ⟨Comp.curry (pos.price hac hμ), Comp.curry (vel.price hac hμ), ?_⟩
  have sw : Comp o (fun p : (ℝ × X) × X => (p.1.1, p.2)) := by effective
  have joint := ((pos.comp Comp.prod_fst).inter (vel.comp sw)).price hac hμ
  refine Comp.curry (Comp.curry (joint.congr fun _ => ?_))
  refine congrArg μ.real (Set.ext fun _ => ?_)
  exact ⟨fun ⟨⟨a, b⟩, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, a, c⟩⟩

/-- Split the parameter pairs. -/
lemma splitPairs {f : ℝ → X × X → ℝ} {g : ℝ → X × X → ℝ}
    {j : ℝ → X × X → X × X → ℝ}
    (h : Comp o f ∧ Comp o g ∧ Comp o j) :
    Comp o (fun t a b => f t (a, b)) ∧ Comp o (fun t a b => g t (a, b)) ∧
    Comp o (fun t a b c d => j t (a, b) (c, d)) := by
  obtain ⟨hf, hg, hj⟩ := h
  exact ⟨by effective, by effective, by effective⟩

section

variable {μ : Measure (Phase (Fin N) d)} [IsProbabilityMeasure μ]

public theorem comp_cube (h : Setup m d) (hl : m.Admissible l) (hac : μ ≪ m.vol l)
    (hm : Comp o m) (hμ : Comp o μ) :
    Comp o (detectPos m μ) ∧ Comp o (detectVel m μ) ∧ Comp o (detectBoth m μ) :=
  prices (lo := fun r => rectConst (-r)) (hi := rectConst) h hl hac hm hμ
    (by unfold rectConst; effective) (by unfold rectConst; effective) (Faces.ae_cube h _)

public theorem comp_rect (h : Setup m d) (hac : μ ≪ m.vol .lab)
    (hm : Comp o m) (hμ : Comp o μ) :
    Comp o (detectRectPos m μ) ∧ Comp o (detectRectVel m μ) ∧ Comp o (detectRectBoth m μ) := by
  have H := prices (l := .lab) h trivial hac hm hμ Comp.prod_fst Comp.prod_snd
    (fun t x => Faces.ae_rect h t x.1 x.2)
  have := splitPairs H
  exact this

end

end Detection

namespace Detection

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embedding with point at infinity represented by zero.
We use this instead of stereographic projection; note the continuous decoding on
the nonzero image (divide vector by squared last coordinate). -/
@[expose] public def cone (x : E) : E × ℝ :=
  (((1 + ‖x‖)⁻¹ ^ 2) • x, (1 + ‖x‖)⁻¹)

public lemma norm_cone (x : E) : ‖cone x‖ = (1 + ‖x‖)⁻¹ := by
  simp only [cone, Prod.norm_def, norm_smul, Real.norm_eq_abs]
  have h : 0 < 1 + ‖x‖ := by positivity
  rw [abs_pow, abs_of_pos (inv_pos.mpr h)]
  apply max_eq_right
  rw [sq, mul_assoc, mul_le_iff_le_one_right (inv_pos.mpr h), inv_mul_le_one₀ h]
  exact le_add_of_nonneg_left zero_le_one

lemma norm_cone_small {q : ℚ} (hq : 0 < q) {x : E} (hx : ((q⁻¹ : ℚ) : ℝ) < ‖x‖) :
    ‖cone x‖ ≤ q := by
  have hx' : 0 < 1 + ‖x‖ := by positivity
  rw [norm_cone, inv_le_comm₀ hx' (Rat.cast_pos.mpr hq), ← Rat.cast_inv]
  exact hx.le.trans (le_add_of_nonneg_left zero_le_one)

lemma comp_cone [Rep E] [EffNormedSpace E] :
    Comp 0 (cone (E := E)) := by
  unfold cone
  effective
  intro x
  positivity

end

open Classical in
/-- Compute a partial map extended by zero. For each tolerance, two semitests:
domain (compute exactly) or certification of a small answer (use zero). -/
lemma through {α E : Type} [Rep α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Rep E] [EffNormedSpace E]
    {dom : α → Prop} (hd : Comp 0 dom)
    {f : α → E} (hf : CompOn 0 f {x | dom x})
    {test : α → ℚ → Prop} (ht : Comp 0 test)
    (cover : ∀ x q, ¬dom x → test x q)
    (cert : ∀ x q, 0 < q → test x q → dom x → ‖f x‖ ≤ q) :
    Comp 0 (fun x => if dom x then f x else 0) := by
  let s := {z : α × ℚ × Bool |
    0 < z.2.1 ∧ ((z.2.2 = true ∧ dom z.1) ∨ (z.2.2 ≠ true ∧ test z.1 z.2.1))}
  let f' := fun x : {x // dom x} => f x
  have : Comp 0 f' := hf
  have valid (y : s) (b : y.val.2.2 = true) : dom y.val.1 :=
    (y.property.2.resolve_right (fun p => p.1 b)).2
  refine EffMetric.approx (s := s) (g := fun y =>
    if b : y.val.2.2 = true then f' ⟨_, valid y b⟩ else 0)
    (by unfold s; effective) (by effective) ?_ ?_
  · intro x q hq
    by_cases h : dom x
    · exact ⟨true, hq, .inl ⟨rfl, h⟩⟩
    · exact ⟨false, hq, .inr ⟨Bool.false_ne_true, cover _ _ h⟩⟩
  · intro y
    rcases y.property with ⟨hq, ⟨b, d⟩ | ⟨b, h⟩⟩
    · rw [dite_eq_left b, ite_eq_left d]
      exact (dist_self _).trans_le (Rat.cast_nonneg.mpr hq.le)
    · rw [dite_eq_right b, dist_zero_right]
      split
      · exact cert _ _ hq h ‹_›
      · exact (norm_zero.trans_le (Rat.cast_nonneg.mpr hq.le))

open Classical in
@[expose] public def compactPath (m : Mass (Fin N)) (z : P) (t : ℝ) :=
  if z ∈ (m.vf d).source t then
    (cone ((m.vf d).flow t z).1, cone ((m.vf d).flow t z).2)
  else 0

open Classical in
public theorem comp_compactPath :
    CompOn 0 (fun x : Mass (Fin N) × P => compactPath x.1 x.2)
      {x | safe x.1 x.2} := by
  have := comp_cone (E := Q)
  apply Comp.curry
  unfold compactPath
  have ce := comp_escape (N := N) (d := d) (o := 0)
  refine through
    (by effective) ?_
    (test := fun x q => escape x.1.val.1 x.1.val.2 x.2 ((q⁻¹ : ℚ) : ℝ))
    (by effective)
    (fun x _ => (safe_escape x.1.property _ _).1)
    ?_
  · unfold CompOn
    effective
    exact fun x => x.property
  · intro x q hq he hd
    obtain ⟨hq1, hq2⟩ := (safe_escape x.1.property _ _).2 he hd
    exact max_le (norm_cone_small hq hq1) (norm_cone_small hq hq2)

public theorem continuous_compactPath {m : Mass (Fin N)} {z : P}
    (h : safe m z) : Continuous (compactPath m z) := by
  have c := comp_compactPath (N := N) (d := d)
  unfold CompOn at c
  let x : {x : Mass (Fin N) × P // safe x.1 x.2} := ⟨(m, z), h⟩
  obtain ⟨o, hx⟩ := Comp.exists_oracle x
  exact (c.lift.app hx).continuous

end Detection
end OAI.MathematicalPhysics.NewtonianGravity.Four
