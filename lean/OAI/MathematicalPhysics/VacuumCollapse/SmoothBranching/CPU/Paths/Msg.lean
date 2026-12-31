module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChEngineDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Messages in transit

This file defines communication through passages whose transfer kernels
are in the `Pass.Spool` format.

At a cut with socket coordinates, the label is the oscillatory variable.
A *message* is a tensor field depending on the label and three transverse
coordinates (relative time, and two spatial coordinates). We can sample
the field at a gate or on a junction. The integral operators are complex
linear; we use the totalised integral as in the chain engine.

A journey is the data for passage after passage on a powered wire.
`Journey.progress`: the gate source field evolves through

* passage 0: send the source;
* junction 0 & passage 1: refract the resulting message;
* junction 1 & passage 2;
* ...

The messages are in **normalised** units; passage voltage factors have
telescoped out. Thus each refractive step carries an explicit factor
h^(-2ι), to be paid for by the focusing estimate.

See Ci5–6, Ck9, Va.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false
public section
noncomputable section

open Pass EAlg Ultra Param
open scoped Matrix

@[expose] section

/-- Message in face coordinates (label; relative time and side). -/
abbrev Msg := ℝ → V 3 → Ten ℂ

/-! ### Coordinates -/

section

def label (z : V 4) : ℝ := (sp z) 0

def transverse (z : V 4) : V 3 := tx (z 0) (sp (sp z))

def join (u : ℝ) (X : V 3) : V 4 := tx (X 0) (tx u (sp X))

variable (u : ℝ) (X : V 3) (z : V 4)

@[simp] theorem label_join : label (join u X) = u := by
  simp [join, label]

@[simp] theorem transverse_join : transverse (join u X) = X := by
  simp [join, transverse]

@[simp] theorem join_label_transverse : join (label z) (transverse z) = z := by
  simp [join, label, transverse]

theorem norm_join : ‖join u X‖ = max ‖u‖ ‖X‖ := by
  rw [join, norm_tx, norm_tx, max_left_comm, ← norm_tx, tx_sp]

theorem norm_label_transverse : ‖z‖ = max ‖label z‖ ‖transverse z‖ := by
  rw [← norm_join, join_label_transverse]

theorem norm_label_le : ‖label z‖ ≤ ‖z‖ := by
  rw [norm_label_transverse]
  exact le_max_left ..

theorem norm_transverse_le : ‖transverse z‖ ≤ ‖z‖ := by
  rw [norm_label_transverse]
  exact le_max_right ..

/-- Reordering as a linear isometry. -/
def joinIso : (ℝ × V 3) ≃ₗᵢ[ℝ] V 4 where
  toFun p := join p.1 p.2
  invFun z := (label z, transverse z)
  left_inv p := Prod.ext (label_join p.1 p.2) (transverse_join p.1 p.2)
  right_inv := join_label_transverse
  map_add' p q := by
    simp only [join, Prod.fst_add, Prod.snd_add, Pi.add_apply, sp_add, tx_add]
  map_smul' c p := by
    simp only [join, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      sp_smul, tx_smul, RingHom.id_apply]
  norm_map' p := norm_join p.1 p.2

theorem joinIso_apply (p) : joinIso p = join p.1 p.2 := rfl

theorem joinIso_symm_apply : joinIso.symm z = (label z, transverse z) := rfl

@[simp] theorem join_zero : join 0 0 = 0 := map_zero joinIso
@[simp] theorem label_zero : label 0 = 0 := rfl
@[simp] theorem transverse_zero : transverse 0 = 0 := tx_zero_zero

theorem label_chart (f : Face) : label (f.chart z) = f.phase z := by
  simp [Face.chart, Face.uv, label]

theorem transverse_chart (f : Face) :
    transverse (f.chart z) = tx (z 0 - f.center 0) (f.side (sp z)) := by
  simp [Face.chart, Face.uv, transverse]

end

/-! ### I/O -/

def load (src : Face) (cut : V 4 → ℝ) : CFld →ₗ[ℂ] Msg where
  toFun F u X := cut (join u X) • F (src.loc (join u X))
  map_add' F G := funext fun _ => funext fun _ => smul_add _ (F _) (G _)
  map_smul' c F := funext fun _ => funext fun _ => smul_comm _ c (F _)

def deliver (dst : Face) : Msg →ₗ[ℂ] CFld where
  toFun g z := g (label (dst.chart z)) (transverse (dst.chart z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem load_apply (src : Face) (cut : V 4 → ℝ) (F : CFld) (u : ℝ) (X : V 3) :
    load src cut F u X = cut (join u X) • F (src.loc (join u X)) := rfl

theorem deliver_apply (dst : Face) (g : Msg) (z : V 4) :
    deliver dst g z = g (label (dst.chart z)) (transverse (dst.chart z)) := rfl

end

/-! ### Single-step operators -/

section

variable (K δ : ℝ) (B : Spool)

/-- Through a passage, integrating against a source message (including in time).
The four integration variables are in the order *relative time, label, side*. -/
def send : Msg →ₗ[ℂ] Msg where
  toFun g v Y := intV fun z : V 4 =>
    beam K δ B v Y (label z) (transverse z) *ᵥ g (label z) (transverse z)
  map_add' g g' := by
    funext v Y
    simp only [Pi.add_apply, Matrix.mulVec_add, intV_add]
  map_smul' c g := by
    funext v Y
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, intV_smul]

/-- Through a passage with fixed input time. -/
def relay (s : ℝ) : (V 3 → Ten ℂ) →ₗ[ℂ] Msg where
  toFun g v Y := intV fun p : V 3 =>
    beam K δ B v Y (p 0) (tx s (sp p)) *ᵥ g p
  map_add' g g' := by
    funext v Y
    simp only [Pi.add_apply, Matrix.mulVec_add, intV_add]
  map_smul' c g := by
    funext v Y
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, intV_smul]

variable (χ Ψ : V 3 → ℝ)

/-- At a junction, change label (plus clip). `p` below is the **new** spatial
chart coordinate. -/
@[expose] def shiftLabel : Msg →ₗ[ℂ] (V 3 → Ten ℂ) where
  toFun g p := χ p • g (p 0 + Ψ p) (tx 0 (sp p))
  map_add' g g' := funext fun _ => smul_add _ (g _ _) (g' _ _)
  map_smul' c g := funext fun _ => smul_comm _ c (g _ _)

/-- Junction lens followed by through-passage. -/
@[expose] def refract : Msg →ₗ[ℂ] Msg :=
  relay K δ B 0 ∘ₗ shiftLabel χ Ψ

theorem send_apply (g : Msg) (v : ℝ) (Y : V 3) :
    send K δ B g v Y = intV fun z : V 4 =>
      beam K δ B v Y (label z) (transverse z) *ᵥ g (label z) (transverse z) := by rfl

theorem relay_apply (s : ℝ) (g : V 3 → Ten ℂ) (v : ℝ) (Y : V 3) :
    relay K δ B s g v Y = intV fun p : V 3 =>
      beam K δ B v Y (p 0) (tx s (sp p)) *ᵥ g p := by rfl

theorem refract_apply (g : Msg) (v : ℝ) (Y : V 3) :
    refract K δ B χ Ψ g v Y = intV fun p : V 3 =>
      beam K δ B v Y (p 0) (tx 0 (sp p)) *ᵥ
        (χ p • g (p 0 + Ψ p) (tx 0 (sp p))) := by rfl

end

@[expose] section

/-! ### Aperture mask -/

section
open SmoothBranching.Extensions

open scoped _root_.ContDiff

def window (t : ℝ) : ℝ := Real.smoothTransition (4 - t ^ 2)

def windowY (y : V 2) : ℝ := window (y 0) * window (y 1)

/-- Aperture with scales U (label) and Y (transverse). -/
def aperture (U Y : ℝ) (p : V 3) : ℝ :=
  window (p 0 / U) * windowY (Y⁻¹ • sp p)

theorem window_smooth : ContDiff ℝ ∞ window :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem windowY_smooth : ContDiff ℝ ∞ windowY :=
  (window_smooth.comp (contDiff_apply ..)).mul (window_smooth.comp (contDiff_apply ..))

theorem aperture_smooth (U Y : ℝ) : ContDiff ℝ ∞ (aperture U Y) :=
  (window_smooth.comp ((contDiff_apply ..).div_const _)).mul
    (windowY_smooth.comp (contDiff_id.sp.const_smul Y⁻¹))

theorem window_nonneg (t) : 0 ≤ window t := Real.smoothTransition.nonneg _

theorem window_le (t) : window t ≤ 1 := Real.smoothTransition.le_one _

theorem window_one {t : ℝ} (h : |t| ≤ 1) : window t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  linarith [sq_abs t, pow_le_pow_left₀ (abs_nonneg _) h 2]

theorem window_lt {t : ℝ} (h : window t ≠ 0) : |t| < 2 := by
  by_contra! hu
  apply h
  refine Real.smoothTransition.zero_of_nonpos ?_
  linarith [sq_abs t, pow_le_pow_left₀ (by norm_num) hu 2]

theorem windowY_nonneg (y) : 0 ≤ windowY y :=
  mul_nonneg (window_nonneg _) (window_nonneg _)

theorem windowY_le (y) : windowY y ≤ 1 :=
  (mul_le_of_le_one_left (window_nonneg _) (window_le _)).trans (window_le _)

theorem windowY_one {y : V 2} (h : ‖y‖ ≤ 1) : windowY y = 1 := by
  have w (i) := window_one ((norm_le_pi_norm y i).trans h)
  rw [windowY, w, w, mul_one]

theorem windowY_lt {y : V 2} (h : windowY y ≠ 0) : ‖y‖ < 2 := by
  rw [windowY, mul_ne_zero_iff] at h
  rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]
  exact Fin.forall_fin_two.mpr ⟨window_lt h.1, window_lt h.2⟩

theorem aperture_nonneg (U Y p) : 0 ≤ aperture U Y p :=
  mul_nonneg (window_nonneg _) (windowY_nonneg _)

theorem aperture_le (U Y p) : aperture U Y p ≤ 1 :=
  (mul_le_of_le_one_left (windowY_nonneg _) (window_le _)).trans (windowY_le _)

theorem aperture_one {U Y : ℝ} (hU : 0 < U) (hY : 0 < Y) {p : V 3}
    (hu : |p 0| ≤ U) (hy : ‖sp p‖ ≤ Y) : aperture U Y p = 1 := by
  rw [aperture, window_one, windowY_one, one_mul]
  · rwa [norm_smul, norm_inv, Real.norm_of_nonneg hY.le, inv_mul_le_iff₀ hY, mul_one]
  · rwa [abs_div, abs_of_pos hU, div_le_iff₀ hU, one_mul]

theorem aperture_lt {U Y : ℝ} (hU : 0 < U) (hY : 0 < Y) {p : V 3}
    (h : aperture U Y p ≠ 0) : |p 0| < 2 * U ∧ ‖sp p‖ < 2 * Y := by
  rw [aperture, mul_ne_zero_iff] at h
  have hu := window_lt h.1
  have hy := windowY_lt h.2
  rw [abs_div, abs_of_pos hU, div_lt_iff₀ hU] at hu
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hY.le, inv_mul_lt_iff₀ hY, mul_comm] at hy
  exact ⟨hu, hy⟩

end

/-! ### Powered schedule -/

/-- Lens aperture cost in the label direction. -/
@[upar_def] def apertureU : Hy ℝ := 0.05 * σ0

/-- Lens aperture cost in the spatial transverse direction. -/
@[upar_def] def apertureY : Hy ℝ := 0.2 * ι

def lensMask [UIdx] (h : ℝ) : V 3 → ℝ :=
  aperture (h ^ apertureU) (h ^ apertureY)

/-- Journey through any number of passages on a powered wire.
`phase i`: label mismatch at the junction **after** passage i.
`cut`: clip the input in local coordinates. -/
structure Journey where
  src : Face
  h : ℝ
  cut : V 4 → ℝ
  spool : ℕ → Spool
  phase : ℕ → V 3 → ℝ
  deriving Inhabited

end

namespace Journey

variable [UIdx] (J : Journey)

/-- Physical gate source to first message, after passage 0. -/
@[expose] def first : CFld →ₗ[ℂ] Msg :=
  (J.h ^ (-4 * a - 1)) • (send J.h⁻¹ 0 (J.spool 0) ∘ₗ load J.src J.cut)

/-- After passage i to after passage (i + 1). -/
@[expose] def step (i : ℕ) : Msg →ₗ[ℂ] Msg :=
  (J.h ^ (-2 * ι)) • refract J.h⁻¹ 0 (J.spool (i + 1)) (lensMask J.h) (J.phase i)

/-- Physical gate source to message after passage i. -/
def progress : ℕ → (CFld →ₗ[ℂ] Msg) :=
  Nat.rec J.first (fun i g => J.step i ∘ₗ g)

theorem first_apply (F : CFld) :
    J.first F = (J.h ^ (-4 * a - 1)) •
      send J.h⁻¹ 0 (J.spool 0) (load J.src J.cut F) := rfl

theorem step_apply (i : ℕ) (g : Msg) :
    J.step i g = (J.h ^ (-2 * ι)) •
      refract J.h⁻¹ 0 (J.spool (i + 1)) (lensMask J.h) (J.phase i) g := rfl

theorem progress_zero : J.progress 0 = J.first := by rfl

theorem progress_succ (i : ℕ) : J.progress (i + 1) = J.step i ∘ₗ J.progress i := by rfl

end Journey

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
