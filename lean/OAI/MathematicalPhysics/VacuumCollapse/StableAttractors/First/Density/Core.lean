module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Short
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

/-!
# The spherical background and radial evolution variables

Matrix operations; colors and panels; Ctx, our background setup.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Accelerate FastCLM

/-!
## Radial evolution variables: matrix operations
-/

open scoped Entries

section
open Mat

/-- Projection onto symmetric matrices with y row/column omitted.
On contravariant densities, isolates the evolution components;
on metric perturbations, fixes the radial gauge choice. -/
def evol : Mat 4 →L[ℝ] Mat 4 :=
  cl (fun m i j => if i = 1 ∨ j = 1 then 0 else (m i j + m j i)/2) (by intros _ _ _ _; entries)

theorem evol_evol (m : Mat 4) : evol (evol m) = evol m := by
  simp only [evol, cl_apply]; entries

theorem evol_symm (m : Mat 4) : (evol m).Symm := by
  simp only [evol, cl_apply]; entries

/-- A convenient block matrix. -/
def block (x y z w : ℝ) : Mat 4 :=
  ![![x, y, 0, 0], ![y, z, 0, 0], ![0, 0, w, 0], ![0, 0, 0, w]]

/-- Symmetric angular-tracefree projection. -/
def tt : Mat 4 →L[ℝ] Mat 4 :=
  cl (fun m =>
    let x := (m 2 2 - m 3 3)/2
    let y := (m 2 3 + m 3 2)/2
    ![0, 0, ![0, 0, x, y], ![0, 0, y, -x]]) (by intros _ _ _ _; entries)

/-- Make a regular-part matrix (no y components, TT zero).
Arguments: ss, half angular trace, mixed scale, source of mixed s/angular. -/
def plain (x w r : ℝ) (m : Mat 4) : Mat 4 :=
  let a := r * (m 0 2 + m 2 0)/2
  let b := r * (m 0 3 + m 3 0)/2
  ![![x, 0, a, b], 0, ![a, 0, w, 0], ![b, 0, 0, w]]

/-- Half angular trace. -/
def atr (m : Mat 4) := (m 2 2 + m 3 3)/2

/-- Principal coefficient of the evolution equations (including regular part). -/
def princ (q : ℝ) : Mat 4 →L[ℝ] Mat 4 :=
  cl (fun m => q • tt m + plain (-atr m) (-(m 0 0)/2 - q * atr m) (1/2) m) (by
    intros _ _ _ _
    simp only [tt, cl_apply]
    entries (defs := [plain, atr]))

/-- Inverse regular block, TT killed. -/
def rsolve (q : ℝ) : Mat 4 →L[ℝ] Mat 4 :=
  cl (fun m => plain (2 * (q * m 0 0 - atr m)) (-(m 0 0)) 2 m)
    (by intros _ _ _ _; entries (defs := [plain, atr]))

local macro "surface" : tactic =>
  `(tactic| (simp only [rsolve, princ, tt, evol, cl_apply]; entries (defs := [plain, atr])))

variable (q : ℝ) (m : Mat 4)

theorem tt_tt : tt (tt m) = tt m := by surface
theorem evol_tt : evol (tt m) = tt m := by surface
theorem tt_evol : tt (evol m) = tt m := by surface
theorem evol_princ : evol (princ q m) = princ q m := by surface
theorem evol_rsolve : evol (rsolve q m) = rsolve q m := by surface
theorem princ_tt : princ q (tt m) = q • tt m := by surface
theorem princ_rsolve : princ q (rsolve q m) = evol m - tt m := by surface

/-- Affine dependence on q. -/
theorem princ_affine : princ q m = princ 0 m + q • (princ 1 m - princ 0 m) := by surface

/-- Angular-only support. -/
def Angular (m : Mat 4) : Prop :=
  ∀ i j : Fin 4, i.val < 2 ∨ j.val < 2 → m i j = 0

theorem tt_ang : Angular (tt m) := by
  simp only [tt, cl_apply]; entries

/-! ### Stabilizer algebra -/

/-- Identity in the radial block; no mixing. -/
def AngularMap (a : Mat 4) : Prop :=
  ∀ i j : Fin 4, i.val < 2 ∨ j.val < 2 → a i j = if i = j then 1 else 0

variable {a : Mat 4}

/-- Matrices modeling the stabilizer action. -/
structure Fixed (a : Mat 4) : Prop where
  fix : AngularMap a
  right : a.mm a.tp = one 4
  left : a.tp.mm a = one 4

theorem Fixed.evol_pull (ha : Fixed a) :
    evol (m.pull a) = (evol m).pull a := by
  simp only [evol, cl_apply]
  entries (rw := [ha.fix])

theorem Fixed.tt_pull (ha : Fixed a) :
    tt (m.pull a) = (tt m).pull a := by
  simp only [tt, cl_apply]
  entries (rw := [ha.fix]) [ha.right, ha.left]

theorem Fixed.princ_pull (ha : Fixed a) :
    princ q (m.pull a) = (princ q m).pull a := by
  simp only [princ, tt, cl_apply]
  entries (defs := [plain, atr]) (rw := [ha.fix]) [ha.right, ha.left]

theorem Fixed.rsolve_pull (ha : Fixed a) :
    rsolve q (m.pull a) = (rsolve q m).pull a := by
  simp only [rsolve, cl_apply]
  entries (defs := [plain, atr]) (rw := [ha.fix]) [ha.right, ha.left]

/-! ### Recovering from the missing row -/

def row : Mat 4 →L[ℝ] X 4 :=
  cl (fun m => m 1) (by intros _ _ _ _; rfl)

def placeRow : X 4 →L[ℝ] Mat 4 :=
  cl (fun r i j => if i = 1 then r j else if j = 1 then r i else 0)
    (by intros _ _ _ _; entries)

theorem evol_row {m : Mat 4} (hm : m.Symm) :
    evol m + placeRow (row m) = m := by
  simp only [evol, row, placeRow, cl_apply]
  entries [hm]

end

/-!
## Finite angular types

"Color" c with space V indexes a family of fields that depends linearly
on v : V. Scaling and rotations pull such fields back to one another.

Also: profiles on color space and their panel subspace.
-/

section
open Similarity

/-- A finite-dimensional color space with a quarter turn and a commuting
right action of Spin(3); ω is the log-dilation frequency. We assume a
smooth ambient parametrization of the action (as in the polynomial case). -/
structure Color where
  ω : ℝ
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  J : V →L[ℝ] V
  act : X 4 → (V →L[ℝ] V)
  sq (v : V) : J (J v) = -v
  one (v : V) : act Spin.one v = v
  mul {p q : X 4} (hp : len p = 1) (hq : len q = 1) (v : V) :
    act (Spin.mul p q) v = act q (act p v)
  comm {q : X 4} (hq : len q = 1) (v : V) : act q (J v) = J (act q v)
  smooth_act : ∀ {n : ℕ∞}, ContDiff ℝ n act

attribute [instance] Color.group Color.space Color.finite

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)

def swing (t : ℝ) : V →L[ℝ] V :=
  Real.cos t • .id ℝ V + Real.sin t • J

theorem swing_apply (t : ℝ) (v : V) :
    swing J t v = Real.cos t • v + Real.sin t • J v := rfl

theorem swing_zero (v : V) : swing J 0 v = v := by simp [swing_apply]

theorem swing_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (swing J) := by unfold swing; fun_prop

theorem norm_swing (t : ℝ) : ‖swing J t‖ ≤ 1 + ‖J‖ := by
  unfold swing
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_mul (Real.abs_cos_le_one t) ContinuousLinearMap.norm_id_le (norm_nonneg _)
      zero_le_one).trans (by simp)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)

variable (sq : ∀ v, J (J v) = -v)
include sq

theorem swing_add (t u : ℝ) (v : V) :
    swing J (t+u) v = swing J t (swing J u v) := by
  simp only [swing_apply, Real.cos_add, Real.sin_add, map_add, map_smul, sq]
  module

theorem deriv_swing (t : ℝ) :
    HasDerivAt (swing J) (J.comp (swing J t)) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (ContinuousLinearMap.id ℝ V)).add
    ((Real.hasDerivAt_sin t).smul_const J)
  convert! h using 1
  apply ContinuousLinearMap.ext; intro v
  change J (swing J t v) = -Real.sin t • v + Real.cos t • J v
  rw [swing_apply, map_add, map_smul, map_smul, sq, smul_neg, neg_smul, add_comm]
end

namespace Color
variable (c : Color)

/-- Phase when shrinking by exp(-s). -/
def phase (s : ℝ) : c.V →L[ℝ] c.V := swing c.J (c.ω * s)

theorem phase_apply (s : ℝ) (v : c.V) :
    c.phase s v = Real.cos (c.ω * s) • v + Real.sin (c.ω * s) • c.J v := rfl

theorem phase_zero (v : c.V) : c.phase 0 v = v := by rw [phase, mul_zero, swing_zero]

theorem phase_add (s t : ℝ) (v : c.V) :
    c.phase (s+t) v = c.phase s (c.phase t v) := by
  unfold phase; rw [mul_add, swing_add _ c.sq]

theorem smooth_phase {n : WithTop ℕ∞} : ContDiff ℝ n c.phase :=
  (swing_smooth _).comp (contDiff_const.mul contDiff_id)

theorem act_phase {q : X 4} (hq : len q = 1) (s : ℝ) (v : c.V) :
    c.act q (c.phase s v) = c.phase s (c.act q v) := by
  rw [phase_apply, map_add, map_smul, map_smul, c.comm hq, phase_apply]

theorem phase_deriv (v : c.V) : HasDerivAt (fun s => c.phase s v) (c.ω • c.J v) 0 := by
  simp only [phase_apply]
  have l := (hasDerivAt_id' (0 : ℝ)).const_mul c.ω
  simpa using! (l.cos.smul_const v).add (l.sin.smul_const (c.J v))

end Color

open Mat

/-! ### The spatial rotation on components -/

abbrev rot (q : X 4) : Mat 4 := P (R q)

theorem rot_mv (q x : X 4) : (rot q).mv x = Spin.actT q x :=
  P_R_mv q x

theorem rot_one : rot Spin.one = Mat.one 4 := by rw [rot, R_one, P_one]

theorem rot_mul (p q : X 4) :
    rot (Spin.mul p q) = (rot p).mm (rot q) := by unfold rot; rw [R_mul, P_mm]

section
variable {q : X 4} (hq : len q = 1)
include hq

theorem rot_inv : (rot q).inv = (rot q).tp :=
  (tp_tp _).symm.trans (congrArg tp (spin hq).P_inv_tp)

theorem rot_left : (rot q).tp.mm (rot q) = Mat.one 4 := by
  rw [← rot_inv hq, inv_mm_self (spin hq).det_p]

theorem rot_right : (rot q).mm (rot q).tp = Mat.one 4 := by
  rw [← rot_inv hq, mm_inv (spin hq).det_p]

theorem rot_conj : rot (Spin.conj q) = (rot q).tp := by
  rw [← rot_inv hq]
  exact (inv_eq_left_inv (by rw [← rot_mul, Spin.conj_mul_of_mem hq, rot_one])).symm

end

theorem smooth_rot {n : WithTop ℕ∞} : ContDiff ℝ n rot := by
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  simp_rw [← mv_axis_apply _ j i, rot_mv]
  fun_prop

/-- Pole direction for polar samples/directions. -/
def pole : X 3 := ![1, 0, 0]

theorem len_pole : len pole = 1 := by
  apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
  rw [len_sq_dot]
  entries (defs := [pole])

private theorem cols {q : X 4} (hq : Spin.act q pole = pole) :
    ∀ i j : Fin 4, j.val < 2 → rot q i j = if i = j then 1 else 0 := by
  rw [← R_mv] at hq
  entries (defs := [rot, P, pole]) [hq]

theorem rot_fixed {q : X 4} (hq : len q = 1) (hp : Spin.act q pole = pole) : Fixed (rot q) := by
  refine ⟨?_, rot_right hq, rot_left hq⟩
  have hx := cols (show Spin.act (Spin.conj q) pole = pole by
    conv_lhs => rw [← hp]
    rw [← Spin.act_mul, Spin.conj_mul_of_mem hq, Spin.act_one])
  rw [rot_conj hq] at hx
  entries [cols hp, hx]

/-! ### Profiles, panels -/

namespace Color
variable (c : Color)

/-- Profile space (colored matrices). -/
abbrev Prof := c.V →L[ℝ] Mat 4

/-- Symmetric and equivariant under the stabilizer of the pole. -/
structure Stable (F : c.Prof) : Prop where
  symm (v : c.V) : (F v).Symm
  rotates {q : X 4} (hq : len q = 1) (hp : Spin.act q pole = pole) (v : c.V) :
    (F v).pull (rot q) = F (c.act q v)

structure OnPanel (F : c.Prof) : Prop extends c.Stable F where
  evol (v : c.V) : evol (F v) = F v

open ContinuousLinearMap (comp_apply)

def stableSpace : Submodule ℝ c.Prof where
  carrier := {F | c.Stable F}
  zero_mem' := ⟨fun _ => by intros _ _; rfl, fun _ _ _ => zero_pull _⟩
  add_mem' {F G} (h : c.Stable F) (k : c.Stable G) :=
    ⟨fun _ => (h.symm _).add (k.symm _), fun hq hp v => by
      rw [add_apply, add_apply, add_pull, h.rotates hq hp, k.rotates hq hp]⟩
  smul_mem' t F h := by
    change c.Stable _ at h
    exact ⟨fun _ => (h.symm _).smul _, fun hq hp v => by
      rw [smul_apply, smul_apply, smul_pull, h.rotates hq hp]⟩

def panelSpace : Submodule ℝ c.Prof where
  carrier := {F | c.OnPanel F}
  zero_mem' := ⟨c.stableSpace.zero_mem, fun _ => map_zero _⟩
  add_mem' {F G} (h : c.OnPanel F) (k : c.OnPanel G) :=
    ⟨c.stableSpace.add_mem h.toStable k.toStable, fun _ => by
      rw [add_apply, map_add, h.evol, k.evol]⟩
  smul_mem' t F h := by
    change c.OnPanel _ at h
    exact ⟨c.stableSpace.smul_mem _ h.toStable, fun _ => by
      rw [smul_apply, map_smul, h.evol]⟩

/-- Stable colored matrices in the image of the evolution projection.
A type wrapper for performance: use generic instances from the normed
space structure rather than exposing a submodule of a CLM space. -/
def Panel : Type := c.panelSpace

instance : NormedAddCommGroup c.Panel := inferInstanceAs (NormedAddCommGroup c.panelSpace)
instance : NormedSpace ℝ c.Panel := inferInstanceAs (NormedSpace ℝ c.panelSpace)
instance : FiniteDimensional ℝ c.Panel := inferInstanceAs (FiniteDimensional ℝ c.panelSpace)

def val : c.Panel →L[ℝ] c.Prof := c.panelSpace.subtypeL

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev post (L : E →L[ℝ] F) :=
  ContinuousLinearMap.compL ℝ c.V _ _ L

theorem post_apply (L : E →L[ℝ] F) (f : c.V →L[ℝ] E) (v : c.V) :
    c.post L f v = L (f v) := rfl

theorem post_reg {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k} {f : G → E →L[ℝ] F} (hf : Reg k f) :
    Reg k (fun y => c.post (f y)) :=
  (ContinuousLinearMap.compL ℝ c.V E F).contDiff.comp hf
end

def proj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) : E →L[ℝ] S :=
  (S.projectionOnto _ S.exists_isCompl.choose_spec).toContinuousLinearMap

/-- A projection onto stable profiles along an arbitrary complement. -/
def project : c.Prof →L[ℝ] c.Prof :=
  c.stableSpace.subtypeL.comp (proj c.stableSpace)

theorem project_stable (f : c.Prof) : c.Stable (c.project f) := by
  rw [project, comp_apply]
  exact Subtype.property (p := fun f => f ∈ c.stableSpace) _

theorem project_fixed {f : c.Prof} (hf : c.Stable f) : c.project f = f :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left
    c.stableSpace.exists_isCompl.choose_spec ⟨f, hf⟩)

theorem panel_ext {f g : c.Panel} (h : ∀ v, c.val f v = c.val g v) : f = g :=
  Subtype.ext (ContinuousLinearMap.ext h)

theorem onPanel (f : c.Panel) : c.OnPanel (c.val f) := f.property

theorem panel_map (M : Mat 4 →L[ℝ] Mat 4) (e : ∀ m, evol (M m) = M m)
    (k : ∀ {a}, Fixed a → ∀ m, M (m.pull a) = (M m).pull a)
    {f : c.Prof} (hf : c.Stable f) :
    c.OnPanel (c.post M f) :=
  ⟨⟨fun v => (e (f v)) ▸ evol_symm _, fun hq hp v => by
      rw [post_apply, post_apply, ← hf.rotates hq hp, k (rot_fixed hq hp)]⟩,
    fun v => e (f v)⟩

def panelMap (M : Mat 4 →L[ℝ] Mat 4) (e : ∀ m, evol (M m) = M m)
    (k : ∀ {a}, Fixed a → ∀ m, M (m.pull a) = (M m).pull a) :
    c.Panel →L[ℝ] c.Panel :=
  (c.post M).restrict fun f (h : c.OnPanel f) => c.panel_map M e k h.toStable

/-- TT projection on panels. -/
def TF : c.Panel →L[ℝ] c.Panel :=
  c.panelMap tt evol_tt (fun ha m => ha.tt_pull m)

/-- Principal coefficient. -/
def principal (q : ℝ) : c.Panel →L[ℝ] c.Panel :=
  c.panelMap (princ q) (evol_princ q) (fun ha m => ha.princ_pull q m)

/-- Regular-block solve. -/
def solve (q : ℝ) : c.Panel →L[ℝ] c.Panel :=
  c.panelMap (rsolve q) (evol_rsolve q) (fun ha m => ha.rsolve_pull q m)

/-- Phase generator. -/
def K : c.Panel →L[ℝ] c.Panel :=
  (ContinuousLinearMap.compL ℝ c.V _ (Mat 4) |>.flip c.J).restrict (by
    intro f hf
    change c.OnPanel f at hf
    refine ⟨⟨fun v => hf.symm _, fun hq hp v => ?_⟩, fun v => hf.evol _⟩
    change (f (c.J v)).pull _ = f (c.J _)
    rw [hf.rotates hq hp, c.comm hq])

variable (q : ℝ) (f : c.Panel) (v : c.V)

theorem TF_val : c.val (c.TF f) v = tt (c.val f v) := rfl
theorem principal_val : c.val (c.principal q f) v = princ q (c.val f v) := rfl
theorem K_val : c.val (c.K f) v = c.val f (c.J v) := rfl
theorem solve_val : c.val (c.solve q f) v = rsolve q (c.val f v) := rfl

theorem TF_TF : c.TF (c.TF f) = c.TF f :=
  c.panel_ext fun _ => tt_tt _

theorem K_K : c.K (c.K f) = -f :=
  c.panel_ext fun _ => by rw [K_val, K_val, c.sq, map_neg]; rfl

theorem TF_K : c.TF (c.K f) = c.K (c.TF f) :=
  c.panel_ext fun _ => rfl

theorem principal_TF : c.principal q (c.TF f) = q • c.TF f :=
  c.panel_ext fun _ => princ_tt _ _

theorem principal_solve : c.principal q (c.solve q f) = f - c.TF f :=
  c.panel_ext fun v => by
    rw [map_sub, sub_apply, principal_val, solve_val, TF_val, princ_rsolve, (c.onPanel f).evol v]

theorem principal_affine :
    c.principal q = c.principal 0 + q • (c.principal 1 - c.principal 0) :=
  ContinuousLinearMap.ext fun f => c.panel_ext fun v => princ_affine q (c.val f v)

theorem continuous_principal : Continuous c.principal := by
  have h := funext c.principal_affine
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Extract a panel by projecting to stable profiles then to evolution components. -/
def extract : c.Prof →L[ℝ] c.Panel :=
  ((c.post evol).comp c.project).codRestrict c.panelSpace fun f =>
    c.panel_map evol evol_evol (fun ha m => ha.evol_pull m) (c.project_stable f)

theorem val_extract {g : c.Prof} (hg : c.Stable g) :
    c.val (c.extract g) v = evol (g v) := by
  change evol (c.project g v) = _
  rw [c.project_fixed hg]

theorem extract_val : c.extract (c.val f) = f :=
  c.panel_ext fun v =>
    (c.val_extract _ (c.onPanel f).toStable).trans ((c.onPanel f).evol v)

end Color
end

/-!
## Density proof context

Data extracted from the stationary spherical-family frame. The
nonlinear solution is used only as a background; estimates here
may depend arbitrarily on the individual solution.
-/

open Red

/-- Through CH (including vertex). -/
def through : Set (X 4) := {x | x 0 ≤ lip * len x}
def before : Set (X 4) := {x | x 0 < lip * len x}

/-- Gas regularity on nonzero sections with homogeneous momentum. -/
structure RegularGas {d : ℕ} (k : ℕ∞) (w : ℕ) (b : X d → X 3 → ℝ) : Prop extends RepGas w b where
  reg (x p) : x ≠ 0 → p ≠ 0 → CAt k (Function.uncurry b) (x, p)

/-- Background data: regular CSS metric and gas, spherically
symmetric and solving Einstein through CH; gentle ray flow
and barrier property; radial chart with shape and motion
properties.  -/
structure Ctx where
  n : ℕ
  big : 10000 ≤ n
  reg : ℕ
  ample : 10*n ≤ reg
  g : Met
  g_zero : g 0 = 0
  temporal {x} (hx : x ≠ 0) : TemporalAt reg g x
  g_css (x) {a : ℝ} (ha : 0 < a) : g (a • x) = g x
  g_rot {q : X 4} (hq : len q = 1) {x} (hx : x ∈ through) :
    (g (Spin.actT q x)).pull (rot q) = g x
  gentle : Gentle g (rate n)
  barrier : ∀ x : X 4, x ≠ 0 → x 0 = lip * len x →
    ∀ p : X 3, p ≠ 0 → lip * (x ⬝ᵥ (wind g x p).1) ≤ len x

  b : Br
  b_reg : RegularGas ((n+30 : ℕ) : ℕ∞) 4 b
  b_css (x) {a : ℝ} (ha : 0 < a) : b (a • x) = b x
  b_rot {q : X 4} (hq : len q = 1) {x} (hx : x ∈ through) (p) :
    b (Spin.actT q x) (Spin.act q p) = b x p
  β : GasDir
  β_reg : RegularGas ((n+30 : ℕ) : ℕ∞) 2 β
  β_css (x) {a : ℝ} (ha : 0 < a) : β (a • x) = β x

  tr_zero : tr g b = 0
  launch (x p) : b (X.cons 0 x) p = β x p ^ 2
  einstein {x} (hx : x ∈ through) : E g x = mom g b x

  p : Radial.Polar
  shape : p.Shape reg
  chart : p.Chart reg
  physics : p.Physics g
  motion : p.Motion g b
  through_event (s y : ℝ) {n} (hn : len n = 1) :
    p.event s y n ∈ through ↔ y ≤ p.d
  before_event (s y : ℝ) {n} (hn : len n = 1) :
    p.event s y n ∈ before ↔ y < p.d
  q'_c : deriv p.q p.c ∈ Set.Ioo 0 1
  q'_d : deriv p.q p.d ∈ Set.Ioo (-1) 0

namespace Ctx
variable (s : Ctx)

/-- Cap stress. -/
def S := E s.g - mom s.g s.b

/-- Regularity level n + small offset. -/
abbrev k (j : ℕ) : ℕ∞ := (s.n + j : ℕ)

theorem le (i j : ℕ) (h : i ≤ j := by decide) : s.k i ≤ s.k j :=
  Nat.cast_le.mpr (Nat.add_le_add_left h _)

theorem reg_le (j : ℕ) (h : j ≤ 1000 := by decide) : s.k j ≤ s.reg := by
  apply Nat.cast_le.mpr
  have := s.big; have := s.ample; omega

theorem low (i j : ℕ) (h : i ≤ 10000 := by decide) : (i : ℕ∞) ≤ s.k j :=
  Nat.cast_le.mpr ((h.trans s.big).trans (Nat.le_add_right ..))

/-! ### Polar event basics -/

/-- Sample event at zero log-scale and angle the pole. -/
def sample (y : ℝ) := s.p.event 0 y pole

/-- Scaled coordinate basis at y (pole). -/
def basis (y : ℝ) : Mat 4 :=
  let R := s.p.R y
  ![![-s.p.T y, deriv s.p.T y, 0, 0], ![-R, deriv s.p.R y, 0, 0], ![0, 0, R, 0], ![0, 0, 0, R]]

variable {x : X 4}

theorem temp (hx : x ≠ 0) : TemporalAt (s.k 30) s.g x :=
  (s.temporal hx).of_le (s.reg_le 30)

theorem metric (hx : x ≠ 0) : MetricAt (s.k 30) s.g x := (s.temp hx).metricAt

theorem yReg (hx : x.tail ≠ 0) : CAt (s.k 30) s.p.yCoord x :=
  (s.chart.y_reg hx).lower (s.reg_le 30)

theorem sReg (hx : x.tail ≠ 0) : CAt (s.k 30) s.p.sCoord x :=
  (s.chart.s_reg hx).lower (s.reg_le 30)

theorem eventReg :
    Reg (s.k 30) (fun z : ℝ × ℝ × X 3 => s.p.event z.1 z.2.1 z.2.2) :=
  Reg.lower (by
    have ht := s.shape.reg_T
    have hr := s.shape.reg_R
    unfold Reg Radial.Polar.event
    fun_prop) (s.reg_le 30)

theorem sampleReg : Reg (s.k 30) s.sample :=
  s.eventReg.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

theorem regQuad {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {a b c d : E → F}
    (ha : Reg k a) (hb : Reg k b) (hc : Reg k c) (hd : Reg k d) :
    Reg k (fun x => ![a x, b x, c x, d x]) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem basisReg : Reg (s.k 30) s.basis := by
  have ht := Reg.lower s.shape.reg_T (s.reg_le 30)
  have hr := Reg.lower s.shape.reg_R (s.reg_le 30)
  have ht' : Reg (s.k 30) (deriv s.p.T) := Reg.der (Reg.lower s.shape.reg_T (s.reg_le 31))
  have hr' : Reg (s.k 30) (deriv s.p.R) := Reg.der (Reg.lower s.shape.reg_R (s.reg_le 31))
  have z : Reg (s.k 30) (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  exact regQuad (regQuad ht.neg ht' z z) (regQuad hr.neg hr' z z)
    (regQuad z z hr z) (regQuad z z z hr)

open Radial.Polar Mat

theorem basisPos (y : ℝ) : 0 < (s.basis y).det := by
  have eq : (s.basis y).det = s.p.delta y * s.p.R y ^ 2 := by
    entries (defs := [basis, delta])
  rw [eq]; exact mul_pos (s.shape.delta_pos _) (pow_pos (s.shape.R_pos _) _)

theorem basisNe (y : ℝ) : (s.basis y).det ≠ 0 := (s.basisPos _).ne'

theorem basis_comm {a : Mat 4} (ha : AngularMap a) (y : ℝ) :
    a.mm (s.basis y) = (s.basis y).mm a := by
  entries (defs := [basis]) (rw := [ha])

variable {n : X 3} {q : X 4}

theorem y_event (r y : ℝ) (hn : len n = 1) :
    s.p.yCoord (s.p.event r y n) = y := (s.chart.coords_event _ _ hn).2.1

theorem s_event (r y : ℝ) (hn : len n = 1) :
    s.p.sCoord (s.p.event r y n) = r := (s.chart.coords_event _ _ hn).1

theorem ang_event (r y : ℝ) (hn : len n = 1) :
    ang (s.p.event r y n).tail = n := (s.chart.coords_event _ _ hn).2.2.1

theorem tail_event (r y : ℝ) (hn : len n = 1) :
    (s.p.event r y n).tail ≠ 0 := (s.chart.coords_event _ _ hn).2.2.2

theorem ne_of_tail (hx : x.tail ≠ 0) : x ≠ 0 :=
  fun e => hx (by rw [e]; rfl)

theorem sample_tail (y : ℝ) : (s.sample y).tail ≠ 0 := s.tail_event _ _ len_pole
theorem sample_ne (y : ℝ) : s.sample y ≠ 0 := ne_of_tail (s.sample_tail _)
theorem y_sample (y : ℝ) : s.p.yCoord (s.sample y) = y := s.y_event _ _ len_pole

theorem act_event (q : X 4) (r y : ℝ) (n : X 3) :
    Spin.actT q (s.p.event r y n) = s.p.event r y (Spin.act q n) := by
  rw [event, event, Spin.actT_smul, Spin.actT, X.tail_cons, X.cons_zero, Spin.act_smul]

theorem event_add (t r y : ℝ) (n : X 3) :
    s.p.event (t+r) y n = Real.exp (-t) • s.p.event r y n := by
  rw [event, event, neg_add, Real.exp_add, mul_smul]

theorem event_rot (r y : ℝ) (q : X 4) :
    s.p.event r y (Spin.act q pole) = Real.exp (-r) • Spin.actT q (s.sample y) := by
  rw [sample, act_event, ← event_add, add_zero]

theorem act_sample (hp : Spin.act q pole = pole) (y : ℝ) :
    Spin.actT q (s.sample y) = s.sample y := by rw [sample, act_event, hp]

theorem tail_act_iff (hq : len q = 1) :
    (Spin.actT q x).tail ≠ 0 ↔ x.tail ≠ 0 := by
  rw [Spin.actT_tail, ← len_pos, ← len_pos, Spin.len_act_of_mem hq]

theorem act_ne (hq : len q = 1) (hx : x ≠ 0) : Spin.actT q x ≠ 0 := by
  rw [← len_pos, Spin.len_actT_of_mem hq]; exact len_pos.mpr hx

theorem tail_smul_iff {a : ℝ} (ha : 0 < a) : (a • x).tail ≠ 0 ↔ x.tail ≠ 0 := by
  rw [X.tail_smul, Ne, smul_eq_zero, or_iff_right ha.ne']

/-! ### Past regions -/

open Set Filter Topology

/-- Closed solid past of radial level z (vertex included). -/
def past (z : ℝ) : Set (X 4) := {x | x 0 ≤ s.p.slope z * len x.tail}

def earlier (z : ℝ) : Set (X 4) := {x | x 0 < s.p.slope z * len x.tail}

theorem closed_past (z : ℝ) : IsClosed (s.past z) :=
  isClosed_le (continuous_apply _) (by fun_prop)

theorem open_earlier (z : ℝ) : IsOpen (s.earlier z) :=
  isOpen_lt (continuous_apply _) (by fun_prop)

variable {z z' : ℝ}

theorem earlier_past : s.earlier z ⊆ s.past z := fun _ h => le_of_lt (show _ < (_ : ℝ) from h)

theorem past_closure : s.past z ⊆ closure (s.earlier z) := by
  intro x hx
  have h : Continuous (fun t : ℝ => X.cons t x.tail) := by fun_prop
  rw [← X.cons_tail x]
  exact mem_closure_of_tendsto
    ((h.tendsto _).mono_left (show 𝓝[<] (x 0) ≤ _ from nhdsWithin_le_nhds))
    (eventually_mem_nhdsWithin.mono fun t ht => by
      rw [earlier, mem_ofPred, X.tail_cons, X.cons_zero]
      exact lt_of_lt_of_le ht hx)

theorem past_mono (h : z ≤ z') : s.past z ⊆ s.past z' :=
  fun _ hx => le_trans hx <| mul_le_mul_of_nonneg_right
    (s.chart.slope_strict.monotone h) (len_nonneg _)

theorem act_past (hq : len q = 1) : Spin.actT q x ∈ s.past z ↔ x ∈ s.past z := by
  simp only [past, mem_ofPred, Spin.actT_head, Spin.actT_tail, Spin.len_act_of_mem hq]

theorem smul_past {a : ℝ} (ha : 0 < a) : a • x ∈ s.past z ↔ x ∈ s.past z := by
  rw [past, mem_ofPred, mem_ofPred, X.tail_smul, len_smul, abs_of_pos ha, mul_left_comm _ a,
    Pi.smul_apply, smul_eq_mul, mul_le_mul_iff_right₀ ha]

private theorem ratio_event (r y : ℝ) (hn : len n = 1) :
    (s.p.event r y n) 0 / len (s.p.event r y n).tail = s.p.slope y := by
  rw [event, X.tail_smul, X.tail_cons, len_smul, len_smul, hn, mul_one,
    abs_of_pos (s.shape.R_pos _), abs_of_pos (Real.exp_pos _), Pi.smul_apply, X.cons_zero,
    smul_eq_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne', Radial.Polar.slope]

private theorem ratio_coord (hx : x.tail ≠ 0) :
    x 0 / len x.tail = s.p.slope (s.p.yCoord x) := by
  have h := s.ratio_event (s.p.sCoord x) (s.p.yCoord x) (len_ang hx)
  rwa [s.chart.event_coords hx] at h

theorem past_iff (hx : x.tail ≠ 0) : x ∈ s.past z ↔ s.p.yCoord x ≤ z := by
  rw [past, mem_ofPred, ← div_le_iff₀ (len_pos.mpr hx), s.ratio_coord hx,
    s.chart.slope_strict.le_iff_le]

theorem earlier_iff (hx : x.tail ≠ 0) : x ∈ s.earlier z ↔ s.p.yCoord x < z := by
  rw [earlier, mem_ofPred, ← div_lt_iff₀ (len_pos.mpr hx), s.ratio_coord hx,
    s.chart.slope_strict.lt_iff_lt]

theorem past_sample (y : ℝ) : s.sample y ∈ s.past z ↔ y ≤ z := by
  rw [s.past_iff (s.sample_tail y), s.y_sample]

theorem past_center (hx : x.tail = 0) : x ∈ s.past z ↔ x 0 ≤ 0 := by
  rw [past, mem_ofPred, hx, len_zero, mul_zero]

theorem earlier_center (hx : x.tail = 0) : x ∈ s.earlier z ↔ x 0 < 0 := by
  rw [earlier, mem_ofPred, hx, len_zero, mul_zero]

theorem len_center (hx : x.tail = 0) : len x = |x 0| := by
  apply (sq_eq_sq₀ (len_nonneg _) (abs_nonneg _)).mp
  rw [X.len_sq_tail, hx, len_zero, sq_abs]
  ring

theorem center_ne (hx : x ≠ 0) (hc : x.tail = 0) : x 0 ≠ 0 := by
  rwa [← abs_pos, ← len_center hc, len_pos]

theorem lip_pos : 0 < lip := by unfold lip; positivity

theorem lip_lt : lip < 1 := by
  unfold lip
  rw [inv_lt_one_iff₀]
  right
  rw [Real.lt_sqrt zero_le_one]
  norm_num

theorem through_center (hx : x.tail = 0) : x ∈ through ↔ x 0 ≤ 0 := by
  rw [through, mem_ofPred, len_center hx]
  constructor
  · intro h
    by_contra! h'
    rw [abs_of_pos h'] at h
    exact (mul_lt_of_lt_one_left h' lip_lt).not_ge h
  · exact fun h => h.trans <| mul_nonneg lip_pos.le (abs_nonneg _)

theorem before_center (hx : x.tail = 0) : x ∈ before ↔ x 0 < 0 := by
  rw [before, mem_ofPred, len_center hx]
  constructor
  · intro h
    by_contra! h'
    rw [abs_of_nonneg h'] at h
    exact (mul_le_of_le_one_left h' lip_lt.le).not_gt h
  · exact fun h => h.trans_le <| mul_nonneg lip_pos.le (abs_nonneg _)

theorem through_eq : through = s.past s.p.d := by
  ext x
  by_cases hx : x.tail = 0
  · rw [through_center hx, s.past_center hx]
  · have h := s.through_event (s.p.sCoord x) (s.p.yCoord x) (len_ang hx)
    rwa [s.chart.event_coords hx, ← s.past_iff hx] at h

theorem before_eq : before = s.earlier s.p.d := by
  ext x
  by_cases hx : x.tail = 0
  · rw [before_center hx, s.earlier_center hx]
  · have h := s.before_event (s.p.sCoord x) (s.p.yCoord x) (len_ang hx)
    rwa [s.chart.event_coords hx, ← s.earlier_iff hx] at h

theorem through_sample (y : ℝ) : s.sample y ∈ through ↔ y ≤ s.p.d := s.through_event _ _ len_pole

theorem act_through (hq : len q = 1) : Spin.actT q x ∈ through ↔ x ∈ through := by
  rw [through, mem_ofPred, mem_ofPred, Spin.actT_head, Spin.len_actT_of_mem hq]

/-! ### Agreement through a boundary -/

variable {E : Type} [NormedAddCommGroup E]

theorem pastEq (hx : x ∈ s.past z)
    {f g : X 4 → E} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (e : ∀ᶠ u in 𝓝 x, u ∈ s.earlier z → f u = g u) :
    f x = g x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (s.past_closure hx)
  have he : f =ᶠ[𝓝[s.earlier z] x] g :=
    ((e.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin).mono
      fun _ h => h.1 h.2
  exact tendsto_nhds_unique (hf.continuousWithinAt.tendsto.congr' he) hg.continuousWithinAt

variable [NormedSpace ℝ E]

theorem pastPd (hx : x ∈ s.past z)
    {f g : X 4 → E} (hf : CAt 1 f x) (hg : CAt 1 g x)
    (e : ∀ᶠ u in 𝓝 x, u ∈ s.earlier z → f u = g u) (j : Fin 4) :
    pd j f x = pd j g x := by
  refine s.pastEq hx (hf.pd j (l := 0) le_rfl).continuousAt
    (hg.pd j (l := 0) le_rfl).continuousAt ?_
  filter_upwards [eventually_eventually_nhds.mpr e] with u hu hu'
  refine pd_congr _ ?_
  filter_upwards [hu, (s.open_earlier z).mem_nhds hu'] with v hv hv'
  exact hv hv'

end Ctx

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density
