module

public import OAI.NumberTheory.Langlands.ArchGL.Two.RankTwoBasic
public import OAI.NumberTheory.Langlands.ArchGL.Diff.Difference
public import OAI.NumberTheory.Langlands.LocalChar.ArchBase
public import OAI.NumberTheory.Langlands.ArchIndCell
import OAI.NumberTheory.Langlands.Parabolic
import OAI.LieTheory.Langlands.Units

/-!
# Rank two principal series: homogeneous model

A vector gives a homogeneous profile on nonzero first rows by dividing evaluation
by the bottom inducing character (including normalization) on the determinant.
Here we develop this model, prove smoothness away from zero.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArchGL.Two

open LieTheory.Langlands

open Arch

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  (χ : Fin 2 → LocalChar K)

def bottom : LocalChar K := χ 1 * LocalChar.normPow K (1/2)

def top : LocalChar K := χ 0 / LocalChar.normPow K (1/2)

def ratio : LocalChar K := top χ / bottom χ

lemma normPow_half (x : Kˣ) :
    (LocalChar.normPow K (1/2) x : ℂ) = Real.sqrt (modulus K x) := by
  have hx : 0 < (modulus K x : ℝ) := by
    rw [coe_modulus]
    exact pow_pos (norm_pos_iff.mpr x.ne_zero) _
  rw [LocalChar.coe_normPow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  push_cast
  ring_nf

lemma mult_eq (a d : Kˣ) :
    mult χ a d = (top χ a : ℂ) * bottom χ d := by
  rw [mult, Real.sqrt_div (by positivity)]
  simp only [top, bottom, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.div_apply,
    Units.val_mul, Units.val_div_eq_div_val, normPow_half, Complex.ofReal_div]
  ring

section Row
omit [LocalFld K]

def row (g : MGL 2 K) : K × K := (g 0 0, g 0 1)

def right (g : MGL 2 K) : K × K →ₗ[K] K × K where
  toFun x := (x.1 * g 0 0 + x.2 * g 1 0, x.1 * g 0 1 + x.2 * g 1 1)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

lemma right_apply (g : MGL 2 K) (x) :
    right g x = (x.1 * g 0 0 + x.2 * g 1 0, x.1 * g 0 1 + x.2 * g 1 1) := rfl

lemma row_mul (g h : MGL 2 K) : row (g*h) = right h (row g) := by
  simp [row, right_apply, Matrix.mul_apply, Fin.sum_univ_two]

lemma row_ne (g : MGL 2 K) : row g ≠ 0 := by
  intro h
  have := row_mul g g⁻¹
  rw [mul_inv_cancel, h, map_zero] at this
  simpa [row] using congrArg Prod.fst this

lemma exists_row {x : K × K} (hx : x ≠ 0) : ∃ g, row g = x := by
  by_cases h : x.1 = 0
  · have h' : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![x.1, x.2; 1, 0]
      (by simpa [Matrix.det_fin_two]), rfl⟩
  · exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![x.1, x.2; 0, 1]
      (by simpa [Matrix.det_fin_two]), rfl⟩

end Row

variable [IsArch K]

open Classical in
/-- Profile (as a continuous functional at each point). -/
def prof (x : K × K) : (principal χ).Smooth →L[ℂ] ℂ :=
  if hx : x = 0 then 0 else
    let g := (exists_row hx).choose
    (bottom χ (MGL.det g) : ℂ)⁻¹ • ev χ g

@[simp] lemma prof_zero : prof χ 0 = 0 := by simp [prof]

variable [HasArchInd]

lemma prof_row (g : MGL 2 K) (v : (principal χ).Smooth) :
    prof χ (row g) v = (bottom χ (MGL.det g) : ℂ)⁻¹ * ev χ g v := by
  let h := (exists_row (row_ne g)).choose
  have hh : row h = row g := (exists_row (row_ne g)).choose_spec
  let p := h * g⁻¹
  have hr : row p = (1, 0) := by
    rw [row_mul, hh, ← row_mul, mul_inv_cancel]
    simp [row]
  have hp : Tri p 1 (MGL.det p) := by
    obtain ⟨h1,h2⟩ := Prod.mk.inj hr
    refine ⟨h1,h2,?_⟩
    change p 1 1 = p.val.det
    simp [Matrix.det_fin_two, h1, h2]
  rw [prof, dite_eq_right (row_ne g)]
  change (bottom χ (MGL.det h) : ℂ)⁻¹ * ev χ h v = _
  have he : p*g = h := inv_mul_cancel_right _ _
  rw [← he, map_mul, map_mul, Units.val_mul, ev_lower χ hp, mult_eq, map_one]
  simp [mul_assoc]

lemma prof_smul (a : Kˣ) (x : K × K) (v) :
    prof χ ((a : K) • x) v = ratio χ a * prof χ x v := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨g,rfl⟩ := exists_row hx
  have hp : Tri (torus a) a 1 := by constructor <;> simp
  have hr : row (torus a * g) = (a : K) • row g := by
    rw [row_mul, right_apply]
    simp [row]
  rw [← hr, prof_row, prof_row, map_mul, torus_det, map_mul, Units.val_mul,
    ev_lower χ hp, mult_eq, map_one, Units.val_one, ratio, ContinuousMonoidHom.div_apply,
    Units.val_div_eq_div_val]
  ring

lemma prof_sρ (g : MGL 2 K) (x : K × K) (v) :
    prof χ x ((principal χ).sρ g v) = bottom χ (MGL.det g) * prof χ (right g x) v := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨h,rfl⟩ := exists_row hx
  rw [← row_mul, prof_row, prof_row, map_mul, map_mul, Units.val_mul, ev_sρ]
  field_simp

lemma prof_upper (x : K) (v) : prof χ (1, x) v = ev χ (upper x) v := by
  simpa [row] using prof_row χ (upper x) v

section Smooth

open scoped Matrix.Norms.Operator
variable [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

omit [LocalFld K] [IsArch K] [HasArchInd] in
private lemma liftRow (x : K × K) (hx : x ≠ 0) :
    ∃ g : K × K → MGL 2 K, PlotAt ∞ g x ∧ ∀ᶠ y in 𝓝 x, row (g y) = y := by
  obtain ⟨h,rfl⟩ := exists_row hx
  obtain ⟨p,hp,he⟩ := exists_plotAt_val h
  let L : K × K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun y => !![y.1, y.2; 0,0]
      map_add' := by
        intros
        ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := by
        intros
        ext i j; fin_cases i <;> fin_cases j <;> simp }
  let F := fun y => h.val + L (y - row h)
  have hF : ContDiffAt ℝ ∞ F (row h) :=
    contDiffAt_const.add ((L.restrictScalars ℝ).toContinuousLinearMap.contDiff.comp_contDiffAt _
      (show ContDiffAt ℝ ∞ (fun y => y - row h) (row h) from
        contDiffAt_id.sub contDiffAt_const))
  have hv : F (row h) = h.val := by simp [F]
  rw [← hv] at hp he
  refine ⟨_, (hp.of_le le_top).comp hF, ?_⟩
  filter_upwards [hF.continuousAt.eventually he] with y hy
  rw [row, hy]
  ext <;> simp [F,L,row]

lemma contDiffAt_prof {x : K × K} (hx : x ≠ 0) (v) :
    ContDiffAt ℝ ∞ (fun y => prof χ y v) x := by
  obtain ⟨g,hg,hr⟩ := liftRow x hx
  let d : MGL 2 K →ₜ* Kˣ := ⟨MGL.det, Matrix.GeneralLinearGroup.continuous_det⟩
  have hb : ContDiffAt ℝ ∞ (fun y => (bottom χ (MGL.det (g y)) : ℂ)) x :=
    plotAt_units.mp (hg.map ((bottom χ).comp d))
  apply (((hb.inv (Units.ne_zero _)).mul ((smooth_ev χ v).comp_plotAt hg))).congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  simpa only [hy, Pi.inv_apply] using prof_row χ (g y) v

end Smooth

def degree : ℝ := absDegree K * ((χ 0).exponent - (χ 1).exponent - 1)

lemma homogeneous [NormedAlgebra ℝ K] [FiniteDimensional ℝ K] (v) :
    Diff.Homogeneous (fun x => prof χ x v) (degree χ) := by
  refine ⟨fun x hx => contDiffAt_prof χ hx v, fun r hr => ?_⟩
  let a : Kˣ := Units.mk0 (algebraMap ℝ K r) ((map_ne_zero _).mpr hr.ne')
  have he : (ratio χ).exponent = (χ 0).exponent - (χ 1).exponent - 1 := by
    simp [ratio, top, bottom]
    ring
  refine ⟨ratio χ a, ?_, fun x => ?_⟩
  · rw [LocalChar.norm_apply, he, coe_modulus,
      show ‖(a : K)‖ = r by simp [a, abs_of_pos hr], degree,
      Real.rpow_natCast_mul hr.le]
  · rw [← prof_smul]
    exact congrArg (fun y => prof χ y v) (by exact (IsScalarTower.algebraMap_smul K r x).symm)

end

/-! ## Compact cell test vectors -/

variable {K : Type} [NontriviallyNormedField K]

private lemma upper_mem (x : K) : upper x ∈ MGL.unip 2 K :=
  MGL.root_mem_unip (by decide) _

lemma upper_of_mem {g : MGL 2 K} (hg : g ∈ MGL.unip 2 K) :
    upper (g 0 1) = g := by
  ext i j
  rw [upper_val]
  by_cases h : j ≤ i
  · rw [MGL.mem_unip.mp hg h]; fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private def entry : MGL.unip 2 K ≃ₜ K where
  toFun x := x.val 0 1
  invFun x := ⟨_,upper_mem x⟩
  left_inv g := Subtype.ext (upper_of_mem g.property)
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (MGL.continuous_root (by decide)).subtype_mk _

variable [LocalFld K] [IsArch K] [HasArchCell] (χ : Fin 2 → LocalChar K)

lemma ext_upper {v w} (h : ∀ x, ev χ (upper x) v = ev χ (upper x) w) : v = w := by
  refine ((Blocks.ones 2).cellProps K).ext_smooth (fun u => ?_)
  change ev χ u.val v = ev χ u.val w
  rw [← upper_of_mem u.property]
  exact h _

open scoped Matrix.Norms.Operator in
lemma exists_upper [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    (f : K → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ v, ∀ x, ev χ (upper x) v = f x := by
  let s := Blocks.ones 2
  let G := (∀ i, MGL (s.size i) K) × MGL.unip 2 K
  let fst : G →ₜ* ℂˣ := (s.leviChar χ).comp (ContinuousMonoidHom.fst ..)
  let snd : G →ₜ* MGL 2 K :=
    ContinuousMonoidHom.comp ⟨(MGL.unip 2 K).subtype, continuous_subtype_val⟩
      (ContinuousMonoidHom.snd ..)
  have hs : Smooth (fun x : G => (fst x : ℂ) * f (snd x 0 1)) := by
    intro g
    refine contDiff_iff_contDiffAt.mpr (fun X => ?_)
    have h : PlotAt ∞ (fun Y => g * LieAlg.exp Y) X := plotAt_coord ..
    let L : Matrix (Fin 2) (Fin 2) K →ₗ[ℝ] K :=
      { toFun := fun m => m 0 1
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact (plotAt_units.mp (h.map fst)).mul
      (hf.comp_contDiffAt _ (L.toContinuousLinearMap.contDiff.comp_contDiffAt _
        (plotAt_units.mp (h.map snd))))
  obtain ⟨v,hv,-⟩ := (s.cellProps K).mkSmooth (s.leviLine χ) (f ∘ entry) hs
    (hc.comp_homeomorph _)
  refine ⟨v, fun x => (hv (entry.symm x)).trans ?_⟩
  exact congrArg f (entry.apply_symm_apply x)

end OAI.NumberTheory.Langlands.ArchGL.Two
