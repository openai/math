module

public import OAI.Analysis.Calculus.Gevrey.Calculus
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.Analysis.VectorCalculus.Adjugate
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Coordinates for winding

Basic coordinate calculus, tube charts, and the unit-volume circular chart.
Most explicit constructions in this folder reuse this file; `VorticityPreparation.VortexWinding.Clasp` also
serves as a toolbox for the others (Cartesian Jacobians, cutoffs,
trigonometry in turns).
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding

open Set Filter
open scoped Real Topology
open scoped FastVector

/-! ## Cartesian coordinates -/

namespace Clasp

def vec (x y z : ℝ) : R3 := !₂[x, y, z]

@[simp] theorem vec_x (x y z) : vec x y z 0 = x := rfl
@[simp] theorem vec_y (x y z) : vec x y z 1 = y := rfl
@[simp] theorem vec_z (x y z) : vec x y z 2 = z := rfl

@[simp] theorem vec_eta (p : R3) : vec (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

theorem vec_ext {p q : R3} (hx : p 0 = q 0) (hy : p 1 = q 1) (hz : p 2 = q 2) :
    p = q := by rw [← vec_eta p, hx, hy, hz, vec_eta]

theorem coords_eq_of_vec_eq {x y z x' y' z'} (h : vec x y z = vec x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by simpa [vec] using h

def ax : R3 := vec 1 0 0

theorem vec_repr (x y z : ℝ) :
    vec x y z = x • ax + y • vec 0 1 0 + z • vec 0 0 1 := by
  apply vec_ext <;> simp [ax]

theorem hasDerivAt_vec {f g h : ℝ → ℝ} {a b c t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (hh : HasDerivAt h c t) :
    HasDerivAt (fun s => vec (f s) (g s) (h s)) (vec a b c) t := by
  rw [show (fun s => vec (f s) (g s) (h s)) = _ from funext fun s => vec_repr (f s) (g s) (h s),
    vec_repr a]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

@[fun_prop] theorem gAt_vec
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} {x : E} (hf : GevreyAt f x) (hg : GevreyAt g x) (hh : GevreyAt h x) :
    GevreyAt (fun y => vec (f y) (g y) (h y)) x := by unfold vec; fun_prop

@[fun_prop] theorem continuous_vec
    {E : Type*} [TopologicalSpace E] {f g h : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun y => vec (f y) (g y) (h y)) := by unfold vec; fun_prop

theorem closed_box (a b c d : ℝ) :
    let S := {p : R3 | |p 0| ≤ a ∧ |p 1| ≤ b ∧ p 2 ∈ Icc c d}
    IsCompact S ∧ Convex ℝ S := by
  let L : ℝ × ℝ × ℝ →ₗ[ℝ] R3 :=
    { toFun := fun p => vec p.1 p.2.1 p.2.2
      map_add' := fun _ _ => vec_ext rfl rfl rfl
      map_smul' := fun _ _ => vec_ext rfl rfl rfl }
  intro S
  have he : S = L '' (Icc (-a) a ×ˢ Icc (-b) b ×ˢ Icc c d) := by
    ext p; simp only [S, mem_ofPred_eq, abs_le]
    exact ⟨fun hp => ⟨(p 0, p 1, p 2), hp, vec_eta p⟩, by rintro ⟨_, h, rfl⟩; exact h⟩
  rw [he]
  exact ⟨(isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      L.continuous_of_finiteDimensional,
    ((convex_Icc ..).prod ((convex_Icc ..).prod (convex_Icc ..))).linear_image L⟩

/-! ### Volume -/

/-- Determinant of three columns. -/
def vol (a b c : R3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - b 0 * (a 1 * c 2 - a 2 * c 1) + c 0 * (a 1 * b 2 - a 2 * b 1)

theorem vol_eq (a b c : R3) : vol a b c = dot (cross a b) c := by
  simp [vol, dot, Fin.sum_univ_succ, cross]
  ring

theorem vol_cycle (a b c : R3) : vol a b c = vol b c a := by
  rw [vol_eq, dot_comm, dot_cross, dot_comm, ← vol_eq]

theorem vol_add_last (a b c d : R3) :
    vol a b (c + d) = vol a b c + vol a b d := by simp [vol_eq, dot_add_right]

theorem vol_smul_last (a b c : R3) (s : ℝ) :
    vol a b (s • c) = s * vol a b c := by simp [vol_eq, dot_smul_right]

theorem vol_add_first (a b c d : R3) :
    vol (a + b) c d = vol a c d + vol b c d := by
  rw [vol_cycle, vol_add_last, ← vol_cycle a, ← vol_cycle b]

theorem vol_add_second (a b c d : R3) :
    vol a (b + c) d = vol a b d + vol a c d := by
  rw [vol_cycle, vol_add_first, ← vol_cycle a, ← vol_cycle a c]

theorem vol_smul_first (a b c : R3) (s : ℝ) :
    vol (s • a) b c = s * vol a b c := by
  rw [vol_cycle, vol_smul_last, ← vol_cycle a]

theorem vol_smul_second (a b c : R3) (s : ℝ) :
    vol a (s • b) c = s * vol a b c := by
  rw [vol_cycle, vol_smul_first, ← vol_cycle a]

theorem vol_swap (a b c : R3) : vol a b c = - vol b a c := by
  rw [vol_eq, vol_eq, cross_skew, dot_neg_left]

@[simp] theorem vol_self (a b : R3) : vol a a b = 0 := by simp [vol_eq]

@[simp] theorem vol_self' (a b : R3) : vol a b b = 0 := by rw [vol_cycle, vol_self]
@[simp] theorem vol_self'' (a b : R3) : vol a b a = 0 := by rw [vol_cycle, vol_self']

theorem det_cols (F : R3 →L[ℝ] R3) :
    F.det = vol (F ax) (F (vec 0 1 0)) (F (vec 0 0 1)) := by
  rw [vol_eq, triple_mat, ← vol_eq]
  simp [vol, ax]

theorem det_lines {F : R3 → R3} {x y z : ℝ} {a b c : R3}
    (hf : DifferentiableAt ℝ F (vec x y z))
    (hx : HasDerivAt (fun s => F (vec s y z)) a x)
    (hy : HasDerivAt (fun s => F (vec x s z)) b y)
    (hz : HasDerivAt (fun s => F (vec x y s)) c z) :
    (fderiv ℝ F (vec x y z)).det = vol a b c := by
  rw [det_cols]
  congr 1
  · exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq x (hasDerivAt_vec (hasDerivAt_id' _)
      (hasDerivAt_const _ y) (hasDerivAt_const _ z)) rfl).unique hx
  · exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq y (hasDerivAt_vec (hasDerivAt_const _ x)
      (hasDerivAt_id' _) (hasDerivAt_const _ z)) rfl).unique hy
  · exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq z (hasDerivAt_vec (hasDerivAt_const _ x)
      (hasDerivAt_const _ y) (hasDerivAt_id' _)) rfl).unique hz

section

variable {f : R3 → R3} {p d : R3} {i : Fin 3}

/-! Derivatives and Jacobians via straight line slices. -/

theorem hasDerivAt_proj (p d : R3) (i) :
    HasDerivAt (fun t : ℝ => (p + t • d) i) (d i) 0 := by
  exact hasDerivAt_add_smul 0 (p i) (d i)

theorem hasDerivAt_col {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : GevreyAt f p) (d) :
    HasDerivAt (fun t : ℝ => f (p + t • d)) (fderiv ℝ f p d) 0 :=
  hf.hasFDerivAt.hasLineDerivAt d

theorem hasDerivAt_entry (hf : GevreyAt f p) (d i) :
    HasDerivAt (fun t : ℝ => f (p + t • d) i) (fderiv ℝ f p d i) 0 :=
  (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_col hf d)

theorem entry_eq (hf : GevreyAt f p) {x : ℝ}
    (h : HasDerivAt (fun t : ℝ => f (p + t • d) i) x 0) :
    fderiv ℝ f p d i = x := (hasDerivAt_entry hf d i).unique h

theorem along_affine (hd : GevreyAt f p) {v w : R3}
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (p + t • v) = f p + t • w) :
    fderiv ℝ f p v = w :=
  (hasDerivAt_col hd v).unique ((hasDerivAt_add_smul (0 : ℝ) _ _).congr_of_eventuallyEq h)

theorem vertical_eq (hd : GevreyAt f p) {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d (p 2))
    (he : ∀ q, f q 2 = g (q 2)) (v : R3) : fderiv ℝ f p v 2 = d * v 2 := by
  apply entry_eq hd
  simp_rw [he]
  exact hg.comp_of_eq _ (hasDerivAt_proj ..) (by simp)

/-- Determinant with prescribed horizontal block V and vertical scaling d. -/
theorem det_horizontal (L : R3 →L[ℝ] R3) (V : R3 → R3) (d : ℝ)
    (hz : ∀ v, L v 2 = d * v 2) (hv : ∀ v : R3, v 2 = 0 → L v = V v) :
    L.det = (V ax 0 * V (vec 0 1 0) 1 - V ax 1 * V (vec 0 1 0) 0) * d := by
  rw [det_cols, vol]
  simp only [hz]
  rw [hv ax rfl, hv (vec 0 1 0) rfl]
  simp [ax]; ring

theorem det_isotropic (L : R3 →L[ℝ] R3) (a d : ℝ)
    (hz : ∀ v, L v 2 = d * v 2) (hv : ∀ v : R3, v 2 = 0 → L v = a • v) :
    L.det = a * (a * d) := by
  rw [det_horizontal L _ d hz hv]
  simp [ax, mul_assoc]

/-- Diagonal scaling of the three coordinates. -/
def axes (a b c : ℝ) (p : R3) := vec (a * p 0) (b * p 1) (c * p 2)

theorem axes_eq (a b c : ℝ) : axes a b c = matDiag ![a, b, c] :=
  funext fun x => (matDiag_three _ _ _ x).symm

theorem det_axes (a b c : ℝ) (p) : (fderiv ℝ (axes a b c) p).det = a * b * c := by
  simp [axes_eq, det_matDiag, Fin.prod_univ_succ, mul_assoc]

end

/-! ## Cutoffs and interpolations -/

section

def step (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

variable {a b x t : ℝ}

@[fun_prop] theorem gAt_step : GevreyAt (step a b) x := by unfold step; fun_prop

theorem step_nonneg (a b t) : 0 ≤ step a b t := Real.smoothTransition.nonneg _
theorem step_le (a b t) : step a b t ≤ 1 := Real.smoothTransition.le_one _
theorem step_mem : step a b x ∈ Icc 0 1 := ⟨step_nonneg .., step_le ..⟩

theorem step_zero (h : a < b) (hx : x ≤ a) : step a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le))

theorem step_one (h : a < b) (hx : b ≤ x) : step a b x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right hx _))

theorem step_mono (h : a < b) : Monotone (step a b) :=
  fun _ _ he => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right he _) (sub_nonneg.mpr h.le))

theorem step_sq_lo (h : a ^ 2 < b ^ 2) (hx : |x| ≤ a) : step (a ^ 2) (b ^ 2) (x ^ 2) = 0 :=
  step_zero h (sq_le_sq.mpr (le_trans hx (le_abs_self _)))

theorem step_sq_hi (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) (hx : b ≤ |x|) :
    step (a ^ 2) (b ^ 2) (x ^ 2) = 1 :=
  step_one h (sq_le_sq.mpr (by rwa [abs_of_nonneg hb]))

theorem sign_cases (h : |x| = 1) : x = 1 ∨ x = -1 := (abs_eq zero_le_one).mp h

def mix (t a b : ℝ) := (1 - t) * a + t * b

@[simp] theorem mix_zero (a b) : mix 0 a b = a := by simp [mix]
@[simp] theorem mix_one (a b) : mix 1 a b = b := by simp [mix]
@[simp] theorem mix_self (t a) : mix t a a = a := by unfold mix; ring

theorem mix_mem {s : Set ℝ} (hs : Convex ℝ s) (ht : t ∈ Icc 0 1)
    (ha : a ∈ s) (hb : b ∈ s) : mix t a b ∈ s :=
  hs ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

theorem mix_pos (ht : t ∈ Icc 0 1) (ha : 0 < a) (hb : 0 < b) : 0 < mix t a b :=
  mix_mem (convex_Ioi _) ht ha hb

@[fun_prop] theorem gAt_mix {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {f g h : X → ℝ} (hf : GevreyAt f x) (hg : GevreyAt g x) (hh : GevreyAt h x) :
    GevreyAt (fun y => mix (f y) (g y) (h y)) x := by unfold mix; fun_prop

theorem hasDerivAt_mix {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (t) :
    HasDerivAt (fun y => mix t (f y) (g y)) (mix t a b) x :=
  (hf.const_mul _).add (hg.const_mul _)

end

end Clasp

/-! ## The unit-periodic tube -/

section

variable {a b a' b' : ℝ} {p q r : R3}

theorem tube_mono (ha : a ≤ a') (hb : b ≤ b') : tube a b ⊆ tube a' b' :=
  fun _ hp => ⟨hp.1.trans_le ha, hp.2.trans_le hb⟩

theorem mem_tube : p ∈ tube a b ↔ |p 0| < a ∧ |p 1| < b := Iff.rfl

theorem isOpen_tube : IsOpen (tube a b) :=
  (isOpen_lt (by fun_prop : Continuous fun p : R3 => |p 0|) continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous fun p : R3 => |p 1|) continuous_const)

@[simp] theorem period_fst (k) : period k 0 = 0 := rfl
@[simp] theorem period_snd (k) : period k 1 = 0 := rfl
@[simp] theorem period_thd (k) : period k 2 = k := rfl

@[simp] theorem period_zero : period 0 = 0 := by
  ext i
  fin_cases i <;> simp

theorem period_add (k l : ℤ) : period (k + l) = period k + period l := by
  ext i
  fin_cases i <;> simp

@[simp] theorem period_neg (k : ℤ) : period (-k) = - period k := by
  ext i
  fin_cases i <;> simp

@[simp] theorem add_period_mem (k : ℤ) : p + period k ∈ tube a b ↔ p ∈ tube a b := by
  simp [mem_tube]

@[refl] theorem Rel.refl (p) : Rel p p := ⟨0, by simp⟩

@[symm] theorem Rel.symm (h : Rel p q) : Rel q p := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by simp⟩

@[trans] theorem Rel.trans (h : Rel p q) (g : Rel q r) : Rel p r := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := g
  exact ⟨k + l, by rw [period_add, add_assoc]⟩

instance : Trans Rel Rel Rel := ⟨Rel.trans⟩

theorem rel_iff : Rel p q ↔ p 0 = q 0 ∧ p 1 = q 1 ∧ ∃ k : ℤ, q 2 = p 2 + k := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨by simp, by simp, k, by simp⟩
  · rintro ⟨h, g, k, e⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i <;> simp [h, g, e]

theorem Rel.mem (h : Rel p q) (hp : p ∈ tube a b) : q ∈ tube a b := by
  obtain ⟨k, rfl⟩ := h
  simpa using hp

theorem rel_add_period (p) (k : ℤ) : Rel p (p + period k) := ⟨k, rfl⟩

theorem exists_add_period_Icc (p : R3) :
    ∃ k, (p + period k) 2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨-⌊p 2⌋, ?_⟩
  simpa [Int.fract, sub_eq_add_neg] using
    And.intro (Int.fract_nonneg (p 2)) (Int.fract_lt_one (p 2)).le

/-- A compact cell in the covering cylinder. Includes both boundary copies. -/
def cell (a b : ℝ) : Set R3 :=
  {p | |p 0| ≤ a ∧ |p 1| ≤ b ∧ p 2 ∈ Icc (0 : ℝ) 1}

theorem isCompact_cell : IsCompact (cell a b) := (Clasp.closed_box ..).1

theorem mem_ctube : p ∈ ctube a b ↔ |p 0| ≤ a ∧ |p 1| ≤ b := Iff.rfl

theorem tube_subset_ctube : tube a b ⊆ ctube a b :=
  fun _ hp => ⟨hp.1.le, hp.2.le⟩

theorem ctube_mono (ha : a ≤ a') (hb : b ≤ b') : ctube a b ⊆ ctube a' b' :=
  fun _ hp => ⟨hp.1.trans ha, hp.2.trans hb⟩

theorem ctube_subset_tube (ha : a < a') (hb : b < b') : ctube a b ⊆ tube a' b' :=
  fun _ hp => ⟨hp.1.trans_lt ha, hp.2.trans_lt hb⟩

theorem cell_subset_ctube : cell a b ⊆ ctube a b :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

@[simp] theorem add_period_mem_ctube (k : ℤ) :
    p + period k ∈ ctube a b ↔ p ∈ ctube a b := by simp [mem_ctube]

theorem exists_add_period_mem_cell' (hp : p ∈ ctube a b) : ∃ k, p + period k ∈ cell a b := by
  obtain ⟨k, hk⟩ := exists_add_period_Icc p
  have h := (add_period_mem_ctube k).mpr hp
  exact ⟨k, h.1, h.2, hk⟩

theorem cell_subset_tube (ha : a < a') (hb : b < b') : cell a b ⊆ tube a' b' :=
  cell_subset_ctube.trans (ctube_subset_tube ha hb)

theorem exists_add_period_mem_cell (hp : p ∈ tube a b) : ∃ k, p + period k ∈ cell a b :=
  exists_add_period_mem_cell' (tube_subset_ctube hp)

theorem compact_image_ctube {F : R3 → R3} (hc : ContinuousOn F (ctube a b))
    (he : ∀ p ∈ ctube a b, ∀ k, F (p + period k) = F p) :
    IsCompact (F '' ctube a b) := by
  have e : F '' ctube a b = F '' cell a b := by
    refine Subset.antisymm ?_ (image_mono cell_subset_ctube)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := exists_add_period_mem_cell' hp
    exact ⟨_, hk, he p hp k⟩
  exact e ▸ isCompact_cell.image_of_continuousOn (hc.mono cell_subset_ctube)

namespace TubeChart

variable {F : R3 → R3}

theorem mono (hf : TubeChart a' b' F) (ha : a ≤ a') (hb : b ≤ b') : TubeChart a b F where
  gev p hp := hf.gev p (tube_mono ha hb hp)
  det p hp := hf.det p (tube_mono ha hb hp)
  eq p hp q hq := hf.eq p (tube_mono ha hb hp) q (tube_mono ha hb hq)

theorem apply_eq (hf : TubeChart a b F) (hp : p ∈ tube a b) (h : Rel p q) : F p = F q :=
  (hf.eq _ hp _ (h.mem hp)).mpr h

theorem add_period (hf : TubeChart a b F) (hp : p ∈ tube a b) (k : ℤ) :
    F (p + period k) = F p :=
  (hf.apply_eq hp (rel_add_period p k)).symm

theorem det_ne (hf : TubeChart a b F) (hp : p ∈ tube a b) :
    (fderiv ℝ F p).det ≠ 0 :=
  (hf.det p hp).ne'

variable {x : R3}

theorem map_nhds (h : TubeChart a b F) (hx : x ∈ tube a b) :
    Filter.map F (𝓝 x) = 𝓝 (F x) :=
  (h.gev _ hx).map_nhds (invertible_det (h.det_ne hx))

theorem image_open (h : TubeChart a b F) :
    IsOpen (F '' tube a b) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← h.map_nhds hx]
  exact image_mem_map (isOpen_tube.mem_nhds hx)

theorem image_compact (h : TubeChart a' b' F) (ha : a < a') (hb : b < b') :
    IsCompact (F '' ctube a b) := by
  have i := ctube_subset_tube ha hb
  exact compact_image_ctube (h.gev.continuousOn.mono i) (fun _ hp => h.add_period (i hp))

end TubeChart

/-! ## Winding in tube coordinates -/

variable {c : ℝ → R2}

theorem coil_fst (b d e c p) :
    coil b d e c p 0 = p 0 / (b * d) + c (p 2) 0 := rfl
theorem coil_snd (b d e c p) :
    coil b d e c p 1 = p 1 / (b * e) + c (p 2) 1 := rfl

theorem coil_maps {d e : ℕ} {l m r : ℝ} (hc : ∀ z, ‖c z‖ ≤ m)
    (hd : |(b * d)⁻¹| ≤ l) (he : |(b * e)⁻¹| ≤ l) (h : a * l + m ≤ r) :
    MapsTo (coil b d e c) (ctube a a) (ctube r r) := by
  intro p hp
  have f (n : ℝ) (hn : |(b * n)⁻¹| ≤ l) (i) (x : ℝ) (hx : |x| ≤ a) :
      |x / (b * n) + c (p 2) i| ≤ r := by
    refine (abs_add_le ..).trans (le_trans (add_le_add ?_ ((PiLp.norm_apply_le ..).trans (hc _))) h)
    rw [div_eq_mul_inv, abs_mul]
    exact mul_le_mul hx hn (abs_nonneg _) ((abs_nonneg x).trans hx)
  exact ⟨f d hd 0 _ hp.1, f e he 1 _ hp.2⟩

theorem squeeze_bound {b d : ℝ} (hb : 100 ≤ b) (hd : 3 ≤ d) : (b * d)⁻¹ ≤ 1 / 300 :=
  inv_le_of_inv_le₀ (by norm_num) ((mul_le_mul_of_nonneg hb hd (by norm_num)
    (by linarith)).trans' (by norm_num))

theorem coil_mem_tube {d e : ℕ} (hb : 100 ≤ b) (hd : 0 < d) (he : 0 < e)
    (hc : ∀ z, ‖c z‖ ≤ 3 / 10) (hp : p ∈ tube 2 2) : coil b d e c p ∈ tube (1 / 2) (1 / 2) := by
  have estimate (n : ℕ) (hn : 0 < n) : |(b * n)⁻¹| ≤ 100⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ (by norm_num) (hb.trans
      ((le_mul_of_one_le_right (by linarith) (by exact_mod_cast hn)).trans (le_abs_self (b * n))))
  exact ctube_subset_tube (by norm_num) (by norm_num)
    (coil_maps hc (estimate d hd) (estimate e he) le_rfl (tube_subset_ctube hp))

end

/-! ## Polar frames -/

namespace Clasp

def sn (z : ℝ) := Real.sin (2 * π * z)
def cs (z : ℝ) := Real.cos (2 * π * z)
def v (z : ℝ) := vec 0 (cs z) (sn z)
def w (z : ℝ) := vec 0 (-sn z) (cs z)

theorem unit (z : ℝ) : cs z ^ 2 + sn z ^ 2 = 1 := Real.cos_sq_add_sin_sq _

theorem vol_polar (z : ℝ) : vol ax (v z) (w z) = 1 := by
  simp [ax, v, w, vol]
  nlinarith [unit z]

/-- Equality modulo a turn. -/
def Same (s t : ℝ) : Prop := ∃ k : ℤ, t = s + k

namespace Same

variable {s t u : ℝ}

@[refl] theorem refl (s : ℝ) : Same s s := ⟨0, by simp⟩

@[symm] theorem symm (h : Same s t) : Same t s := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by simp⟩

@[trans] theorem trans (h : Same s t) (k : Same t u) : Same s u := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := k
  exact ⟨i + j, by rw [Int.cast_add, add_assoc]⟩

theorem eq_of_lt_one (h : Same s t) (k : |s - t| < 1) : s = t := by
  obtain ⟨i, rfl⟩ := h
  have : |i| < 1 := by
    have : |(i : ℝ)| < 1 := by simpa using k
    exact_mod_cast this
  have : i = 0 := by rw [abs_lt] at this; omega
  simp [this]

theorem cos (h : Same s t) : cs s = cs t := by
  obtain ⟨i, rfl⟩ := h
  unfold cs
  rw [mul_add, mul_comm _ (i : ℝ), Real.cos_add_int_mul_two_pi]

theorem sin (h : Same s t) : sn s = sn t := by
  obtain ⟨i, rfl⟩ := h
  unfold sn
  rw [mul_add, mul_comm _ (i : ℝ), Real.sin_add_int_mul_two_pi]

theorem v_eq (h : Same s t) : v s = v t := by simp [v, h.cos, h.sin]
theorem w_eq (h : Same s t) : w s = w t := by simp [w, h.cos, h.sin]

theorem of_trig (hc : cs s = cs t) (hs : sn s = sn t) : Same s t := by
  have : Real.cos (2 * π * t - 2 * π * s) = 1 := by
    rw [Real.cos_sub, show Real.cos (2 * π * s) = _ from hc,
      show Real.sin (2 * π * s) = _ from hs]
    simpa [pow_two, cs, sn] using unit t
  obtain ⟨i, hi⟩ := (Real.cos_eq_one_iff _).mp this
  refine ⟨i, mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity) ?_⟩
  linarith

theorem map_periodic {E : Type*} (h : Same s t) {f : ℝ → E} (hf : Function.Periodic f 1) :
    f s = f t := by
  obtain ⟨k, rfl⟩ := h
  simpa using (hf.int_mul k s).symm

end Same

@[simp] theorem cs_zero : cs 0 = 1 := by simp [cs]
@[simp] theorem sn_zero : sn 0 = 0 := by simp [sn]
@[simp] theorem cs_neg (t) : cs (-t) = cs t := by simp [cs]
@[simp] theorem sn_neg (t) : sn (-t) = -sn t := by simp [sn]

theorem spin_vec (x y t z : ℝ) :
    Coil.spin z (vec x y t) = x • ax + y • v z + t • w z := by
  apply vec_ext <;> simp [ax, v, w, Coil.spin_apply, cs, sn] <;> ring

theorem v_spin (z) : v z = Coil.spin z (vec 0 1 0) := by simp [spin_vec]

theorem w_spin (z) : w z = Coil.spin z (vec 0 0 1) := by simp [spin_vec]

theorem v_add (s t : ℝ) : v (s + t) = cs t • v s + sn t • w s := by
  rw [v_spin, Coil.spin_add, ← v_spin, v, spin_vec, zero_smul, zero_add]

theorem w_add (s t : ℝ) : w (s + t) = cs t • w s + (-sn t) • v s := by
  rw [w_spin, Coil.spin_add, ← w_spin, w, spin_vec, zero_smul, zero_add, add_comm]

theorem norm_v (s) : ‖v s‖ = 1 := by
  rw [v_spin, LinearIsometryEquiv.norm_map, PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_succ]

theorem hasDerivAt_v {p : ℝ → ℝ} {x p' : ℝ} (h : HasDerivAt p p' x) :
    HasDerivAt (fun t => v (p t)) ((2 * π * p') • w (p x)) x := by
  have hh := h.const_mul (2 * π)
  convert hasDerivAt_vec (hasDerivAt_const x 0) hh.cos hh.sin using 1
  · rfl
  apply vec_ext <;> simp [w, cs, sn, mul_comm]

/-- Turning a pair of columns. -/
def turn (t : ℝ) (pair : R3 × R3) : R3 × R3 :=
  (cs t • pair.1 + sn t • pair.2, (-sn t) • pair.1 + cs t • pair.2)

@[simp] theorem turn_zero (pair) : turn 0 pair = pair := by simp [turn]

theorem turn_vol (t pair c) : vol (turn t pair).1 (turn t pair).2 c = vol pair.1 pair.2 c := by
  simp only [turn, vol_add_first, vol_add_second, vol_smul_first, vol_smul_second, vol_self]
  rw [vol_swap pair.2 pair.1 c]
  linear_combination vol pair.1 pair.2 c * unit t

end Clasp

open Clasp

/-! ## The circular chart -/

variable {p q : R3} {a b : ℝ}

theorem radius_pos {y : ℝ} (h : -π < y) : 0 < radius y := by
  rw [radius, Real.sqrt_pos]
  have hpi : 0 < π := Real.pi_pos
  field_simp
  linarith

theorem radius_sq {y : ℝ} (h : -π < y) :
    radius y ^ 2 = 1 + y / π :=
  Real.sq_sqrt (Real.sqrt_pos.mp (radius_pos h)).le

@[simp] theorem volumeCoordinates_fst (p : R3) : volumeCoordinates p 0 = p 0 := rfl
theorem volumeCoordinates_snd (p : R3) :
    volumeCoordinates p 1 = radius (p 1) * Real.cos (2 * π * p 2) := rfl
theorem volumeCoordinates_thd (p : R3) :
    volumeCoordinates p 2 = radius (p 1) * Real.sin (2 * π * p 2) := rfl

namespace Clasp

def jacR (y : ℝ) : ℝ := (2 * π * radius y)⁻¹

theorem jacR_pos {y : ℝ} (h : -π < y) : 0 < jacR y := by
  unfold jacR; have := radius_pos h; positivity

theorem hasDerivAt_radius {y : ℝ} (h : -π < y) : HasDerivAt radius (jacR y) y := by
  convert (((hasDerivAt_id' y).div_const π).const_add 1).sqrt
    (Real.sqrt_pos.mp (radius_pos h)).ne' using 1
  · rfl
  unfold jacR radius
  ring

theorem volumeCoordinates_repr (x y z : ℝ) :
    volumeCoordinates (vec x y z) = x • ax + radius y • v z := by
  apply vec_ext <;> simp [volumeCoordinates_snd, volumeCoordinates_thd, v, ax, cs, sn]

end Clasp

theorem volumeCoordinates_expand (p : R3) :
    volumeCoordinates p = p 0 • ax + radius (p 1) • v
      (p 2) := by rw [← volumeCoordinates_repr, vec_eta]

theorem volumeCoordinates_spin (p : R3) :
    volumeCoordinates p = Coil.spin (p 2)
      (vec (p 0) (radius (p 1)) 0) := by rw [volumeCoordinates_expand, spin_vec]; simp

theorem volumeCoordinates_add_period (p : R3) (k : ℤ) :
    volumeCoordinates (p + period k) = volumeCoordinates p := by
  have e : Same (p 2) ((p + period k) 2) := ⟨k, by simp⟩
  rw [volumeCoordinates_expand, volumeCoordinates_expand, ← e.v_eq]
  simp

theorem level_volumeCoordinates (hp : -π < p 1) : level (volumeCoordinates p) = p 1 := by
  rw [level, volumeCoordinates_snd, volumeCoordinates_thd,
    mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq,
    radius_sq hp]
  field_simp
  ring

theorem level_volumeCoordinates_inv (h : -π < level (volumeCoordinates p)) : -π < p 1 := by
  by_contra! hn
  have e : radius (p 1) = 0 := by
    unfold radius
    rw [Real.sqrt_eq_zero_of_nonpos]
    have hi := (div_le_iff₀ Real.pi_pos).mpr (show p 1 ≤ -1 * π by simpa)
    linarith
  simp [volumeCoordinates, e, level] at h

theorem volumeCoordinates_eq_volumeCoordinates (hp : -π < p 1) (hq : -π < q 1) :
    volumeCoordinates p = volumeCoordinates q ↔ Rel p q := by
  constructor
  · intro e
    have ex : p 0 = q 0 := by simpa using congrArg (fun r : R3 => r 0) e
    have ey : p 1 = q 1 := by rw [← level_volumeCoordinates hp, ← level_volumeCoordinates hq, e]
    rw [volumeCoordinates_expand, volumeCoordinates_expand, ex, ey, add_right_inj] at e
    have et := smul_right_injective _ (radius_pos hq).ne' e
    exact rel_iff.mpr ⟨ex, ey, Same.of_trig (congrArg (fun r : R3 => r 1) et)
      (congrArg (fun r : R3 => r 2) et)⟩
  · rintro ⟨k, rfl⟩
    exact (volumeCoordinates_add_period p k).symm

@[fun_prop] theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

@[fun_prop] theorem continuous_volumeCoordinates :
    Continuous volumeCoordinates := by unfold volumeCoordinates; fun_prop

@[fun_prop] theorem gAt_radius {y : ℝ} (h : -π < y) : GevreyAt radius y := by
  have : 1 + y / π ≠ 0 := (Real.sqrt_pos.mp (radius_pos h)).ne'
  unfold radius
  fun_prop (disch := assumption)

@[fun_prop] theorem gAt_volumeCoordinates (hp : -π < p 1) : GevreyAt volumeCoordinates p := by
  unfold volumeCoordinates
  fun_prop (disch := assumption)

theorem differentiableAt_volumeCoordinates (hp : -π < p 1) : DifferentiableAt ℝ volumeCoordinates p :=
  (gAt_volumeCoordinates hp).differentiableAt

theorem fderiv_volumeCoordinates (hp : -π < p 1) (h : R3) :
    fderiv ℝ volumeCoordinates p h = Coil.spin (p 2)
      (matDiag ![1, jacR (p 1), (jacR (p 1))⁻¹] h) := by
  apply (hasDerivAt_col (gAt_volumeCoordinates hp) h).unique
  have hr := (hasDerivAt_radius hp).comp_of_eq _ (hasDerivAt_proj p h 1) (by simp)
  simp only [volumeCoordinates_expand]
  refine (((hasDerivAt_proj p h 0).smul_const ax).add
    (hr.smul (hasDerivAt_v (hasDerivAt_proj p h 2)))).congr_deriv ?_
  rw [← axes_eq, axes, spin_vec]
  simp only [Function.comp_apply, zero_smul, add_zero, jacR, inv_inv]
  module

theorem det_volumeCoordinates (hp : -π < p 1) : (fderiv ℝ volumeCoordinates p).det = 1 := by
  have e : fderiv ℝ volumeCoordinates p =
      (Coil.spin (p 2)).toLinearIsometry.toContinuousLinearMap *
        matDiag ![1, jacR (p 1), (jacR (p 1))⁻¹] :=
    ContinuousLinearMap.ext (fderiv_volumeCoordinates hp)
  rw [e, mat_det_mul, Coil.det_spin, det_matDiag]
  simp [Fin.prod_univ_succ, (jacR_pos hp).ne']

theorem tube_radius (hb : b ≤ π) (hp : p ∈ tube a b) : -π < p 1 :=
  (neg_le_neg hb).trans_lt (abs_lt.mp hp.2).1

theorem ctube_radius (hb : b < π) (hp : p ∈ ctube a b) : -π < p 1 :=
  (neg_lt_neg hb).trans_le (abs_le.mp hp.2).1

theorem compact_volumeCoordinates_image (a b : ℝ) : IsCompact (volumeCoordinates '' ctube a b) :=
  compact_image_ctube continuous_volumeCoordinates.continuousOn
    (fun _ _ => volumeCoordinates_add_period _)

theorem jetOn_pull_volumeCoordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : LocallyGevrey f) (hb : b < π) :
    ∀ᶠ P in atTop, ∀ k, JetBoundOn k 2 P⁻¹ (f ∘ volumeCoordinates) (ctube a b) P := by
  have g : GevreyOn (f ∘ volumeCoordinates) (cell a b) := fun _ hp =>
    (gAt_volumeCoordinates (ctube_radius hb (cell_subset_ctube hp))).post (hf _)
  filter_upwards [g.eventually_jetOn isCompact_cell] with P h k x hx
  obtain ⟨i, hi⟩ := exists_add_period_mem_cell' hx
  rw [add_comm] at hi
  exact (h k _ hi).shift.congr (.of_forall fun _ => by
    simp only [Function.comp_apply, add_comm (period _), volumeCoordinates_add_period])

theorem jetOn_volumeCoordinates (a : ℝ) (h : b < π) :
    ∀ᶠ P in atTop, ∀ k, JetBoundOn k 2 P⁻¹ volumeCoordinates (ctube a b) P :=
  jetOn_pull_volumeCoordinates (f := id) (fun _ => gevreyAt_id) h

theorem volumeCoordinates_volume (hb : b ≤ π) : TubeVolume a b volumeCoordinates :=
  fun _ hp => det_volumeCoordinates (tube_radius hb hp)

theorem volumeCoordinates_chart (hb : b ≤ π) : TubeChart a b volumeCoordinates where
  gev _ hp := gAt_volumeCoordinates (tube_radius hb hp)
  det _ hp := (volumeCoordinates_volume hb _ hp).symm ▸ zero_lt_one
  eq _ hp _ hq := volumeCoordinates_eq_volumeCoordinates (tube_radius hb hp)
    (tube_radius hb hq)

@[simp] theorem radius_zero : radius 0 = 1 := by simp [radius]

theorem volumeCoordinates_mark (x : ℝ) :
    volumeCoordinates !₂[x, 0, 0] = !₂[x, 1, 0] := by simp [volumeCoordinates]

theorem spin_volumeCoordinates (z : ℝ) (p : R3) :
    Coil.spin z (volumeCoordinates p) = volumeCoordinates (p + !₂[0, 0, z]) := by
  rw [volumeCoordinates_spin, ← Coil.spin_add, volumeCoordinates_spin, add_comm z]
  simp

@[simp] theorem spin_axial (z : ℝ) (p : R3) : (Coil.spin z p) 0 = p 0 := by simp [Coil.spin_apply]

@[simp] theorem level_spin (z : ℝ) (p : R3) : level (Coil.spin z p) = level p := by
  simp [level, Coil.spin_apply]
  linear_combination ((p 1) ^ 2 + (p 2) ^ 2) * Real.sin_sq_add_cos_sq (2 * π * z)

@[simp] theorem spin_mem_disk (z : ℝ) (p : R3) : Coil.spin z p ∈ disk ↔ p ∈ disk := by simp [disk]

@[simp] theorem spin_mem_room (z : ℝ) (p : R3) : Coil.spin z p ∈ room ↔ p ∈ room := by simp [room]

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
