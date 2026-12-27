module

public import OAI.NumberTheory.BirchSwinnertonDyer.Constructions

/-! Finite matrix units.

We use `MatU G` in place of the GeneralLinearGroup solely to avoid
passing around choices of Fintype and DecidableEq. Metrics here use
the Elementwise norm on forward matrices for compatibility with
analytic maps (always on fixed label types); quantitative bounds
use `Matrix.opNorm`.

Operations (Kronecker, block, diagonal) are in MatrixOps. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Topology Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise

variable {G H : Type*} [Finite G] [Finite H]

/-- The group of invertible complex matrices on a finite index set. -/
@[ext]
structure MatU (G : Type*) [Finite G] where
  mat : Matrix G G ℂ
  det_mat_ne (F : Fintype G) (D : DecidableEq G) : mat.det ≠ 0

namespace MatU

variable (u v : MatU G)

theorem mat_injective : Function.Injective (mat (G := G)) := fun _ _ => MatU.ext

section Det
variable [F : Fintype G] [D : DecidableEq G]

@[expose] def ofDet (m : Matrix G G ℂ) (h : m.det ≠ 0) : MatU G :=
  ⟨m, fun F' D' => by rwa [Subsingleton.elim F' F, Subsingleton.elim D' D]⟩

@[simp] theorem mat_ofDet (m : Matrix G G ℂ) (h : m.det ≠ 0) :
    (ofDet m h).mat = m := rfl

@[simp] theorem det_mat_ne_zero : u.mat.det ≠ 0 := u.det_mat_ne _ _

theorem isUnit_det_mat : IsUnit u.mat.det := isUnit_iff_ne_zero.mpr u.det_mat_ne_zero

theorem isUnit_mat : IsUnit u.mat := (Matrix.isUnit_iff_isUnit_det _).mpr u.isUnit_det_mat

end Det

@[no_expose] instance : Mul (MatU G) :=
  letI := Fintype.ofFinite G
  letI := Classical.typeDecidableEq G
  ⟨fun u v => ofDet (u.mat * v.mat) (by simp)⟩

@[no_expose] instance : One (MatU G) :=
  letI := Fintype.ofFinite G
  letI := Classical.typeDecidableEq G
  ⟨ofDet 1 (by simp)⟩

@[no_expose] instance : Inv (MatU G) :=
  letI := Fintype.ofFinite G
  letI := Classical.typeDecidableEq G
  ⟨fun u => ofDet u.mat⁻¹ (by simp [Matrix.det_nonsing_inv])⟩

-- Specialized formulas against whichever instances are current.
theorem mat_mul [F : Fintype G] : (u*v).mat = u.mat * v.mat := by
  have h : F = Fintype.ofFinite G := Subsingleton.elim ..
  rw [h]
  rfl

theorem mat_one [D : DecidableEq G] : (1 : MatU G).mat = 1 := by
  have h : D = Classical.typeDecidableEq G := Subsingleton.elim ..
  rw [h]
  rfl

theorem mat_inv [F : Fintype G] [D : DecidableEq G] : u⁻¹.mat = u.mat⁻¹ := by
  have h : F = Fintype.ofFinite G := Subsingleton.elim ..
  have k : D = Classical.typeDecidableEq G := Subsingleton.elim ..
  rw [h, k]
  rfl

instance : Group (MatU G) where
  mul_assoc u v w := mat_injective (by
    let := Fintype.ofFinite G
    simp [mat_mul, Matrix.mul_assoc])
  one_mul u := mat_injective (by
    classical
    let := Fintype.ofFinite G
    simp [mat_mul, mat_one])
  mul_one u := mat_injective (by
    classical
    let := Fintype.ofFinite G
    simp [mat_mul, mat_one])
  inv_mul_cancel u := mat_injective (by
    classical
    let := Fintype.ofFinite G
    rw [mat_mul, mat_one, mat_inv]
    exact Matrix.nonsing_inv_mul _ u.isUnit_det_mat)

instance : Inhabited (MatU G) := ⟨1⟩

@[simp] theorem mat_inv_mul [Fintype G] [DecidableEq G] :
    u⁻¹.mat * u.mat = 1 := by simp [← mat_mul, mat_one]

@[simp] theorem mat_mul_inv [Fintype G] [DecidableEq G] :
    u.mat * u⁻¹.mat = 1 := by simp [← mat_mul, mat_one]

@[simp] theorem mat_eq_one [DecidableEq G] :
    u.mat = 1 ↔ u = 1 := by rw [← mat_one, mat_injective.eq_iff]

theorem mat_pow [Fintype G] [DecidableEq G] (n : ℕ) :
    (u^n).mat = u.mat ^ n := by
  induction n with
  | zero => simp [mat_one]
  | succ n ih => simp only [pow_succ, mat_mul, ih]

def det : ℂ :=
  letI := Fintype.ofFinite G
  letI := Classical.typeDecidableEq G
  u.mat.det

theorem det_eq [F : Fintype G] [D : DecidableEq G] : u.det = u.mat.det := by
  have h : F = Fintype.ofFinite G := Subsingleton.elim ..
  have k : D = Classical.typeDecidableEq G := Subsingleton.elim ..
  rw [h, k]
  rfl

@[simp] theorem det_ne : u.det ≠ 0 := by
  classical
  let := Fintype.ofFinite G
  simp [det_eq]

@[simp] theorem det_mul : (u*v).det = u.det * v.det := by
  classical
  let := Fintype.ofFinite G
  simp [det_eq, mat_mul]

@[simp] theorem det_one : (1 : MatU G).det = 1 := by
  classical
  let := Fintype.ofFinite G
  simp [det_eq, mat_one]

@[simp] theorem det_inv : u⁻¹.det = u.det⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simp [← det_mul]

@[simp] theorem det_pow (n : ℕ) : (u^n).det = u.det ^ n := by
  induction n <;> simp [pow_succ, *]

theorem det_conj : (u*v*u⁻¹).det = v.det := by
  simp [mul_right_comm u.det]

section Units
variable [Fintype G] [DecidableEq G]

@[expose] def units : MatU G ≃* (Matrix G G ℂ)ˣ where
  toFun u := ⟨u.mat, u⁻¹.mat, mat_mul_inv u, mat_inv_mul u⟩
  invFun w := ofDet w.val (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp w.isUnit))
  left_inv _ := rfl
  right_inv _ := Units.ext rfl
  map_mul' u v := Units.ext (mat_mul u v)

@[simp] theorem val_units : (units u).val = u.mat := rfl

@[simp] theorem mat_units_symm (w : (Matrix G G ℂ)ˣ) :
    (units.symm w).mat = w.val := rfl

end Units

@[no_expose] instance : MetricSpace (MatU G) :=
  letI := Fintype.ofFinite G
  MetricSpace.induced mat mat_injective inferInstance

theorem dist_eq [F : Fintype G] : dist u v = dist u.mat v.mat := by
  rw [Subsingleton.elim F (Fintype.ofFinite G)]
  rfl

theorem dist_eq_norm [Fintype G] : dist u v = ‖u.mat - v.mat‖ := by
  rw [dist_eq, _root_.dist_eq_norm]

theorem isometry_mat [Fintype G] : Isometry (mat (G := G)) :=
  Isometry.of_dist_eq fun u v => (dist_eq u v).symm

theorem isEmbedding_mat : IsEmbedding (mat (G := G)) := by
  let := Fintype.ofFinite G
  exact isometry_mat.isEmbedding

@[fun_prop] theorem continuous_mat : Continuous (mat (G := G)) :=
  isEmbedding_mat.continuous

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → MatU G} :
    Continuous f ↔ Continuous (fun x => (f x).mat) :=
  isEmbedding_mat.continuous_iff

theorem tendsto_iff {X : Type*} {l : Filter X} {f : X → MatU G} :
    Tendsto f l (𝓝 u) ↔ Tendsto (fun x => (f x).mat) l (𝓝 u.mat) :=
  isEmbedding_mat.tendsto_nhds_iff

@[fun_prop] theorem continuous_det : Continuous (det (G := G)) := by
  classical
  let := Fintype.ofFinite G
  rw [funext (fun u : MatU G => u.det_eq)]
  fun_prop

instance : IsTopologicalGroup (MatU G) where
  continuous_mul := by
    let := Fintype.ofFinite G
    rw [continuous_iff]
    simp only [mat_mul]
    fun_prop
  continuous_inv := by
    classical
    let := Fintype.ofFinite G
    rw [continuous_iff]
    simp only [mat_inv]
    refine continuous_iff_continuousAt.mpr fun u =>
      (continuousAt_matrix_inv u.mat ?_).comp continuous_mat.continuousAt
    rw [show Ring.inverse = (Inv.inv : ℂ → ℂ) by ext; simp]
    exact continuousAt_inv₀ u.det_mat_ne_zero

theorem isOpenEmbedding_mat : IsOpenEmbedding (mat (G := G)) := by
  classical
  let := Fintype.ofFinite G
  refine ⟨isEmbedding_mat, ?_⟩
  rw [show Set.range mat = {m : Matrix G G ℂ | m.det ≠ 0} from Set.ext fun m =>
    ⟨by rintro ⟨u,rfl⟩; exact u.det_mat_ne_zero, fun h => ⟨ofDet m h, rfl⟩⟩]
  exact isOpen_ne_fun (by fun_prop) continuous_const

instance : LocallyCompactSpace (MatU G) := by
  have : LocallyCompactSpace (Matrix G G ℂ) :=
    inferInstanceAs (LocallyCompactSpace (G → G → ℂ))
  exact isOpenEmbedding_mat.locallyCompactSpace

theorem dist_le_iff {r : ℝ} (hr : 0 ≤ r) :
    dist u v ≤ r ↔ ∀ i j, ‖u.mat i j - v.mat i j‖ ≤ r := by
  let := Fintype.ofFinite G
  rw [dist_eq_norm]
  exact Matrix.norm_le_iff hr

theorem entry_le_dist (i j) : ‖u.mat i j - v.mat i j‖ ≤ dist u v :=
  (dist_le_iff u v dist_nonneg).mp le_rfl i j

/-- Log-scale operator norm bound in both directions. -/
@[expose] def Bound (a : ℝ) : Prop :=
  u.mat.opNorm ≤ Real.exp a ∧ u⁻¹.mat.opNorm ≤ Real.exp a

/-- Unitary, i.e. inverse matrix is the conjugate transpose. -/
@[expose] def Unitary : Prop := u⁻¹.mat = u.matᴴ

variable {u v} {a b : ℝ}

theorem Bound.inv (hu : u.Bound a) : u⁻¹.Bound a :=
  ⟨hu.2, by simpa using hu.1⟩

@[simp] theorem bound_inv : u⁻¹.Bound a ↔ u.Bound a :=
  ⟨fun h => by simpa using h.inv, Bound.inv⟩

theorem Bound.mono (hu : u.Bound a) (h : a ≤ b) : u.Bound b :=
  ⟨hu.1.trans (Real.exp_le_exp.mpr h), hu.2.trans (Real.exp_le_exp.mpr h)⟩

theorem Bound.mul (hu : u.Bound a) (hv : v.Bound b) : (u*v).Bound (a+b) := by
  let := Fintype.ofFinite G
  rw [Bound, mat_mul, mul_inv_rev, mat_mul, Real.exp_add]
  constructor
  · exact (Matrix.opNorm_mul_le ..).trans
      (mul_le_mul hu.1 hv.1 (Matrix.opNorm_nonneg _) (Real.exp_pos _).le)
  · rw [mul_comm]
    exact (Matrix.opNorm_mul_le ..).trans
      (mul_le_mul hv.2 hu.2 (Matrix.opNorm_nonneg _) (Real.exp_pos _).le)

theorem Bound.entry (hu : u.Bound a) (i j) : ‖u.mat i j‖ ≤ Real.exp a :=
  (Matrix.norm_apply_le_opNorm ..).trans hu.1

theorem Bound.norm_le [Fintype G] (hu : u.Bound a) : ‖u.mat‖ ≤ Real.exp a :=
  (Matrix.norm_le_iff (Real.exp_pos _).le).mpr hu.entry

theorem Bound.nonneg [Nonempty G] (hu : u.Bound a) : 0 ≤ a := by
  classical
  have h := (hu.mul hu.inv).1
  simp [mat_one, Real.one_le_exp_iff] at h
  linarith

theorem isClosed_bound (a : ℝ) : IsClosed {u : MatU G | u.Bound a} :=
  have h : Continuous (fun u : MatU G => u.mat.opNorm) := by fun_prop
  (isClosed_le h continuous_const).inter
    (isClosed_le (h.comp continuous_inv) continuous_const)

theorem isClosedEmbedding_pair :
    IsClosedEmbedding (fun u : MatU G => (u.mat, u⁻¹.mat)) := by
  classical
  let := Fintype.ofFinite G
  constructor
  · exact .of_comp (continuous_mat.prodMk (continuous_mat.comp continuous_inv))
      continuous_fst isEmbedding_mat
  · have h : Set.range (fun u : MatU G => (u.mat, u⁻¹.mat)) = {p | p.1 * p.2 = 1} := by
      refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
      · rintro ⟨u,rfl⟩
        exact mat_mul_inv u
      · let u := ofDet p.1 (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hp))
        exact ⟨u, Prod.ext rfl (left_inv_eq_right_inv (mat_inv_mul u) hp)⟩
    rw [h]
    exact isClosed_eq (by fun_prop) continuous_const

theorem isCompact_bound (a : ℝ) : IsCompact {u : MatU G | u.Bound a} := by
  let := Fintype.ofFinite G
  have hc := isCompact_closedBall (0 : Matrix G G ℂ) (Real.exp a)
  refine (isClosedEmbedding_pair.isCompact_preimage (hc.prod hc)).of_isClosed_subset
    (isClosed_bound a) ?_
  intro u hu
  change u.Bound a at hu
  exact ⟨mem_closedBall_zero_iff.mpr hu.norm_le, mem_closedBall_zero_iff.mpr hu.inv.norm_le⟩

theorem bound_of_compact {s : Set (MatU G)} (hs : IsCompact s) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ u ∈ s, Bound u a := by
  have h : Continuous (fun u : MatU G => u.mat.opNorm) := by fun_prop
  obtain ⟨b,hb⟩ := hs.bddAbove_image (h.max (h.comp continuous_inv)).continuousOn
  refine ⟨max b 0, le_max_right .., fun u hu => max_le_iff.mp ((hb ⟨u,hu,rfl⟩).trans ?_)⟩
  exact (le_max_left ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem exists_bound (u : MatU G) : ∃ a, u.Bound a :=
  let ⟨a,_,h⟩ := bound_of_compact (isCompact_singleton (x := u))
  ⟨a, h _ rfl⟩

theorem Unitary.mat_inv (hu : u.Unitary) : u⁻¹.mat = u.matᴴ := hu

@[simp] theorem Unitary.one : Unitary (1 : MatU G) := by
  classical
  simp [Unitary, mat_one]

theorem Unitary.mul (hu : u.Unitary) (hv : v.Unitary) : (u*v).Unitary := by
  let := Fintype.ofFinite G
  rw [Unitary, mul_inv_rev, mat_mul, mat_mul, hu.mat_inv, hv.mat_inv, Matrix.conjTranspose_mul]

theorem Unitary.inv (hu : u.Unitary) : u⁻¹.Unitary := by
  rw [Unitary, inv_inv, hu.mat_inv, Matrix.conjTranspose_conjTranspose]

@[simp] theorem unitary_inv : u⁻¹.Unitary ↔ u.Unitary :=
  ⟨fun h => by simpa using h.inv, Unitary.inv⟩

section
variable [Fintype G] [DecidableEq G]

theorem Unitary.iso (hu : u.Unitary) : u.matᴴ * u.mat = 1 :=
  hu.mat_inv ▸ mat_inv_mul u

theorem Unitary.coiso (hu : u.Unitary) : u.mat * u.matᴴ = 1 :=
  hu.mat_inv ▸ mat_mul_inv u

theorem Unitary.mem (hu : u.Unitary) : u.mat ∈ Matrix.unitaryGroup G ℂ :=
  ⟨hu.iso, hu.coiso⟩

theorem Unitary.of_iso (h : u.matᴴ * u.mat = 1) : u.Unitary :=
  (left_inv_eq_right_inv h (mat_mul_inv u)).symm

theorem Unitary.of_coiso (h : u.mat * u.matᴴ = 1) : u.Unitary :=
  left_inv_eq_right_inv (mat_inv_mul u) h

theorem Unitary.of_mem (h : u.mat ∈ Matrix.unitaryGroup G ℂ) : u.Unitary :=
  .of_iso h.1

@[simp] theorem mat_mem_unitary : u.mat ∈ Matrix.unitaryGroup G ℂ ↔ u.Unitary :=
  ⟨Unitary.of_mem, Unitary.mem⟩

@[expose] def ofIso (m : Matrix G G ℂ) (h : mᴴ * m = 1) : MatU G :=
  ofDet m (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_left_inverse h))

@[simp] theorem mat_ofIso (m : Matrix G G ℂ) (h : mᴴ * m = 1) :
    (ofIso m h).mat = m := rfl

@[simp] theorem Unitary.ofIso (m : Matrix G G ℂ) (h : mᴴ * m = 1) :
    (ofIso m h).Unitary := .of_iso h
end

theorem Unitary.norm_det (hu : u.Unitary) : ‖u.det‖ = 1 := by
  classical
  let := Fintype.ofFinite G
  rw [det_eq, ← Matrix.rdet_square]
  exact Matrix.rdet_of_coiso hu.coiso

theorem Unitary.bound (hu : u.Unitary) : u.Bound 0 := by
  classical
  let := Fintype.ofFinite G
  rw [Bound, Real.exp_zero]
  exact ⟨Matrix.opNorm_le_one_of_iso hu.iso, Matrix.opNorm_le_one_of_iso hu.inv.iso⟩

@[simp] theorem Bound.one : Bound (1 : MatU G) 0 := Unitary.one.bound

theorem Bound.pow (hu : u.Bound a) (n : ℕ) : (u^n).Bound (n*a) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hu

theorem Unitary.bound_mul (hu : u.Unitary) (hv : v.Bound a) : (u*v).Bound a := by
  simpa using hu.bound.mul hv

theorem Bound.mul_unitary (hu : u.Bound a) (hv : v.Unitary) : (u*v).Bound a := by
  simpa using hu.mul hv.bound

theorem Unitary.bound_mul_iff (hu : u.Unitary) : (u*v).Bound a ↔ v.Bound a :=
  ⟨fun h => by simpa using hu.inv.bound_mul h, hu.bound_mul⟩

theorem Unitary.bound_mul_iff' (hv : v.Unitary) : (u*v).Bound a ↔ u.Bound a :=
  ⟨fun h => by simpa using h.mul_unitary hv.inv, fun h => h.mul_unitary hv⟩

theorem isClosed_unitary : IsClosed {u : MatU G | u.Unitary} :=
  isClosed_eq (continuous_mat.comp continuous_inv)
    (show Continuous (fun u : MatU G => u.matᴴ) by fun_prop)

theorem isCompact_unitary : IsCompact {u : MatU G | u.Unitary} :=
  (isCompact_bound 0).of_isClosed_subset isClosed_unitary (fun _ => Unitary.bound)

end MatU
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
