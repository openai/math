module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Matrices
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Compact: ambient Euclidean geometry and diagonal torus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev V (n : Type) := EuclideanSpace ℝ n

def D : V n →L[ℝ] M n := LinearMap.toContinuousLinearMap {
  toFun := fun a => Matrix.diagonal fun i => (a i : ℂ)
  map_add' := by
    intro a b
    rw [Matrix.diagonal_add]
    congr 1; funext i; simp
  map_smul' := by
    intro r a
    rw [← Matrix.diagonal_smul]
    congr 1; funext i; simp
}

lemma D_eq (a : V n) : D a = Matrix.diagonal (fun i => (a i : ℂ)) := rfl

lemma D_entry (a : V n) (i : n) : D a i i = a i := by simp [D_eq]

lemma D_diag (a : V n) : (D a).IsDiag := Matrix.isDiag_diagonal _

lemma star_D (a : V n) : star (D a) = D a := by
  rw [D_eq, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; funext i; simp

lemma trace_D (a b : V n) : Matrix.trace (D a * D b) = ⟪a, b⟫ := by
  simp [D_eq, Matrix.diagonal_mul_diagonal, PiLp.inner_apply, mul_comm]

lemma D_injective : Function.Injective (D (n := n)) := by
  intro a b h
  ext i
  rw [← Complex.ofReal_inj, ← D_entry, ← D_entry, h]

lemma exists_D {x : M n} (hd : x.IsDiag) (hx : star x = x) :
    ∃ a : V n, D a = x := by
  refine ⟨WithLp.toLp _ (fun i => (x i i).re), ?_⟩
  ext i j : 2
  by_cases h : i = j
  · subst j
    rw [D_entry]
    exact Complex.conj_eq_iff_re.mp (show star (x i i) = _ by rw [← Matrix.star_apply, hx])
  · rw [D_diag _ h, hd h]

lemma commute_diag {x y : M n} (hx : x.IsDiag) (hy : y.IsDiag) : Commute x y := by
  rw [← hx.diagonal_diag, ← hy.diagonal_diag]
  rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

lemma D_lie_apply (a : V n) (x : M n) (i j : n) :
    ⁅D a, x⁆ i j = ((a i - a j : ℝ) : ℂ) * x i j := by
  rw [Ring.lie_def, D_eq, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

lemma iD_skew (a : V n) : Skew (Complex.I • D a) := by
  rw [Skew, star_smul, star_D, Complex.star_def, Complex.conj_I, neg_smul]

def cis (r : ℝ) : ℂ := Complex.exp (Complex.I * r)

@[simp] lemma cis_zero : cis 0 = 1 := by simp [cis]
lemma cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by simp [cis, mul_add, Complex.exp_add]
lemma cis_neg (a : ℝ) : cis (-a) = (cis a)⁻¹ := by simp [cis, Complex.exp_neg]

lemma cis_conj (a : ℝ) : cis (-a) = star (cis a) := by simp [cis, ← Complex.exp_conj]
lemma cis_ne_zero (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _
lemma cis_pi : cis Real.pi = -1 := by rw [cis, mul_comm, Complex.exp_pi_mul_I]
lemma cis_two_pi : cis (2 * Real.pi) = 1 := by rw [two_mul, cis_add, cis_pi, neg_mul_neg, one_mul]

lemma cis_period {a : ℝ} (h : cis (2 * Real.pi * a) = 1) : ∃ k : ℤ, a = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity) ?_⟩
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hk]
  push_cast
  ring

def tor (a : V n) : G n := ex (Complex.I • D a)

lemma tor_eq (a : V n) : (tor a).val = Matrix.diagonal (fun i => cis (a i)) := by
  rw [tor, ex_val, D_eq, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, cis, Complex.exp_eq_exp_ℂ]
  rfl

@[simp] lemma tor_zero : tor (0 : V n) = 1 := by simp [tor]
lemma tor_neg (a : V n) : tor (-a) = (tor a)⁻¹ := by simp [tor]
lemma tor_add (a b : V n) : tor (a + b) = tor a * tor b := by
  unfold tor
  rw [map_add, smul_add, ex_add (commute_diag ((D_diag a).smul _) ((D_diag b).smul _))]

@[fun_prop] lemma continuous_tor : Continuous (tor (n := n)) := by unfold tor; fun_prop

lemma adj_tor (a : V n) (x : M n) (i j : n) :
    adj (tor a) x i j = cis (a i - a j) * x i j := by
  rw [adj_apply, ← tor_neg, tor_eq, tor_eq, Matrix.mul_diagonal, Matrix.diagonal_mul,
    sub_eq_add_neg, cis_add]
  change _ * cis (-(a j)) = _
  ring

section
variable (E : Submodule ℝ (V n))

def torRange : Subgroup (G n) where
  carrier := tor '' (E : Set (V n))
  one_mem' := ⟨0, E.zero_mem, tor_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, E.add_mem ha hb, tor_add a b⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, E.neg_mem ha, tor_neg a⟩

/-- Compact torus; use closure so the same treatment applies to arbitrary planes. -/
def T : Subgroup (G n) := (torRange E).topologicalClosure

lemma TU : T E ≤ U n := by
  refine (torRange E).topologicalClosure_minimal ?_ (closed _)
  rintro _ ⟨a, -, rfl⟩
  exact (iD_skew a).ex_mem

instance : CompactSpace (T E) :=
  compact_of_unitary (TU E) (torRange E).isClosed_topologicalClosure

instance : ConnectedSpace (T E) := by
  have h : IsConnected (E : Set (V n)) :=
    isConnected_iff_connectedSpace.mpr (inferInstanceAs (ConnectedSpace E))
  exact isConnected_iff_connectedSpace.mp (h.image _ continuous_tor.continuousOn).closure

variable {E}

lemma tor_mem {a : V n} (ha : a ∈ E) : tor a ∈ T E :=
  (torRange E).le_topologicalClosure ⟨a, ha, rfl⟩

def tOf {a : V n} (ha : a ∈ E) : T E := ⟨tor a, tor_mem ha⟩

lemma tor_ind {p : G n → Prop} {t : G n} (ht : t ∈ T E)
    (hc : IsClosed {t | p t}) (h : ∀ a ∈ E, p (tor a)) : p t :=
  closure_minimal (s := tor '' (E : Set (V n))) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) hc ht

lemma tor_ind' {p : T E → Prop} (t : T E)
    (hc : IsClosed {t | p t}) (h : ∀ a (ha : a ∈ E), p (tOf ha)) : p t := by
  obtain ⟨t', ht', eq⟩ : (t : G n) ∈ Subtype.val '' {t | p t} :=
    tor_ind t.property ((closed _).isClosedEmbedding_subtypeVal.isClosedMap _ hc)
      (fun a ha => ⟨tOf ha, h a ha, rfl⟩)
  exact (Subtype.ext eq : t' = t) ▸ (ht' : p t')

lemma T_diag {t : G n} (ht : t ∈ T E) : t.val.IsDiag := by
  intro i j hij
  apply tor_ind (p := fun t => t.val i j = 0) ht
  · exact isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
  intro a _
  rw [tor_eq]
  exact Matrix.isDiag_diagonal _ hij

lemma T_commute (s t : T E) : Commute s t :=
  Subtype.ext (Units.ext (commute_diag (T_diag s.property) (T_diag t.property)))
end

open Equiv

/-- Permutation actions on matrices and ambient Euclidean space. -/
def pm : Perm n →* G n := Matrix.permMatrixHom.toHomUnits

lemma pm_val (p : Perm n) : (pm p).val = p⁻¹.permMatrix ℂ := rfl

lemma pm_unitary (p : Perm n) : pm p ∈ U n := by
  have e : star (pm p).val = (pm p)⁻¹.val := by
    rw [← map_inv, pm_val, pm_val, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  constructor
  · rw [e, Units.inv_mul]
  · rw [e, Units.mul_inv]

lemma adj_pm (p : Perm n) (x : M n) (i j : n) :
    adj (pm p) x i j = x (p⁻¹ i) (p⁻¹ j) := by
  rw [adj_apply, ← map_inv, pm_val, pm_val, inv_inv, Perm.permMatrix, Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

def pv : Perm n →* (V n ≃ₗᵢ[ℝ] V n) where
  toFun p := LinearIsometryEquiv.piLpCongrLeft _ _ _ p
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

omit [DecidableEq n] in
lemma pv_apply (p : Perm n) (a : V n) (i : n) : pv p a i = a (p⁻¹ i) := rfl

lemma D_pv (p : Perm n) (a : V n) : D (pv p a) = adj (pm p) (D a) := by
  ext i j : 2
  rw [adj_pm]
  by_cases h : i = j
  · subst j; rw [D_entry, D_entry, pv_apply]
  · rw [D_diag _ h, D_diag _ (p⁻¹.injective.ne h)]

lemma tor_pv (p : Perm n) (a : V n) : tor (pv p a) = act (pm p) (tor a) := by
  rw [tor, tor, D_pv, ← map_smul, ex_adj]

lemma match_perm (u : G n) :
    ∃ p : Perm n, ∀ a b : V n, adj u (D a) = D b → pv p a = b := by
  have h : u.val.det ≠ 0 := (u.isUnit.map Matrix.detMonoidHom).ne_zero
  rw [Matrix.det_apply'] at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨p, fun a b hab => ?_⟩
  rw [adj_eq, D_eq, D_eq] at hab
  ext i
  obtain ⟨j, rfl⟩ := p.surjective i
  have e := Matrix.ext_iff.mpr hab (p j) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (u.val _ _)] at e
  rw [pv_apply, show p⁻¹ (p j) = j by simp, ← Complex.ofReal_inj]
  exact mul_left_cancel₀
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp) j (Finset.mem_univ _)) e

section
variable (E : Submodule ℝ (V n))

/-- Projected weights. -/
def wt (i : n) : V n := E.starProjection (PiLp.single _ i 1)

/-- Integral character span. -/
def lattice : AddSubgroup (V n) := AddSubgroup.closure (Set.range (wt E))

lemma wt_mem (i : n) : wt E i ∈ E := E.starProjection_apply_mem _

lemma wt_lat (i : n) : wt E i ∈ lattice E := AddSubgroup.subset_closure ⟨i, rfl⟩

variable {E}

omit [DecidableEq n] in
lemma inner_proj (x : V n) {a : V n} (ha : a ∈ E) :
    ⟪E.starProjection x, a⟫ = ⟪x, a⟫ := by
  rw [eq_comm, ← sub_eq_zero, ← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero _ _ ha

lemma wt_inner (i : n) {a : V n} (ha : a ∈ E) : ⟪wt E i, a⟫ = a i := by
  rw [wt, inner_proj _ ha]
  simpa using EuclideanSpace.inner_single_left i 1 a

omit [DecidableEq n] in
lemma same {x y : V n} (hx : x ∈ E) (hy : y ∈ E)
    (h : ∀ a ∈ E, ⟪x, a⟫ = ⟪y, a⟫) : x = y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left,
    h _ (E.sub_mem hx hy), sub_self]

/-- Each integral weight exponentiates, with an ambient continuous lift. -/
lemma lattice_exp {x : V n} (hx : x ∈ lattice E) :
    ∃ f : G n → ℂ, Continuous f ∧ ∀ a ∈ E, f (tor a) = cis ⟪x, a⟫ := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨fun u => u.val i i, Units.continuous_val.matrix_elem i i,
      fun a ha => by beta_reduce; rw [tor_eq, Matrix.diagonal_apply_eq, wt_inner _ ha]⟩
  | zero => exact ⟨fun _ => 1, continuous_const, fun _ _ => by rw [inner_zero_left, cis_zero]⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨f, fc, hf⟩ := ih
    obtain ⟨g, gc, hg⟩ := jh
    exact ⟨fun u => f u * g u, fc.mul gc, fun a ha => by
      beta_reduce; rw [hf a ha, hg a ha, inner_add_left, cis_add]⟩
  | neg _ _ ih =>
    obtain ⟨f, fc, hf⟩ := ih
    exact ⟨fun u => star (f u), fc.star, fun a ha => by beta_reduce; rw [hf a ha, inner_neg_left, cis_conj]⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact
