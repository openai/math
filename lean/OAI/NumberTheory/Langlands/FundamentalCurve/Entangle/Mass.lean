module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Project

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {ι : Type} [Fintype ι]

/-- Total trace over both blocks. -/
def mass : Test ι →ₗ[ℝ] ℝ where
  toFun X := ∑ b, (X b).trace
  map_add' X Y := by simp only [Pi.add_apply, trace_add,Finset.sum_add_distrib]
  map_smul' c X := by simp only [Pi.smul_apply,trace_smul,smul_eq_mul,
    RingHom.id_apply,Finset.mul_sum]

lemma mass_apply (X : Test ι) : mass X = ∑ b, (X b).trace := rfl

@[simp] lemma mass_sym (X : Test ι) : mass (sym X) = mass X := by
  simp only [mass_apply,sym_apply,trace_smul,trace_add,trace_transpose,smul_eq_mul]
  apply Finset.sum_congr rfl; intros; ring

@[simp] lemma mass_probe (b : Fin 2) (x : ι → ℝ) : mass (probe b x) = x ⬝ᵥ x := by
  rw [mass_apply,Finset.sum_eq_single b]
  · rw [probe_apply,ite_eq_left rfl]; rfl
  · intro a _ h; simp [probe_apply,h]
  · simp

@[simp] lemma mass_mix (b : Fin 2) (x y : ι → ℝ) : mass (mix b x y) = x ⬝ᵥ y := by
  simp [mix_polar,add_dotProduct,dotProduct_add,dotProduct_comm y x]
  ring

@[simp] lemma mass_one [DecidableEq ι] : mass (1 : Test ι) = 2 * Fintype.card ι := by
  simp [mass_apply,two_mul]

lemma mass_nonneg {X : Test ι} (h : X ∈ tests ι) : 0 ≤ mass X := by
  rw [←mass_sym X,mass_apply]
  exact Finset.sum_nonneg fun b _ => (h b).trace_nonneg

lemma mass_substitute {j : Type} [Fintype j] {C : Fin 2 → Matrix ι j ℝ}
    (h : ∀ b, Frame (C b)) (X : Test j) : mass (substitute C X) = mass X := by
  classical
  rw [mass_apply,mass_apply]
  apply Finset.sum_congr rfl; intro b _
  rw [substitute_apply,trace_mul_comm,←Matrix.mul_assoc,(frame_iff _).mp (h b),one_mul]

lemma Frame.mass_turn {j : Type} [Fintype j] {C : Matrix ι j ℝ} (h : Frame C) (X : ST j) :
    mass (turn C X) = mass X := mass_substitute (fun _ => h.signed) X

lemma SeesSym.abs_mass_bound {g : Form (Test ι)} (hs : SeesSym g) {r : ℝ}
    (h : ∀ a b x y, |g (probe a x) (probe b y)| ≤ r * (x ⬝ᵥ x) * (y ⬝ᵥ y))
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι) :
    |g X Y| ≤ r * mass X * mass Y := by
  rw [←hs,←hs.right,←mass_sym X,←mass_sym Y]
  let p X Y := |g X Y| ≤ r * mass X * mass Y
  apply tests_induction (p:=fun X => p X (sym Y)) hx
  · intro A B h1 h2; unfold p
    rw [map_add,Form.add1,mul_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add h1 h2)
  intro a x
  apply tests_induction hy
  · intro A B h1 h2; unfold p
    rw [map_add,Form.add2,mul_add]
    exact (abs_add_le ..).trans (add_le_add h1 h2)
  · intro b y; simpa [p] using h a b x y

lemma dot_unit_smul_exists {x : ι → ℝ} (h : x ≠ 0) :
    ∃ (t : ℝ) (u : ι → ℝ), x = t • u ∧ u ⬝ᵥ u = 1 := by
  have hp : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg x)
      (Ne.symm (mt dotProduct_self_eq_zero.mp h))
  refine ⟨√(x ⬝ᵥ x), (√(x ⬝ᵥ x))⁻¹ • x, (smul_inv_smul₀ (by positivity) x).symm, ?_⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,
    inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

lemma SeesSym.abs_mass_of_unit {g : Form (Test ι)} (hs : SeesSym g) {r : ℝ}
    (h : ∀ a b x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → |g (probe a x) (probe b y)| ≤ r)
    {X Y} (hx : X ∈ tests ι) (hy : Y ∈ tests ι) :
    |g X Y| ≤ r * mass X * mass Y := by
  refine hs.abs_mass_bound ?_ hx hy
  intro a b x y
  by_cases h1 : x=0
  · simp [h1]
  by_cases h2 : y=0
  · simp [h2]
  obtain ⟨t,u,rfl,hu⟩ := dot_unit_smul_exists h1
  obtain ⟨s,v,rfl,hv⟩ := dot_unit_smul_exists h2
  rw [probe_smul,probe_smul,Form.smul1,Form.smul2,abs_mul,abs_mul,abs_sq,abs_sq]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h a b u v hu hv) (sq_nonneg _)) (sq_nonneg _)).trans ?_
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,hu,hv]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
