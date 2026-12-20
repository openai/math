module
public import OAI.NumberTheory.BSD.C02.Win.Defs

/-!
# Rational combinations of tuples of vectors
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {W : Type*} [AddCommGroup W] [Module ℚ W]
variable {ι : Type*} {κ : Type*} {μ : Type*}

lemma dual_ext {x y : V} (h : ∀ f : V →ₗ[ℚ] ℚ, f x = f y) : x = y :=
  let b := Module.Free.chooseBasis ℚ V
  b.ext_elem fun i => h (b.coord i)

section action

variable [Fintype κ]

lemma act_apply (M : Matrix ι κ ℚ) (x : κ → V) (i : ι) :
    act V M x i = ∑ j, M i j • x j :=
  rfl

lemma act_rat (M : Matrix ι κ ℚ) (x : κ → ℚ) :
    act ℚ M x = M.mulVec x :=
  rfl

lemma act_map (f : V →ₗ[ℚ] W) (M : Matrix ι κ ℚ) (x : κ → V) (i) :
    f (act V M x i) = act W M (fun j => f (x j)) i := by
  rw [act_apply, act_apply, map_sum]
  simp_rw [map_smul]

lemma act_zero (x : κ → V) : act V (0 : Matrix ι κ ℚ) x = 0 := by
  funext i
  rw [act_apply]
  simp

lemma act_one [DecidableEq κ] (x : κ → V) : act V (1 : Matrix κ κ ℚ) x = x := by
  funext i
  rw [act_apply]
  simp [Matrix.one_apply, ite_smul]

lemma act_add (M N : Matrix ι κ ℚ) (x : κ → V) :
    act V (M + N) x = act V M x + act V N x := by
  funext i
  simp [act, add_smul, Finset.sum_add_distrib]

lemma act_smul (c : ℚ) (M : Matrix ι κ ℚ) (x : κ → V) :
    act V (c • M) x = c • act V M x := by
  funext i
  simp [act, mul_smul, Finset.smul_sum]

lemma act_neg (M : Matrix ι κ ℚ) (x : κ → V) :
    act V (-M) x = -act V M x := by
  simpa using act_smul (-1) M x

lemma act_sub (M N : Matrix ι κ ℚ) (x : κ → V) :
    act V (M - N) x = act V M x - act V N x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, act_add, act_neg]

lemma act_mul [Fintype μ] (M : Matrix ι κ ℚ) (N : Matrix κ μ ℚ) (x : μ → V) :
    act V (M * N) x = act V M (act V N x) := by
  funext i
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.sum_smul,
    mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma act_mul' [Fintype μ] (M : Matrix ι κ ℚ) (N : Matrix κ μ ℚ) :
    act V (M * N) = (act V M).comp (act V N) :=
  LinearMap.ext (act_mul M N)

lemma matrix_ext {M N : Matrix ι κ ℚ} (h : ∀ x, act ℚ M x = act ℚ N x) : M = N := by
  classical
  exact Matrix.ext_of_mulVec_single fun _ => h _

end action

section selection

/-- Read the entries at `s i`. -/
def sel (s : ι → κ) : Matrix ι κ ℚ := by
  classical
  exact Matrix.of fun i j => if s i = j then 1 else 0

lemma sel_apply [DecidableEq κ] (s : ι → κ) (i j) :
    sel s i j = if s i = j then 1 else 0 := by
  by_cases h : s i = j <;> simp [sel, h]

lemma sel_id [DecidableEq κ] : sel (id : κ → κ) = 1 := by
  ext
  simp [sel_apply, Matrix.one_apply]

lemma act_sel [Fintype κ] (s : ι → κ) (x : κ → V) :
    act V (sel s) x = fun i => x (s i) := by
  classical
  funext i
  rw [act_apply]
  simp [sel_apply, ite_smul]

lemma sel_mul [Fintype κ] (s : ι → κ) (M : Matrix κ μ ℚ) (i j) :
    (sel s * M) i j = M (s i) j := by
  classical
  simp [Matrix.mul_apply, sel_apply, ite_mul]

lemma sel_mul_sel [Fintype κ] (s : ι → κ) (t : κ → μ) :
    sel s * sel t = sel (t ∘ s) := by
  ext
  rw [sel_mul]
  rfl

end selection

section mix

variable (I : Slots)

lemma mat_mulVec (g : I.GLQ) (x : I → ℚ) :
    (mat I g).mulVec x = g x := by
  classical
  rw [mat, LinearMap.toMatrix'_mulVec]
  rfl

lemma act_rat_mat (g : I.GLQ) (x : I → ℚ) :
    act ℚ (mat I g) x = g x :=
  mat_mulVec I g x

lemma act_mat_dual (f : V →ₗ[ℚ] ℚ) (g : I.GLQ) (x : I → V) (i) :
    f (act V (mat I g) x i) = g (fun j => f (x j)) i := by
  rw [act_map, act_rat_mat]

lemma mat_injective : Function.Injective (mat I) := by
  intro g h e
  apply LinearEquiv.ext
  intro x
  rw [← mat_mulVec, ← mat_mulVec, e]

lemma mat_apply (g : I.GLQ) (i j) :
    mat I g i j = g (I.only j 1 0) i := by
  classical
  rw [mat, LinearMap.toMatrix'_apply]
  have h : (Pi.single j 1 : I → ℚ) = I.only j 1 0 :=
    funext fun k => by simp [Pi.single_apply, Slots.only]
  rw [h]
  rfl

lemma mat_refl [DecidableEq I] :
    mat I (.refl ℚ _) = 1 :=
  matrix_ext fun x => by rw [act_rat_mat, act_one]; rfl

lemma mat_trans (g h : I.GLQ) :
    mat I (g.trans h) = mat I h * mat I g :=
  matrix_ext fun x => by rw [act_rat_mat, act_mul, act_rat_mat, act_rat_mat]; rfl

lemma mat_symm_mul [DecidableEq I] (g : I.GLQ) :
    mat I g.symm * mat I g = 1 := by
  rw [← mat_trans, LinearEquiv.self_trans_symm, mat_refl]

lemma mat_mul_symm [DecidableEq I] (g : I.GLQ) :
    mat I g * mat I g.symm = 1 :=
  mat_symm_mul I g.symm

lemma act_mat_left (g : I.GLQ) (x : I → V) :
    act V (mat I g.symm) (act V (mat I g) x) = x := by
  classical
  rw [← act_mul, mat_symm_mul, act_one]

lemma act_mat_right (g : I.GLQ) (x : I → V) :
    act V (mat I g) (act V (mat I g.symm) x) = x :=
  act_mat_left I g.symm x

lemma act_mat_outer (J : Slots) (g : I.GLQ) (x : I.prod J → V) (i j) :
    act V (mat (I.prod J) (outer I J g)) x (i, j) =
      act V (mat I g) (fun k => x (k,j)) i := by
  apply dual_ext
  intro f
  rw [act_mat_dual, act_mat_dual]
  rfl

variable (V)

/-- Extension of the slot mix to arbitrary tuples of vectors. -/
def matEquiv (g : I.GLQ) : (I → V) ≃ₗ[ℚ] (I → V) where
  __ := act V (mat I g)
  invFun := act V (mat I g.symm)
  left_inv := act_mat_left I g
  right_inv := act_mat_right I g

lemma Box.mem_mix (g : I.GLQ) (x : Submodule ℚ (I → V)) (y : I → V) :
    y ∈ (subspaces V).mix I g x ↔ act V (mat I g.symm) y ∈ x := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [act_mat_left]
  · intro h
    exact ⟨_, h, act_mat_right ..⟩

end mix

end OAI.NumberTheory.BSD.C02.Win
