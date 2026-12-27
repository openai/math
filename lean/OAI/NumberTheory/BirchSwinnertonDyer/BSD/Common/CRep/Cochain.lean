module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Ambient
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Continuous group cochains

Use inhomogeneous cochains, in the usual convention with first face
acted on by the first argument. Defined by transport of alternating
deletion on right-homogeneous cochains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {G : Type} [Group G] {n : ℕ}

/-- Relative steps `gᵢ gᵢ₊₁⁻¹`. -/
def steps (x : Fin (n+1) → G) : Fin n → G :=
  fun i => x i.castSucc * (x i.succ)⁻¹

lemma steps_right (x : Fin (n+1) → G) (h : G) :
    steps (fun i => x i * h) = steps x := by
  ext; simp [steps, mul_assoc]

/-- Walk starting at a given vertex. -/
def walk : {n : ℕ} → G → (Fin n → G) → Fin (n+1) → G
  | 0, g, _ => fun _ => g
  | _+1, g, y => Fin.cons g (walk ((y 0)⁻¹ * g) (Fin.tail y))

@[simp]
lemma walk_head (g : G) (y : Fin n → G) : walk g y 0 = g := by
  cases n <;> simp [walk]

@[simp]
lemma steps_walk (g : G) (y : Fin n → G) : steps (walk g y) = y := by
  induction n generalizing g with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    ext i
    rw [walk]
    cases i using Fin.cases with
    | zero => simp [steps]
    | succ i =>
      simpa [steps, Fin.tail, ← Fin.succ_castSucc] using
        congrFun (ih ((y 0)⁻¹ * g) (Fin.tail y)) i

lemma walk_steps (x : Fin (n+1) → G) : walk (x 0) (steps x) = x := by
  induction n with
  | zero => ext i; fin_cases i; rfl
  | succ n ih =>
    rw [walk, show (steps x 0)⁻¹ * x 0 = Fin.tail x 0 by simp [steps, Fin.tail],
      show Fin.tail (steps x) = steps (Fin.tail x) by rfl, ih, Fin.cons_self_tail]

lemma walk_one_steps (x : Fin (n+1) → G) :
    walk 1 (steps x) = fun i => x i * (x 0)⁻¹ := by
  simpa [steps_right] using walk_steps (fun i => x i * (x 0)⁻¹)

variable {R : Type} [CommRing R] [TopologicalSpace G] [IsTopologicalGroup G]

lemma steps_cont : Continuous (steps (n := n) (G := G)) := by unfold steps; fun_prop

lemma walk_cont : Continuous (fun x : G × (Fin n → G) => walk x.1 x.2) := by
  induction n with
  | zero => simp [walk]; fun_prop
  | succ n ih =>
    refine continuous_pi fun i => ?_
    cases i using Fin.cases
    · simp; fun_prop
    · simp only [walk, Fin.cons_succ]
      have h : Continuous (fun x : G × (Fin (n+1) → G) => ((x.2 0)⁻¹ * x.1, Fin.tail x.2)) := by
        unfold Fin.tail; fun_prop
      exact (continuous_apply _).comp (ih.comp h)

/-- Inhomogeneous continuous cochains. -/
abbrev Cochain (M : CRep R G) (n : ℕ) := C(Fin n → G, M)

variable {M : CRep R G}

local notation "ι" => ContinuousMonoidHom.id G

def homogenize (M : CRep R G) (n : ℕ) :
    M.Cochain n ≃ₗ[R] M.Amb ι n where
  toFun f := ⟨⟨fun x => M.ρ (x 0)⁻¹ (f (steps x)),
      continuous_ρ ((continuous_apply _).inv) (f.continuous.comp steps_cont)⟩, by
    intro x h
    simp [steps_right]⟩
  invFun a := ⟨fun y => a.1 (walk 1 y),
    a.1.continuous.comp (walk_cont.comp (continuous_const.prodMk continuous_id))⟩
  left_inv f := by ext; simp
  right_inv a := by
    ext x
    change M.ρ _ (a.1 _) = _
    rw [walk_one_steps]
    have h := a.equivariance x (x 0)⁻¹
    simp at h
    rw [h]; simp
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp

lemma homogenize_apply (f : M.Cochain n) (x) :
    (M.homogenize n f).1 x = M.ρ (x 0)⁻¹ (f (steps x)) := rfl

lemma dehomogenize_apply (a : M.Amb ι n) (y) :
    (M.homogenize n).symm a y = a.1 (walk 1 y) := rfl

def d (M : CRep R G) (n : ℕ) : M.Cochain n →ₗ[R] M.Cochain (n+1) :=
  (M.homogenize (n+1)).symm.toLinearMap.comp
    ((M.ambD ι n).comp (M.homogenize n).toLinearMap)

lemma homogenize_d (f : M.Cochain n) :
    M.homogenize (n+1) (M.d n f) = M.ambD ι n (M.homogenize n f) :=
  LinearEquiv.apply_symm_apply _ _

lemma d_sq (f : M.Cochain n) : M.d (n+1) (M.d n f) = 0 := by
  apply (M.homogenize _).injective
  rw [homogenize_d, homogenize_d, ambD_sq, map_zero]

/-- Continuous inhomogeneous cochain complex. -/
abbrev cochains (M : CRep R G) : CochainComplex (ModuleCat R) ℤ :=
  Nonneg.complex (fun n => ModuleCat.of R (M.Cochain n)) (fun n =>
    ModuleCat.ofHom (M.d n)) (by intro n; ext f : 2; exact d_sq f)

lemma cochains_d (M : CRep R G) (n : ℕ) :
    M.cochains.d n ↑(n+1) = ModuleCat.ofHom (M.d n) :=
  Nonneg.d ..

/-- Continuous group cohomology. -/
abbrev H (M : CRep R G) (n : ℤ) : ModuleCat R := M.cochains.homology n

lemma d_apply (f : M.Cochain n) (x) :
    M.d n f x = Simplex.δ (fun y => M.ρ (y 0)⁻¹ (f (steps y))) (walk 1 x) := rfl

lemma d_zero (f : M.Cochain 0) (x) :
    M.d 0 f x = M.ρ (x 0) (f Fin.elim0) - f Fin.elim0 := by
  rw [d_apply]
  simp [Simplex.δ, Fin.sum_univ_two, walk, Subsingleton.elim (steps _) Fin.elim0, sub_eq_add_neg]

lemma d_one (f : M.Cochain 1) (x) :
    M.d 1 f x = M.ρ (x 0) (f (fun _ => x 1)) -
      f (fun _ => x 0 * x 1) + f (fun _ => x 0) := by
  rw [d_apply, Simplex.δ, Fin.sum_univ_three]
  have a : walk 1 x 1 = (x 0)⁻¹ := by change ((x 0)⁻¹ * 1) = _; simp
  have b : walk 1 x 2 = (x 1)⁻¹ * (x 0)⁻¹ := by
    change ((x 1)⁻¹ * ((x 0)⁻¹ * 1)) = _
    simp
  have h₀ : steps (walk 1 x ∘ Fin.succ) = fun _ => x 1 := by
    ext i; fin_cases i
    change walk 1 x 1 * (walk 1 x 2)⁻¹ = _
    simp [a, b]
  have h₁ : steps (walk 1 x ∘ (1 : Fin 3).succAbove) = fun _ => x 0 * x 1 := by
    ext i; fin_cases i
    change walk 1 x 0 * (walk 1 x 2)⁻¹ = _
    simp [b]
  have h₂ : steps (walk 1 x ∘ (2 : Fin 3).succAbove) = fun _ => x 0 := by
    ext i; fin_cases i
    change walk 1 x 0 * (walk 1 x 1)⁻¹ = _
    simp [a]
  simp [a, h₀, h₁, h₂, sub_eq_add_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
