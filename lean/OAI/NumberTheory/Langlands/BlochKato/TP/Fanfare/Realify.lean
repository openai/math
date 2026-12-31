module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PreludePack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bright

/-!
# One mode

Realified compact coefficient of one mode, with incidence to a packed rotor.
Only the X-side of this single mode is needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare

open Matrix Module

def reIm : Basis (Fin 2) ℝ (Unit → ℂ) :=
  Complex.basisOneI.map (LinearEquiv.funUnique Unit ℝ ℂ).symm

variable {K D I S : Type} [Group K] [TopologicalSpace K] (p : ℕ) [Fact p.Prime]
  [Fintype D] [DecidableEq D]

section
variable (U : K → Matrix D D ℂ)

def realify : Rotor K p (D × Fin 2) where
  X z := Real.exp (1/2 * z.1.toAdd) • Pack.mat reIm (fun _ => U z.2)
  P _ := 1
  rate := 1/2

omit [Group K] [TopologicalSpace K] [Fintype D] in
theorem realify_U (k : K) : (realify p U).U k = Pack.mat reIm (fun _ => U k) := by
  simp [Rotor.U, realify]

variable {U}

theorem sound (h : Lit U) : (realify p U).Sound where
  X_continuous := (continuous_const.mul continuous_fst).rexp.smul
    ((Pack.mat reIm).continuous_of_finiteDimensional.comp
      (continuous_pi fun _ => h.continuous.comp continuous_snd))
  X_one := by
    change (realify p U).U 1 = _
    rw [realify_U, h.one]
    exact Pack.mat_one reIm
  X_mul z w := by
    dsimp [realify]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Pack.mat_mul,
      mul_add, Real.exp_add, h.mul]
    rfl
  X_time z := by rw [realify_U]; rfl
  P_continuous := continuous_const
  P_one := rfl
  P_mul _ _ := (mul_one _).symm

end

def vec : (D → ℂ) ≃ₗ[ℝ] (D × Fin 2 → ℝ) :=
  (LinearEquiv.funUnique _ _ _).symm ≪≫ₗ Pack.vec reIm

variable [Fintype I] [DecidableEq I] [DecidableEq S]
  (a : Basis I ℝ (S → ℂ))

def ins (s : S) : Matrix (D × I) (D × Fin 2) ℝ :=
  LinearMap.toMatrix' ((Pack.vec a).toLinearMap ∘ₗ LinearMap.single ℝ _ s ∘ₗ
    vec.symm.toLinearMap)

def test (s : S) : Matrix (D × Fin 2) (D × I) ℝ :=
  LinearMap.toMatrix' (vec.toLinearMap ∘ₗ LinearMap.proj s ∘ₗ (Pack.vec a).symm.toLinearMap)

theorem split (s t : S) :
    test (D := D) a s * ins (D := D) a t = if s = t then 1 else 0 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec]
  generalize (Pi.single i 1 : D × Fin 2 → ℝ) = v
  by_cases h : s = t <;>
    simp [test, ins, LinearMap.toMatrix'_mulVec, h]

private theorem ins_mat (s : S) (A : S → Matrix D D ℂ) :
    Pack.mat a A * ins (D := D) a s = ins (D := D) a s * Pack.mat reIm (fun _ => A s) := by
  refine ext_of_mulVec_single fun i => ?_
  obtain ⟨v,hv⟩ := vec.surjective (Pi.single i 1)
  have h : Pack.mat reIm (fun _ => A s) *ᵥ vec v = vec (A s *ᵥ v) :=
    Pack.mulVec reIm _ (fun _ => v)
  rw [← hv, ← mulVec_mulVec, ← mulVec_mulVec, h]
  simp [ins, LinearMap.toMatrix'_mulVec, Pack.mulVec]
  funext t
  by_cases ht : t = s <;> simp [ht]

variable {p a} {R : Rotor K p (D × I)} {U : S → K → Matrix D D ℂ}

theorem weave (s : S)
    (hx : ∀ k, R.U k = Pack.mat a (fun t => U t k))
    (hs : R.Sound) (hr : R.rate = 1/2) (z : TimeGroup K) :
    R.X z * ins (D := D) a s = ins (D := D) a s * (realify p (U s)).X z := by
  rw [hs.X_time, hr, hx, Matrix.smul_mul, ins_mat, ← Matrix.mul_smul]
  rfl

theorem lesser (s : S)
    (hx : ∀ k, R.U k = Pack.mat a (fun t => U t k))
    {q} (hl : R.Lesser q) : (realify p (U s)).Lesser q := by
  have h k : test (D := D) a s * (R.U k * ins (D := D) a s) = (realify p (U s)).U k := by
    rw [hx, ins_mat, ← Matrix.mul_assoc, split, ite_eq_left rfl, Matrix.one_mul, realify_U]
  intro g g' e
  rw [← h, hl g g' e, h]

end OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare
