module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Profiles

/-!
# Diagonal shifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open H.Row Mat
open scoped Classical

variable {A : Slot}

def diagOp (f : ∀ i, A i → ℂ) : Op A A := fun i => Matrix.diagonal (f i)

@[simp] theorem diagOp_apply (f : ∀ i, A i → ℂ) (i) : diagOp f i = Matrix.diagonal (f i) := rfl

@[simp] theorem diagOp_one : diagOp (A:=A) 1 = 1 := by funext; simp
@[simp] theorem diagOp_zero : diagOp (A:=A) 0 = 0 := by funext; simp

variable (f g : ∀ i, A i → ℂ)

theorem diagOp_add : diagOp (f + g) = diagOp f + diagOp g := by
  funext i; exact (Matrix.diagonal_add (f i) (g i)).symm

theorem diagOp_smul (c : ℕ → ℂ) :
    diagOp (A:=A) (fun i => c i • f i) = c • diagOp f := by
  funext; simp [Matrix.diagonal_smul]

theorem diagOp_mul : diagOp (f * g) = diagOp f ◆ diagOp g := by
  funext i; exact (Matrix.diagonal_mul_diagonal ..).symm

theorem adj_diagOp : (diagOp f).adj = diagOp (star f) := by
  funext i; exact Matrix.diagonal_conjTranspose _

namespace Place

open Filter

variable (p : Place)

theorem Cost.diag {p : Place} {f : ∀ i, A i → ℂ} {s : ℝ}
    (h : ∀ t : ℝ, s < t → ∀ᶠ i in p.u, ∀ a, ‖f i a‖ ≤ p.budget t i) :
    p.Cost (diagOp f) s :=
  fun _ ht => (h _ ht).mono fun _ hi =>
    (Matrix.opNorm_diagonal_le _ (p.budget_pos _ _).le).mpr hi

theorem Cost.diag_one {p : Place} {f : ∀ i, A i → ℂ}
    (h : ∀ᶠ i in p.u, ∀ a, ‖f i a‖ ≤ 1) :
    p.Cost (diagOp f) 0 :=
  diag fun _ ht => h.mono fun i hi a =>
    (hi a).trans (by rw [← p.budget_zero i]; exact p.budget_mono ht.le i)

/-- Diagonal fees. -/
def charge (s : Profile A) : ∀ i, A i → ℂ := fun i a => p.coin (s i a) i

@[simp] theorem charge_apply (s : Profile A) (i a) : p.charge s i a = p.coin (s i a) i := rfl

@[simp] theorem charge_zero : p.charge (A:=A) 0 = 1 := by ext; simp

theorem charge_add (s t : Profile A) : p.charge (s+t) = p.charge s * p.charge t := by
  ext; simp [coin_add]

/-- Positive diagonal climb by a profile. -/
@[simps] def climb (s : Profile A) : BasisChange A A where
  mat := diagOp (p.charge s)
  inv := diagOp (p.charge (-s))
  mi := by rw [← diagOp_mul, ← charge_add]; simp
  im := by rw [← diagOp_mul, ← charge_add]; simp

theorem climb_add (s t : Profile A) :
    p.climb (s+t) = (p.climb s).mul (p.climb t) := by
  apply BasisChange.ext; simp [charge_add, diagOp_mul]

@[simp] theorem climb_zero : p.climb (A:=A) 0 = .refl A := by
  apply BasisChange.ext; simp

theorem climb_neg (s : Profile A) : p.climb (-s) = (p.climb s).symm := BasisChange.ext rfl

@[simp] theorem climb_flat (a : ℝ) : p.climb (.flat a) = p.lift A a := by
  apply BasisChange.ext
  ext i j k : 3
  by_cases h : j = k
  · subst k; simp
  · simp [h]

theorem jac_climb (s : Profile A) (i) : p.jac (p.climb s).mat i = ∑ a, s i a := by
  have h (m : Matrix (A i) (A i) ℂ) : m.rdet = ‖m.det‖ := by
    simp [Matrix.rdet, Matrix.det_mul, ← sq]
  simp only [jac, h, climb_mat, diagOp_apply, Matrix.det_diagonal, norm_prod,
    charge_apply, norm_coin]
  rw [Real.log_prod (by intros; exact (p.budget_pos ..).ne'), Finset.mul_sum]
  simp [budget, mul_div_cancel₀ _ (p.pos i).ne']

theorem tally_jac_climb [Live A] (s : Profile A) :
    p.tally A.own (p.jac (p.climb s).mat) = p.ζ s.avg := by
  rw [tally_def]
  congr 1
  funext
  simp [-climb_mat, jac_climb, Profile.avg]

theorem jac_lift (s : ℝ) : p.jac (p.lift A s).mat = (fun i => A.dim i * s) := by
  funext
  rw [← climb_flat, jac_climb]; simp [Shape.dim, Shape.card]

theorem Cost.climb {p : Place} {s : Profile A} {c}
    (h : ∀ᶠ i in p.u, ∀ a, s i a ≤ c) :
    p.Cost (p.climb s).mat c :=
  diag fun _ ht => h.mono fun i hi a => by
    simpa using p.budget_mono ((hi a).trans ht.le) i

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
