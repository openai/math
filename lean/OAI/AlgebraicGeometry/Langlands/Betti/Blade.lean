module

public import OAI.AlgebraicGeometry.Langlands.Betti.Plot
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
Model fibers. `Blade n` is the exterior algebra on complex-valued real
covectors of `V n`, with its wedge product. Kept ungraded for simpler
algebra; we will track graded pieces as subspaces.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti


/-- Complex-valued real covectors in standard coordinates. -/
abbrev Cot (n : ℕ) := V n →L[ℝ] ℂ

def Blade (n : ℕ) := ExteriorAlgebra ℂ (Cot n)

namespace Blade
variable {l m n : ℕ}

instance : Ring (Blade n) := inferInstanceAs (Ring (ExteriorAlgebra ℂ (Cot n)))
instance : Algebra ℂ (Blade n) := inferInstanceAs (Algebra ℂ (ExteriorAlgebra ℂ (Cot n)))

/-- Inclusion of degree-one. -/
def cov : Cot n →ₗ[ℂ] Blade n := ExteriorAlgebra.ι ℂ

lemma cov_sq (f : Cot n) : cov f * cov f = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma cov_swap (f g : Cot n) : cov f * cov g = -(cov g * cov f) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Induction, adding terms and prepending covectors. -/
@[elab_as_elim]
lemma induction {P : Blade n → Prop} (one : P 1)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : ℂ) a, P a → P (r • a))
    (cov : ∀ f a, P a → P (cov f * a)) (a : Blade n) : P a := by
  suffices h : ∀ b, P b → P (a * b) by simpa using h 1 one
  refine ExteriorAlgebra.induction
    (C := fun a : Blade n => ∀ b, P b → P (a * b)) ?_ cov ?_ ?_ a
  · intro r b hb
    change P ((algebraMap ℂ (Blade n) r) * b)
    rw [← Algebra.smul_def]
    exact smul _ _ hb
  · rintro (x : Blade n) (y : Blade n) hx hy b hb
    change P (x * y * b)
    rw [mul_assoc]
    exact hx _ (hy _ hb)
  · rintro (x : Blade n) (y : Blade n) hx hy b hb
    change P ((x + y) * b)
    rw [add_mul]
    exact add _ _ (hx _ hb) (hy _ hb)

/-- Pullback along general covector map. -/
def along (F : Cot n →ₗ[ℂ] Cot m) : Blade n →ₐ[ℂ] Blade m :=
  ExteriorAlgebra.map F

lemma along_cov (F : Cot n →ₗ[ℂ] Cot m) (f) :
    along F (cov f) = cov (F f) :=
  ExteriorAlgebra.map_apply_ι _ _

def pull (L : V m →L[ℝ] V n) : Blade n →ₐ[ℂ] Blade m :=
  along { toFun := fun f => f.comp L
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }

lemma pull_cov (L : V m →L[ℝ] V n) (f) :
    pull L (cov f) = cov (f.comp L) :=
  along_cov _ _

lemma pull_comp (L : V m →L[ℝ] V n) (K : V l →L[ℝ] V m)
    (a : Blade n) :
    pull (L.comp K) a = pull K (pull L a) := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | cov _ _ h => simp only [map_mul, pull_cov, h]; rfl

lemma pull_id (a : Blade n) :
    pull (ContinuousLinearMap.id ℝ (V n)) a = a := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | cov _ _ h => simp only [map_mul, pull_cov, h]; rfl

/-- Parity involution. -/
def flip : Blade n →ₐ[ℂ] Blade n :=
  along (-LinearMap.id)

lemma flip_cov (f : Cot n) :
    flip (cov f) = -cov f :=
  (along_cov ..).trans (map_neg ..)

lemma flip_flip (a : Blade n) : flip (flip a) = a := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | cov _ _ h => simp only [map_mul, flip_cov, h, map_neg, neg_neg]

lemma cov_mul (f : Cot n) (a : Blade n) :
    cov f * a = flip a * cov f := by
  induction a using induction with
  | one => simp
  | add _ _ h g => rw [mul_add, map_add, add_mul, h, g]
  | smul _ _ h => rw [map_smul, mul_smul_comm, smul_mul_assoc, h]
  | cov _ _ h =>
    rw [← mul_assoc, cov_swap, neg_mul, mul_assoc, h,
      map_mul, flip_cov, mul_assoc, neg_mul]

lemma along_flip (F : Cot n →ₗ[ℂ] Cot m) (a : Blade n) :
    along F (flip a) = flip (along F a) := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [map_smul, h]
  | cov _ _ h => simp only [map_mul, flip_cov, h, map_neg, along_cov]

lemma pull_flip (L : V m →L[ℝ] V n) (a : Blade n) :
    pull L (flip a) = flip (pull L a) := along_flip ..

open scoped ComplexConjugate

private lemma antilift {A : Type} [Ring A] [Algebra ℂ A] (F : Cot n → A)
    (hadd : ∀ x y, F (x+y) = F x + F y)
    (hsmul : ∀ (r : ℂ) x, F (r • x) = conj r • F x)
    (hsq : ∀ x, F x * F x = 0) :
    ∃ c : Blade n →+* A, (∀ f, c (cov f) = F f) ∧
      ∀ (r : ℂ) a, c (r • a) = conj r • c a := by
  let : Algebra ℂ A := Algebra.compHom A (starRingEnd ℂ)
  let G : Cot n →ₗ[ℂ] A := ⟨⟨F, hadd⟩, hsmul⟩
  let c : Blade n →ₐ[ℂ] A := ExteriorAlgebra.lift ℂ ⟨G, hsq⟩
  exact ⟨c.toRingHom, fun f => ExteriorAlgebra.lift_ι_apply ℂ G hsq f,
    fun r a => map_smul c r a⟩

lemma cc_exists (n : ℕ) :
    ∃ c : Blade n →+* Blade n,
      (∀ f, c (cov f) = cov (Complex.conjCLE.toContinuousLinearMap.comp f)) ∧
      ∀ (r : ℂ) a, c (r • a) = conj r • c a := by
  apply antilift (fun f => cov (Complex.conjCLE.toContinuousLinearMap.comp f))
  · intro f g
    rw [← map_add]
    congr 1
    ext z : 1
    exact map_add (starRingEnd ℂ) (f z) (g z)
  · intro r f
    rw [← map_smul]
    congr 1
    ext z : 1
    exact map_mul (starRingEnd ℂ) r (f z)
  · exact fun _ => cov_sq _

/-- Real structure, conjugating covectors and coefficients. -/
def cc : Blade n →+* Blade n := (cc_exists n).choose

lemma cc_cov (f : Cot n) : cc (cov f) =
    cov (Complex.conjCLE.toContinuousLinearMap.comp f) :=
  (cc_exists n).choose_spec.1 _

lemma cc_smul (r : ℂ) (a : Blade n) :
    cc (r • a) = conj r • cc a :=
  (cc_exists n).choose_spec.2 ..

lemma cc_cc (a : Blade n) : cc (cc a) = a := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp [cc_smul, h]
  | cov f a h =>
    simp only [map_mul, cc_cov, h]
    congr 2
    ext z : 1
    exact star_star _

lemma pull_cc (L : V m →L[ℝ] V n) (a : Blade n) :
    pull L (cc a) = cc (pull L a) := by
  induction a using induction with
  | one => simp
  | add _ _ h g => simp only [map_add, h, g]
  | smul _ _ h => simp only [cc_smul, map_smul, h]
  | cov _ _ h => simp only [map_mul, cc_cov, pull_cov, h]; rfl

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
