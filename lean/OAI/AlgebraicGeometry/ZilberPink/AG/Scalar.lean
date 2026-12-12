module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Line
import OAI.AlgebraicGeometry.ZilberPink.AG.Support

/-!
# Scalar arithmetic

Adapted from `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Affine`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X]

lemma mem_basicOpen_of_valΓ {s : Γ((model X).X, ⊤)} (h : ∀ x, valΓ x s ≠ 0)
    (y : (model X).X) : y ∈ (model X).X.basicOpen s :=
  (preimage_supp_subset_iff .univ (constr_open ((model X).X.basicOpen s).isOpen)).mp
    (fun x _ => (supp_mem_basicOpen s x).mpr (h x)) (mem_univ y)

lemma isUnit_iff_valΓ (s : Γ((model X).X, ⊤)) : IsUnit s ↔ ∀ x, valΓ x s ≠ 0 := by
  refine ⟨fun h x => (h.map (valΓ x)).ne_zero, fun h => ?_⟩
  apply (model X).X.toRingedSpace.isUnit_of_isUnit_germ ⊤ s
  intro x _
  exact ((model X).X.mem_basicOpen_top ..).mp (mem_basicOpen_of_valΓ h x)

lemma isUnit_iff_qvalΓ [QForm X] (s : Γ((qmodel X).X, ⊤)) :
    IsUnit s ↔ ∀ x, qvalΓ x s ≠ 0 := by
  refine ⟨fun h x => (h.map (qvalΓ x)).ne_zero, fun h => ?_⟩
  apply (qmodel X).X.toRingedSpace.isUnit_of_isUnit_germ ⊤ s
  intro x _
  apply ((qmodel X).X.mem_basicOpen_top ..).mp
  have : Surjective (qcart X).hom := MorphismProperty.of_isPullback (qcart X).pb.flip inferInstance
  obtain ⟨x,rfl⟩ := (qcart X).hom.surjective x
  change x ∈ (qcart X).hom ⁻¹ᵁ (qmodel X).X.basicOpen s
  rw [Scheme.Hom.preimage_basicOpen_top]
  exact mem_basicOpen_of_valΓ h x

namespace Morph

variable {f g : X → ℂ}

@[fun_prop] theorem add (hf : Morph f) (hg : Morph g) :
    Morph (fun x => f x + g x) :=
  (morph_valΓ (hf.section + hg.section)).congr fun x => by
    simp only [map_add, valΓ_section]

@[fun_prop] theorem sub (hf : Morph f) (hg : Morph g) :
    Morph (fun x => f x - g x) :=
  (morph_valΓ (hf.section - hg.section)).congr fun x => by
    simp only [map_sub, valΓ_section]

@[fun_prop] theorem mul (hf : Morph f) (hg : Morph g) :
    Morph (fun x => f x * g x) :=
  (morph_valΓ (hf.section * hg.section)).congr fun x => by
    simp only [map_mul, valΓ_section]

@[fun_prop] theorem neg (hf : Morph f) :
    Morph (fun x => -f x) :=
  (morph_valΓ (-hf.section)).congr fun x => by
    simp only [map_neg, valΓ_section]

@[fun_prop] theorem pow (hf : Morph f) (n : ℕ) :
    Morph (fun x => f x ^ n) :=
  (morph_valΓ (hf.section ^ n)).congr fun x => by
    simp only [map_pow, valΓ_section]

@[fun_prop] theorem inv (hf : Morph f) (h : ∀ x, f x ≠ 0) :
    Morph (fun x => (f x)⁻¹) := by
  have hu : IsUnit hf.section := (isUnit_iff_valΓ _).mpr fun x => by rw [valΓ_section]; exact h x
  refine (morph_valΓ ↑(hu.unit⁻¹)).congr fun x => ?_
  apply eq_inv_of_mul_eq_one_right
  nth_rewrite 1 [← hf.valΓ_section x]
  rw [← map_mul, hu.mul_val_inv, map_one]

@[fun_prop] theorem div (hf : Morph f) (hg : Morph g) (h : ∀ x, g x ≠ 0) :
    Morph (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

@[fun_prop] theorem zpow (hf : Morph f) (h : ∀ x, f x ≠ 0) (n : ℤ) :
    Morph (fun x => f x ^ n) := by
  cases n with
  | ofNat n => exact hf.pow n
  | negSucc n => exact (hf.pow (n+1)).inv fun x => pow_ne_zero _ (h x)

@[fun_prop] theorem finset_sum {ι : Type*} {f : ι → X → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Morph (f i)) :
    Morph (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[fun_prop] theorem finset_prod {ι : Type*} {f : ι → X → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Morph (f i)) :
    Morph (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact .mul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[fun_prop] theorem polynomial_eval (hf : Morph f) (p : Polynomial ℂ) :
    Morph (fun x => p.eval (f x)) := by
  induction p using Polynomial.induction_on with
  | C a => simp only [Polynomial.eval_C]; exact .const _
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact .mul (.const _) (hf.pow _)

@[fun_prop] theorem mvPolynomial_eval {ι : Type*} {f : X → ι → ℂ}
    (h : ∀ i, Morph (fun x => f x i)) (p : MvPolynomial ι ℂ) :
    Morph (fun x => MvPolynomial.eval (f x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact .const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (h i)

end Morph

section
variable [QForm X]

namespace QMorph

@[fun_prop] lemma zero : QMorph (fun _ : X => (0 : ℂ)) := const_qbar 0
@[fun_prop] lemma one : QMorph (fun _ : X => (1 : ℂ)) := const_qbar 1

variable {f g : X → ℂ}

@[fun_prop] theorem add (hf : QMorph f) (hg : QMorph g) :
    QMorph (fun x => f x + g x) :=
  (qmorph_qvalΓ (hf.section + hg.section)).congr fun x => by
    simp only [map_add, qvalΓ_section]

@[fun_prop] theorem sub (hf : QMorph f) (hg : QMorph g) :
    QMorph (fun x => f x - g x) :=
  (qmorph_qvalΓ (hf.section - hg.section)).congr fun x => by
    simp only [map_sub, qvalΓ_section]

@[fun_prop] theorem mul (hf : QMorph f) (hg : QMorph g) :
    QMorph (fun x => f x * g x) :=
  (qmorph_qvalΓ (hf.section * hg.section)).congr fun x => by
    simp only [map_mul, qvalΓ_section]

@[fun_prop] theorem neg (hf : QMorph f) :
    QMorph (fun x => -f x) :=
  (qmorph_qvalΓ (-hf.section)).congr fun x => by
    simp only [map_neg, qvalΓ_section]

@[fun_prop] theorem pow (hf : QMorph f) (n : ℕ) :
    QMorph (fun x => f x ^ n) :=
  (qmorph_qvalΓ (hf.section ^ n)).congr fun x => by
    simp only [map_pow, qvalΓ_section]

@[fun_prop] theorem inv (hf : QMorph f) (h : ∀ x, f x ≠ 0) :
    QMorph (fun x => (f x)⁻¹) := by
  have hu : IsUnit hf.section := (isUnit_iff_qvalΓ _).mpr fun x => by rw [qvalΓ_section]; exact h x
  refine (qmorph_qvalΓ ↑(hu.unit⁻¹)).congr fun x => ?_
  apply eq_inv_of_mul_eq_one_right
  nth_rewrite 1 [← hf.qvalΓ_section x]
  rw [← map_mul, hu.mul_val_inv, map_one]

@[fun_prop] theorem div (hf : QMorph f) (hg : QMorph g) (h : ∀ x, g x ≠ 0) :
    QMorph (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

@[fun_prop] theorem zpow (hf : QMorph f) (h : ∀ x, f x ≠ 0) (n : ℤ) :
    QMorph (fun x => f x ^ n) := by
  cases n with
  | ofNat n => exact hf.pow n
  | negSucc n => exact (hf.pow (n+1)).inv fun x => pow_ne_zero _ (h x)

@[fun_prop] theorem finset_sum {ι : Type*} {f : ι → X → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, QMorph (f i)) :
    QMorph (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[fun_prop] theorem finset_prod {ι : Type*} {f : ι → X → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, QMorph (f i)) :
    QMorph (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact .mul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end QMorph
end

variable {ι R : Type*} [CommSemiring R] {f : X → ι → ℂ}

@[fun_prop] lemma Morph.eval₂Hom (h : ∀ i, Morph (fun x => f x i))
    (a : R →+* ℂ) (p : MvPolynomial ι R) :
    Morph (fun x => MvPolynomial.eval₂Hom a (f x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂Hom_C]; exact .const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval₂Hom_X']; exact hp.mul (h i)

@[fun_prop] lemma Morph.aeval [Algebra R ℂ] (h : ∀ i, Morph (fun x => f x i))
    (p : MvPolynomial ι R) : Morph (fun x => MvPolynomial.aeval (f x) p) :=
  Morph.eval₂Hom h _ p

variable [QForm X]

lemma QMorph.eval₂Hom (h : ∀ i, QMorph (fun x => f x i))
    (a : R →+* ℂ) (ha : ∀ r, a r ∈ qbar) (p : MvPolynomial ι R) :
    QMorph (fun x => MvPolynomial.eval₂Hom a (f x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂Hom_C]; exact .const_qbar ⟨_, ha c⟩
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval₂Hom_X']; exact hp.mul (h i)

@[fun_prop] lemma QMorph.aeval (h : ∀ i, QMorph (fun x => f x i))
    (p : MvPolynomial ι qbar) : QMorph (fun x => MvPolynomial.aeval (f x) p) :=
  QMorph.eval₂Hom h (algebraMap qbar ℂ) (fun r => r.2) p

@[fun_prop] lemma QMorph.aeval_int (h : ∀ i, QMorph (fun x => f x i))
    (p : MvPolynomial ι ℤ) : QMorph (fun x => MvPolynomial.aeval (f x) p) :=
  QMorph.eval₂Hom h (algebraMap ℤ ℂ) (fun r => qbar.intCast_mem r) p

end OAI.AlgebraicGeometry.ZilberPink.AG
