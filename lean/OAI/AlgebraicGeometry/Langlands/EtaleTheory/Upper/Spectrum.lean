module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.Linear
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.RootsExact
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Spectral API

Read eigenvalues in the complex numbers via a field embedding.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open NumberTheory.Langlands Extensions

open Module Function

set_option autoImplicit false

variable {k : Type} [Field k] (ι : k →+* ℂ)
  {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

open Classical in
/-- Eigenvalues with multiplicities (for finite-dimensional spaces;
defined as ∅ otherwise, so use with a finite-dimensionality proof). -/
def spectrum (f : End k U) : Multiset ℂ :=
  if _ : FiniteDimensional k U then (f.charpoly.map ι).roots else 0

variable [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]

lemma spectrum_def (f : End k U) : spectrum ι f = (f.charpoly.map ι).roots := by
  rw [spectrum, dite_eq_left]

lemma spectrum_powerSum (f : End k U) (n : ℕ) :
    (spectrum ι f).powerSum n = ι (LinearMap.trace k U (f^n)) := by
  let := ι.toAlgebra
  change (spectrum (algebraMap k ℂ) f).powerSum n = (algebraMap k ℂ) _
  rw [spectrum_def, ← LinearMap.charpoly_baseChange, Multiset.powerSum,
    ← LinearMap.trace_baseChange, LinearMap.baseChange_pow,
    ← LinearMap.roots_charpoly_pow _ (IsAlgClosed.splits _),
    ← End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]

lemma spectrum_sum (f : End k U) :
    (spectrum ι f).sum = ι (LinearMap.trace k U f) := by
  simpa [Multiset.powerSum_one] using spectrum_powerSum ι f 1

lemma spectrum_card (f : End k U) :
    (spectrum ι f).card = finrank k U := by
  have e := spectrum_powerSum ι f 0
  rw [Multiset.powerSum_zero, pow_zero, Module.End.one_eq_id, LinearMap.trace_id,
    map_natCast] at e
  exact_mod_cast e

lemma spectrum_pow (f : End k U) (m : ℕ) :
    spectrum ι (f^m) = (spectrum ι f).map (· ^ m) := by
  apply Multiset.eq_of_all_powerSum_eq
  intro n
  rw [Multiset.powerSum_map_pow, spectrum_powerSum, spectrum_powerSum, pow_mul]

lemma spectrum_tensor (f : End k U) (g : End k V) :
    spectrum ι (TensorProduct.map f g) = (spectrum ι f).tensor (spectrum ι g) := by
  apply Multiset.eq_of_all_powerSum_eq
  intro n
  rw [Multiset.powerSum_tensor, spectrum_powerSum, spectrum_powerSum, spectrum_powerSum,
    TensorProduct.map_pow, LinearMap.trace_tensorProduct', map_mul]


lemma spectrum_eq_zero (f : End k U) : spectrum ι f = 0 ↔ Subsingleton U := by
  rw [← Multiset.card_eq_zero, spectrum_card, finrank_zero_iff]

lemma spectrum_ne_zero {f : End k U} (hf : Bijective f) {a}
    (ha : a ∈ spectrum ι f) : a ≠ 0 := by
  rintro rfl
  have hm := f.charpoly_monic
  rw [spectrum_def, Polynomial.mem_roots (hm.map ι).ne_zero, Polynomial.IsRoot.def,
    ← ι.map_zero, Polynomial.eval_map_apply, ι.injective.eq_iff] at ha
  rw [← Polynomial.coeff_zero_eq_eval_zero] at ha
  exact (f.isUnit_det ((Module.End.isUnit_iff _).mpr hf)).ne_zero (by
    rw [LinearMap.det_eq_sign_charpoly_coeff, ha, mul_zero])

lemma spectrum_one :
    spectrum ι (1 : End k U) = Multiset.replicate (finrank k U) 1 := by
  rw [← pow_zero (1 : End k U), spectrum_pow, ← spectrum_card ι (1 : End k U)]
  simp

lemma spectrum_smul (f : End k U) (c : k) :
    spectrum ι (c • f) = (spectrum ι f).map (ι c * ·) := by
  apply Multiset.eq_of_all_powerSum_eq
  intro n
  rw [Multiset.powerSum_map_mul, spectrum_powerSum, spectrum_powerSum, smul_pow,
    map_smul, smul_eq_mul, map_mul, map_pow]

lemma spectrum_congr {f : End k U} {g : End k V} (e : U ≃ₗ[k] V)
    (he : ∀ x, e (f x) = g (e x)) : spectrum ι f = spectrum ι g := by
  have : e.conj f = g := by
    ext
    simp [LinearEquiv.conj_apply, he]
  rw [spectrum_def, spectrum_def, ← this, LinearEquiv.charpoly_conj]

lemma spectrum_shortExact {f : End k U} {g : End k V} {h : End k W}
    (i : U →ₗ[k] V) (p : V →ₗ[k] W)
    (hi : Injective i) (hp : Surjective p) (e : Exact i p)
    (l : ∀ x, i (f x) = g (i x)) (r : ∀ y, p (g y) = h (p y)) :
    spectrum ι g = spectrum ι f + spectrum ι h := by
  rw [spectrum_def, spectrum_def, spectrum_def, LinearMap.charpoly_of_exact _ _ _ i p hi hp e l r,
    Polynomial.map_mul, Polynomial.roots_mul]
  exact ((f.charpoly_monic.map ι).mul (h.charpoly_monic.map ι)).ne_zero

private lemma spectrum_quot {f : End k U} {g : End k V}
    (p : U →ₗ[k] V) (hp : Surjective p) (h : ∀ x, p (f x) = g (p x)) :
    ∃ kf : End k (LinearMap.ker p), (∀ x, (kf x).val = f x.val) ∧
      spectrum ι f = spectrum ι kf + spectrum ι g := by
  have hf : ∀ x ∈ LinearMap.ker p, f x ∈ LinearMap.ker p := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [h, hx, map_zero]
  refine ⟨f.restrict hf, fun _ => rfl, spectrum_shortExact ι (LinearMap.ker p).subtype p
    (Submodule.injective_subtype _) hp ?_ (fun _ => rfl) h⟩
  exact LinearMap.exact_subtype_ker_map p


lemma spectrum_le_of_surj {f : End k U} {g : End k V}
    (p : U →ₗ[k] V) (hp : Surjective p) (h : ∀ x, p (f x) = g (p x)) :
    spectrum ι g ≤ spectrum ι f := by
  obtain ⟨_, -, e⟩ := spectrum_quot ι p hp h
  rw [e]
  exact le_add_self

lemma spectrum_le_of_inj {f : End k U} {g : End k V}
    (i : U →ₗ[k] V) (hi : Injective i) (h : ∀ x, i (f x) = g (i x)) :
    spectrum ι f ≤ spectrum ι g := by
  let R := LinearMap.range i
  have hg : R ≤ R.comap g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, h x⟩
  rw [spectrum_shortExact ι (h := R.mapQ R g hg) i R.mkQ hi (R.mkQ_surjective)
    (LinearMap.exact_map_mkQ_range i) h (fun _ => rfl)]
  exact le_self_add

lemma spectrum_exact {f : End k U} {g : End k V} {h : End k W}
    (i : U →ₗ[k] V) (p : V →ₗ[k] W) (e : Exact i p)
    (l : ∀ x, i (f x) = g (i x)) (r : ∀ y, p (g y) = h (p y)) :
    spectrum ι g ≤ spectrum ι f + spectrum ι h := by
  let R := LinearMap.range p
  let a : End k R := h.restrict (by rintro _ ⟨y, rfl⟩; exact ⟨_, r y⟩)
  let b := p.rangeRestrict
  obtain ⟨kf, hk, E⟩ := spectrum_quot ι (f := g) (g := a) b (LinearMap.surjective_rangeRestrict p)
    (fun y => Subtype.ext (r y))
  rw [E]
  apply add_le_add
  · have step (x) : x ∈ LinearMap.ker b ↔ x ∈ Set.range i :=
      (show x ∈ LinearMap.ker b ↔ p x = 0 from Subtype.ext_iff).trans (e x)
    apply spectrum_le_of_surj ι (i.codRestrict _ (fun x => (step _).mpr ⟨_, rfl⟩))
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (step x).mp hx
      exact ⟨y, rfl⟩
    · intro x
      apply Subtype.ext
      rw [hk]
      exact l x
  · exact spectrum_le_of_inj ι R.subtype (Submodule.injective_subtype _) (fun _ => rfl)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
