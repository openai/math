module

public import OAI.Algebra.Langlands.Resultant.Forms
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Clearing a homogeneous perfect-test law by Frobenius powers
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open Filter MvPolynomial

variable {k ι A : Type} [Field k] [Infinite k] [CommRing A] [Algebra k A]

variable [Finite ι]

omit [Infinite k] [Algebra k A] in
private lemma extract (q : ℕ) (φ : A →+* k) (x : ι → k) (F : MvPolynomial ι A) :
    ∃ g : Polynomial k, (∀ t, g.eval t = eval₂Hom φ (t • x) F) ∧
      g.coeff q = run (fun e : Deg ι q => φ (F.coeff e.val)) x := by
  classical
  induction F using induction_on' with
  | monomial d a =>
    refine ⟨Polynomial.monomial d.degree (eval₂Hom φ x (monomial d a)), fun t => ?_, ?_⟩
    · simp [Polynomial.eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
      ring
    · simp [Polynomial.coeff_monomial, run, form, eval_monomial, coeff_monomial]
      split
      next hd =>
        rw [Finset.sum_eq_single (⟨d,hd⟩ : Deg ι q)]
        · simp
        · intro b _ hb
          have h : d ≠ b.val := fun e => hb (Subtype.ext e.symm)
          simp [h]
        · simp
      next hd =>
        have h (b : Deg ι q) : d ≠ b.val := fun e => hd (e ▸ b.2)
        simp [h]
  | add a b hx hy =>
    obtain ⟨g,hg,h⟩ := hx
    obtain ⟨g',hg',h'⟩ := hy
    refine ⟨g+g', fun t => by rw [Polynomial.eval_add,hg,hg',map_add], ?_⟩
    rw [Polynomial.coeff_add,h,h', ← run_add]
    simp
    rfl

variable (p : ℕ) [Fact p.Prime]

lemma pow_desc {R : Type} [CommRing R] [CharP R p]
    (y : PerfectClosure R p) : ∀ᶠ n : ℕ in atTop, ∃ F, PerfectClosure.of R p F = y ^ (p^n) := by
  obtain ⟨⟨m,x⟩,rfl⟩ := PerfectClosure.mk_surjective _ _ y
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨x ^ (p ^ d), ?_⟩
  rw [map_pow, pow_add, pow_mul, ← PerfectClosure.iterate_frobenius_mk _ _ m, iterate_frobenius]

variable [CharP k p] [PerfectRing k p]

theorem clear (f : (A →ₐ[k] k) → (ι → k) → k)
    (hom : ∀ φ t x, f φ (t • x) = t * f φ x)
    (test : ∀ {B : Type} [CommRing B] [Algebra k B] [PerfectRing B p]
      (φ : A →ₐ[k] B) (x : ι → B),
      ∃ y : B, ∀ ψ : B →ₐ[k] k, ψ y = f (ψ.comp φ) (ψ ∘ x)) :
    ∀ᶠ n : ℕ in atTop, ∃ a : Deg ι (p^n) → A, ∀ (φ : A →ₐ[k] k) x,
      run (φ ∘ a) x = f φ x ^ (p^n) := by
  rcases subsingleton_or_nontrivial A with h|h
  · refine Eventually.of_forall fun _ => ⟨0,fun φ => ?_⟩
    exact (zero_ne_one (α := k) (by rw [← map_zero φ, ← map_one φ,
      Subsingleton.elim (0:A) 1])).elim

  let R := MvPolynomial ι A
  have : CharP R p := ⟨fun n => by
    rw [← map_natCast (algebraMap k R), (map_eq_zero _), CharP.cast_eq_zero_iff k p]⟩
  let c := PerfectClosure.of R p
  let s := c.comp C
  let := (s.comp (algebraMap k A)).toAlgebra
  let j : A →ₐ[k] PerfectClosure R p := { s with commutes' := fun _ => rfl }
  obtain ⟨y,hy⟩ := test j (c ∘ X)
  filter_upwards [pow_desc p y] with n hn
  obtain ⟨F,hF⟩ := hn
  refine ⟨fun e => F.coeff e.val, fun φ x => ?_⟩
  have eval (x) : eval₂Hom φ.toRingHom x F = f φ x ^ (p^n) := by
    let v := eval₂Hom φ.toRingHom x
    let e := PerfectClosure.lift R p k v
    have ev t : e (c t) = v t := rfl
    have ej t : e (j t) = φ t := (ev (C t)).trans (eval₂Hom_C _ _ _)
    let ψ : PerfectClosure R p →ₐ[k] k := { e with
      commutes' := fun t => (ej _).trans (φ.commutes t) }
    have ex : ψ ∘ (c ∘ X) = x := funext fun i =>
      (ev (X i)).trans (by simp [v])
    rw [← ev F, hF, map_pow]
    change ψ y ^ _ = _
    rw [hy, ex, show ψ.comp j = φ by exact AlgHom.ext ej]

  obtain ⟨g,hg,eq⟩ := extract (p^n) φ.toRingHom x F
  refine eq.symm.trans ?_
  have hx : g = Polynomial.monomial (p^n) (f φ x ^ (p^n)) :=
    Polynomial.funext fun t => by rw [hg,eval,hom,mul_pow,Polynomial.eval_monomial,mul_comm]
  rw [hx,Polynomial.coeff_monomial,ite_eq_left rfl]

end OAI.Algebra.Langlands.Resultant
