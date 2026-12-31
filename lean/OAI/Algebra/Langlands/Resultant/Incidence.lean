module

public import OAI.Algebra.Langlands.Resultant.Forms

/-!
# Generic point of the resultant hypersurface
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant

open MvPolynomial
variable {ι : Type} [Finite ι] {q : ℕ}
variable {k : Type} [Field k]

private def param {R : Type} [CommRing R] (x : ι → R)
    (w : Deg ι q → R) (a : Idx ι q → R) : Idx ι q → R := fun (i,e) =>
  run w x * a (i,e) - run (row a i) x * w e

private lemma param_root {R : Type} [CommRing R] (x : ι → R)
    (w : Deg ι q → R) (a : Idx ι q → R) : Root (param x w a) x := fun i => by
  change run (run w x • row a i - run (row a i) x • w) x = 0
  rw [run_sub, run_smul, run_smul, mul_comm, sub_self]

private lemma map_param {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (w : Deg ι q → R) (a : Idx ι q → R) :
    f ∘ param x w a = param (f ∘ x) (f ∘ w) (f ∘ a) := by
  ext ⟨i,e⟩
  simp only [Function.comp_apply, param, map_sub, map_mul, map_run]
  rfl

private lemma param_surj {a : Idx ι q → k} (ha : Bad a) :
    ∃ x w, param x w a = a := by
  classical
  obtain ⟨x,hx,h⟩ := ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  refine ⟨x, Pi.single (eye q j) (x j ^ q)⁻¹, ?_⟩
  ext ⟨i,e⟩
  simp [param, run_single, h i, inv_mul_cancel₀ (pow_ne_zero _ hj)]

theorem generic_bad (ι : Type) [Finite ι] [Nonempty ι] (q : ℕ) (k : Type) [Field k] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R)
      (a : Idx ι q → R), Bad a ∧
        ∀ b : Idx ι q → k, Bad b → ∃ f : R →ₐ[k] k, f ∘ a = b := by
  let R := MvPolynomial (ι ⊕ Deg ι q ⊕ Idx ι q) k
  let x : ι → R := X ∘ Sum.inl
  let w : Deg ι q → R := X ∘ Sum.inr ∘ Sum.inl
  let a : Idx ι q → R := X ∘ Sum.inr ∘ Sum.inr
  refine ⟨R, inferInstance, inferInstance, inferInstance, param x w a,
    ⟨x, Function.ne_iff.mpr ⟨Classical.ofNonempty, X_ne_zero _⟩, param_root _ _ _⟩, ?_⟩
  intro b hb
  obtain ⟨y,u,hu⟩ := param_surj hb
  let f : R →ₐ[k] k := aeval (Sum.elim y (Sum.elim u b))
  refine ⟨f, (map_param f.toRingHom ..).trans (Eq.trans ?_ hu)⟩
  congr 1 <;> ext i <;> simp [x,w,a,f,R]

end OAI.Algebra.Langlands.Resultant
