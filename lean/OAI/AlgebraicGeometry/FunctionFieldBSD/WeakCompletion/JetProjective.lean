module

public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic


public section


namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Function MvPolynomial

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]


private lemma polynomial_projective (σ : Type u) (n : ℕ) :
    Module.Projective R (MvPolynomial σ R ⧸ (idealOfVars σ R ^ n)) := by
  let e := (basisMonomials σ R).repr
  have apply (d) (f) : e f d = f.coeff d := rfl
  let I := (idealOfVars σ R ^ n).restrictScalars R
  let F : Module.End R ((σ →₀ ℕ) →₀ R) :=
    { Finsupp.filterAddHom (fun d ↦ d.degree < n) with map_smul' := fun _ _ => Finsupp.filter_smul }
  let T := e.symm.toLinearMap ∘ₗ F ∘ₗ e.toLinearMap
  have coeff_t (d f) : (T f).coeff d = if d.degree < n then f.coeff d else 0 := by
    rw [← apply,← apply]
    change e (e.symm (F _)) _ = _
    rw [e.apply_symm_apply]
    exact Finsupp.filter_apply ..
  have ker : I ≤ T.ker := by
    intro f hf
    rw [LinearMap.mem_ker]
    ext d
    rw [coeff_t]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split
    · exact (mem_pow_idealOfVars_iff' ..).mp hf d ‹_›
    · rfl
  apply Module.Projective.of_split (I.liftQ T ker) I.mkQ
  apply LinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := I.mkQ_surjective x
  apply (Submodule.Quotient.eq I).mpr
  change T f - f ∈ _
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro d hd
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_t, ite_eq_left hd, sub_self]

-- Adapted as noted above.
lemma jet_projective [Algebra.FormallySmooth R A] (ε : A →ₐ[R] R) (n : ℕ) :
    Module.Projective R (A ⧸ (RingHom.ker ε ^ n)) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero, Ideal.one_eq_top]
    infer_instance
  let m := RingHom.ker ε
  let I := idealOfVars A R
  let q := aeval (R := R) (fun x => x - algebraMap R A (ε x))
  have sur : Surjective q := fun x => ⟨X x + algebraMap R _ (ε x), by simp [q]⟩

  have ic : m.comap q = I := by
    apply le_antisymm
    · have e : Ideal.Quotient.mkₐ R I = (Algebra.ofId R _).comp (ε.comp q) := by
        refine algHom_ext fun x => ?_
        simp [q, I]
      intro f hf
      have : ε (q f) = 0 := hf
      exact Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mkₐ R I f = 0 by
        rw [e, AlgHom.comp_apply, AlgHom.comp_apply, this, map_zero])
    · apply Ideal.span_le.mpr
      rintro _ ⟨x, rfl⟩
      change ε (q (X x)) = 0
      simp [q]
  let i := Ideal.Quotient.mkₐ R (I ^ n)
  let j := Ideal.Quotient.mkₐ R (m ^ n)
  have le : I ^ n ≤ (m ^ n).comap q := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr ic.ge) _
  let k := Ideal.quotientMapₐ _ q le
  have ki (x) : k (i x) = j (q x) := rfl
  have ks : Surjective k := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x,rfl⟩ := sur x
    exact ⟨_, ki _⟩

  have mem {x y} (hy : y ∈ m) (e : k x = j y) : x ∈ I.map i := by
    obtain ⟨f,rfl⟩ : ∃ f, i f = x := Ideal.Quotient.mk_surjective _
    rw [ki] at e
    apply Ideal.mem_map_of_mem
    rw [← ic]
    exact m.sub_mem_iff_left hy |>.mp
      (Ideal.pow_le_self hn (Ideal.Quotient.eq.mp e))
  have nil : (I.map i) ^ n = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  have kn : IsNilpotent (RingHom.ker k) :=
    ⟨n, bot_unique ((Ideal.pow_right_mono
      (fun x hx => mem (m.zero_mem) (by rw [map_zero]; exact hx)) n).trans nil.le)⟩
  let g := Algebra.FormallySmooth.liftOfSurjective j k ks kn
  have kg (x) : k (g x) = j x :=
    Algebra.FormallySmooth.liftOfSurjective_apply ..
  have gker : m ^ n ≤ RingHom.ker g := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    exact bot_unique ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr
      (show m ≤ (I.map i).comap g from fun x hx => mem hx (kg x))) n).trans nil.le)
  have := polynomial_projective (R := R) A n
  apply Module.Projective.of_split
    (Ideal.Quotient.liftₐ _ g (fun _ h => gker h)).toLinearMap k.toLinearMap
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact kg a

lemma jet_finite [Algebra.FiniteType R A] (ε : A →ₐ[R] R) (n : ℕ) :
    Module.Finite R (A ⧸ (RingHom.ker ε ^ n)) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero, Ideal.one_eq_top]
    infer_instance
  let j := Ideal.Quotient.mkₐ R (RingHom.ker ε ^ n)
  refine @Algebra.IsIntegral.finite _ _ _ _ _ ?_ _
  constructor
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, j x = y := Ideal.Quotient.mk_surjective y
  rw [← sub_add_cancel (j x) (algebraMap R _ (ε x))]
  refine IsIntegral.add (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_) isIntegral_algebraMap
  rw [← j.commutes, ← map_sub, ← map_pow]
  rw [show j _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (by simp) n)]
  exact isIntegral_zero

end OAI.AlgebraicGeometry.FunctionFieldBSD
