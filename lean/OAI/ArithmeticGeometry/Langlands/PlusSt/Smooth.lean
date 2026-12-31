module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.Tensor

/-!
# Regularizing smooth matrices

Forward and inverse comparison matrices land in positive periods after
twisting, provided all smooth periods satisfy certain de Rham bounds.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open FF Filter
open scoped TensorProduct

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℚ_[p] E]
variable {ι : Type} [Fintype ι] {H : Type}

def Smooth (l : Filter H) (i : H → Gp p) (ρ : H → Matrix ι ι E) (Y : Matrix ι ι (St p E)) : Prop :=
  ∀ᶠ g in l, (ρ g).map (algebraMap _ _) * Y.map (gal p E (i g)) = Y

def Cosmooth (l : Filter H) (i : H → Gp p) (ρ : H → Matrix ι ι E)
    (Z : Matrix ι ι (St p E)) : Prop :=
  ∀ᶠ g in l, Z.map (gal p E (i g)) = Z * (ρ g).map (algebraMap _ _)

variable {l : Filter H} {i : H → Gp p} {ρ : H → Matrix ι ι E}
  {Y Z : Matrix ι ι (St p E)}

theorem inverse_gal [DecidableEq ι] (h : Y * Z = 1)
    {g : Gp p} {M : Matrix ι ι (St p E)}
    (e : M * Y.map (gal p E g) = Y) : Z.map (gal p E g) = Z * M := by
  rw [← Matrix.one_mul (Z.map _), ← mul_eq_one_comm.mp h, Matrix.mul_assoc, ← e]
  rw [Matrix.mul_assoc M, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one]

theorem Smooth.inv [DecidableEq ι] (h : Smooth l i ρ Y) (hz : Y * Z = 1) :
    Cosmooth l i ρ Z := h.mono fun _ => inverse_gal hz

variable (f : St p E →ₗ[E] St p E)
  (hf : ∀ g x, gal p E g (f x) = f (gal p E g x))

include hf in
theorem Smooth.map (h : Smooth l i ρ Y) :
    Smooth l i ρ (Y.map f) := by
  refine h.mono fun g e => Matrix.ext fun a b => ?_
  have ee := congrArg f (Matrix.ext_iff.mpr e a b)
  simpa only [Matrix.mul_apply, Matrix.map_apply, hf, ← Algebra.smul_def, map_sum, map_smul]
    using ee

include hf in
theorem Cosmooth.map (h : Cosmooth l i ρ Y) :
    Cosmooth l i ρ (Y.map f) := by
  refine h.mono fun g e => Matrix.ext fun a b => ?_
  have ee := congrArg f (Matrix.ext_iff.mpr e a b)
  simpa only [Matrix.mul_apply, Matrix.map_apply, hf, mul_comm _ (algebraMap _ _ _),
    ← Algebra.smul_def, map_sum, map_smul] using ee

variable [PeriodRingFacts] [Theory] [Theta] [PeriodRealization] [TLaws] [Divisors]

omit [Fintype ι] in
theorem regularize (Y : Matrix ι ι (St p E)) (w : ℕ)
    (hb : ∀ f : St p E →ₗ[E] St p E, (∀ g x, gal p E g (f x) = f (gal p E g x)) →
      ∀ a b, st p E (f (Y a b)) ∈ fil p E (-w)) :
    ∃ X : Matrix ι ι (E ⊗[ℚ_[p]] Poly p), X.map (inclL p E) = ts p E ^ w • Y := by
  have hl (a b) : ∃ x, inclL p E x = ts p E ^ w * Y a b := by
    refine liftsL _ fun d n => ?_
    have e : (N p E)^[n] (ts p E ^ w * Y a b) = ts p E ^ w * (N p E)^[n] (Y a b) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, N_ts, Function.iterate_succ_apply']
    rw [e, map_mul, map_pow, phi_ts, smul_pow, smul_mul_assoc,
      AlgHom.map_smul_of_tower, map_mul, map_pow, st_ts, ← add_neg_cancel (w : ℤ)]
    refine Submodule.smul_of_tower_mem _ _ (fil_mul (fil_pow _) ?_)
    rw [← Module.End.pow_apply]
    refine hb ((φ p E d).toLinearMap.comp ((N p E) ^ n)) (fun g x => ?_) a b
    simp only [LinearMap.comp_apply, Module.End.pow_apply]
    change gal _ _ _ (φ _ _ _ ((N p E)^[n] x)) = φ _ _ _ ((N p E)^[n] _)
    rw [gal_phi]
    congr 1
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', gal_N, ih, Function.iterate_succ_apply']
  choose x hx using hl
  exact ⟨Matrix.of x, Matrix.ext hx⟩

theorem Smooth.regular (h : Smooth l i ρ Y) (w : ℕ)
    (hb : ∀ M, Smooth l i ρ M → ∀ a b, st p E (M a b) ∈ fil p E (-w)) :
    ∃ X : Matrix ι ι (E ⊗[ℚ_[p]] Poly p), X.map (inclL p E) = ts p E ^ w • Y :=
  regularize Y w fun f hf => hb _ (h.map f hf)

theorem Smooth.positive (h : Smooth l i ρ Y)
    (hb : ∀ M, Smooth l i ρ M → ∀ a b, st p E (M a b) ∈ fil p E 0) :
    ∃ X : Matrix ι ι (E ⊗[ℚ_[p]] Poly p), X.map (inclL p E) = Y := by
  simpa only [pow_zero, one_smul] using h.regular 0 (by simpa using hb)

theorem Cosmooth.regular (h : Cosmooth l i ρ Y) (w : ℕ)
    (hb : ∀ M, Cosmooth l i ρ M → ∀ a b, st p E (M a b) ∈ fil p E (-w)) :
    ∃ X : Matrix ι ι (E ⊗[ℚ_[p]] Poly p), X.map (inclL p E) = ts p E ^ w • Y :=
  regularize Y w fun f hf => hb _ (h.map f hf)

theorem Cosmooth.positive (h : Cosmooth l i ρ Y)
    (hb : ∀ M, Cosmooth l i ρ M → ∀ a b, st p E (M a b) ∈ fil p E 0) :
    ∃ X : Matrix ι ι (E ⊗[ℚ_[p]] Poly p), X.map (inclL p E) = Y := by
  simpa only [pow_zero, one_smul] using h.regular 0 (by simpa using hb)

end OAI.ArithmeticGeometry.Langlands.PlusSt
