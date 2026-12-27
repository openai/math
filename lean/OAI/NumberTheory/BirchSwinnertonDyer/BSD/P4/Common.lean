module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol

/-!
# Common rational relations

For a finite list of marking vectors, this is the rational kernel
descent property. It's on the actual finite-place vectors (strict,
not taken modulo coboundaries), with inclusion in the archimedean
kernel. This also gives simultaneous rational coordinates once
spanning at one prime.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

variable {κ : Type} [Fintype κ] {N : Type*} [AddCommGroup N] [Module ℚ N]
variable {M : Nat.Primes → Type*} [∀ p, AddCommGroup (M p)] [∀ p : Nat.Primes, Module ℚ_[p] (M p)]

/-- The lists of finite-place values have a common space of relations,
defined over the rationals. These relations vanish on archimedean values too. -/
def CommonRelations (z : ∀ p, κ → M p) (a : κ → N) : Prop :=
  ∃ R : Submodule ℚ (κ → ℚ),
    (∀ (p : Nat.Primes) (t : κ → ℚ_[p]), ∑ i, t i • z p i = 0 ↔
      t ∈ Submodule.span ℚ_[p] ((fun s : κ → ℚ => fun i => (s i : ℚ_[p])) '' (R : Set _))) ∧
    ∀ s ∈ R, ∑ i, s i • a i = 0

theorem CommonRelations.map {z : ∀ p, κ → M p} {a : κ → N} (h : CommonRelations z a)
    {N' : Type*} [AddCommGroup N'] [Module ℚ N'] (f : N →ₗ[ℚ] N') :
    CommonRelations z (fun i => f (a i)) := by
  obtain ⟨R, hz, ha⟩ := h
  exact ⟨R, hz, fun s hs => by simpa using congrArg f (ha s hs)⟩

omit [Fintype κ] in
private lemma solve (R : Submodule ℚ (Option κ → ℚ)) (p : Nat.Primes)
    (u : Option κ → ℚ_[p]) (hu : u none ≠ 0)
    (h : u ∈ Submodule.span ℚ_[p] ((fun s : Option κ → ℚ => fun i => (s i : ℚ_[p])) '' (R : Set _))) :
    ∃ s ∈ R, s none = -1 := by
  have : ∃ s ∈ R, s none ≠ 0 := by
    by_contra! hn
    apply hu
    clear hu
    induction h using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      simp [hn s hs]
    | zero => rfl
    | add _ _ _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
    | smul _ _ _ hx => rw [Pi.smul_apply, hx, smul_zero]
  obtain ⟨s, hs, hs'⟩ := this
  exact ⟨-(s none)⁻¹ • s, R.smul_mem _ hs, by rw [Pi.smul_apply, smul_eq_mul, neg_mul, inv_mul_cancel₀ hs']⟩

theorem CommonRelations.coord {V : Coeff} {ms : Option κ → Symbol V}
    (h : CommonRelations (fun p i => (ms i).z p) (fun i => (ms i).arch))
    (p : Nat.Primes)
    (hspan : (ms none).z p ∈ Submodule.span ℚ_[p] (Set.range fun i => (ms (some i)).z p)) :
    ∃ t : κ → ℚ, ms none = ∑ i, t i • ms (some i) := by
  obtain ⟨R, hz, ha⟩ := h
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hspan
  obtain ⟨s, hs, hs'⟩ := solve R p (fun i => i.elim (-1) t) (by simp)
    ((hz p _).mp (by simp [Fintype.sum_option, ht]))
  have hs0 : ∑ i, s i • ms i = 0 := by
    refine Symbol.ext ?_ ?_
    · change Symbol.archLinear V _ = 0
      simp only [map_sum, map_smul]
      exact ha s hs
    · funext q g
      change Symbol.zLinear V q g _ = 0
      have e := (hz q (fun i => s i)).mpr (Submodule.subset_span ⟨s, hs, rfl⟩)
      simp only [Rat.cast_smul_eq_qsmul] at e
      simp only [map_sum, map_smul]
      have e' := congrFun e g
      rw [Finset.sum_apply] at e'
      exact e'
  exact ⟨fun i => s (some i), by simpa [Fintype.sum_option, hs', neg_add_eq_zero] using hs0⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
