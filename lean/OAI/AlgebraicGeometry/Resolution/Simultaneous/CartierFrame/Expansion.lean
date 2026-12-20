module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.DegreeFiltration
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import Mathlib.FieldTheory.Perfect
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Filtration
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Adaptation
import OAI.RingTheory.Frobenius.Reindex

/-!
# Monomial expansion

For a frame (`x`, `d`), all elements of A have expansions into monomials in
finitely many variables with denominators powers of d, without top cancellation
for any valuation trivial on the base field and orthogonal on the frame. The monomials have a
special form and the exponents are linearly bounded in the degree of the input.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K}

-- Monomials `z^q * x^e` with digits less than q. We will take z with denominator d³.
private def monomials (F : CartierFrame A) (s : Set K) (q : ℕ) : Set K :=
  Set.image2 (fun z e ↦ z ^ q * pMonomial F.coord e) s
    (Set.univ : Set (Fin (enatTrdeg k K).toNat → Fin q))

variable {F : CartierFrame A} {s : Set K}

private lemma mem_monomials {q : ℕ} {z} (hz : z ∈ s) (e) :
    z ^ q * pMonomial (p := q) F.coord e ∈ monomials F s q :=
  ⟨z, hz, e, Set.mem_univ _, rfl⟩

-- Stitching digits: substitution back into a Cartier expansion.
private lemma mul_mem_monomials {p q : ℕ} {m} (hm : m ∈ monomials F s q) (i) :
    m ^ p * pMonomial (p := p) F.coord i ∈ monomials F s (q * p) := by
  obtain ⟨z, hz, e, -, rfl⟩ := hm
  rw [mul_pow, ← pow_mul, mul_assoc, ← pMonomial_pDigitEquiv]
  exact mem_monomials hz _

variable [Fact (ringChar k).Prime] [CharP K (ringChar k)]
local notation "p" => ringChar k

private lemma mem_span_of_coeff {q : ℕ} {g : LogValuation K Γ} (hg : F.Orthogonal g) {f : K}
    (h : ∀ i, F.basis.coeff f i ∈
      Submodule.span k {m ∈ monomials F s q | g m ≤ g (F.basis.coeff f i)}) :
    f ∈ Submodule.span k {m ∈ monomials F s (q * p) | g m ≤ g f} := by
  -- It suffices to express each term of the Cartier expansion.
  let V := Submodule.span k {m ∈ monomials F s (q * p) | g m ≤ g f}
  change f ∈ V
  rw [← F.basis.pSum_coeff f, pSum_eq]
  refine V.sum_mem fun i _ ↦ ?_
  refine Submodule.span_induction («p» := fun c _ ↦ c ^ p * pMonomial F.coord i ∈ V)
    ?_ ?_ ?_ ?_ (h i)
  · rintro m ⟨hm, hle⟩
    refine Submodule.subset_span ⟨mul_mem_monomials hm i, ?_⟩
    apply le_trans _ (hg.coeff F.basis f i)
    simp only [g.map_mul, g.map_pow]
    exact add_le_add_left (nsmul_le_nsmul_right hle _) _
  · rw [zero_pow (NeZero.ne p), zero_mul]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [add_pow_char, add_mul]
    exact Submodule.add_mem _ ha hb
  · intro a b _ hb
    rw [smul_pow, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hb

variable [PerfectField k]
variable (Γ)

/-- There are fixed finite data such that every element of A admits a monomial
expansion adapted to any valuation trivial on the base field and orthogonal on the
frame. Each term has value at most that of the element.

More precisely, the monomials are of the form
`(y/d³)^q * ∏ i, x i ^ e i` with `y` from a fixed finite set of nonzero ring elements;
the digits `e i` are less than `q`, a multiple of the characteristic
(in fact the proof takes `q` a power, fixed per degree bound).

At each fixed degree bound we provide a finite set of monomials working uniformly:
given the element and valuation we can expand using the subset of the monomials
having sufficiently low value.
-/
public theorem exists_monomial_expansion (F : CartierFrame A) (G : Generators A) :
    ∃ s : Set K, s.Finite ∧ (∀ y ∈ s, y ∈ A ∧ y ≠ 0) ∧
    ∀ n : ℕ, ∃ t : Set K, t.Finite ∧
      (∀ m ∈ t, ∃ y ∈ s, ∃ (q : ℕ) (e : Fin (enatTrdeg k K).toNat → ℕ),
        p ∣ q ∧ q ≤ p * (n + 1) ∧ (∀ i, e i < q) ∧
        m = (y / F.denominator ^ 3) ^ q * ∏ i, F.coord i ^ e i) ∧
      ∀ f ∈ G.level n, ∀ g : LogValuation K Γ, g.Trivial k → F.Orthogonal g →
        f ∈ Submodule.span k {m ∈ t | g m ≤ g f} := by
  obtain ⟨S, -⟩ := F.isDenominator.exists_filtration
    F.denominator_mem F.denominator_ne_zero G Set.finite_empty (by simp)
  -- Adapt level zero simultaneously to all orthogonal valuations.
  obtain ⟨s, sfin, sV, had⟩ := F.exists_adapted_spanning_set Γ (S.space 0)
    (fun _ hf ↦ S.coeff_mem (S.mono (Nat.zero_le _) hf))
  -- Expand along the Cartier tree until reaching level zero.
  have reach (g : LogValuation K Γ) (htr : g.Trivial k) (hg : F.Orthogonal g) (l : ℕ) :
      ∀ f ∈ S.space l, f ∈ Submodule.span k {m ∈ monomials F s (p ^ l) | g m ≤ g f} := by
    induction l with
    | zero =>
      intro f hf
      rw [pow_zero]
      refine Submodule.span_mono ?_ (had f hf g htr hg)
      rintro z ⟨hz, hle⟩
      refine ⟨?_, hle⟩
      simpa only [pMonomial_zero, pow_one, mul_one] using mem_monomials (F := F) (q := 1) hz 0
    | succ l ih =>
      intro f hf
      rw [pow_succ]
      exact mem_span_of_coeff hg fun i ↦ ih _ (S.coeff_mem hf i)
  -- Clear the denominators at level zero.
  have hd := pow_ne_zero 3 F.denominator_ne_zero
  refine ⟨(F.denominator ^ 3 * ·) '' s, sfin.image _, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hV, hne⟩ := sV z hz
    exact ⟨S.cube_mul_mem hV, mul_ne_zero hd hne⟩
  intro n
  -- Choose depth by degree.
  let l := Nat.log p (n + 1) + 1
  have lo : n ≤ p ^ l :=
    (Nat.le_succ n).trans (Nat.lt_pow_succ_log_self Fact.out _).le
  have hi : p ^ l ≤ p * (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p (Nat.succ_ne_zero n))
  refine ⟨monomials F s (p ^ l), sfin.image2 _ Set.finite_univ, ?_, ?_⟩
  · rintro _ ⟨z, hz, e, -, rfl⟩
    refine ⟨_, ⟨z, hz, rfl⟩, p ^ l, fun i ↦ (e i).val,
      dvd_pow_self _ (Nat.succ_ne_zero _), hi, fun i ↦ (e i).isLt, ?_⟩
    simp only [mul_div_cancel_left₀ z hd, pMonomial_eq]
  · exact fun f hf g htr hg ↦ reach g htr hg l f (S.covers l (G.level_mono lo hf))

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
