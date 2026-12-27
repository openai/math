module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pieces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl.Descent

/-!
# Number-field passage: estimates
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open BSD Filter Sums
open scoped Abelian BigOperators

namespace Transfer

variable {D : Type} [Group D] [Fintype D]
    {E : IntermediateField ℚ ℂ}

theorem budget_card (E : IntermediateField ℚ ℂ) (b : D → ℂ) :
    Budget E b (Module.finrank ℚ E * Fintype.card D) := by
  exact Impl.budget_card b

omit [Fintype D] in
theorem finite_compositum [Finite D] (h : FiniteDimensional ℚ E) (θ : Rho D) :
    FiniteDimensional ℚ (compositum E θ) := by
  exact Impl.finite_compositum h θ

variable {K : Type} [Field K] [NumberField K] [Places K]

variable (π : GalAbs K →* D) (hπ : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (GalAbs K)))
    {b : D → ℂ} {c : FPlace K → ℂ}

include hπ ho in
theorem cheb (hb : ClassFn b) (hc : ∀ᶠ v in cofinite, c v = b (π v.arithFrob)) :
    Rate (aggregate FPlace.q c) 0 0 (𝔼 g, b g) 0 := by
  exact Impl.cheb π hπ ho hb hc

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {α : ℝ}
    {V : Rho (GalAbs K)}

namespace Quality

section

include ho

theorem bounds (h : Quality (standard K) ℓ E α V) (hs : V.Semisimple) :
    Bounds (standard K) ℓ E α V π hπ := by
  exact Impl.bounds π hπ ho h hs

theorem no_high (h : Quality (standard K) ℓ E α V) (hs : V.Semisimple)
    {n : ℕ} (hn : α < n) : (piece ℓ V π hπ n).dim = 0 :=
  (h.bounds π hπ ho hs).1 _ hn

theorem char_mem (h : Quality (standard K) ℓ E α V) (hs : V.Semisimple)
    (x : D) : (head ℓ α V π hπ).char x ∈ E :=
  ((h.bounds π hπ ho hs).2.2.1 x).1

variable {B : ℕ}

/-- The general estimate, centered version. -/
theorem rate_class_centered (h : Quality (standard K) ℓ E α V)
    (hb : ClassFn b) (hB : Budget E b B)
    (hc : ∀ᶠ v in cofinite, c v =
      (V.char v.arithFrob - (v.q : ℂ) ^ m α *
        (head ℓ α V.ss π hπ).char (π v.arithFrob)) * b (π v.arithFrob)) :
    Rate (aggregate FPlace.q c) α 0 0
      (cost K (V.dim - (head ℓ α V.ss π hπ).dim) B α) := by
  rw [← V.dim_ss]
  rw [← V.char_ss_fun] at hc
  exact ((h.ss.bounds π hπ ho V.semisimple_ss).2.2.2 b hb B hB).1 c hc

/-- The general estimate, with mean restored. -/
theorem rate_class (h : Quality (standard K) ℓ E α V)
    (hb : ClassFn b) (hB : Budget E b B)
    (hc : ∀ᶠ v in cofinite, c v = V.char v.arithFrob * b (π v.arithFrob)) :
    Rate (aggregate FPlace.q c) α (m α)
      (𝔼 x, (head ℓ α V.ss π hπ).char x * b x)
      (cost K (V.dim - (head ℓ α V.ss π hπ).dim) B α) := by
  rw [← V.dim_ss]
  rw [← V.char_ss_fun] at hc
  exact (((h.ss.bounds π hπ ho V.semisimple_ss).2.2.2 b hb B hB).2 c hc).1

/-- The general estimate applied with constant class function,
but retaining the dimension saving from a given finite quotient. -/
theorem rate_quotient (h : Quality (standard K) ℓ E α V)
    (hc : ∀ᶠ v in cofinite, c v = V.char v.arithFrob) :
    Rate (aggregate FPlace.q c) α (m α) (tate ℓ α V.ss)
      (cost K (V.dim - (head ℓ α V.ss π hπ).dim) (Module.finrank ℚ E) α) := by
  simpa only [Pi.one_apply, mul_one, expect_head_char] using
    h.rate_class π hπ ho .one budget_one (c := c) (by simpa)

end

private def trivial_quotient (K : Type) [Field K] : GalAbs K →* Unit := 1

omit [NumberField K] [Places K] in
private lemma trivial_surj : Function.Surjective (trivial_quotient K) :=
  fun _ => ⟨1, rfl⟩

omit [NumberField K] [Places K] in
private lemma trivial_open : IsOpen ((trivial_quotient K).ker : Set (GalAbs K)) :=
  by
    rw [show ((trivial_quotient K).ker : Set (GalAbs K)) = Set.univ
      from Set.eq_univ_of_forall fun _ => rfl]
    exact isOpen_univ

omit [NumberField K] [Places K] in
private lemma trivial_dim :
    (head ℓ α V (trivial_quotient K) trivial_surj).dim = tate ℓ α V :=
  ((Rho.invDim_of_triv _ fun _ => map_one _).symm.trans (head_invDim ..))

/-- Untwisted estimate. -/
theorem rate (h : Quality (standard K) ℓ E α V)
    (hc : ∀ᶠ v in cofinite, c v = V.char v.arithFrob) :
    Rate (aggregate FPlace.q c) α (m α) (tate ℓ α V.ss)
      (cost K (V.dim - tate ℓ α V.ss) (Module.finrank ℚ E) α) := by
  simpa only [trivial_dim] using
    h.rate_quotient (trivial_quotient K) trivial_surj trivial_open hc

theorem rate_centered (h : Quality (standard K) ℓ E α V)
    (hc : ∀ᶠ v in cofinite, c v = V.char v.arithFrob - (v.q : ℂ) ^ m α * tate ℓ α V.ss) :
    Rate (aggregate FPlace.q c) α 0 0
      (cost K (V.dim - tate ℓ α V.ss) (Module.finrank ℚ E) α) := by
  rw [← trivial_dim]
  apply h.rate_class_centered _ _ trivial_open .one budget_one
  filter_upwards [hc] with v hv
  rw [hv, Pi.one_apply, mul_one, show trivial_quotient K v.arithFrob = 1 from rfl,
    Rho.char_one, trivial_dim]

theorem identifies (h : Quality (standard K) ℓ E α V) (ha : Active α)
    (hc : ∀ᶠ v in cofinite, c v = V.char v.arithFrob) :
    Identifies (aggregate FPlace.q c) (m α) (tate ℓ α V.ss) := by
  have hb := h.ss.bounds (trivial_quotient K) trivial_surj trivial_open V.semisimple_ss
  have hc' : ∀ᶠ v in cofinite, c v = V.ss.char v.arithFrob *
      (1 : Unit → ℂ) (trivial_quotient K v.arithFrob) := by simpa
  simpa only [Pi.one_apply, mul_one, expect_head_char] using
    ((hb.2.2.2 1 .one _ budget_one).2 c hc').2 ha

end Quality

end Transfer

open Transfer

theorem transferGoal : TransferGoal canonical := by
  intro D _ _
  refine ⟨fun E h => ⟨finite_compositum h, budget_card E⟩, ?_⟩
  intro K _ _ π hπ ho
  let := choices K
  exact ⟨fun _ hb _ hc => cheb π hπ ho hb hc,
    fun _ _ _ _ _ h hs => Quality.bounds π hπ ho h hs⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
