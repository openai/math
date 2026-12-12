module

public import OAI.NumberTheory.ABC.Count.Recipe

/-!
# Auxiliary polynomial (first step in wit:target)

Apply the count `recipe` over a field, with several coordinate systems simultaneously.
The tests give a list of linear equations, fewer than the monomials we can use,
so a single nonzero polynomial can meet the stronger vanishing conditions for all
the systems.

## Guide to `ABC.Count`

We construct the initial auxiliary polynomial f₀ of §3. The task is simultaneous
vanishing for pairs of Witt variables, in several coordinate systems. For vanishing in
one system, write X and Y for the two Witt vectors *in that system*. In Lean we specify
each system by its matrix from (X,Y) back to original coordinates; `pull` is precomposition
with that matrix. We work entirely with formal polynomials. For the count, we don't even
need invertibility of the coordinate changes.

* `Statement`: `Strong` expresses the desired vanishing in a single system;
  `AuxBound` is the main existence statement in the form we need for abc, with a specific
  sufficient size hypothesis on s.
* `Tilt` and `Concentration`: find an energy cutoff, by a moments argument.
* `Encoding`: a packing argument bounding all violations of `Strong`.
* `Pull` and `PullBounds`: naturality, weight bounds.
* `Recipe`: result corresponding to `wit:count` (`recipe`).
* This file: obtains `auxBound` by linear algebra.

For the size hypothesis of `recipe`, K ≥ 1 stands for 1/ξ in `wit:count` (one only
needs ξ ≤ 1), and we use

  120 K ≤ (ε log s)^2.

For `AuxBound` take K equal to one plus the number of systems. The variance
estimate in `Concentration` gives the sufficient condition 4 + 8 K ≤ ε log s
used in `AuxBound` and `Vanishing.TargetLemma`. We retain exact homogeneity
for the exponent tests for coprime triples in the effective abc proof
(lines 919–1078 of the manuscript).

Though `AuxBound` for abc is stated over a field (not necessarily algebraically closed)
in universe 0, `recipe` allows systems over rings and is universe-polymorphic.

## Comparison with §3.1

As in the paper, the energy filtration is preserved by Witt substitutions, and we want
to impose some linear conditions (coefficient extractions upon certain substitutions)
at a cost that is low compared with the number of monomials to work with, below an energy
cutoff to be determined.

We make two simplifications within this setup:

1. Work with polynomials of *exact* homogeneous weight D. Then given the positive-slot
   part of a monomial there's a single parameter left for allocating both base exponents.
   (After substituting e-th powers for X, there's still homogeneity, with reweighting.)
   For each positive-part monomial of total weight w and deviation x of X-weight from
   its mean parameter M, we get
   * at least D − w choices of monomial for our ansatz,
   * at most 16 x²/(ε D) conditions per system (including all e together).

   Thus we only need a second moment estimate, not fourth.
2. Obtain the cutoff by averaging. Interpreting the above bounds as credits and charges,
   it's enough to be solvent in aggregate with a positive monotone discount factor
   depending on energy. We take this exponential, so the tilted exponents in different
   variables are independent geometric random variables. This lets us dispense with
   simplex integrals, using only a finite summation-by-parts calculation on a lattice box
   to bound the second moment. (We work truncated, with favorable boundary terms.)

As in the paper, the key to concentration is that we have harmonic divergence for the
center and summability of the squares for the variance. We set

  M ≈ (1/2 − ε/10) D,

the target used in the paper. For example, e=1 violations (X-weight < (1/2 − ε/4) D)
occur only if the positive-part X-weight is substantially *below* its center; for higher
powers, after the e=1 conditions, the full X-weight scales by e and we need to force most
excess into the base, so violations occur only if the positive-part X-weight (now in the
power-input variable) is substantially *above* its center.

## After f₀

The polynomial we've constructed need not be nonzero at any given target. But it meets
stronger-than-needed vanishing conditions so there's room for losses. A zero estimate and
a stability argument (the other parts of §3, formalized separately) will extract suitable
derivatives to give nonvanishing.
-/

public section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Solve fewer linear equations than the allowed monomials. -/
theorem solve {σ ι K : Type*} [Field K] [Fintype ι] {U : Finset (σ →₀ ℕ)}
    (h : Fintype.card ι < U.card) (ℓ : ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f, f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i, ℓ i f = 0 := by
  let b : Module.Basis U K _ := basisRestrictSupport K (U : Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U : Set (σ →₀ ℕ)))
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f, fun he => hne (Subtype.ext he), f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩

theorem auxBound : AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq : 120 * (1 + (Fintype.card ι : ℝ)) ≤ (ε * Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U, B, hcard, hU, hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h : Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ : ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i, q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := solve h ℓ
  exact ⟨f, hf, fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i, ⟨q, hq⟩)⟩

end OAI.NumberTheory.ABC.Count
