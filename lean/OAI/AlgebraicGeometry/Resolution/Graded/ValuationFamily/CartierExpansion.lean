module

public import Mathlib.FieldTheory.Perfect
public import OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
import Mathlib.Algebra.CharP.Algebra
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Expansion

/-!
# Laurent certificates from a finite frame cover

Apply `Simultaneous.CartierFrame.exists_monomial_expansion` to each frame in the cover.
Each expansion term is a monomial of the form

`(y / d^3)^q ∏ x_i^e_i`

where `x_i` are frame coordinates, `d` is the frame denominator, `q` is divisible by
the characteristic, and `y` comes from a fixed finite set. All these variables are in
the affine algebra but need not be homogeneous.

Choose the leading parts of these variables as distinguished generators.
Assume a presentation records their residual values exactly. At each centered
valuation, choose an adapted frame. Expand every entry of the presentation and take leading parts
(`ValuationFamily.lead_mem_span`). These terms are Laurent monomials in the distinguished
generators and satisfy `Presentation.ScalarBounds`.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily

universe u

section Exponents

open Cox

variable {I J : Type*} [Fintype I]
variable (ξ : I → J) (d y : J) (q : ℕ) (e : I → ℕ)

/-- Exponent vector of an expansion term, using variable indices `ξ`, `d`, `y`. -/
private def exponent : J → ℤ :=
  (q : ℤ) • (unit y - (3 : ℤ) • unit d) +
    dot (fun i => (e i : ℤ)) (fun i => unit (ξ i))

private lemma exponent_nonneg (j : J) (hj : j ≠ d) :
    0 ≤ exponent ξ d y q e j := by
  rw [exponent, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
    unit_of_ne hj, smul_zero, sub_zero, dot_apply]
  exact add_nonneg
    (mul_nonneg (Int.natCast_nonneg q) (unit_nonneg y j))
    (dot_nonneg (fun _ => Int.natCast_nonneg _) (fun _ => unit_nonneg _ _))

private lemma dvd_exponent {p : ℕ} (hp : p ∣ q)
    (j : J) (hj : j ∉ Set.range ξ) :
    (p : ℤ) ∣ exponent ξ d y q e j := by
  have hz : (fun i => unit (ξ i) j) = 0 :=
    funext fun i => unit_of_ne fun h => hj ⟨i, h.symm⟩
  rw [exponent, Pi.add_apply, dot_apply, hz, dot_zero, add_zero,
    Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp) _

variable [Fintype J]

private lemma laurentMonomial_exponent {K : Type*} [Field K] (z : J → K) (hz : ∀ j, z j ≠ 0) :
    laurentMonomial z (exponent ξ d y q e) =
      (z y / z d ^ 3) ^ q * ∏ i, z (ξ i) ^ e i := by
  simp only [exponent, laurentMonomial_add hz, laurentMonomial_smul,
    laurentMonomial_sub hz, laurentMonomial_dot hz, laurentMonomial_unit,
    zpow_natCast, zpow_ofNat]
  rw [laurentMonomial]
  simp only [zpow_natCast]

private lemma exponent_dot_congr {G : Type*} [AddCommGroup G] {w w' : J → G}
    (hx : ∀ i, w (ξ i) = w' (ξ i)) (hd : w d = w' d) (hy : w y = w' y) :
    dot (exponent ξ d y q e) w = dot (exponent ξ d y q e) w' := by
  simp only [exponent, add_dot, smul_dot, sub_dot, unit_dot, dot_assoc, hx, hd, hy]

/-- A finite set of candidate exponents, given a power bound. -/
private lemma finite_candidates (I J : Type*) [Fintype I] [Fintype J] (N : ℕ) :
    ∃ D : Set (J → ℤ), D.Finite ∧
      ∀ (ξ : I → J) d y q e, q ≤ N → (∀ i, e i < q) → exponent ξ d y q e ∈ D := by
  let f : ((I → J) × J × J × Fin (N + 1) × (I → Fin N)) → (J → ℤ) :=
    fun (ξ, d, y, q, e) => exponent ξ d y q (fun i => e i)
  refine ⟨_, Set.finite_range f, ?_⟩
  intro ξ d y q e hq he
  exact ⟨(ξ, d, y, ⟨q, Nat.lt_succ_of_le hq⟩, fun i => ⟨_, (he i).trans_le hq⟩), rfl⟩

end Exponents

open Simultaneous

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : MarkedAlgebra k K}

/-- Put leading parts of finitely many candidates into one generating set. -/
private lemma exists_generators (s : MarkedAlgebra k K) (S : Set K) (hS : S.Finite) :
    ∃ Z : HomogeneousGenerators s, ∀ f ∈ S, f ∈ s.A → f ≠ 0 → s.weight.lead f ∈ Z.elems := by
  let Z := {z ∈ s.weight.lead '' insert 1 S | z ∈ s.A ∧ z ≠ 0 ∧ s.weight.Homogeneous z}
  have hZ : Z.Finite := ((hS.insert 1).image _).subset fun _ h => h.1
  have h1 : (1 : K) ∈ hZ.toFinset := hZ.mem_toFinset.mpr
    ⟨⟨1, Set.mem_insert _ _, map_one _⟩, s.A.one_mem, one_ne_zero, s.weight.homogeneous_one⟩
  refine ⟨{
    elems := hZ.toFinset
    nonempty := ⟨_, h1⟩
    mem := fun h => (hZ.mem_toFinset.mp h).2.1
    ne_zero := fun h => (hZ.mem_toFinset.mp h).2.2.1
    homogeneous := fun h => (hZ.mem_toFinset.mp h).2.2.2
  }, ?_⟩
  intro f hf hm hne
  exact hZ.mem_toFinset.mpr ⟨⟨f, Or.inr hf, rfl⟩, s.weight.lead_mem hm,
    s.weight.lead_ne_zero hne, s.weight.homogeneous_lead f⟩

/-- A finite cover by adapted frames gives uniform scalar bounds for Laurent expansions. -/
public theorem admitsScalarBounds_of_frames [PerfectField k] [Fact (ringChar k).Prime]
    (c : ValuationFamily s)
    (atlas : ∃ A : Set (CartierFrame s.A), A.Finite ∧
      ∀ x, ∃ F ∈ A, F.IsAdaptedPair (s.tilt x) (c.valuation x)) :
    c.AdmitsScalarBounds := by
  obtain ⟨A, hA, hwork⟩ := atlas
  obtain ⟨G⟩ : Nonempty (Generators s.A) := inferInstance
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  choose Y hYfin hY h_expand using fun F : CartierFrame s.A =>
    CartierFrame.exists_monomial_expansion ValueField F G
  -- Collect leading parts of all variables for the expansions.
  let seeds (F : CartierFrame s.A) := insert F.denominator (Set.range F.coord ∪ Y F)
  have hfin : (⋃ F ∈ A, seeds F).Finite :=
    hA.biUnion fun F _ => ((Set.finite_range _).union (hYfin F)).insert _
  obtain ⟨Z, hZ⟩ := exists_generators s _ hfin
  refine ⟨Z, ?_⟩

  intro P T _ W hC
  -- One power bound for expansions of all entries.
  obtain ⟨n, hn⟩ := G.exists_level_subset (Set.finite_range P.coord)
    (Set.range_subset_iff.mpr P.coord_mem)
  obtain ⟨D, hDfin, hD⟩ :=
    finite_candidates (Fin (enatTrdeg k K).toNat) P.Index (ringChar k * (n + 1))
  refine ⟨D, hDfin, fun x => ?_⟩
  obtain ⟨F, hF, hw⟩ := hwork x
  obtain ⟨t, -, ht, hspan⟩ := h_expand F n

  -- Represent each variable's leading part by an entry whose weight is exactly the residual value.
  have cover (f : K) (hf : f ∈ seeds F) (hm : f ∈ s.A) (hne : f ≠ 0) :
      ∃ i, P.coord i = s.weight.lead f ∧ W.weight x i = c.residualValue x (P.coord i) := by
    obtain ⟨i, hi, he⟩ := hC.covers _ (hZ f (Set.mem_biUnion hF hf) hm hne)
    exact ⟨i, hi, by rw [hi, he]⟩
  choose ξ hξ hξwt using fun i => cover (F.coord i) (Or.inr (Or.inl ⟨i, rfl⟩))
    (F.coord_mem i) (F.coord_ne_zero i)
  obtain ⟨d, hd, hdwt⟩ := cover F.denominator (Or.inl rfl) F.denominator_mem F.denominator_ne_zero
  have active : P.value x d = W.weight x d := by
    change x.valuation.value (P.coord d) = _
    rw [hdwt, hd, c.residualValue_lead, residualValue,
      eq_sub_iff_add_eq', ← s.tilt_value]
    unfold LogValuation.value
    rw [hw.denominator_eq]
  refine ⟨Set.range ξ, ?_, fun j => ?_⟩
  · simpa only [Set.image_univ, Set.ncard_univ, Nat.card_fin] using
      Set.ncard_image_le (f := ξ) Set.finite_univ

  -- Expand entry j and take leading parts.
  have hj := c.lead_mem_span x
    (hspan (P.coord j) (hn ⟨j, rfl⟩) (c.valuation x) (c.trivial x) hw.orthogonal)
    (fun _ hm => hm.2)
  rw [(P.coord_homogeneous j).lead_eq] at hj
  refine Submodule.span_mono ?_ hj
  rintro _ ⟨m, ⟨⟨hm, -⟩, hcost⟩, rfl⟩

  -- Certify each surviving monomial.
  obtain ⟨b, hb, q, e, hp, hq, he, heq⟩ := ht m hm
  obtain ⟨y, hy, hywt⟩ := cover b (Or.inr (Or.inr hb)) (hY F b hb).1 (hY F b hb).2
  let a := exponent ξ d y q e
  have hlaur : laurentMonomial P.coord a = s.weight.lead m := by
    simp only [a, laurentMonomial_exponent _ _ _ _ _ _ P.coord_ne_zero, heq, hξ, hd, hy, map_mul,
      map_div₀, map_pow, map_prod]
  refine ⟨a, ⟨?_, dvd_exponent _ _ _ _ _ hp, hD _ _ _ _ _ hq he, ?_⟩, hlaur⟩
  · intro i hi
    exact exponent_nonneg _ _ _ _ _ _ fun h => hi (h.symm ▸ active)
  · calc
      Cox.dot a (W.weight x) = Cox.dot a (fun i => c.residualValue x (P.coord i)) :=
        exponent_dot_congr _ _ _ _ _ hξwt hdwt hywt
      _ = c.residualValue x m := by
        rw [← c.residualValue_laurentMonomial x P.coord_ne_zero, hlaur, c.residualValue_lead]
      _ ≤ c.residualValue x (P.coord j) := hcost
      _ ≤ W.weight x j := hC.le_weight x j

end OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily
