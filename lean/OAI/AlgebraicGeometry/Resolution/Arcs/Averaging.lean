module

public import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
public import OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
public import OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction
public import OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension
public import OAI.Analysis.Nonarchimedean.Unramified.Trace
public import OAI.RingTheory.AdditivePolynomial
public import OAI.RingTheory.AdditiveSubstitution.Interpolation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.MetricSpace.Contracting
import OAI.RingTheory.AdditiveSubstitution.Reduction
import OAI.RingTheory.Frobenius.NormedLift

/-!
# Averaging marked automorphisms

For each marked automorphism `σ` of an unramified level `M/D`, take the residue of
`σ(a) - a` as its label. An equivariant retraction onto the open unit ball lifts the
labels to roots of an additive polynomial over `D`.

The corresponding Lagrange weights average the translates of a Tate-valued map
`β` on `M`. Contraction gives a unique perturbation `β` whose average fixes the
p-basis. Uniqueness gives equivariance under Galois automorphisms and translation
by the roots. After descent to `D`, the shift takes values in bounded series and the
average takes values in Tate series. The resulting interpolation formula is part of
`exists_averaging`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory
open MarkedEmbedding
open OAI.Analysis.Nonarchimedean Unramified Reduction

@[expose] public section

/-! ## Galois action on bounded series and additive substitutions -/

variable {Z : Type*} [NormedField Z]
    {D M : Subfield Z} [Fact (D ≤ M)]
    {H : Subgroup (M ≃+* M)}

/-- Conjugation permutes a subgroup stable under the Galois action. -/
def galoisConj (hst : IsGaloisStable D H) (g : Gal(M/D)) : Equiv.Perm H :=
  (MulAut.conj g.toRingEquiv).toEquiv.subtypeEquiv fun σ => by
    refine ⟨hst g σ, fun h => ?_⟩
    have := hst g.symm _ h
    change g.toRingEquiv⁻¹ * (g.toRingEquiv * σ * g.toRingEquiv⁻¹) *
      (g.toRingEquiv⁻¹)⁻¹ ∈ H at this
    simpa [mul_assoc] using this

theorem galoisConj_apply (hst : IsGaloisStable D H) (g : Gal(M/D)) (σ : H) (x : M) :
    g (σ.val x) = (galoisConj hst g σ).val (g x) := by
  change _ = g (σ.val (g.symm (g x)))
  rw [g.symm_apply_apply]

variable [IsUltrametricDist Z]

open BoundedSeries

local notation "incl" => ContractiveHom.algebraMap D M

theorem isometry_map_inclusion : Isometry (map incl) :=
  MvBoundedSeries.isometry_map (incl).isometry

theorem norm_map_inclusion (v) : ‖map incl v‖ = ‖v‖ :=
  (AddMonoidHomClass.isometry_iff_norm _).mp isometry_map_inclusion v

variable [CompleteSpace D]

/-- An element of the Galois group acts isometrically on an unramified level. -/
def galoisHom (hM : IsLevel D M) (g : Gal(M/D)) : M →+*₁ M :=
  ContractiveHom.ofIsometry g.toAlgHom.toRingHom (hM.isometry g)

theorem exists_series_of_invariant (hM : IsLevel D M) (v : BoundedSeries M)
    (hv : ∀ g, map (galoisHom hM g) v = v) : ∃ w, map incl w = v := by
  have := hM.finite
  have := hM.galois
  have (i : ℕ) : ∃ x, incl x = coeff i v :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := D) _).mpr fun g => by
      change galoisHom hM g (coeff i v) = _
      rw [← coeff_map, hv]
  choose f hf using this
  refine ⟨ofCoeff f ⟨‖v‖, fun i => ?_⟩, ?_⟩
  · rw [← (incl).norm_map, hf]; exact norm_coeff_le ..
  · exact BoundedSeries.ext (by simp [hf])

theorem exists_substitution_of_invariant (hM : IsLevel D M) {p : ℕ} (A : AdditiveSubstitution.Integral p M)
    (he : ∀ g, A.cover.map (galoisHom hM g).toRingHom = A.cover) :
    ∃ F : AdditiveSubstitution.Integral p D, F.map incl = A := by
  obtain ⟨v, e⟩ := exists_series_of_invariant hM (ofPolynomial A.cover) (by simp [he])
  obtain ⟨f, rfl⟩ := (isPolynomial_map_iff (incl).isometry.injective v).mp
    (e ▸ isPolynomial_ofPolynomial A.cover)
  have hf := ofPolynomial_injective ((map_ofPolynomial _ _).symm.trans e)
  have norm (x) : ‖(incl).toRingHom x‖ = ‖x‖ := (incl).norm_map _
  have hu : ‖f.coeff 1‖ = 1 := by rw [← norm, ← Polynomial.coeff_map, hf]; exact A.linear_unit
  refine ⟨{
    twist := A.twist
    cover := f
    isAdditive := A.isAdditive.of_support_subset (by rw [← hf,
      Polynomial.support_map_of_injective _ (RingHom.injective _)])
    integral := by rw [← norm_map_inclusion (M := M), e]; exact A.integral
    linear_unit := hu
    linear_ne_zero := norm_pos_iff.mp (hu ▸ zero_lt_one)
    leading_unit := ?_ }, AdditiveSubstitution.Integral.ext rfl hf⟩
  rw [← norm, ← Polynomial.leadingCoeff_map_of_injective (RingHom.injective _), hf]
  exact A.leading_unit

/-! ## Equivariant labels -/

variable (p : ℕ) [Fact p.Prime] [CharP Z p]
include p

/-- Galois-equivariant additive retraction to the open unit ball. -/
theorem exists_equivariant_retraction (hM : IsLevel D M) :
    ∃ l : M →+ M, (∀ x, ‖l x‖ < 1) ∧ (∀ x, ‖x‖ < 1 → l x = x) ∧
      (∀ g : Gal(M/D), ∀ x, g (l x) = l (g x)) := by
  have := hM.finite
  let := Fintype.ofFinite Gal(M/D)
  let := (ZMod.castHom (dvd_refl p) M).toAlgebra
  let s : Submodule (ZMod p) M :=
    { carrier := {x | ‖x‖ < 1}
      zero_mem' := norm_zero.trans_lt zero_lt_one
      add_mem' := Ultrametric.add_lt
      smul_mem' := by
        intro a x hx
        rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
        exact (IsUltrametricDist.norm_nsmul_le _ _).trans_lt hx }
  obtain ⟨f, hf⟩ := s.subtype.exists_leftInverse_of_injective (by simp)
  have fix (x) (hx : ‖x‖ < 1) : (f x : M) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hf (⟨x, hx⟩ : s))
  -- Symmetrize using trace weights.
  obtain ⟨w, hw, one⟩ := hM.exists_sum_one
  let l (x) := ∑ g : Gal(M/D), g (w * f (g.symm x))
  refine ⟨⟨⟨l, by simp [l]⟩, by simp [l, mul_add, Finset.sum_add_distrib]⟩, ?_, ?_, ?_⟩
  · intro x
    apply Ultrametric.sum_lt zero_lt_one
    intro g _
    rw [hM.norm_map, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt (f _).property
  · intro x hx
    have (g : Gal(M/D)) := fix (g.symm x) ((hM.norm_map _ _).trans_lt hx)
    change l x = _
    simp [l, this, ← Finset.sum_mul, one]
  · intro g x
    change g (l x) = l _
    simp only [l, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    change _ = g (h (w * f (h.symm (g.symm (g x)))))
    rw [g.symm_apply_apply]

/-- The residue labels of the marked automorphisms lift equivariantly to roots of
one additive polynomial defined over the base. Multiplication in the group
corresponds to addition of the lifted roots. -/
theorem exists_galois_equivariant_roots [Fintype H] [Infinite M] (hM : IsLevel D M)
    (hst : IsGaloisStable D H) {Y} (hd : H ≤ automorphisms Y M) (a : D)
    (hgap : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    ∃ (N : AdditiveSubstitution.RootEnumeration p M H) (F : AdditiveSubstitution.Integral p D),
      F.map incl = N.substitution ∧
      (∀ σ, residue (N.point σ) = residue (σ.val (incl a) - incl a)) ∧
      (∀ σ τ, N.point (σ * τ) = N.point σ + N.point τ) ∧
      ∀ g : Gal(M/D), ∀ σ, g (N.point σ) = N.point (galoisConj hst g σ) := by
  obtain ⟨l, bd, fix, eqv⟩ := exists_equivariant_retraction p hM
  let π := (AddMonoidHom.id M) - l
  let d (σ : H) := σ.val (incl a) - incl a
  let j := π ∘ d
  have gap (σ : H) (hne : σ ≠ 1) : ‖d σ‖ = 1 :=
    hgap σ σ.property (fun h => hne (Subtype.ext h))
  have hd' (σ) : ‖d σ‖ ≤ 1 := by
    rcases eq_or_ne σ 1 with rfl | h
    · simp [d]
    exact (gap σ h).le
  have hj (σ) : ‖j σ‖ ≤ 1 := Ultrametric.sub (hd' σ) (bd _).le
  have close (σ) : ‖d σ - j σ‖ < 1 := by simpa [j, π] using bd (d σ)
  have add (σ τ) : j (σ * τ) = j σ + j τ := by
    have cocycle : d (σ * τ) = σ.val (d τ) + d σ := by simp [d]
    rw [add_comm]
    simp only [j, Function.comp_apply]
    rw [cocycle, map_add, add_left_inj, ← sub_eq_zero, ← map_sub]
    apply sub_eq_zero.mpr
    obtain ⟨c, hc, h⟩ := (hd σ.property).1
    exact (fix _ ((h _).trans_lt ((mul_le_of_le_one_right hc.1.le (hd' τ)).trans_lt hc.2))).symm
  have sep : Pairwise fun σ τ => ‖j σ - j τ‖ = 1 := by
    intro σ τ h
    have eq : j σ - j τ = j (σ / τ) := by rw [sub_eq_iff_eq_add, ← add, div_mul_cancel]
    rw [eq, ← gap _ (div_ne_one.mpr h)]
    apply Ultrametric.norm_eq
    rw [gap _ (div_ne_one.mpr h), norm_sub_rev]
    apply close
  have gal_j (g : Gal(M/D)) (σ) : g (j σ) = j (galoisConj hst g σ) := by
    simp [j, d, π, eqv, galoisConj_apply hst]
  obtain ⟨N, hj', nod⟩ :=
    AdditiveSubstitution.RootEnumeration.exists_of_additive (p := p) j add hj sep
  obtain ⟨F, hF⟩ := exists_substitution_of_invariant hM N.substitution (fun g => by
    rw [nod, Lagrange.nodal, Polynomial.map_prod]
    refine Fintype.prod_equiv (galoisConj hst g) _ _ fun σ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← gal_j]
    rfl)
  refine ⟨N, F, hF, ?_⟩
  rw [hj']
  exact ⟨fun σ => ((residue_eq_residue (hd' σ) (hj _)).mpr (close _)).symm, add, gal_j⟩

end

/-! ## Interpolating marked automorphisms -/

open BoundedSeries

universe u

/-- A shift and a simultaneous average for the marked automorphisms in `H`.

`shift` is a based motion at operator distance less than one from the inclusion.
`mean` takes values in the Tate algebra and agrees with `shift` on invariants.
Each automorphism `σ` has label equal to the residue of `σ(a) - a`.

If `∑ i, σ(xᵢ) yᵢ` is integral for every `σ`, then `∑ i, mean(xᵢ) shift(yᵢ)` is
integral as well. Composing its reduction with `cover` gives a polynomial of
degree less than the order of `H`. Its value at each label is the residue of the
sum for the corresponding automorphism. -/
public structure Averaging (p : ℕ) {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    {D M : Subfield Z} [Fact (D ≤ M)] (H : Subgroup (M ≃+* M)) (a : D) where
  shift : D →+*₁ BoundedSeries D
  mean : D → BoundedSeries D
  dist_shift_lt_one : dist shift C < 1
  constantCoeff_mean : ∀ x, constantCoeff (mean x) = x
  constantCoeff_shift : ∀ x, constantCoeff (shift x) = x
  isTate_mean : ∀ x, IsTate (mean x)
  mean_eq_shift_of_fixed : ∀ x, (∀ σ : H, σ.val (algebraMap D M x) = algebraMap D M x) → mean x = shift x
  residueLabel : H → ResidueRing M
  residueLabel_eq : ∀ σ, residueLabel σ = residue (σ.val (algebraMap D M a) - algebraMap D M a)
  residueLabel_mul : ∀ σ η, residueLabel (σ * η) = residueLabel σ + residueLabel η
  residueLabel_injective : Function.Injective residueLabel
  cover : Polynomial (ResidueRing D)
  isAdditive : IsAdditivePolynomial p cover
  linear_ne_zero : cover.coeff 1 ≠ 0
  degree_eq_card : cover.natDegree = Nat.card H
  interpolation {n : ℕ} (x y : Fin n → D) :
    let z (σ : H) := ∑ j, σ.val (algebraMap D M (x j)) * algebraMap D M (y j)
    let e := ∑ j, mean (x j) * shift (y j)
    (∀ σ, ‖z σ‖ ≤ 1) → ‖e‖ ≤ 1 ∧ ∃ P : Polynomial (ResidueRing D),
      P.natDegree < Nat.card H ∧ PowerSeries.reparam cover (reduceCoeff e) = P ∧
      ∀ σ, (P.map (ResidueRing.map (ContractiveHom.algebraMap D M))).eval (residueLabel σ) = residue (z σ)

section

variable {p : ℕ} {Z : Type*} [NormedField Z] [IsUltrametricDist Z]
    {D M : Subfield Z} {Y : Set Z}
    {H : Subgroup (M ≃+* M)} [Fintype H]
    (N : AdditiveSubstitution.RootEnumeration p M H)
    {ι : Type*}

section Averages

/-! ### The unique averaged perturbation -/

/-- Interpolate the values of `β` on the automorphism orbit of `x` with the Lagrange
weights of the lifted residue labels. -/
def weightedAverage (β : M →+*₁ Tate M 1) (x : M) : Tate M 1 :=
  ∑ σ, N.tateWeight σ * β (σ.val x)

/-- The Tate-valued map `β` lies at operator distance less than one from the
constant map, and its Lagrange average fixes the prescribed p-basis `b`. -/
structure FixesBasisOnAverage (b : ι → M) (β : M →+*₁ Tate M 1) : Prop where
  dist_lt_one : dist β Tate.C < 1
  weightedAverage_eq : ∀ i, weightedAverage N β (b i) = Tate.C (b i)

theorem existsUnique_average [Fact p.Prime] [CharP Z p] [CompleteSpace M] [Finite ι]
    (hd : H ≤ automorphisms Y M)
    {b : ι → M} (hb : IsPBasis p b) (hb' : PMonomialBound p b 1) :
    ∃! β, FixesBasisOnAverage N b β := by
  obtain ⟨c, hc, bd⟩ := IsClose.exists_uniform_bound fun σ : H => automorphisms.close (hd σ.property)
  change ∀ σ : H, ∀ x, ‖σ.val x - x‖ ≤ c * ‖x‖ at bd
  have hc₀ := hc.1.le
  -- Update β by resetting its p-basis values.
  let val (β : M →+*₁ Tate M 1) (i : ι) :=
    Tate.C (b i) - ∑ σ, N.tateWeight σ * β (σ.val (b i) - b i)
  have aux (β) : ∃ γ : M →+*₁ Tate M 1, (∀ i, γ (b i) = val β i) ∧ dist γ Tate.C < 1 := by
    obtain ⟨γ, h, -, -, hγ⟩ := hb.exists_contractive_perturbation hb' Tate.C (val β) (fun i => by
      simp only [val, sub_sub_cancel_left, norm_neg]
      exact Ultrametric.sum (by positivity) fun σ _ =>
        (N.norm_mul_tateWeight ..).trans ((β.norm_le _).trans (bd σ _))) hc₀ (by simpa using hc.2)
    exact ⟨γ, h, hγ⟩
  choose step hval near using aux
  have close (β) {γ} (h : dist γ Tate.C < 1) : 1 * dist (step β) γ < 1 := by
    rw [one_mul]
    exact (IsUltrametricDist.dist_triangle_max ..).trans_lt
      (max_lt (near β) ((dist_comm ..).trans_lt h))
  have hcst : ContractingWith ⟨c, hc₀⟩ step := by
    refine ⟨hc.2, LipschitzWith.of_dist_le_mul fun β γ => ?_⟩
    change dist _ _ ≤ c * _
    rw [mul_comm, ← one_mul (dist β γ * _)]
    refine hb.dist_le_of_near hb' (close _ (near _)) (by positivity) fun i => ?_
    rw [hval, hval, norm_sub_rev]
    simp only [val, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← mul_sub, mul_assoc]
    exact Ultrametric.sum (by positivity) fun σ _ =>
      (N.norm_mul_tateWeight ..).trans ((β.norm_sub_le γ _).trans
        (mul_le_mul_of_nonneg_left (bd σ _) dist_nonneg))
  have iff (β) (i) : step β (b i) = β (b i) ↔ weightedAverage N β (b i) = Tate.C (b i) := by
    rw [hval]
    simp only [val, weightedAverage, map_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      N.sum_tateWeight, one_mul]
    rw [sub_eq_iff_eq_add, add_sub_cancel]
    exact eq_comm
  have : Nonempty (M →+*₁ Tate M 1) := ⟨Tate.C⟩
  let β := hcst.fixedPoint step
  have fix : step β = β := hcst.fixedPoint_isFixedPt
  refine ⟨β, ⟨fix ▸ near β, fun i => (iff β i).mp (by rw [fix])⟩, fun γ h => ?_⟩
  exact hcst.fixedPoint_unique (hb.ext_of_near hb' (close γ h.dist_lt_one)
    (fun i => (iff γ i).mpr (h.weightedAverage_eq i)))

/-! ### Symmetries and constant coefficients -/

variable {b : ι → M} {β : M →+*₁ Tate M 1} (sol : FixesBasisOnAverage N b β)
    (uniq : ∀ γ, FixesBasisOnAverage N b γ → γ = β)

include sol

theorem constantCoeff_average [Fact p.Prime] [CharP Z p] [Finite ι]
    (hb : IsPBasis p b) (hb' : PMonomialBound p b 1)
    (add : ∀ σ η, N.point (σ * η) = N.point σ + N.point η)
    (x : M) :
    constantCoeff (ofTate (β x)) = x ∧
    constantCoeff (ofTate (weightedAverage N β x)) = x := by
  classical
  have one : N.point 1 = 0 := by simpa using (add 1 1).symm
  let π := (constantCoeff (R := M)).comp ofTate
  have tateWeight (σ) : π (N.tateWeight σ) = if σ = 1 then 1 else 0 := by
    by_cases h : σ = 1 <;>
      simpa [π, h, N.ofTate_tateWeight, constantCoeff_ofPolynomial, one,
        Polynomial.coeff_zero_eq_eval_zero] using N.eval_lagrangeWeight σ 1
  have eq (y) : π (weightedAverage N β y) = π (β y) := by simp [weightedAverage, tateWeight]
  have e : π.comp β = π.comp Tate.C :=
    hb.ext_of_near hb' (by rw [one_mul]; exact (π.dist_postcomp_le ..).trans_lt sol.dist_lt_one)
      (fun i => (eq _).symm.trans (congrArg π (sol.weightedAverage_eq i)))
  have h : π (β x) = x := by simpa [π] using DFunLike.congr_fun e x
  exact ⟨h, (eq _).trans h⟩

include uniq

/-- Translating by the negative of a root acts by the corresponding marked automorphism. -/
theorem translate_perturbation [CompleteSpace M]
    (hd : H ≤ automorphisms Y M)
    (add : ∀ σ η, N.point (σ * η) = N.point σ + N.point η)
    (σ : H) (x : M) : N.translate σ (β x) = β (σ.val x) := by
  have h := hd (σ⁻¹).property
  let d := ContractiveHom.ofIsometry (σ⁻¹).val.toRingHom (automorphisms.isometry h)
  let γ := (N.translate σ).comp (β.comp d)
  have e : γ = β := by
    apply uniq
    constructor
    · obtain ⟨c, hc, hd⟩ := h.1
      have near : dist d (ContractiveHom.id M) < 1 :=
        ((ContractiveHom.dist_le_iff hc.1.le).mpr hd).trans_lt hc.2
      have fix : (N.translate σ).comp (Tate.C.comp (ContractiveHom.id M)) = Tate.C :=
        ContractiveHom.ext (N.translate_C _)
      rw [← fix]
      exact ((N.translate σ).dist_postcomp_le ..).trans_lt
        ((β.dist_comp_le ..).trans_lt (max_lt sol.dist_lt_one near))
    · intro i
      rw [← N.translate_C σ, ← sol.weightedAverage_eq, weightedAverage, weightedAverage, map_sum]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun η => ?_
      rw [map_mul, N.translate_tateWeight add]
      change _ = N.tateWeight (σ * η) * N.translate σ (β (σ.val.symm (σ.val (η.val (b i)))))
      rw [RingEquiv.symm_apply_apply]
  have he := DFunLike.congr_fun e (σ.val x)
  change N.translate σ (β (σ.val.symm (σ.val x))) = _ at he
  rwa [RingEquiv.symm_apply_apply] at he

/-- Galois equivariance on fixed inputs. -/
theorem galois_invariant_average [Fact (D ≤ M)] [CompleteSpace D]
    (hM : IsLevel D M) (hst : IsGaloisStable D H)
    (g : Gal(M/D)) (hg : ∀ σ, g (N.point σ) = N.point (galoisConj hst g σ))
    (hb : ∀ i, g (b i) = b i)
    (x : M) (hx : g x = x) :
    map (galoisHom hM g) (ofTate (β x)) = ofTate (β x) ∧
    map (galoisHom hM g) (ofTate (weightedAverage N β x)) = ofTate (weightedAverage N β x) := by
  let ρ := Tate.map (r := 1) (galoisHom hM g)
  have tateWeight (σ) : ρ (N.tateWeight σ) = N.tateWeight (galoisConj hst g σ) := N.map_tateWeight _ _ hg σ
  have c (z) : ρ (Tate.C z) = Tate.C (g z) := MvTate.map_C (galoisHom hM g) _
  let d := galoisHom hM g.symm
  let γ := ρ.comp (β.comp d)
  have act (z) : ρ (β z) = γ (g z) := congrArg (ρ ∘ β) (g.symm_apply_apply z).symm
  have act' (z) : ρ (weightedAverage N β z) = weightedAverage N γ (g z) := by
    rw [weightedAverage, weightedAverage, map_sum]
    exact Fintype.sum_equiv (galoisConj hst g) _ _ fun σ => by
      rw [map_mul, tateWeight, act, galoisConj_apply hst]
  have e : γ = β := by
    apply uniq
    constructor
    · have fix : ρ.comp (Tate.C.comp d) = Tate.C := ContractiveHom.ext fun z =>
        (c _).trans (congrArg Tate.C (g.apply_symm_apply z))
      rw [← fix]
      exact (ρ.dist_postcomp_le ..).trans_lt ((d.dist_precomp_le ..).trans_lt sol.dist_lt_one)
    · intro i
      rw [← hb, ← act', sol.weightedAverage_eq, c]
  have map_eq (v) : map (galoisHom hM g) (ofTate v) = ofTate (ρ v) := MvBoundedSeries.map_ofTate ..
  rw [map_eq, map_eq, act, act', hx, e]
  exact ⟨rfl, rfl⟩

end Averages

/-! ### Galois descent along F -/

variable [Fact (D ≤ M)] (F : AdditiveSubstitution.Integral p D)

local notation "incl" => ContractiveHom.algebraMap D M

/-- Substitute the additive polynomial `F.cover` and extend coefficients from `D` to `M`. -/
def embed (F : AdditiveSubstitution.Integral p D) (M : Subfield Z) [Fact (D ≤ M)] :
    BoundedSeries D →+*₁ BoundedSeries M :=
  (map (ContractiveHom.algebraMap D M)).comp (reparam (ofPolynomial F.cover))

variable [Fact p.Prime]

theorem norm_embed (v) : ‖embed F M v‖ = ‖v‖ := by
  rw [embed, ContractiveHom.comp_apply, norm_map_inclusion, norm_reparam F.isReversible]

theorem isometry_embed : Isometry (embed F M) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr (norm_embed F)

theorem lift_series [CompleteSpace D] (hM : IsLevel D M) (v : BoundedSeries M)
    (hv : ∀ g, map (galoisHom hM g) v = v) :
    ∃ u, embed F M u = v := by
  obtain ⟨w, rfl⟩ := exists_series_of_invariant hM v hv
  exact ⟨_, congrArg (map incl) (reparam_compInverse_rightInverse F.isReversible w)⟩

theorem lift_hom [CompleteSpace D] (hM : IsLevel D M)
    (f : D →+*₁ BoundedSeries M) (hf : ∀ z g, map (galoisHom hM g) (f z) = f z) :
    ∃ τ : D →+*₁ BoundedSeries D, (embed F M).comp τ = f := by
  choose t ht using fun z => lift_series F hM _ (hf z)
  have inj := (isometry_embed (M := M) F).injective
  refine ⟨{
    toFun := t
    map_zero' := inj (by simp [ht])
    map_one' := inj (by simp [ht])
    map_add' := fun _ _ => inj (by simp [ht])
    map_mul' := fun _ _ => inj (by simp [ht])
    norm_le' := fun z => ?_ }, ContractiveHom.ext ht⟩
  change ‖t z‖ ≤ _
  rw [← norm_embed (M := M) F, ht]; exact f.norm_le z

/-! ### Interpolation -/

open Lagrange Finset

/-- Interpolation formula with any integral tuple. -/
theorem reduction_interpolates (β : M →+*₁ Tate M 1) (strict : dist β Tate.C < 1)
    (z : H → M) (hz : ∀ σ, ‖z σ‖ ≤ 1) (e : BoundedSeries D)
    (he : embed F M e = ofTate (∑ σ, N.tateWeight σ * β (z σ))) :
    ‖e‖ ≤ 1 ∧ ∃ P : Polynomial (ResidueRing D),
      P.natDegree < Nat.card H ∧ PowerSeries.reparam F.reduction.cover (reduceCoeff e) = P ∧
      ∀ σ, (P.map (ResidueRing.map incl)).eval (residue (N.point σ)) = residue (z σ) := by
  let : DecidableEq H := fun _ _ => Classical.propDecidable _
  let q := interpolate univ N.point z
  have hq : ofPolynomial q = ofTate (∑ σ, N.tateWeight σ * Tate.C (z σ)) := by
    simp only [q, interpolate_apply, map_sum, map_mul, ofPolynomial_C, N.ofTate_tateWeight, ofTate_C]
    exact sum_congr rfl fun _ _ => mul_comm ..
  have hqn : ‖ofPolynomial q‖ ≤ 1 := by
    rw [hq, norm_ofTate]
    exact Ultrametric.sum zero_le_one fun σ _ =>
      (N.norm_mul_tateWeight ..).trans ((Tate.C.norm_le _).trans (hz σ))
  have close : ‖embed F M e - ofPolynomial q‖ < 1 := by
    rw [he, hq, ← map_sub, norm_ofTate, ← sum_sub_distrib]
    refine Ultrametric.sum_lt zero_lt_one fun σ _ => ?_
    rw [← mul_sub]
    exact (N.norm_mul_tateWeight ..).trans_lt ((β.norm_sub_le Tate.C _).trans_lt
      ((mul_le_of_le_one_right dist_nonneg (hz _)).trans_lt strict))
  have hen : ‖e‖ ≤ 1 := by
    rw [← norm_embed (M := M) F, ← sub_add_cancel (embed F M e) (ofPolynomial q)]
    exact Ultrametric.add close.le hqn
  -- Thus the reduction after substitution is polynomial even over D.
  have eq := reduceCoeff_eq_of_norm_sub_lt close
  rw [embed, ContractiveHom.comp_apply, reduceCoeff_map _ ((ContractiveHom.norm_le _ _).trans hen),
    reduceCoeff_reparam F.constantCoeff_cover F.integral hen, F.reduceCoeff_cover,
      reduceCoeff_ofPolynomial hqn] at eq
  obtain ⟨P, hP⟩ := (PowerSeries.isPolynomial_map_iff (ResidueRing.map incl).injective _).mp
    (eq ▸ PowerSeries.isPolynomial_coe (residuePolynomial q))
  have eq' : P.map (ResidueRing.map incl) = residuePolynomial q := by
    apply Polynomial.coe_injective
    rw [← eq, ← hP]
    ext
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  refine ⟨hen, P, ?_, hP.symm, fun σ => ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (ResidueRing.map incl).injective,
      eq', Nat.card_eq_fintype_card]
    refine (natDegree_residuePolynomial_le _).trans_lt ?_
    by_cases h : q = 0
    · rw [h, Polynomial.natDegree_zero]
      exact N.card_pos
    rw [Polynomial.natDegree_lt_iff_degree_lt h, ← card_univ]
    exact degree_interpolate_lt z N.point_injective.injOn
  · rw [eq', ← residue_eval hqn (N.norm_point_le_one _)]
    exact congrArg residue (eval_interpolate_at_node z N.point_injective.injOn (mem_univ _))

/-! ### Existence of simultaneous averaging -/

variable [CharP Z p]

theorem average [CompleteSpace D] [Infinite M] (hM : IsLevel D M)
    [Finite ι] {b : ι → D} (hb : IsPBasis p b) (hb' : PMonomialBound p b 1)
    (hst : IsGaloisStable D H) (hd : H ≤ automorphisms Y M) (a : D)
    (gap : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nonempty (Averaging p H a) := by
  have := hM.complete
  obtain ⟨N, F, hF, label, add, hg⟩ := exists_galois_equivariant_roots p hM hst hd a gap
  have pBasis := hM.isPBasis hb
  have bound := hM.pMonomialBound hb'
  obtain ⟨β, sol, uniq⟩ := existsUnique_average N hd pBasis bound
  have inv (x) (g) := galois_invariant_average N sol uniq hM hst g (hg g) (fun _ => g.commutes _) (incl x)
    (g.commutes _)
  -- Descend.
  obtain ⟨τ, eq⟩ := lift_hom F hM (ofTate.comp (β.comp incl)) (fun x g => (inv x g).1)
  have hτ (x) : embed F M (τ x) = ofTate (β (incl x)) := DFunLike.congr_fun eq x
  choose μ hμ using fun x => lift_series F hM _ (fun g => (inv x g).2)
  have test {v : BoundedSeries D} {x} (h : constantCoeff (embed F M v) = incl x) :
      constantCoeff v = x := (incl).isometry.injective (by simpa [embed] using h)
  have base := constantCoeff_average N sol pBasis bound add
  refine ⟨{
    shift := τ
    mean := μ
    dist_shift_lt_one := ?_
    constantCoeff_shift := fun x => test (by rw [hτ]; exact (base _).1)
    constantCoeff_mean := fun x => test (by rw [hμ]; exact (base _).2)
    isTate_mean := ?_
    mean_eq_shift_of_fixed := ?_
    residueLabel := fun σ => residue (N.point σ)
    residueLabel_eq := label
    residueLabel_mul := fun σ η => by rw [add, residue_add (N.norm_point_le_one _) (N.norm_point_le_one _)]
    residueLabel_injective := fun σ η e => by
      by_contra h
      exact ((residue_eq_residue (N.norm_point_le_one _) (N.norm_point_le_one _)).mp e).ne
        (N.norm_sub_eq_one h)
    cover := F.reduction.cover
    isAdditive := F.reduction.isAdditive
    linear_ne_zero := F.reduction.linear_ne_zero
    degree_eq_card := by
      rw [F.natDegree_cover_reduction, Nat.card_eq_fintype_card, ← N.degree_eq_card,
        ← hF, F.cover_map, Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
    interpolation := ?_ }⟩
  · have hc : (embed F M).comp C = ofTate.comp (Tate.C.comp incl) := by
      apply ContractiveHom.ext
      simp [embed]
    rw [← ContractiveHom.dist_postcomp (isometry_embed (M := M) F), eq, hc]
    exact (ofTate.dist_postcomp_le ..).trans_lt
      (((incl).dist_precomp_le ..).trans_lt sol.dist_lt_one)
  · intro x
    have d := N.isTate_weighted_trace (β (incl x))
    simp_rw [translate_perturbation N sol uniq hd add] at d
    change IsTate (reparam _ (ofTate (weightedAverage N β (incl x)))) at d
    rw [← hμ, embed, ContractiveHom.comp_apply, map_reparam _ F.constantCoeff_cover F.integral,
      map_ofPolynomial, ← F.cover_map, hF, reparam_compInverse_leftInverse N.substitution.isReversible,
      isTate_map_iff (incl).isometry] at d
    exact d
  · intro x hx
    change ∀ σ : H, σ.val (incl x) = incl x at hx
    apply (isometry_embed (M := M) F).injective
    simp only [hμ, hτ, weightedAverage, hx, ← sum_mul, N.sum_tateWeight, one_mul]
  · intro n x y z e hz
    refine reduction_interpolates N F β sol.dist_lt_one z hz e ?_
    simp only [e, z, map_sum, map_mul, hμ, hτ, weightedAverage, sum_mul, mul_sum, mul_assoc]
    exact sum_comm

end

/-- If the residue labels of a finite Galois-stable group are distinct, there
are a shift and an average interpolating that group on an unramified level. -/
public theorem exists_averaging {p n : ℕ} [Fact p.Prime]
    {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}
    (h : s.CompleteCoordinateBasis X D) {M : Subfield Z} [Fact (D ≤ M)] (hM : IsLevel D M)
    {H : Subgroup (M ≃+* M)} [Finite H]
    (hst : IsGaloisStable D H) (hd : H ≤ automorphisms (s.coordinateRing X) M) (a : D)
    (gap : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nonempty (Averaging p H a) := by
  let := Fintype.ofFinite H
  have := h.sphericallyComplete
  have := h.infinite
  have : Infinite D := Infinite.of_surjective residue (fun x => by
    obtain ⟨y, -, rfl⟩ := exists_residue x
    exact ⟨y, rfl⟩)
  have := Infinite.of_injective _ (algebraMap D M).injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalPBasis
  exact average hM hb.pBasis hb.bound hst hd a gap

end OAI.AlgebraicGeometry.Resolution.Arcs
