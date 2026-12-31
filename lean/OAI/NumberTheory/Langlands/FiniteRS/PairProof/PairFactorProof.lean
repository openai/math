module

public import OAI.NumberTheory.Langlands.FiniteRS.PairProof.PairRootProof
public import OAI.NumberTheory.Langlands.LocalTateAPI
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra

/-!
# Properties of pair epsilon
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.PairProof

open BZ MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K}


open scoped ComplexConjugate

/-! ## Monomial -/

section Monomial
variable [Classification K]

public lemma support_blocks {π : Irr K} {b : Multiset (Irr K)}
    (h : π.blocks = b.bind Irr.blocks) :
    π.support = b.bind Irr.support := by
  rw [← π.expand_blocks, h, expand, Multiset.bind_assoc]
  congr 1
  exact funext Irr.expand_blocks

public lemma dual_blocks {π : Irr K} {b : Multiset (Irr K)}
    (h : π.blocks = b.bind Irr.blocks) :
    π.dual.blocks = (b.map Irr.dual).bind Irr.blocks := by
  simp only [Irr.blocks_dual, h, Multiset.map_bind, Multiset.bind_map]

public lemma blocks_split (π : Irr K) : π.blocks = (π.blocks.map Seg.st).bind Irr.blocks := by
  simp only [Multiset.bind_map, Seg.blocks_st]
  simpa using (Multiset.bind_singleton π.blocks id).symm

variable [Theory]

lemma epsilon_blocks (hψ : ψ ≠ 1) {π : Irr K} {b : Multiset (Irr K)}
    (h : π.blocks = b.bind Irr.blocks) (τ : Irr K) :
    pairEpsilon ψ π τ = (b.map fun ρ => pairEpsilon ψ ρ τ).prod :=
  epsilon_of_sum hψ h (dual_blocks h) (support_blocks h) τ

lemma mono_split (hψ : ψ ≠ 1) (π τ : Irr K)
    (h : ∀ s : Seg K, ∃ d, (pairEpsilon ψ s.st τ).HasDegree (resCard K) d) :
    ∃ d, (pairEpsilon ψ π τ).HasDegree (resCard K) d := by
  choose d hd using h
  rw [epsilon_blocks hψ (blocks_split π), Multiset.map_map]
  exact ⟨_, degree_prod _ (d := d) fun s _ => hd s⟩

lemma mono_st (hψ : ψ ≠ 1) {s t : Seg K} (h : t.ht ≤ s.ht) :
    ∃ d, (pairEpsilon ψ s.st t.st).HasDegree (resCard K) d :=
  degree_of_ord hψ (ord_epsilon_seg hψ h s.support_st t.support_st
    (roots_st ..) (by rw [s.dual_st, t.dual_st, roots_st]))

lemma mono (hψ : ψ ≠ 1) (π τ : Irr K) :
    ∃ d, (pairEpsilon ψ π τ).HasDegree (resCard K) d := by
  refine mono_split hψ _ _ fun s => ?_
  rw [epsilon_symm hψ]
  refine mono_split hψ _ _ fun t => ?_
  rcases le_total s.ht t.ht with h|h
  · exact mono_st hψ h
  · rw [epsilon_symm hψ]
    exact mono_st hψ h

end Monomial

/-! ## Transformations -/

public lemma L_nu [PairRoots K] (π τ : Irr K) (z : ℂ) :
    pairL (π.nu z) τ = (pairL π τ).translate z := by
  rw [pairL, pairL, translate_ofRoots (one_lt_resCard _), PairRoots.nu]

public lemma conjugate_ofRoots {q : ℕ} (h : 1 < q) (r : Multiset ℂ) :
    (ofRoots q r).conjugate = ofRoots q (r.map conj) := by
  ext z
  rw [conjugate_apply, ofRoots_apply h, ofRoots_apply h,
    map_inv₀, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp [conj_qpow]

public lemma L_conj [PairRoots K] (π τ : Irr K) :
    (pairL π τ).conjugate = pairL π.conjugate τ.conjugate := by
  rw [pairL, pairL, conjugate_ofRoots (one_lt_resCard _), PairRoots.conjugate]

section
variable [Theory]

lemma epsilon_scale (hψ : ψ ≠ 1) (a : Kˣ) (π τ : Irr K) :
    pairEpsilon (ψ.scale a) π τ =
      const (π.central a ^ τ.rank * τ.central a ^ π.rank) *
        (expLinear (Real.log (modulus K a))).translate (-(1/2)) ^ (π.rank * τ.rank) *
        pairEpsilon ψ π τ := by
  rw [pairEpsilon, pairEpsilon, Factors.scale hψ, mul_assoc _ (pairGamma ..), mul_div_assoc]

section
variable [Operations K]

public lemma epsilon_reflect (hψ : ψ ≠ 1) (π τ : Irr K) :
    (pairEpsilon ψ⁻¹ π.dual τ.dual).reflect 1 = (pairEpsilon ψ π τ)⁻¹ := by
  simp [pairEpsilon, Operations.dual_dual, Factors.reflect hψ]
  rw [mul_comm (_⁻¹), ← div_eq_mul_inv, div_div]

variable [PairRoots K]

lemma epsilon_twist (hψ : ψ ≠ 1) (π τ : Irr K) (χ : LocalChar K) :
    pairEpsilon ψ (π.twist χ) τ = pairEpsilon ψ π (τ.twist χ) := by
  simp only [pairEpsilon, Factors.twist hψ, Operations.dual_twist, pairL, PairRoots.twist]

lemma epsilon_nu (hψ : ψ ≠ 1) (π τ : Irr K) (z : ℂ) :
    pairEpsilon ψ (π.nu z) τ = (pairEpsilon ψ π τ).translate z := by
  have hd : (π.nu z).dual = π.dual.nu (-z) := by
    simp only [Irr.nu, Operations.dual_twist, LocalChar.normPow_neg]
  rw [pairEpsilon, pairEpsilon, map_div, map_mul, translate_reflect,
    Factors.nu hψ, L_nu, hd, L_nu, reflect_translate, sub_eq_add_neg]

lemma epsilon_char (hψ : ψ ≠ 1) (χ η : LocalChar K) :
    pairEpsilon ψ (.ofChar χ) (.ofChar η) = (χ*η).epsilon ψ := by
  simp only [pairEpsilon, LocalChar.epsilon, Theory.ofChar hψ,
    Operations.dual_ofChar, pairL, PairRoots.ofChar, LocalChar.L_finite, mul_inv]

public lemma epsilon_conj (hψ : ψ ≠ 1) (π τ : Irr K) :
    (pairEpsilon ψ π τ).conjugate = pairEpsilon ψ⁻¹ π.conjugate τ.conjugate := by
  simp only [pairEpsilon, map_div, map_mul, conjugate_reflect, map_one, L_conj,
    Operations.conjugate_dual, Factors.conjugate hψ]

lemma epsilon_norm [Classification K] (hψ : ψ ≠ 1) {π τ : Irr K}
    (hπ : π.rep.Unitarizable) (hτ : τ.rep.Unitarizable) :
    ‖pairEpsilon ψ π τ (1/2)‖ = 1 := by
  obtain ⟨_, h⟩ := mono hψ π τ
  have e : conj (pairEpsilon ψ π τ (1/2)) = (pairEpsilon ψ π τ (1/2))⁻¹ := by
    rw [← inv_apply, ← epsilon_reflect hψ, ← Operations.unitary hπ, ← Operations.unitary hτ,
      ← epsilon_conj hψ, reflect_apply, conjugate_apply]
    rw [show (1 : ℂ) - 1/2 = 1/2 by ring, map_div₀, map_one, map_ofNat]
  have he := congrArg norm e
  rw [RCLike.norm_conj, norm_inv] at he
  have hp := norm_pos_iff.mpr (h.ne_zero (1/2))
  have hsq := (eq_inv_mul_iff_mul_eq₀ hp.ne').mp (show _ = _ * 1 from he.trans (mul_one _).symm)
  nlinarith

end

end

/-! ## Degree and conductor -/

lemma conductor_inv (ψ : AddCharacter K) : ψ⁻¹.conductor = ψ.conductor := by
  simp [AddCharacter.conductor]

section
variable [LocalTateAt K]

public lemma tate_degree (hψ : ψ ≠ 1) (χ : LocalChar K) :
    (χ.epsilon ψ).HasDegree (resCard K) (χ.conductor + ψ.conductor) := by
  rw [LocalTateAt.epsilon_finite χ hψ, ← zero_add ((χ.conductor : ℤ) + _)]
  refine (hasDegree_const _).mul (HasDegree.translate ?_ _)
  rw [HasDegree, neg_mul, mul_comm _ (Real.log _ : ℂ)]
  simpa only [Int.cast_add, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_intCast] using
    (hasExponent_expLinear (Real.log (resCard K) * ((χ.conductor + ψ.conductor : ℤ) : ℝ)))

public lemma tate_unram (hψ : ψ ≠ 1) (h : ψ.conductor = 0)
    {χ : LocalChar K} (hχ : χ.Unramified) : χ.epsilon ψ = 1 := by
  rw [LocalTateAt.epsilon_finite χ hψ, LocalTateAt.rootNumber_unramified hχ hψ,
    h, (χ.conductor_eq_zero).mpr hχ]
  simp

variable [Theory] [Classification K]
    (hzero : ∃ ψ : AddCharacter K, ψ ≠ 1 ∧ ψ.conductor = 0)
include hzero

lemma degree (hψ : ψ ≠ 1) (π τ : Irr K) :
    (pairEpsilon ψ π τ).HasDegree (resCard K)
      (pairConductor π τ + ψ.conductor * π.rank * τ.rank) := by
  let φ : AddCharacter K := Classical.epsilon fun φ => φ ≠ 1 ∧ φ.conductor = 0
  obtain ⟨hφ,hφ₀⟩ : φ ≠ 1 ∧ φ.conductor = 0 := Classical.epsilon_spec hzero
  have h : (pairEpsilon φ π τ).HasDegree (resCard K) (pairConductor π τ) :=
    hasDegree_monDegree (mono hφ π τ)
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, φ.scale a = ψ := by
    obtain ⟨x, rfl⟩ := φ.scale_surjective_ultra hφ ψ
    exact ⟨Units.mk0 x (by rintro rfl; exact hψ φ.scale_zero), rfl⟩
  have t := tate_degree hψ 1
  rw [LocalChar.conductor_one, Nat.cast_zero, zero_add, ← ha, LocalTateAt.epsilon_scale _ hφ,
    tate_unram hφ hφ₀ LocalChar.unramified_one, mul_one, show (1 : LocalChar K) a = 1 from rfl,
    map_one, one_mul] at t
  rw [← ha, epsilon_scale hφ, add_comm, mul_assoc (φ.scale a).conductor, ← Nat.cast_mul,
    ← zero_add ((φ.scale a).conductor * _)]
  exact ((hasDegree_const _).mul (degree_pow t _)).mul h

variable [Operations K] [PairRoots K]

public theorem proveFactors : PairFactors K := by
  obtain ⟨φ, hφ, h⟩ := id hzero
  have d {ψ : AddCharacter K} (hψ : ψ ≠ 1) (h : ψ.conductor = 0) (π τ : Irr K) :
      (pairEpsilon ψ π τ).HasDegree (resCard K) (pairConductor π τ) := by
    simpa [h] using degree hzero hψ π τ
  let d' := d hφ h
  have hq := one_lt_resCard K
  refine {
    symm := epsilon_symm
    blocks := epsilon_blocks
    ofChar := epsilon_char
    twist := epsilon_twist
    nu := epsilon_nu
    scale := epsilon_scale
    degree := degree hzero
    norm_half := epsilon_norm
    conductor_symm := ?_
    conductor_blocks := ?_
    conductor_ofChar := ?_
    conductor_nu := ?_
    conductor_dual := ?_
  }
  · intro π τ
    refine (d' π τ).unique ?_ hq
    rw [epsilon_symm hφ]
    exact d' ..
  · intro π b e τ
    refine (d' π τ).unique ?_ hq
    rw [epsilon_blocks hφ e]
    exact degree_prod _ fun _ _ => d' ..
  · intro χ η
    refine (d' _ _).unique ?_ hq
    rw [epsilon_char hφ]
    simpa [h] using tate_degree hφ (χ * η)
  · intro π τ z
    refine (d' _ _).unique ?_ hq
    rw [epsilon_nu hφ]
    exact (d' π τ).translate _
  · intro π τ
    symm
    apply neg_injective
    refine (d' π τ).inv.unique ?_ hq
    have hdual := d (ψ := φ⁻¹) (by simpa) ((conductor_inv φ).trans h) π.dual τ.dual
    rw [← epsilon_reflect hφ, HasDegree, Int.cast_neg, mul_neg]
    exact HasExponent.reflect hdual _

end
end OAI.NumberTheory.Langlands.FiniteRS.PairProof
