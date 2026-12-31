module

public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.FiniteRS.PairProof.PairMonomial
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.BZ.RankOne
public import OAI.NumberTheory.Langlands.LocalChar.Finite
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Properties of pair roots
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.PairProof

open Langlands

open Langlands.BZ Langlands.MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K}


open scoped ComplexConjugate

public class Operations (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] : Prop where
  blocks_letter (l : Letter K) : l.toIrr.blocks = {l.toSeg}
  blocks_usc (σ : UPCusp K) : σ.toIrr.blocks = {σ.toLetter.toSeg}
  dual_twist (π : Irr K) (χ : LocalChar K) : (π.twist χ).dual = π.dual.twist χ⁻¹
  nu_add (π : Irr K) (z w : ℂ) : (π.nu z).nu w = π.nu (z+w)
  toIrr_twist (σ : UPCusp K) {χ : LocalChar K} (hχ : χ.IsUnitary) :
    (σ.twist χ).toIrr = σ.toIrr.twist χ
  twist_ofChar (χ η : LocalChar K) : (Irr.ofChar χ).twist η = .ofChar (χ * η)
  dual_ofChar (χ : LocalChar K) : (Irr.ofChar χ).dual = .ofChar χ⁻¹
  dual_dual (π : Irr K) : π.dual.dual = π
  unitary {π : Irr K} (h : π.rep.Unitarizable) : π.conjugate = π.dual
  conjugate_dual (π : Irr K) : π.dual.conjugate = π.conjugate.dual


lemma qne : (resCard K : ℂ) ≠ 0 := by
  have := one_lt_resCard K
  exact_mod_cast (show resCard K ≠ 0 by omega)

lemma pow_ne (z : ℂ) : (resCard K : ℂ) ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl qne)

public lemma cpow_surj (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {a : ℂ} (ha : a ≠ 0) : ∃ z : ℂ, a = (resCard K : ℂ) ^ z := by
  have h := one_lt_resCard K
  obtain ⟨z, hz⟩ := Q_surj h a ha
  rw [Q_apply h] at hz
  exact ⟨_, hz.symm⟩

public lemma roots_st [Classification K] (s t : Seg K) :
    pairRoots s.st t.st = segRoots s t := by
  simp [pairRoots, Seg.blocks_st]

/-! ## Bounds -/

variable [Roots K]

omit [Roots K] in
lemma roots_card [Classification K] (hc : ∀ σ τ : UPCusp K, (uscRoots σ τ).card ≤ σ.rank)
    (π τ : Irr K) : (pairRoots π τ).card ≤ π.rank * τ.rank := by
  rw [pairRoots, Multiset.card_bind, ← π.sum_blocks_rank, ← Multiset.sum_map_mul_right]
  refine Multiset.sum_map_le_sum_map _ _ fun s _ => ?_
  rw [Function.comp_apply, Multiset.card_bind, ← τ.sum_blocks_rank, ← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ fun t _ => ?_
  rw [Function.comp_apply, segRoots, Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_map, Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul, Multiset.card_range]
  refine le_trans ?_ (Nat.le_mul_of_pos_right s.rank t.pos)
  exact Nat.mul_le_mul (Nat.succ_le_succ (min_le_left ..)) (hc ..)

lemma usc_ne {σ τ : UPCusp K} {a : ℂ} (ha : a ∈ uscRoots σ τ) : a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [Roots.norm_eq ha]; exact one_ne_zero)

lemma roots_zero (π τ : Irr K) : 0 ∉ pairRoots π τ := by
  simp only [pairRoots, segRoots, Multiset.mem_bind, Multiset.mem_map]
  rintro ⟨_, -, _, -, _, -, _, ha, he⟩
  exact mul_ne_zero (pow_ne _) (usc_ne ha) he

set_option backward.isDefEq.respectTransparency.types false in
lemma roots_norm {π τ : Irr K} (hπ : π.Tempered) (hτ : τ.Tempered)
    {a : ℂ} (ha : a ∈ pairRoots π τ) : ‖a‖ ≤ 1 := by
  simp only [pairRoots, segRoots, Multiset.mem_bind, Multiset.mem_map,
    Multiset.mem_range, Nat.lt_succ_iff, le_min_iff] at ha
  obtain ⟨s, hs, t, ht, j, ⟨h₁,h₂⟩, b, hb, rfl⟩ := ha
  have h := one_lt_resCard K
  rw [norm_mul, Roots.norm_eq hb, mul_one, hπ _ hs, hτ _ ht,
    Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.le)
  have hj₁ : (j : ℝ) ≤ s.ht := by exact_mod_cast h₁
  have hj₂ : (j : ℝ) ≤ t.ht := by exact_mod_cast h₂
  simp
  linarith

/-! ## Symmetries -/

public lemma conj_qpow (q : ℕ) (z : ℂ) :
    conj ((q : ℂ) ^ z) = (q : ℂ) ^ conj z := by
  rw [Complex.cpow_conj] <;> simp [Real.pi_pos.ne]

lemma segRoots_conjugate (s t : Seg K) :
    segRoots s.conjugate t.conjugate = (segRoots s t).map conj := by
  simp only [segRoots, Seg.base_conjugate, Seg.exp_conjugate, Seg.ht_conjugate,
    Roots.dual, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext _
  refine Multiset.map_congr rfl fun a ha => ?_
  simp only [Function.comp_apply, map_mul]
  congr 1
  · simp [conj_qpow, map_ofNat]
  · exact Complex.inv_eq_conj (Roots.norm_eq ha)

lemma segRoots_twist (s t : Seg K) (χ : LocalChar K) :
    segRoots (s.twist χ) t = segRoots s (t.twist χ) := by
  simp only [segRoots, Seg.base_twist, Seg.exp_twist, Seg.ht_twist,
    Roots.twist χ.unitaryPart_isUnitary, Complex.ofReal_add]
  rw [add_assoc (s.exp : ℂ), add_comm (χ.exponent : ℂ)]

lemma roots_conjugate [Classification K] (π τ : Irr K) :
    pairRoots π.conjugate τ.conjugate = (pairRoots π τ).map conj := by
  simp only [pairRoots, Irr.blocks_conjugate, Multiset.bind_map,
    Multiset.map_bind, segRoots_conjugate]

lemma roots_twist [Classification K] (π τ : Irr K) (χ : LocalChar K) :
    pairRoots (π.twist χ) τ = pairRoots π (τ.twist χ) := by
  simp only [pairRoots, Irr.blocks_twist, Multiset.bind_map, ← segRoots_twist]

variable [Operations K]

lemma usc_shift {σ σ' : UPCusp K} {z : ℂ} (h : σ'.toIrr = σ.toIrr.nu z) (τ : UPCusp K) :
    (uscRoots σ' τ).val = (uscRoots σ τ).val.map ((resCard K : ℂ)^(-z) * ·) := by
  rw [Multiset.Nodup.ext (uscRoots _ _).nodup
    ((uscRoots _ _).nodup.map (mul_right_injective₀ (pow_ne _)))]
  intro a
  rw [Multiset.mem_map]
  simp only [Finset.mem_val, Roots.mem, IsUSCRoot, h, Operations.nu_add]
  constructor
  · rintro ⟨w, rfl, hw⟩
    exact ⟨_, ⟨_, rfl, hw⟩, by rw [← Complex.cpow_add _ _ qne, neg_add_cancel_left]⟩
  · rintro ⟨_, ⟨w, rfl, hw⟩, rfl⟩
    exact ⟨_, (Complex.cpow_add _ _ qne).symm, by rwa [add_neg_cancel_left]⟩

lemma usc_nu (σ τ : UPCusp K) (z : ℂ) :
    (uscRoots (σ.twist (LocalChar.normPow K z).unitaryPart) τ).val =
      (uscRoots σ τ).val.map ((resCard K : ℂ)^(-(z-z.re)) * ·) := by
  apply usc_shift _ τ
  rw [Operations.toIrr_twist _ (LocalChar.unitaryPart_isUnitary _), LocalChar.unitaryPart,
    LocalChar.exponent_normPow, Irr.nu, sub_eq_add_neg, LocalChar.normPow_add,
    LocalChar.normPow_neg, div_eq_mul_inv]

lemma segRoots_nu (s t : Seg K) (z : ℂ) :
    segRoots (s.twist (LocalChar.normPow K z)) t =
      (segRoots s t).map ((resCard K : ℂ)^(-z) * ·) := by
  simp only [segRoots, Seg.base_twist, Seg.exp_twist, Seg.ht_twist,
    LocalChar.exponent_normPow, usc_nu, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext _
  congr 1
  funext _
  simp only [Function.comp_apply, ← mul_assoc, ← Complex.cpow_add _ _ qne, Complex.ofReal_add]
  congr 2
  ring

lemma roots_nu [Classification K] (π τ : Irr K) (z : ℂ) :
    pairRoots (π.nu z) τ = (pairRoots π τ).map ((resCard K : ℂ)^(-z) * ·) := by
  simp only [pairRoots, Irr.nu, Irr.blocks_twist, Multiset.bind_map,
    Multiset.map_bind, ← segRoots_nu]

omit [Roots K] in
lemma roots_usc (σ τ : UPCusp K) : pairRoots σ.toIrr τ.toIrr = (uscRoots σ τ).val := by
  simp [pairRoots, Operations.blocks_usc, segRoots]

/-! ## Characters -/

omit [Roots K] [Operations K] in
public lemma normPow_uniformizer (z : ℂ) :
    (LocalChar.normPow K z (uniformizer K) : ℂ) = (resCard K : ℂ)^(-z) := by
  rw [LocalChar.coe_normPow, coe_modulus_uniformizer, Real.log_inv,
    Complex.cpow_def_of_ne_zero qne]
  simp [mul_comm]

omit [Roots K] [Operations K] in
lemma roots_char_cpow (χ : LocalChar K) (z : ℂ) :
    (resCard K : ℂ) ^ z ∈ χ.roots ↔ χ * LocalChar.normPow K z = 1 := by
  rw [LocalChar.mem_roots, mul_eq_one_iff_eq_inv, ← LocalChar.normPow_neg]
  constructor
  · rintro ⟨h, he⟩
    apply h.ext (LocalChar.unramified_normPow _)
    exact Units.ext (by rw [normPow_uniformizer, neg_neg, he])
  · rintro rfl
    exact ⟨LocalChar.unramified_normPow _, by rw [normPow_uniformizer, neg_neg]⟩

lemma usc_char (χ : LocalChar K) (hχ : χ.IsUnitary) (h : (1 : LocalChar K).IsUnitary) :
    (uscRoots (.ofChar χ hχ) (.ofChar 1 h)).val = χ.roots := by
  have hn : χ.roots.Nodup := by
    by_cases hu : χ.Unramified
    · simp [hu.roots_eq]
    · simp [LocalChar.roots_eq_zero hu]
  rw [Multiset.Nodup.ext (uscRoots _ _).nodup hn]
  intro a
  rw [Finset.mem_val]
  by_cases ha : a = 0
  · exact iff_of_false (fun h => usc_ne h ha) (fun h => LocalChar.ne_zero_of_mem_roots h ha)
  obtain ⟨z, rfl⟩ := cpow_surj K ha
  rw [Roots.mem_cpow, UPCusp.toIrr_ofChar, UPCusp.toIrr_ofChar, Irr.nu,
    Operations.twist_ofChar, Operations.dual_ofChar, inv_one,
    Irr.ofChar_injective.eq_iff, roots_char_cpow]

lemma roots_char_one [Classification K] (χ : LocalChar K) :
    pairRoots (.ofChar χ) (.ofChar 1) = χ.roots := by
  have he : χ = χ.unitaryPart * LocalChar.normPow K χ.exponent := by
    rw [LocalChar.unitaryPart, div_mul_cancel]
  have hχ := χ.unitaryPart_isUnitary
  have h : (1 : LocalChar K).IsUnitary := fun x => by simp
  conv => lhs; rw [he, ← Operations.twist_ofChar, ← Irr.nu, roots_nu]
  conv => rhs; rw [he, LocalChar.roots_mul _ (LocalChar.unramified_normPow _), normPow_uniformizer]
  rw [← UPCusp.toIrr_ofChar _ hχ, ← UPCusp.toIrr_ofChar _ h, roots_usc, usc_char]

lemma roots_char [Classification K] (χ η : LocalChar K) :
    pairRoots (.ofChar χ) (.ofChar η) = (χ * η).roots := by
  rw [← roots_char_one, ← Operations.twist_ofChar, roots_twist, Operations.twist_ofChar, one_mul]

public theorem proveRoots [Classification K] (hc : ∀ σ τ : UPCusp K, (uscRoots σ τ).card ≤ σ.rank) :
    PairRoots K where
  symm := roots_symm
  card_le := roots_card hc
  zero_notMem := roots_zero
  norm_le := roots_norm
  blocks := roots_blocks
  usc := roots_usc
  ofChar := roots_char
  conjugate := roots_conjugate
  twist := roots_twist
  nu := roots_nu

end OAI.NumberTheory.Langlands.FiniteRS.PairProof
