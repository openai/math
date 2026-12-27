module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDistance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Character


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty

/-! ## Approx: Unramified approximation -/

section Approx

open IntermediateField IsLocalRing
open scoped LocalNorm

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

local notation "Ω" => AlgebraicClosure K

private theorem residue_approx {β : GalAbs K} (hf : IsLocalArithFrob K β)
    (x : Ω) (hx : ‖x‖ ≤ 1) (hx' : ‖β x - x‖ < 1) :
    ∃ a : K, ‖x - algebraMap K Ω a‖ < 1 := by
  let z : LocalInt Ω := ⟨x,hx⟩
  let u : LocalRes Ω := residue _ z
  have hβ : β • u = u := (LocalInt.residue_eq (x := β • z) (y := z)).mpr hx'
  have hu (g : Gal(LocalRes Ω/LocalRes K)) : g u = u := by
    obtain ⟨σ,rfl⟩ := residueGal_surjective K g
    rw [residueGal_apply]
    induction σ using GalAbs.local_induction with
    | inertia σ h => exact (LocalInt.residue_eq (x := σ • z) (y := z)).mpr (h x hx)
    | frob =>
      rwa [(isLocalArithFrob_iff_residue ..).mp (localFrob_spec K),
        ← (isLocalArithFrob_iff_residue ..).mp hf]
    | mul a b ha hb => rw [mul_smul, hb, ha]
    | closed => exact Subgroup.isClosed_of_isOpen _ (LocalRes.isOpen_stabilizer K u)
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := LocalRes K) u).mpr hu
  obtain ⟨a,rfl⟩ := residue_surjective a
  exact ⟨a, (LocalInt.residue_eq (x := z) (y := algebraMap _ _ a)).mp ha.symm⟩

theorem approx (Y : IntermediateField K Ω) [FiniteDimensional K Y]
    {β : GalAbs K} (hf : IsLocalArithFrob K β) (hb : β ∈ Y.fixingSubgroup)
    (x : Ω) (hx : ∀ σ ∈ localInertia K, σ ∈ Y.fixingSubgroup → σ x = x) :
    ∃ y : Y, ‖x - y‖ ≤ ‖β x - x‖ := by
  obtain ⟨y,-,hmin⟩ := (isCompact_closedBall (0 : Y) ‖x‖).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self (norm_nonneg _)⟩
    (continuous_const.sub continuous_subtype_val).norm.continuousOn (f := fun y ↦ ‖x - y‖)
  refine ⟨y, ?_⟩
  let t : Ω := x - y
  by_contra! h
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective Y.val
  obtain ⟨z,hz⟩ := exists_norm_eq_of_inertia_fixed (i t) (by
    intro σ hs
    have hg : GalAbs.restrict i σ ∈ Y.fixingSubgroup := by
      have : GalAbs.restrict i σ ∈ (GalAbs.restrict i).range := ⟨σ,rfl⟩
      rwa [GalAbs.range_restrict, hi, fieldRange_val] at this
    rw [← GalAbs.restrict_apply]
    unfold t
    erw [map_sub, hx _ ((restrict_mem_localInertia i σ).mpr hs) hg,
      (Y.mem_fixingSubgroup_iff _).mp hg y y.2])
  erw [norm_prolong i] at hz
  change ‖t‖ = ‖(z : Ω)‖ at hz
  have ht : 0 < ‖(z : Ω)‖ := hz ▸ (norm_nonneg _).trans_lt h
  have fb := (Y.mem_fixingSubgroup_iff _).mp hb
  obtain ⟨a,ha⟩ := residue_approx hf (t / z)
    (by rw [norm_div, hz, div_self ht.ne']) (by
      rw [map_div₀, fb z z.2, ← sub_div, norm_div, div_lt_one ht, ← hz]
      simpa [t, fb y y.2] using h)
  let y' : Y := y + algebraMap K Y a * z
  have hlt : ‖x - y'‖ < ‖t‖ := by
    rw [hz, ← div_lt_one ht, ← norm_div]
    change ‖(x - (y + algebraMap K Ω a * (z : Ω))) / (z : Ω)‖ < 1
    rwa [← sub_sub, sub_div, mul_div_cancel_right₀ _ (norm_pos_iff.mp ht)]
  refine hlt.not_ge (hmin (a := y') ?_)
  have hx0 : ‖t‖ ≤ ‖x‖ := by
    simpa [t] using hmin (Metric.mem_closedBall_self (norm_nonneg x))
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖(y' : Ω)‖ ≤ _
  rw [← sub_add_cancel (y' : Ω) x]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  exact max_le (by rw [norm_sub_rev]; exact hlt.le.trans hx0) le_rfl

end Approx

/-! ## Poly: Approximating constant term in totally ramified extensions -/

section Poly

open IntermediateField LocalFld WithZero Common.Herbrand IsLocalRing
open scoped LocalNorm

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]
  {E : Type} [NontriviallyNormedField E] [LocalFld E]
  [NormedAlgebra K E] [FiniteDimensional K E] [IsGalois K E]
open Polynomial

omit [IsGalois K E] [FiniteDimensional K E] in
private theorem norm_coeff_le {y : E} (hy : val E y = exp (-1)) (p : K[X])
    (hp : p.natDegree < localRam K E) : ‖p.coeff 0‖ ≤ ‖aeval y p‖ := by
  by_cases h : p.coeff 0 = 0
  · rw [h, norm_zero]
    apply norm_nonneg
  have hs := mem_support_iff.mpr h
  let f (i : ℕ) := algebraMap K E (p.coeff i) * y ^ i
  have loc (i : ℕ) (hi : i ∈ p.support) :
      (-log (val E (f i))) % localRam K E = (i : ℤ) := by
    replace hi := mem_support_iff.mp hi
    have hi' := (le_natDegree_of_ne_zero hi).trans_lt hp
    rw [map_mul, map_pow, hy, val_algebraMap, log_mul, log_pow, log_pow, log_exp,
      neg_add, nsmul_eq_mul, nsmul_eq_mul, ← mul_neg, mul_neg_one, neg_neg,
      Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · exact pow_ne_zero _ ((_root_.map_ne_zero _).mpr hi)
    · exact pow_ne_zero _ exp_ne_zero
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum,
    IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨0, hs⟩]
  · simpa [f, norm_algebraMap] using Finset.le_sup' (fun i ↦ ‖f i‖) hs
  · rintro i hi j hj hne he
    exact hne (Int.ofNat_inj.mp (by rw [← loc i hi, ← loc j hj, (val_eq_val E).mpr he]))

omit [LocalFld K] [LocalFld E] in
private theorem exists_poly (x : E) :
    ∃ p : K[X], p.Monic ∧ p.degree = Module.finrank K E ∧
      aeval (-x) p = 0 ∧ p.coeff 0 = Algebra.norm K x ∧
      p.map (algebraMap K E) = ∏ σ : Gal(E/K), (X - C (-σ x)) := by
  obtain ⟨p, e⟩ := (mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts K E Gal(E/K) (-x))
  have e' : p.map (algebraMap K E) = ∏ σ : Gal(E/K), (X - C (-σ x)) := by
    simpa [MulSemiringAction.charpoly_eq] using e
  have hm := monic_map_iff.mp (e.symm ▸ MulSemiringAction.monic_charpoly Gal(E/K) (-x))
  refine ⟨p, hm, ?_, ?_, ?_, e'⟩
  · rw [degree_eq_natDegree hm.ne_zero, ← natDegree_map (algebraMap K E), e',
      natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  · rw [← eval_map_algebraMap, e, MulSemiringAction.eval_charpoly]
  · apply (algebraMap K E).injective
    rw [Algebra.norm_eq_prod_automorphisms, ← coeff_map, e', coeff_zero_eq_eval_zero, eval_prod]
    simp

variable {Y : Type} [NontriviallyNormedField Y] [LocalFld Y]
  [NormedAlgebra K Y] [FiniteDimensional K Y] [IsGalois K Y]
  {Ω : Type} [NormedField Ω] [Algebra K Ω]

omit [LocalFld E] in
/-- Compare norms of `x` and uniformizer `y`, optionally with an additive target `c`,
via distances between `y` and conjugates of `x`. -/
theorem norm_norm_sub_le (i : E →ₐ[K] Ω) (j : Y →ₐ[K] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hd : Module.finrank K E = Module.finrank K Y)
    (ht : localRam K Y = Module.finrank K Y)
    (x : E) {y : Y} (hy : val Y y = exp (-1)) (c : K) :
    ‖Algebra.norm K x - Algebra.norm K y - c‖ ≤
      ‖(∏ σ : Gal(E/K), (i (σ x) - j y)) - algebraMap K Ω c‖ := by
  obtain ⟨p, hpm, hpd, -, hpc, hp⟩ := exists_poly K x
  obtain ⟨q, hqm, hqd, hq, hqc, -⟩ := exists_poly K y
  rw [hd, ← ht] at hpd
  have hd' := _root_.Polynomial.degree_sub_lt_left (hpd.trans (by rw [hqd, ht])) hpm.ne_zero
    (show p.leadingCoeff = q.leadingCoeff by rw [hpm.leadingCoeff, hqm.leadingCoeff])
  have hdeg : (p - q - C c).natDegree < localRam K Y := by
    apply (natDegree_sub_le ..).trans_lt (max_lt ?_ ?_)
    · by_cases h : p - q = 0
      · rw [h, natDegree_zero]
        apply localRam_pos
      · rwa [degree_eq_natDegree h, hpd, Nat.cast_lt] at hd'
    · rw [natDegree_C]
      apply localRam_pos
  have h := norm_coeff_le K (y := -y) (by simpa) _ hdeg
  rw [coeff_sub, coeff_sub, hpc, hqc, coeff_C_zero, map_sub, map_sub, hq, sub_zero, aeval_C,
    ← hj (_ - algebraMap K Y c), map_sub, ← aeval_algHom_apply, j.commutes,
    ← eval_map_algebraMap,
    show algebraMap K Ω = i.toRingHom.comp (algebraMap K E) by ext; simp,
    ← Polynomial.map_map, hp, Polynomial.map_prod, eval_prod] at h
  simpa [sub_eq_add_neg, add_comm] using h

end Poly

/-! ## Solve: An inverse-function estimate -/

section Solve

open IsUltrametricDist

variable {E : Type} [NontriviallyNormedField E] [LocalFld E]
  {ι : Type} {r : ℝ} {a : ι → E}

theorem solve (s : Finset ι) (hr : 0 < r) (ha : ∀ i ∈ s, r ≤ ‖a i‖)
    {c : E} (hc : ‖c‖ < r * ∏ i ∈ s, ‖a i‖) :
    ∃ x, ‖x‖ < r ∧ x * ∏ i ∈ s, (a i + x) = c := by
  classical
  let t := c / ∏ i ∈ s, a i
  have hp := Finset.prod_pos fun i hi ↦ hr.trans_le (ha i hi)
  rw [← norm_prod] at hp hc
  have ht : ‖t‖ < r := by rwa [norm_div, div_lt_iff₀ hp]
  let B := {x : E | ‖x‖ ≤ ‖t‖}
  have hB : IsCompact B := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : E) ‖t‖
  let F (u : Finset ι) (x : E) := t * ∏ i ∈ u, a i / (a i + x)
  have hn (x) (hx : x ∈ B) (i) (hi : i ∈ s) : ‖a i + x‖ = ‖a i‖ := by
    apply LocalFld.norm_eq_of_close
    simpa [dist_eq_norm] using ((show ‖x‖ ≤ ‖t‖ from hx).trans_lt ht).trans_le (ha i hi)
  have hn' (x) (hx : x ∈ B) (i) (hi : i ∈ s) : a i + x ≠ 0 := by
    rw [← norm_pos_iff, hn x hx i hi]
    exact hr.trans_le (ha i hi)
  have hF (u : Finset ι) (hu : u ⊆ s) (x) (hx : x ∈ B) : ‖F u x‖ = ‖t‖ := by
    rw [norm_mul, norm_prod, Finset.prod_eq_one, mul_one]
    intro i hi
    rw [norm_div, hn x hx i (hu hi), div_self (hr.trans_le (ha i (hu hi))).ne']
  have hcont : ContinuousOn (F s) B :=
    continuousOn_const.mul (continuousOn_finsetProd _ fun i hi ↦
      continuousOn_const.div (continuousOn_const.add (continuousOn_id' _)) fun x hx ↦ hn' x hx i hi)
  obtain ⟨x,hx,hmin⟩ := hB.exists_isMinOn ⟨t,le_refl ‖t‖⟩ (continuousOn_id.sub hcont).norm
  have fixed : x = F s x := by
    by_contra ne
    let y := F s x
    have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have hy : y ∈ B := (hF s le_rfl x hx).le
    suffices ∀ u : Finset ι, u ⊆ s → ‖F u x - F u y‖ < ‖x - y‖ from
      (this s le_rfl).not_ge (hmin hy)
    intro u hu
    induction u using Finset.induction_on with
    | empty => simpa [F] using hxy
    | @insert i u h ih =>
      obtain ⟨hi,hus⟩ := Finset.insert_subset_iff.mp hu
      have e z (hz : z ∈ B) : F (insert i u) z * (a i + z) = F u z * a i := by
        unfold F
        rw [Finset.prod_insert h, mul_assoc, mul_right_comm (_ / _),
          div_mul_cancel₀ _ (hn' z hz i hi)]
        ring
      have key : (F (insert i u) x - F (insert i u) y) * (a i + x) =
          (F u x - F u y) * a i + (y-x) * F (insert i u) y := by
        linear_combination e x hx - e y hy
      rw [← mul_lt_mul_iff_left₀ (norm_pos_iff.mpr (hn' x hx i hi)), ← norm_mul,
        key, hn x hx i hi]
      apply (norm_add_le_max ..).trans_lt
      rw [max_lt_iff, norm_mul, norm_mul, norm_sub_rev y, hF _ hu _ hy]
      exact ⟨(mul_lt_mul_iff_left₀ (hr.trans_le (ha i hi))).mpr (ih hus),
        (mul_lt_mul_iff_right₀ hxy).mpr (ht.trans_le (ha i hi))⟩
  refine ⟨x,lt_of_le_of_lt hx ht, ?_⟩
  nth_rw 1 [fixed]
  unfold F
  rw [Finset.prod_div_distrib, mul_assoc, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr (hn' x hx))]
  exact div_mul_cancel₀ _ (norm_pos_iff.mp hp)

end Solve

/-! ## Chart: Totally ramified chart adapted to a Frobenius -/

section Chart

open IntermediateField LocalFld WithZero Herbrand Br
open scoped LocalNorm

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

local notation "Ω" => AlgebraicClosure K

structure Chart (χ : Br.Char K) (α : GalAbs K) (E : IntermediateField K Ω) : Prop where
  frob : IsLocalArithFrob K α
  fixed : α ∈ E.fixingSubgroup
  inertia {σ} : σ ∈ localInertia K → (σ ∈ E.fixingSubgroup ↔ σ ∈ χ.hom.ker)
  pairing (y : Eˣ) :
    let u := Units.map (Algebra.norm K) y
    localInv K (χ.symbol u) = (ord K u).toAdd • χ.val α

variable {χ : Br.Char K} {α : GalAbs K}

private theorem ratio (hf : IsLocalArithFrob K α) :
    localFrob K / α ∈ localInertia K := by
  rw [← localDegreeMap_eq_one_iff, map_div, localDegreeMap_frob, isLocalArithFrob_iff.mp hf, div_self']

theorem exists_chart (χ : Br.Char K) (hf : IsLocalArithFrob K α) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ IsGalois K E ∧ Chart χ α E := by
  let u := unram K (χ.val α)
  have hu : u.Unram := unram_prop ..
  let c : Br.Char K := ⟨χ.hom / u.hom, by
    apply Subgroup.isOpen_of_mem_nhds
    filter_upwards [χ.eventual 1, u.eventual 1] with g hg hg'
    change χ.val g - u.val g = 0
    rw [hg,hg', χ.val_one, u.val_one, sub_self]⟩
  have hv (g) : χ.val g = c.val g + u.val g := (sub_add_cancel _ _).symm
  have hfix : c.extField.fixingSubgroup = c.hom.ker :=
    GalAbs.fixingSubgroup_fixedField _ c.open_ker
  refine ⟨_, c.finite_ext, c.galois_ext, hf, ?_, ?_, ?_⟩
  · have he := hu (ratio hf)
    rw [MonoidHom.mem_ker, map_div, div_eq_one] at he
    rw [hfix]
    change χ.val α - u.val α = 0
    rw [← show u.val (localFrob K) = u.val α from he, show u.val _ = _ from unram_frob .., sub_self]
  · intro σ hσ
    rw [hfix, c.mem_ker, χ.mem_ker, hv, (u.mem_ker σ).mp (hu hσ), add_zero]
  · intro y x
    have h0 : c.symbol x = 0 := (c.symbol_zero x).mpr ⟨y, rfl⟩
    rw [χ.add_symbol c u hv, h0, zero_add, localInv_unram u hu]
    rw [show u.val _ = _ from unram_frob ..]

namespace Chart

variable {E : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [IsGalois K E]
    (h : Chart χ α E)

include h

omit h [LocalFld K] [FiniteDimensional K E] in
private theorem ker_iff (g : GalAbs K) :
    GalAbs.quotient E.val g = 1 ↔ g ∈ E.fixingSubgroup := by
  rw [← GalAbs.quotient_ker_val]
  rfl

theorem mem_lower (σ : Gal(E/K)) : σ ∈ localLower K E 0 := by
  let q := GalAbs.quotient E.val
  have hi (g) (hg : g ∈ localInertia K) : q g ∈ localLower K E 0 := by
    rw [← map_localInertia_quotient K E E.val]
    exact ⟨g,hg,rfl⟩
  obtain ⟨g,rfl⟩ := GalAbs.quotient_surjective E.val σ
  induction g using GalAbs.local_induction with
  | inertia g hg => exact hi g hg
  | frob =>
    have he := hi _ (ratio h.frob)
    rwa [map_div, show q α = 1 from (ker_iff _).mpr h.fixed, div_one] at he
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | closed => exact (Set.toFinite (localLower K E 0 : Set Gal(E/K))).isClosed.preimage q.continuous

theorem deg : localDeg K E = 1 :=
  localDeg_of_inertia K E h.mem_lower

theorem ram : localRam K E = Module.finrank K E := by
  rw [← localRam_mul_localDeg, h.deg, mul_one]

theorem degree : Module.finrank K E = χ.hom.ker.relIndex (localInertia K) := by
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective E.val
  rw [← h.ram, ← relIndex_range_restrict i, GalAbs.range_restrict, hi, fieldRange_val,
    Subgroup.relIndex_sup_left]
  unfold Subgroup.relIndex
  congr 1
  ext σ
  exact h.inertia σ.prop

omit [FiniteDimensional K E] in
theorem kernel {g} (hg : g ∈ localInertia K) :
    GalAbs.quotient E.val g = 1 ↔ g ∈ χ.hom.ker :=
  (ker_iff _).trans (h.inertia hg)

omit [FiniteDimensional K E] in
theorem nontrivial (hu : ¬ χ.Unram) : Nontrivial Gal(E/K) := by
  by_contra! hs
  exact hu fun _ hg ↦ (h.kernel hg).mp (Subsingleton.elim _ _)

theorem norm_pair {y : E} (hy : LocalFld.val E y = exp (-1)) :
    ∃ B : Kˣ, (B : K) = Algebra.norm K y ∧ val K B = exp (-1) ∧
      localInv K (χ.symbol B) = χ.val α := by
  lift y to Eˣ using isUnit_iff_ne_zero.mpr (fun he ↦ exp_ne_zero (hy.symm.trans (by rw [he,map_zero])))
  let B := Units.map (Algebra.norm K) y
  have hv : val K B = exp (-1) := by
    change val K (Algebra.norm K (y : E)) = _
    rw [val_norm, h.deg, pow_one, hy]
  refine ⟨B,rfl,hv,(h.pairing y).trans ?_⟩
  rw [val_eq_exp_neg_ord, exp_inj, neg_inj] at hv
  rw [hv, one_smul]

end Chart
end Chart

/-! ## Radius: The distance to changing the symbol -/

section Radius

open LocalFld WithZero Herbrand Br
open scoped LocalNorm

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

local notation "Ω" => AlgebraicClosure K

theorem uni_pos {π : K} (hp : val K π = exp (-1)) : 0 < ‖π‖ :=
  norm_pos_iff.mpr (fun he ↦ exp_ne_zero (hp.symm.trans (by rw [he,map_zero])))

theorem uni_lt {π : K} (hp : val K π = exp (-1)) : ‖π‖ < 1 := by
  rw [← val_lt_one, hp, ← exp_zero, exp_lt_exp]
  decide

variable {χ : Br.Char K} {α : GalAbs K}
    {E : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [IsGalois K E]
    (h : Chart χ α E) {π : E} (hp : val E π = exp (-1)) {g : Gal(E/K)}
    (hg : g ≠ 1)

open scoped Classical
local notation "j" => jump (localLower K E)

namespace Chart

include h hp hg

local notation "r" => ‖π‖ ^ j g

private theorem dist_eq : ‖g π - π‖ = r := by
  rw [← norm_pow, ← val_eq_val, val_displacement _ _ _ (h.mem_lower _) hg π hp,
    map_pow, hp, ← exp_nsmul]
  simp

private theorem le : r ≤ ‖π‖ := by
  have : 0 < j g := ((isLower_localLower _ _).lt_jump hg 0).mpr (h.mem_lower _)
  exact pow_le_of_le_one (norm_nonneg _) (uni_lt hp).le this.ne'

omit hg in
theorem pow_eq {x : K} (hx : val K x = exp (-1)) :
    ‖π‖ ^ Module.finrank K E = ‖x‖ := by
  rw [← norm_algebraMap' E x, ← norm_pow, ← val_eq_val, map_pow,
    val_algebraMap, hp, hx, h.ram]

private theorem approx_chart {β : GalAbs K} (hb : GalAbs.quotient E.val β = g)
    {Y : IntermediateField K Ω} [FiniteDimensional K Y] [IsGalois K Y] (hy : Chart χ β Y) :
    ∃ y : Y, val Y y = exp (-1) ∧ ‖(π : Ω) - y‖ ≤ r := by
  obtain ⟨p,hp'⟩ := val_surjective Y (exp (-1))
  have hn : ‖p‖ = ‖π‖ := by
    apply (pow_left_strictMonoOn₀ (Module.finrank_pos (R := K) (M := Y)).ne').injOn
      (norm_nonneg _) (norm_nonneg _)
    obtain ⟨x,hx⟩ := val_surjective K (exp (-1))
    dsimp only
    rw [hy.pow_eq hp' hx, hy.degree, ← h.degree, h.pow_eq hp hx]
  rcases (h.le hp hg).eq_or_lt with e|e
  · refine ⟨p,hp', ?_⟩
    rw [e, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_neg]; exact max_le le_rfl hn.le
  obtain ⟨y,hy'⟩ := approx Y hy.frob hy.fixed π (by
    intro σ hs hs'
    exact IntermediateField.mem_fixingSubgroup_iff E σ |>.mp
      ((h.inertia hs).mpr ((hy.inertia hs).mp hs')) π π.2)
  have hd : ‖β (π : Ω) - (π : Ω)‖ = r := by
    change ‖β (E.val π) - E.val π‖ = _
    rw [← GalAbs.quotient_apply, hb]
    exact h.dist_eq hp hg
  rw [hd] at hy'
  refine ⟨y, ?_, hy'⟩
  rw [← hp', val_eq_val, hn]
  rw [sub_eq_add_neg] at hy'
  have he := IsUltrametricDist.norm_eq_of_add_norm_lt_max
    ((hy'.trans_lt e).trans_le (le_max_left ..))
  rw [norm_neg] at he
  exact he.symm

local notation "S" => j g + ∑ σ, j σ
local notation "s" => (Finset.univ.erase (1 : Gal(E/K)))

omit hg in
private theorem pow_split :
    ‖π‖ ^ (S) = r * ∏ σ ∈ s, ‖σ π - π‖ := by
  rw [pow_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), jump_one,
    zero_add, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.prod_congr rfl (fun σ hσ ↦ (h.dist_eq hp (Finset.mem_erase.mp hσ).1).symm)

omit hg in
private theorem min_dist (hm : ∀ σ, j σ ≤ j g) (σ) (hσ : σ ∈ s) :
    r ≤ ‖σ π - π‖ := by
  rw [h.dist_eq hp (Finset.mem_erase.mp hσ).1]
  exact pow_le_pow_of_le_one (norm_nonneg _) (uni_lt hp).le (hm σ)

/-- The distance to a norm from another chart, with different symbol. -/
theorem lower (hm : ∀ σ, j σ ≤ j g) :
    ∃ B : Kˣ, val K B = exp (-1) ∧ ‖Algebra.norm K π - B‖ ≤ ‖π‖ ^ (S) ∧
      localInv K (χ.symbol B) ≠ χ.val α := by
  have hlow := h.mem_lower g
  rw [← map_localInertia_quotient _ _ E.val] at hlow
  obtain ⟨σ,hσ,hq : GalAbs.quotient E.val σ = g⟩ := hlow
  have hf : IsLocalArithFrob K (σ * α) := by
    rw [isLocalArithFrob_iff, map_mul, isLocalArithFrob_iff.mp h.frob,
      localDegreeMap_eq_one_iff.mpr hσ, one_mul]
  have hb : GalAbs.quotient E.val (σ * α) = g := by
    have hα : GalAbs.quotient E.val α = 1 := by
      ext x
      change E.val _ = _
      rw [GalAbs.quotient_apply]
      exact (E.mem_fixingSubgroup_iff _).mp h.fixed x x.prop
    rw [map_mul, hα, mul_one, hq]
  obtain ⟨Y,_,_,hy⟩ := exists_chart χ hf
  obtain ⟨y,hyp,hyd⟩ := h.approx_chart hp hg hb hy
  obtain ⟨B,hB,hv,he⟩ := hy.norm_pair hyp
  refine ⟨B, hv, ?_, ?_⟩
  · have hc := norm_norm_sub_le K E.val Y.val (fun _ ↦ rfl)
      (h.degree.trans hy.degree.symm) hy.ram π hyp 0
    rw [sub_zero, map_zero, sub_zero, ← hB, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)] at hc
    rw [h.pow_split hp]
    apply hc.trans
    refine mul_le_mul hyd (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun τ hτ ↦ ?_))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    rw [← sub_add_sub_cancel _ (E.val π)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le le_rfl (hyd.trans (h.min_dist hp hm τ hτ)))
  · rwa [he, χ.val_mul, Ne, add_eq_right, ← χ.mem_ker, ← h.kernel hσ, hq]

/-- No closer change than the one constructed above is possible. -/
theorem upper (hm : ∀ σ, j σ ≤ j g) (B : Kˣ)
    (hB : ‖Algebra.norm K π - B‖ < ‖π‖ ^ (S)) :
    localInv K (χ.symbol B) = χ.val α := by
  rw [h.pow_split hp, ← norm_algebraMap' E (_ - _)] at hB
  obtain ⟨x,hx,hxe⟩ := solve s (pow_pos (uni_pos hp) _) (h.min_dist hp hm) hB
  let y := π - x
  have hy : val E y = exp (-1) := by
    rw [← hp, val_eq_val]
    exact norm_eq_of_close _ (by simpa [dist_eq_norm, y] using hx.trans_le (h.le hp hg))
  obtain ⟨B',hB',-,he⟩ := h.norm_pair hy
  have hc := norm_norm_sub_le K (AlgHom.id K E) (AlgHom.id K E) (fun _ ↦ rfl)
    rfl h.ram π hy (Algebra.norm K π - B)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hB', sub_sub_sub_cancel_left] at hc
  simp only [AlgHom.coe_id, id_eq, AlgEquiv.one_apply,
    show ∀ t, t - y = t - π + x from fun _ ↦ by unfold y; abel,
    sub_self, zero_add, hxe, norm_zero, norm_le_zero_iff] at hc
  rwa [show B = B' from Units.ext (sub_eq_zero.mp hc)]

end Chart
end Radius

/-! ## Cut: Local conductor compatibility -/

section Cut

open LocalFld WithZero Herbrand Br
open scoped LocalNorm

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- The two descriptions of the conductor exponent. -/
public structure Cut (χ : Br.Char K) (m : ℕ) : Prop where
  upper (r : ℝ) : -1 < r → (localUpper K r ≤ χ.hom.ker ↔ (m : ℝ) < r + 1)
  ray (n : ℕ) : m ≤ n ↔
    ∀ x : Kˣ, ‖(x : K)‖ = 1 → val K (x - 1) ≤ exp (-(n : ℤ)) → χ.symbol x = 0

section

variable {χ : Br.Char K} {α : GalAbs K}
    {E : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K E] [IsGalois K E]
    (h : Chart χ α E) {g : Gal(E/K)}
    (hg : g ≠ 1)

open scoped Classical
local notation "j" => jump (localLower K E)
local notation "S" => j g + ∑ σ, j σ

include h hg in
private theorem upper_iff (hm : ∀ σ, j σ ≤ j g) (m : ℕ)
    (he : S = Module.finrank K E * m) (r : ℝ) (hr : -1 < r) :
    localUpper K r ≤ χ.hom.ker ↔ (m : ℝ) < r + 1 := by
  have hb : localUpper K r ≤ χ.hom.ker ↔ localUpperOver K E r = ⊥ := by
    rw [← map_localUpper E.val, Subgroup.map_eq_bot_iff]
    exact ⟨fun hu _ hs ↦ (h.kernel (localUpper_le_inertia _ _ hs)).mpr (hu hs),
      fun hu _ hs ↦ (h.kernel (localUpper_le_inertia _ _ hs)).mp (hu hs)⟩
  have hl := isLower_localLower K E
  have hd : localUpperOver K E r = ⊥ ↔ g ∉ upper (localLower K E) r := by
    rw [localUpperOver, upper_eq]
    constructor
    · intro H; rwa [H]
    · intro H
      rw [← hl.lt_jump hg, not_lt] at H
      apply le_bot_iff.mp
      intro σ hs
      by_contra ne
      exact ((hl.lt_jump ne _).mpr hs).not_ge ((hm σ).trans H)
  rw [hb, hd, hl.isUpper.mem_iff hg hr, not_le]
  rw [hl.mass_eq hg]
  have : (m : ℝ) = ((j g : ℝ) + ∑ σ, (j σ : ℝ)) / Nat.card (localLower K E 0) := by
    rw [← Nat.cast_sum, ← Nat.cast_add, he, Nat.cast_mul, card_localLower_zero, h.ram,
      mul_div_cancel_left₀]
    exact_mod_cast Module.finrank_pos.ne'
  rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1),
    ← Finset.add_sum_erase _ (fun σ ↦ (j σ : ℝ)) (Finset.mem_univ 1), jump_one,
    Nat.cast_zero, zero_add, add_div, Finset.sum_div, _root_.ite_eq_left rfl]
  apply iff_of_eq
  congr 2
  refine Finset.sum_congr rfl (fun σ hσ ↦ ?_)
  rw [_root_.ite_eq_right (Finset.mem_erase.mp hσ).1, hl.mass_eq (Finset.mem_erase.mp hσ).1, min_eq_right]
  gcongr
  exact hm σ

include h hg in
private theorem cut_ram (hm : ∀ σ, j σ ≤ j g) :
    ∃ m, Cut χ m := by
  obtain ⟨π,hp⟩ := val_surjective E (exp (-1))
  obtain ⟨A,hA,hAv,hAs⟩ := h.norm_pair hp
  have hub (B : Kˣ) (hB : ‖(A : K) - B‖ < ‖π‖ ^ (S)) : χ.symbol A = χ.symbol B :=
    (localInv K).injective (hAs.trans (h.upper hp hg hm B (hA ▸ hB)).symm)
  obtain ⟨B,hBv,hlt,hne⟩ := h.lower hp hg hm
  rw [← hA] at hlt
  rw [← hAs, Ne, (localInv K).injective.eq_iff] at hne
  have hv := hlt.antisymm (le_of_not_gt fun h ↦ hne (hub B h).symm)
  have he : val K ((A : K) - B) ^ Module.finrank K E = exp (-((S : ℕ) : ℤ)) := by
    rw [← norm_algebraMap' E ((A : K) - B), ← norm_pow, ← val_eq_val, val_algebraMap,
      h.ram, map_pow, hp, ← exp_nsmul, nsmul_eq_mul, mul_neg_one] at hv
    exact hv
  have hd : Module.finrank K E ∣ (S) := by
    apply Int.natCast_dvd_natCast.mp
    rw [← dvd_neg, ← log_exp (-((S : ℕ) : ℤ)), ← he, log_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨m,hm'⟩ := hd
  have hval : val K ((A : K) - B) = exp (-(m : ℤ)) := by
    rw [hm', pow_mul, h.pow_eq hp hAv, ← norm_pow, ← val_eq_val, map_pow, hAv,
      ← exp_nsmul, nsmul_eq_mul, mul_neg_one] at hv
    exact hv
  refine ⟨m, upper_iff h hg hm m hm', ?_⟩
  intro n
  constructor
  · intro hmn x _ hx
    suffices χ.symbol A = χ.symbol (A * x) by
      rwa [χ.symbol_mul, left_eq_add] at this
    apply hub
    rw [← hv, ← val_lt_val, hval, Units.val_mul, ← mul_one_sub, map_mul, hAv,
      Valuation.map_sub_swap _ 1]
    apply (mul_le_mul_right hx _).trans_lt
    rw [← exp_add, exp_lt_exp]
    omega
  · intro hzero
    by_contra! hgt
    apply hne
    rw [← sub_eq_zero, ← χ.symbol_div]
    apply hzero
    · rw [← val_eq_one, Units.val_div_eq_div_val, map_div₀, hBv, hAv, div_self exp_ne_zero]
    · rw [Units.val_div_eq_div_val, div_sub_one A.ne_zero, map_div₀,
        Valuation.map_sub_swap, hval, hAv, ← exp_sub, exp_le_exp]
      omega

end

open scoped Classical

public theorem cut (χ : Br.Char K) : ∃ m, Cut χ m := by
  by_cases hu : χ.Unram
  · exact ⟨0, fun r hr ↦ iff_of_true (le_trans (localUpper_le_inertia _ _) hu)
      (by rw [Nat.cast_zero]; linarith),
      fun n ↦ iff_of_true (Nat.zero_le _) (fun x hx _ ↦ χ.unram_iff_units.mp hu x hx)⟩
  obtain ⟨L,_,_,h⟩ := exists_chart χ (localFrob_spec K)
  have := h.nontrivial hu
  obtain ⟨σ,hσ⟩ := exists_ne (1 : Gal(L/K))
  obtain ⟨g,-,hm⟩ := Finset.exists_max_image Finset.univ (jump (localLower K L))
    Finset.univ_nonempty
  apply cut_ram h _ (fun τ ↦ hm τ (Finset.mem_univ _))
  rintro rfl
  exact (((isLower_localLower K L).lt_jump hσ 0).mpr (h.mem_lower σ)).not_ge
    (by simpa using hm σ (Finset.mem_univ _))

end Cut

/-! ## Line: One-dimensional conductors -/

public section Line

open LocalFld Herbrand

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
  [FiniteDimensional K L] [IsGalois K L]

open MeasureTheory
open scoped Classical

theorem Cut.integral {χ : Br.Char K} {m : ℕ} (h : Cut χ m)
    (V : FiniteRep ℂ (GalAbs K)) (hd : V.dim = 1) (hk : V.ρ.ker = χ.hom.ker) :
    ∫ r in Set.Ioi (-1 : ℝ), fee V (localUpper K r) = m := by
  let b : ℝ := m - 1
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := (Set.Iic b).indicator (fun _ ↦ (1 : ℝ))),
    setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    setIntegral_const, Real.volume_real_Ioc]
  · simp [b]
  · intro r hr
    simp only [fee_line V _ hd, hk, h.upper r hr, Set.indicator, Set.mem_Iic, b,
      sub_lt_iff_lt_add, ← not_lt, ite_not]

theorem integral_over_line (V : FiniteRep ℂ Gal(L/K)) (hd : V.dim = 1) :
    ∃ m : ℕ, (∫ r in Set.Ioi (-1 : ℝ), fee V (localUpperOver K L r)) = m := by
  have hd' : Module.finrank ℂ (V →ₗ[ℂ] V) = 1 := by
    unfold FiniteRep.dim at hd
    rw [Module.finrank_linearMap, hd, mul_one]
  let e := RingEquiv.ofBijective (algebraMap ℂ (Module.End ℂ V))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd')
  let c := e.symm.toMonoidHom.comp V.ρ
  obtain ⟨u,hu⟩ := CFT.QZ.lift_hom c (fun g ↦ ⟨_,Nat.card_pos,by rw [← map_pow, pow_card_eq_one', map_one]⟩)
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let q := GalAbs.quotient i
  let χ : Br.Char K := ⟨u.comp q.toMonoidHom,
    (isOpen_discrete (u.ker : Set Gal(L/K))).preimage q.continuous⟩
  obtain ⟨m,h⟩ := cut χ
  refine ⟨m,?_⟩
  simp_rw [← map_localUpper i, ← fee_map]
  refine h.integral _ hd ?_
  ext g
  change V.ρ (q g) = 1 ↔ u (q g) = 1
  rw [← map_eq_one_iff _ CFT.QZ.inj, hu]
  exact (map_eq_one_iff _ e.symm.injective).symm

end Line

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty
