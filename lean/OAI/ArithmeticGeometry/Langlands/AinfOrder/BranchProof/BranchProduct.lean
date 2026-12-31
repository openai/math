module

public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchProof.BranchFactor
public import OAI.ArithmeticGeometry.Langlands.WordMap

/-!
# Branch API proof: physical branch kernel
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberField
namespace AinfOrder.BranchProof

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
local notation "A" => AinfC p
local notation "C" => Cp p
local notation "T" => AinfOrder p K
local notation "L" => algebraMap A T
local notation "R" => algebraMap (𝓞 K) T
local notation "Θ" => Ainf.thetaIterate p C

variable (σ : K →+* Cp p) (j : ℤ)

section

def radius (p : ℕ) (j : ℤ) : ℚ := (p : ℚ)^(-j)
def depth (p : ℕ) (j : ℤ) (e : ℕ) : ℚ := radius p j / e
def xi (p : ℕ) [Fact p.Prime] (j : ℤ) : AinfC p := p - boxBracket p (radius p j)

theorem rad_pos : 0 < radius p j := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem rad_mul : (p : ℝ)^j * (radius p j : ℝ) = 1 := by
  rw [radius, Rat.cast_zpow, Rat.cast_natCast, zpow_neg, mul_inv_cancel₀]
  exact zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem depth_mul (e : ℕ) : (p : ℝ)^j * (depth p j e : ℝ) = 1 / e := by
  rw [depth, Rat.cast_div, Rat.cast_natCast, ← mul_div_assoc, rad_mul]

theorem eval_motion_here (π : 𝓞 K) (y : A) [NumberField K] :
    eval p σ j (motion p (sheet p σ j) π y) = σ π - Θ j y := by
  rw [motion, map_add, map_sub, map_one, idem_same, sub_self, zero_add,
    map_mul, idem_same, one_mul, map_sub, eval_left, eval_right]

theorem xi_letter : BoxLetter p (xi p j) := boxLetter_p_sub p (rad_pos j)

theorem xi_dvd (a : A) : xi p j ∣ a ↔ eval p σ j (L a) = 0 := by
  rw [eval_left]; exact (boxEval_thetaIterate p j).dvd _

variable {σ} {π : 𝓞 K} {e : ℕ}

theorem depth_pos (hu : Uniform σ π e) : 0 < depth p j e :=
  div_pos (rad_pos j) (by exact_mod_cast hu.pos)

theorem lift_uniform (hu : Uniform σ π e) :
    ∃ y, Associated (boxBracket p (depth p j e)) y ∧ (Θ j y : C) = σ π := by
  apply (boxEval_thetaIterate p j).lift_associated
  rw [hu.norm, ← depth_mul j e (p := p)]
  exact (boxEval_thetaIterate p j).scale (depth_pos j hu).le

variable [NumberField K]

theorem motion_kernel (hu : Uniform σ π e) {y : A} {d : ℚ} (hd : 0 < d)
    (hy : boxBracket p d ∣ y) (hz : (Θ j y : C) = σ π) (t : T) :
    eval p σ j t = 0 ↔ motion p (sheet p σ j) π y ∣ t := by
  have hm := model j hu
  have hi := hm.motionInfo hd hy
  have hz' (u : T) (h : motion p (sheet p σ j) π y ∣ u) : eval p σ j u = 0 := by
    have hh := map_dvd (eval p σ j) h
    rwa [eval_motion_here, hz, sub_self, zero_dvd_iff] at hh
  let b := (sheetPoly p (sheet p σ j) π).eval y
  have ha : Associated (xi p j) b :=
    (xi_letter j).word.associated_of_dvd (hm.evalLetter hd hy).word
      ((xi_dvd σ j b).mpr (hz' _ ((hi.dvd_left b).mpr dvd_rfl)))
  refine ⟨fun ht ↦ ?_, hz' _⟩
  obtain ⟨a,hta⟩ := hi.letter.lift t
  rw [← sub_add_cancel t (L a)]
  apply dvd_add hta
  rw [hi.dvd_left]
  apply dvd_trans ha.symm.dvd
  have he := hz' _ hta
  rw [xi_dvd σ j]
  rwa [map_sub, ht, zero_sub, neg_eq_zero] at he

theorem dvd (σ : K →+* C) (j : ℤ) (t : T) :
    branch p σ j ∣ t ↔ eval p σ j t = 0 := by
  let P (b : T) := ∀ u : T, eval p σ j u = 0 ↔ b ∣ u
  obtain ⟨π,e,hu⟩ := uniform_exists σ
  obtain ⟨y,hy,hz⟩ := lift_uniform j hu
  exact ((pickAux P).2 ⟨_, motion_kernel j hu (depth_pos j hu) hy.dvd hz⟩ t).symm

theorem assoc (hu : Uniform σ π e) {y : A} {d : ℚ} (hd : 0 < d)
    (hy : boxBracket p d ∣ y) (hz : (Θ j y : C) = σ π) :
    Associated (motion p (sheet p σ j) π y) (branch p σ j) := by
  have he (t) := (dvd σ j t).trans (motion_kernel j hu hd hy hz t)
  exact assoc_of_regular_dvd ((model j hu).motionInfo hd hy).letter.regular
    ((he _).mp dvd_rfl) ((he _).mpr dvd_rfl)

variable (σ)

theorem letter : BoxLetter p (branch p σ j) := by
  obtain ⟨π,e,hu⟩ := uniform_exists σ
  obtain ⟨y,hy,hz⟩ := lift_uniform j hu
  have hd := depth_pos j hu
  exact ((model j hu).motionInfo hd hy.dvd).letter.associated (assoc j hu hd hy.dvd hz)

theorem eval_branch : eval p σ j (branch p σ j) = 0 :=
  (dvd σ j _).mp dvd_rfl

theorem off : branch p σ j ∣ 1 - sheetIdem p (sheet p σ j) := by
  rw [dvd, map_sub, map_one, idem_same, sub_self]

theorem boxEval : BoxEval p (branch p σ j) (eval p σ j) ((p : ℝ)^j) where
  dvd := dvd σ j
  bound := bound σ j
  surj x hx := by obtain ⟨a,ha⟩ := surj_left σ j x hx; exact ⟨_,ha⟩
  pos := (boxEval_thetaIterate p j).pos
  scale {r} hr := by
    rw [boxScale, eval_left]
    exact (boxEval_thetaIterate p j).scale hr

theorem prime : Prime (branch p σ j) := by
  let := (eval p σ j).domain_nontrivial
  refine ⟨(letter σ j).regular.ne_zero,(boxEval σ j).not_unit, fun a b ↦ ?_⟩
  rw [dvd, dvd, dvd, map_mul, mul_eq_zero]
  exact id

theorem phi_branch (i : ℤ) :
    Associated (phi p K i (branch p σ j)) (branch p σ (j-i)) := by
  have he (t : T) : branch p σ (j-i) ∣ t ↔ phi p K i (branch p σ j) ∣ t := by
    obtain ⟨t,rfl⟩ := (phi p K i).surjective t
    rw [dvd, eval_phi, map_dvd_iff, dvd]
  exact (assoc_of_regular_dvd (letter σ (j-i)).regular
    ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)).symm

end

/-!
# Branch API proof: match formulas
-/

section

variable [NumberField K] {τ : K →+* Cp p} {k : ℤ}

theorem match_p : BoxMatch p (branch p σ j) (p : T) (radius p j) := by
  rw [(boxEval σ j).match_iff, map_natCast, norm_p, rad_mul]
  simp [pRad, Real.rpow_neg (Nat.cast_nonneg _)]

variable {σ j}

theorem match_diff (hs : sheet p σ j ≠ sheet p τ k) :
    BoxMatch p (branch p σ j) (branch p τ k) 0 := by
  rw [(boxEval σ j).match_iff, Rat.cast_zero, mul_zero, pRad_zero]
  apply le_antisymm (bound ..)
  have h := (boxEval σ j).norm_le_of_dvd (off τ k)
  rwa [map_sub, map_one, idem_diff σ j hs, sub_zero, norm_one] at h

theorem eval_diff_le (σ τ : K →+* C) (j : ℤ) (x : 𝓞 K) :
    ‖σ x - τ x‖ ≤ ‖eval p σ j (branch p τ j)‖ := by
  obtain ⟨a,ha⟩ := surj_left τ j _ (norm_integer_le_one τ x)
  have hd : branch p τ j ∣ R x - L a := by
    rw [dvd, map_sub, eval_right, ha, sub_self]
  have h := (boxEval σ j).norm_le_of_dvd hd
  rwa [map_sub, eval_right, eval_left, ← eval_left p τ, ha] at h

theorem not_dvd (hne : σ ≠ τ) (j : ℤ) :
    ¬ branch p σ j ∣ branch p τ j := by
  rw [dvd]
  intro he
  apply hne
  apply IsFractionRing.ringHom_ext («A» := 𝓞 K)
  intro x
  have h := eval_diff_le σ τ j x
  rwa [he, norm_zero, norm_le_zero_iff, sub_eq_zero] at h

variable {π : 𝓞 K} {e : ℕ}

theorem eval_via_motion (hu : Uniform σ π e) (hs : sheet p σ j = sheet p τ k) :
    ∃ y, Associated (boxBracket p (depth p k e)) y ∧ (Θ k y : C) = τ π ∧
      ‖eval p σ j (branch p τ k)‖ = ‖σ π - Θ j y‖ := by
  have hu' := uniform hu hs
  obtain ⟨y,hy,hz⟩ := lift_uniform k hu'
  refine ⟨y,hy,hz,?_⟩
  rw [← (boxEval σ j).norm_eq (assoc k hu' (depth_pos k hu') hy.dvd hz),
    ← hs, eval_motion_here]

theorem eval_same (hu : Uniform σ π e) (hs : sheet p σ j = sheet p τ j) :
    ‖eval p σ j (branch p τ j)‖ = ‖σ π - τ π‖ := by
  obtain ⟨y,-,hz,he⟩ := eval_via_motion hu hs
  rwa [hz] at he

theorem max_diff (hu : Uniform σ π e) (hs : sheet p σ j = sheet p τ j) (x : 𝓞 K) :
    ‖σ x - τ x‖ ≤ ‖σ π - τ π‖ := by
  rw [← eval_same hu hs]
  exact eval_diff_le ..

theorem match_eq_index (hu : Uniform σ π e) (hs : sheet p σ j = sheet p τ j) (r : ℚ) :
    BoxMatch p (branch p σ j) (branch p τ j) r ↔
      ‖σ π - τ π‖ = pRad p ((p : ℝ)^j * r) := by
  rw [(boxEval σ j).match_iff, eval_same hu hs]

theorem match_smaller (hu : Uniform σ π e) (hs : sheet p σ j = sheet p τ k)
    (hr : radius p j < radius p k) :
    BoxMatch p (branch p σ j) (branch p τ k) (depth p j e) := by
  obtain ⟨y,hy,-,he⟩ := eval_via_motion hu hs
  rw [(boxEval σ j).match_iff, he, depth_mul, ← hu.norm]
  have hn : ‖(Θ j y : C)‖ = pRad p ((p : ℝ)^j * (depth p k e : ℝ)) :=
    ((boxEval_thetaIterate p j).norm_eq hy.symm).trans
      ((boxEval_thetaIterate p j).scale (depth_pos k hu).le)
  have hlt : ‖(Θ j y : C)‖ < ‖σ π‖ := by
    have hd : depth p j e < depth p k e :=
      div_lt_div_of_pos_right hr (by exact_mod_cast hu.pos)
    rw [hn, hu.norm, pRad_lt_pRad, ← depth_mul j (p := p)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hd) (boxEval σ j).pos
  rw [← norm_neg] at hlt
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le]

theorem match_diff_index (hu : Uniform σ π e) (hs : sheet p σ j = sheet p τ k)
    (hne : j ≠ k) :
    BoxMatch p (branch p σ j) (branch p τ k) (min (radius p j) (radius p k) / e) := by
  have hp : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr : radius p j ≠ radius p k :=
    fun he ↦ hne (neg_injective ((zpow_right_strictMono₀ hp).injective he))
  rcases hr.lt_or_gt with h|h
  · rw [min_eq_left h.le]
    exact match_smaller hu hs h
  · rw [min_eq_right h.le]
    exact (match_smaller (uniform hu hs) hs.symm h).symm (letter ..) (letter ..)

end

/-!
# Branch API proof: product and multiplicity

The product divisibilities are immediate from evaluation. The products
have the correct word length by freeness, so divisibility is association.
For sheet multiplicities we read off the sheet digit's total match cost.
-/

section

variable [NumberField K] {ι : Type*}

theorem prod_dvd (s : Finset ι) {f : ι → K →+* C} (hf : Function.Injective f)
    (t : T) (h : ∀ i ∈ s, branch p (f i) j ∣ t) :
    (∏ i ∈ s, branch p (f i) j) ∣ t := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨u,rfl⟩ := h i (Finset.mem_insert_self ..)
    rw [Finset.prod_insert hi]
    refine mul_dvd_mul_left _ (ih u fun k hk ↦ ?_)
    apply ((prime (f k) j).dvd_or_dvd (h k (Finset.mem_insert_of_mem hk))).resolve_left
    have hki : k ≠ i := fun he ↦ hi (he ▸ hk)
    exact not_dvd (hf.ne hki) j

theorem prod_assoc [Fintype ι] {f : ι → K →+* C} (hf : Function.Injective f)
    (t : T) (hw : BoxWord p t (Fintype.card ι))
    (h : ∀ i, eval p (f i) j t = 0) :
    Associated (∏ i, branch p (f i) j) t := by
  refine BoxWord.associated_of_dvd ?_ hw (prod_dvd j _ hf _ (fun i _ ↦ (dvd ..).mpr (h i)))
  simpa using BoxWord.prod Finset.univ (fun i _ ↦ (letter (f i) j).word)

variable (p K) in
theorem product [Fintype (K →+* C)] :
    Associated (∏ τ : K →+* C, branch p τ j) (L (xi p j)) := by
  refine prod_assoc j Function.injective_id _ ?_ (fun τ ↦ (xi_dvd τ j _).mp dvd_rfl)
  have hc : Fintype.card (K →+* C) = Module.finrank ℚ K := by
    convert Embeddings.card K C using 2
  rw [hc]
  simpa using (xi_letter (p := p) j).word.order K

section extension

variable {F : Type} [Field F] [NumberField F]

omit [NumberField K] [NumberField F] in
theorem eval_map (f : K →+* F) (τ : F →+* C) (t : T) :
    eval p τ j (map p f t) = eval p (τ.comp f) j t := by
  induction t using ind with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tensor =>
    rw [map_mul, AlgHom.commutes, map_right, map_mul, map_mul, eval_left,
      eval_left, eval_right, eval_right]
    rfl

theorem card_ext [Algebra K F]
    [Fintype {τ : F →+* C // τ.comp (algebraMap K F) = σ}] :
    Fintype.card {τ : F →+* C // τ.comp (algebraMap K F) = σ} = Module.finrank K F := by
  let := σ.toAlgebra
  rw [← AlgHom.card K F C]
  exact Fintype.card_congr
    { toFun := fun τ ↦ { τ.1 with commutes' := DFunLike.congr_fun τ.2 }
      invFun := fun τ ↦ ⟨τ.toRingHom,RingHom.ext τ.commutes⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem extension (f : K →+* F) [Fintype {τ : F →+* C // τ.comp f = σ}] :
    Associated (∏ τ : {τ : F →+* C // τ.comp f = σ}, branch p τ.1 j)
      (map p f (branch p σ j)) := by
  refine prod_assoc j Subtype.val_injective _ ?_ (fun τ ↦ ?_)
  · let := f.toAlgebra
    change BoxWord p (map p (algebraMap K F) _)
      (Fintype.card {τ : F →+* C // τ.comp (algebraMap K F) = σ})
    rw [card_ext]
    simpa using (letter σ j).word.orderMap F
  · rw [eval_map, τ.2, eval_branch]

end extension

theorem cover (I : Ideal T) (hI : I.IsMaximal) :
    ∃ τ, (I : Set T) = sheet p τ j := by
  have hx : L (xi p j) ∈ I := by
    change xi p j ∈ I.under A
    rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under ..)]
    exact (boxEval_thetaIterate p j).not_unit
  have hm := I.mem_of_dvd (product p K j).symm.dvd hx
  obtain ⟨τ,-,hτ⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  refine ⟨τ, ((iso τ j).isolates I hI).mp (fun h ↦ ?_)⟩
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one, ← sub_add_cancel 1 (sheetIdem p (sheet p τ j))]
  exact I.add_mem (I.mem_of_dvd (off τ j) hτ) h

theorem sheet_represent (i : ℤ) : ∃ τ, sheet p τ i = sheet p σ j := by
  obtain ⟨τ,hτ⟩ := cover i _ (res_max σ j)
  exact ⟨τ,hτ.symm.trans (res_ker σ j)⟩

variable {σ} {π : 𝓞 K} {e : ℕ}
local notation "D" => motion p (sheet p σ j) π 0

theorem digit_p (hu : Uniform σ π e) : D ∣ (p : T) := by
  have he : ‖σ ((p : 𝓞 K) : K)‖ ≤ pRad p ((e : ℝ)/e) := by
    change ‖σ (algebraMap (𝓞 K) K _)‖ ≤ _
    rw [map_natCast, map_natCast, norm_p, div_self (by exact_mod_cast hu.pos.ne')]
    simp [pRad, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [← map_natCast R]
  exact dvd_trans (dvd_pow_self _ hu.pos.ne') ((digit_dvd j hu e p).mpr he)

theorem digit_xi (hu : Uniform σ π e) (i : ℤ) :
    BoxMatch p D (L (xi p i)) (radius p i) := by
  have hm : BoxMatch p D (-(L (xi p i))) (radius p i) := by
    refine ⟨(rad_pos i).le, ?_⟩
    rw [boxSlice, boxPair_comm, boxPair_comm D]
    apply boxPair_congr
    rw [xi, map_sub, neg_sub, boxScale, map_natCast, sub_right_comm, sub_self,
      zero_sub, dvd_neg]
    exact digit_p j hu
  exact hm.associated (Associated.refl _) ⟨-1,by simp⟩

theorem multiplicity (hu : Uniform σ π e) (i : ℤ) :
    Nat.card {τ // sheet p τ i = sheet p σ j} = e := by
  classical
  let P (τ : K →+* C) := sheet p τ i = sheet p σ j
  let r τ := if P τ then depth p i e else 0
  have hl : BoxLetter p D :=
    ((model j hu).motionInfo zero_lt_one (dvd_zero _)).letter
  have hm (τ) : BoxMatch p D (branch p τ i) (r τ) := by
    apply BoxMatch.symm _ (letter τ i) hl
    rw [(boxEval τ i).match_iff]
    unfold r P
    split
    next hs =>
      rw [depth_mul, ← hs, eval_motion_here, map_zero]
      simpa using (uniform hu hs.symm).norm
    next hs =>
      simp [motion, idem_diff τ i hs]
  have he : ∑ τ, r τ = radius p i :=
    BoxMatch.unique ((BoxMatch.prod Finset.univ (fun τ _ ↦ hm τ)).associated
      (Associated.refl _) (product p K i)) hl (digit_xi j hu i)
  change Nat.card {τ // P τ} = e
  unfold r at he
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at he
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast hu.pos.ne'
  rw [depth, ← mul_div_assoc, div_eq_iff he', mul_comm (radius p i)] at he
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast mul_right_cancel₀ (rad_pos i).ne' he

end

end AinfOrder.BranchProof
end OAI.ArithmeticGeometry.Langlands
