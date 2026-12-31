module

public import OAI.NumberTheory.Langlands.Digit.PeriodAPI

/-!
# Frobenius action by fractions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.PeriodProof

open ArithmeticGeometry.Langlands


set_option autoImplicit false

open Function Set

variable {p : ℕ} [Fact p.Prime] {D E : Type} [AddCommGroup D] [AddCommGroup E]

open scoped TensorProduct

lemma frob_gen (j : ℤ) (r : AinfC p) (x : D) :
    DA.frob p D j (r • DA.ι p x) = boxPhi p j r • DA.ι p x := by
  change TensorProduct.map (boxPhi p j).toAddEquiv.toAddMonoidHom.toIntLinearMap LinearMap.id
    (r • ((1 : AinfC p) ⊗ₜ[ℤ] x)) = boxPhi p j r • ((1 : AinfC p) ⊗ₜ[ℤ] x)
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, TensorProduct.map_tmul]
  rfl

lemma frob_ι (j : ℤ) (x : D) : DA.frob p D j (DA.ι p x) = DA.ι p x := by
  simpa only [map_one, one_smul] using frob_gen (p := p) j 1 x

lemma frob_smul (j : ℤ) (r : AinfC p) (x : DA p D) :
    DA.frob p D j (r • x) = boxPhi p j r • DA.frob p D j x := by
  induction x using DA.induction_on with
  | smul => rw [← mul_smul, frob_gen, frob_gen, map_mul, mul_smul]
  | add _ _ ih ih' => rw [smul_add, map_add, map_add, ih, ih', smul_add]

lemma frob_zero (x : DA p D) : DA.frob p D 0 x = x := by
  induction x using DA.induction_on with
  | smul => rw [frob_gen, boxPhi_zero]; rfl
  | add _ _ ih ih' => rw [map_add, ih, ih']

lemma frob_add (i j : ℤ) (x : DA p D) :
    DA.frob p D (i+j) x = DA.frob p D i (DA.frob p D j x) := by
  induction x using DA.induction_on with
  | smul => rw [frob_gen, frob_gen, frob_gen, boxPhi_add_apply]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']

lemma frob_map (f : D →+ E) (j : ℤ) (x : DA p D) :
    DA.frob p E j (DA.map p f x) = DA.map p f (DA.frob p D j x) := by
  induction x using DA.induction_on with
  | smul => rw [frob_gen, map_smul, map_smul (DA.map p f), DA.map_ι, frob_gen]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, map_add, ih, ih']

abbrev frac (q : ℚ) : DA p D →ₗ[AinfC p] DLoc p D :=
  qmul p _ q ∘ₗ inc p _

lemma asFrac (z : DLoc p D) : ∃ q x, z = frac q x := by
  obtain ⟨n,x,h⟩ := exists_denom z
  refine ⟨-(n:ℚ), x, ?_⟩
  rw [frac, LinearMap.comp_apply, ← h, ← qmul_of_nonneg (by positivity), qmul_neg_left]

lemma lower {q r : ℚ} (h : q ≤ r) (x : DA p D) :
    frac q (boxBracket p (r-q) • x) = frac r x := by
  rw [frac, LinearMap.comp_apply, map_smul, ← qmul_of_nonneg (sub_nonneg.mpr h),
    ← qmul_add, add_sub_cancel]
  rfl

lemma asFrac₂ (z w : DLoc p D) : ∃ q x y, z = frac q x ∧ w = frac q y := by
  obtain ⟨q,x,rfl⟩ := asFrac z
  obtain ⟨r,y,rfl⟩ := asFrac w
  exact ⟨min q r, _, _, (lower (min_le_left ..) _).symm, (lower (min_le_right ..) _).symm⟩

variable [Finite D] [PPower p D]

lemma pos (p : ℕ) [Fact p.Prime] : 0 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos

private lemma compat (j : ℤ) {q r : ℚ} {x y : DA p D} (h : frac q x = frac r y) :
    frac ((p:ℚ)^j * q) (DA.frob p D j x) = frac ((p:ℚ)^j * r) (DA.frob p D j y) := by
  wlog le : q ≤ r
  · exact (this j h.symm (le_of_not_ge le)).symm
  have i : Injective (frac (p := p) (D := D) q) :=
    (qmul_bijective ..).injective.comp (DA.inc_injective ..)
  rw [i (h.trans (lower le y).symm), frob_smul, boxPhi_boxBracket, mul_sub,
    lower (mul_le_mul_of_nonneg_left le (zpow_pos (pos p) j).le)]

lemma works (j : ℤ) : IsLocFrob p D j (locFrob j) := by
  apply Classical.epsilon_spec
  choose q x hx using (asFrac (p := p) (D := D))
  let f z := frac ((p:ℚ)^j * q z) (DA.frob p D j (x z))
  have h (q' x') : f (frac q' x') = frac ((p:ℚ)^j * q') (DA.frob p D j x') :=
    compat j (hx _).symm
  refine ⟨⟨⟨f,?_⟩,?_⟩, h⟩
  · simpa using h 0 0
  · intro z w
    obtain ⟨q',y,t,rfl,rfl⟩ := asFrac₂ z w
    change f _ = f _ + f _
    rw [← map_add, h, h, h, map_add, map_add]

lemma fr (j : ℤ) (q : ℚ) (x : DA p D) :
    locFrob j (frac q x) = frac ((p:ℚ)^j * q) (DA.frob p D j x) :=
  works j q x

lemma locFrob_inc (j : ℤ) (x : DA p D) :
    locFrob j (inc p _ x) = inc p _ (DA.frob p D j x) := by
  simpa only [mul_zero, frac, LinearMap.comp_apply, qmul_zero] using fr j 0 x

lemma locFrob_smul (j : ℤ) (r : AinfC p) (x : DLoc p D) :
    locFrob j (r • x) = boxPhi p j r • locFrob j x := by
  obtain ⟨_,_,rfl⟩ := asFrac x
  rw [← map_smul, fr, fr, frob_smul, map_smul]

lemma locFrob_qmul (j : ℤ) (q : ℚ) (x : DLoc p D) :
    locFrob j (qmul p _ q x) = qmul p _ ((p : ℚ)^j * q) (locFrob j x) := by
  obtain ⟨_,_,rfl⟩ := asFrac x
  simp only [frac, LinearMap.comp_apply, ← qmul_add]
  rw [works j, works j, mul_add, qmul_add]

lemma locFrob_zero (x : DLoc p D) : locFrob 0 x = x := by
  obtain ⟨_,_,rfl⟩ := asFrac x
  rw [fr, zpow_zero, one_mul, frob_zero]

lemma locFrob_add (i j : ℤ) (x : DLoc p D) : locFrob (i+j) x = locFrob i (locFrob j x) := by
  obtain ⟨_,_,rfl⟩ := asFrac x
  rw [fr, fr, fr, frob_add, zpow_add₀ (pos p).ne', mul_assoc]

lemma locFrob_neg (j : ℤ) (x : DLoc p D) : locFrob (-j) (locFrob j x) = x := by
  rw [← locFrob_add, neg_add_cancel, locFrob_zero]

lemma onto (j : ℤ) : Surjective (locFrob (p := p) (D := D) j) :=
  fun x => ⟨locFrob (-j) x, by rw [← locFrob_add, add_neg_cancel, locFrob_zero]⟩

def lin (j : ℤ) :
    DLoc p D →ₛₗ[(boxPhi p j : AinfC p →+* AinfC p)] DLoc p D where
  toAddHom := (locFrob j).toAddHom
  map_smul' := locFrob_smul j

lemma inj (j : ℤ) : Injective (locFrob (p := p) (D := D) j) :=
  LeftInverse.injective (locFrob_neg j)

variable (U V : DRaw p D)

lemma eq_map (j : ℤ) : frobRaw j U = U.map (lin j) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨q,x,h,rfl⟩
    exact ⟨_, h, works j q x⟩
  · rintro _ ⟨x,h,rfl⟩
    obtain ⟨q,z,rfl⟩ := asFrac x
    exact Submodule.subset_span ⟨q,z,h,(fr j q z).symm⟩

lemma locFrob_mem {x : DLoc p D} {U : DRaw p D} {j : ℤ} :
    locFrob j x ∈ frobRaw j U ↔ x ∈ U := by
  rw [eq_map]
  constructor
  · rintro ⟨y,h,e⟩; rwa [← inj j e]
  · exact fun h => ⟨_,h,rfl⟩

lemma fg {U : DRaw p D} (h : U.FG) (j : ℤ) : (frobRaw j U).FG := by
  rw [eq_map]
  exact h.map _

lemma frobRaw_zero : frobRaw 0 U = U := by
  ext x
  simpa only [locFrob_zero] using (locFrob_mem (j := 0) (x := x) (U := U))

lemma frobRaw_add (i j : ℤ) : frobRaw (i+j) U = frobRaw i (frobRaw j U) := by
  ext x
  obtain ⟨_,rfl⟩ := onto (i+j) x
  rw [locFrob_mem, locFrob_add, locFrob_mem, locFrob_mem]

lemma frobRaw_le (j : ℤ) : frobRaw j U ≤ frobRaw j V ↔ U ≤ V := by
  constructor
  · exact fun h x hx => (locFrob_mem (j := j)).mp (h (locFrob_mem.mpr hx))
  · intro h x
    obtain ⟨_,rfl⟩ := onto j x
    rw [locFrob_mem, locFrob_mem]
    exact fun hx => h hx

def orderIso (j : ℤ) : DRaw p D ≃o DRaw p D where
  toFun := frobRaw j
  invFun := frobRaw (-j)
  left_inv x := by rw [← frobRaw_add, neg_add_cancel, frobRaw_zero]
  right_inv x := by rw [← frobRaw_add, add_neg_cancel, frobRaw_zero]
  map_rel_iff' := frobRaw_le _ _ j

lemma frobRaw_std (j : ℤ) : frobRaw j (std p (DA p D)) = std p _ := by
  rw [eq_map]
  ext y
  constructor
  · rintro ⟨_, ⟨x,rfl⟩,rfl⟩; exact ⟨_, (locFrob_inc j x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨_, ⟨DA.frob p D (-j) x, rfl⟩, ?_⟩
    change locFrob j _ = _
    rw [locFrob_inc, ← frob_add, add_neg_cancel, frob_zero]

lemma pz (p : ℕ) [Fact p.Prime] (j : ℤ) : 0 < (p:ℝ)^j :=
  (exp_period p j ▸ Real.exp_pos _)

lemma frobRaw_shift (j : ℤ) (t : ℝ) :
    frobRaw j (shift t U) = shift ((p : ℝ)^j * t) (frobRaw j U) := by
  ext x
  obtain ⟨z,rfl⟩ := onto j x
  have surj : Surjective (fun q => (p : ℚ)^j * q) := by
    intro q
    exact ⟨_, mul_inv_cancel_left₀ (zpow_pos (pos p) j).ne' q⟩
  rw [locFrob_mem, mem_shift, mem_shift]
  conv_rhs => rw [surj.exists]
  apply exists_congr
  intro q
  rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, mul_assoc,
    mul_le_mul_iff_right₀ (pz p j), mem_qshift, mem_qshift, ← mul_neg,
    ← locFrob_qmul, locFrob_mem]

variable [Finite E] [PPower p E]

lemma nat (j : ℤ) (f : D →+ E) (x : DLoc p D) :
    locFrob j (DA.loc p f x) = DA.loc p f (locFrob j x) := by
  obtain ⟨_,_,rfl⟩ := asFrac x
  rw [frac, LinearMap.comp_apply, map_qmul, locFrob_qmul, locFrob_qmul,
    DA.loc, locMap_inc, locFrob_inc, locFrob_inc, map_qmul, locMap_inc, frob_map]

lemma maps : PeriodMaps p D E where
  locFrob_loc := nat
  comap_frobRaw j f V := by
    ext x
    obtain ⟨_,rfl⟩ := onto j x
    rw [Submodule.mem_comap, ← nat, locFrob_mem, locFrob_mem, Submodule.mem_comap]
  map_frobRaw j f U := by
    ext x
    obtain ⟨_,rfl⟩ := onto j x
    rw [locFrob_mem]
    constructor
    · rintro ⟨y,h,e⟩
      obtain ⟨_,rfl⟩ := onto j y
      rw [← nat] at e
      exact ⟨_, locFrob_mem.mp h, inj j e⟩
    · rintro ⟨y,h,rfl⟩
      exact ⟨_, locFrob_mem.mpr h, (nat ..).symm⟩

end OAI.NumberTheory.Langlands.Digit.PeriodProof
