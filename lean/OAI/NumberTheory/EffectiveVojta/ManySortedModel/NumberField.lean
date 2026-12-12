module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldLaws
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic

/-!
# Number field arithmetic in a many-sorted model

The number field laws give a step size at each finite place, a
lattice of finitely supported functions with a monotone linear
functional, the product formula and a ramification estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

/-- The basic number field theory. Used as `[M.Basic] [M.NumberFieldTheory K]`. -/
class NumberFieldTheory : Prop extends M.FieldLaws K, M.CostLaws K, M.MeanLaws K, M.ValueLaws K,
  M.PrimeLaws K, M.ChargeLaws K, M.HeightLaws K

variable [M.Basic] [M.NumberFieldTheory K]

/-! ## The vector lattice of costs -/

namespace Cost
variable {M K}

/-- `n • f` uses scalar multiplication by `n` cast into `M.R`. -/
instance : AddCommGroup (M.Cost K) :=
  letI : SMul ℕ (M.Cost K) := ⟨fun n f => (n : M.R) • f⟩
  letI : SMul ℤ (M.Cost K) := ⟨fun n f => (n : M.R) • f⟩
  Function.Injective.addCommGroup eval (fun _ _ h => ext (congrFun h))
    (funext zero_apply) (fun a b => funext (add_apply a b)) (fun a => funext (neg_apply a))
    (fun a b => funext (sub_apply a b))
    (fun a n => funext fun v => (smul_apply (n : M.R) a v).trans (nsmul_eq_mul ..).symm)
    (fun a n => funext fun v => (smul_apply (n : M.R) a v).trans (zsmul_eq_mul ..).symm)

instance : Module M.R (M.Cost K) :=
  let f : M.Cost K →+ (M.Place K → M.R) :=
    { toFun := eval, map_zero' := funext zero_apply
      map_add' := fun a b => funext (add_apply a b) }
  Function.Injective.module _ f (fun _ _ h => ext (congrFun h))
    (fun x a => funext (smul_apply x a))

instance : Lattice (M.Cost K) :=
  have h {a b : M.Cost K} : eval a ≤ eval b ↔ a ≤ b := le_iff.symm
  Function.Injective.lattice eval (fun _ _ h => ext (congrFun h)) h
    (by intro a b; rw [lt_iff_le_not_ge, h, h, lt_iff])
    (fun a b => funext (sup_apply a b)) (fun a b => funext (inf_apply a b))

instance : IsOrderedAddMonoid (M.Cost K) :=
  Function.Injective.isOrderedAddMonoid eval (fun a b => funext (add_apply a b)) le_iff.symm

omit [M.Basic] in
lemma nonneg_iff {a : M.Cost K} : 0 ≤ a ↔ ∀ v, 0 ≤ a v := by
  simp only [le_iff, zero_apply]

instance : IsOrderedModule M.R (M.Cost K) :=
  .of_smul_nonneg fun x hx a ha =>
    nonneg_iff.mpr fun v => by
      rw [smul_apply]
      exact mul_nonneg hx (nonneg_iff.mp ha v)

variable {ι : Type*}

@[simp] lemma nsmul_apply (n : ℕ) (a : M.Cost K) (v : M.Place K) :
    (n • a) v = n * a v := smul_apply _ _ _

@[simp] lemma abs_apply (a : M.Cost K) (v : M.Place K) : |a| v = |a v| := by
  rw [abs, sup_apply, neg_apply]
  rfl

@[simp] lemma sum_apply (s : Finset ι) (f : ι → M.Cost K) (v : M.Place K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  let g : M.Cost K →+ M.R :=
    { toFun := fun a => a v
      map_zero' := zero_apply v
      map_add' := fun a b => add_apply a b v }
  map_sum g f s

@[simp] lemma fold_sup_apply (s : Finset ι) (a : M.Cost K) (f : ι → M.Cost K) (v : M.Place K) :
    (s.fold max a f) v = s.fold max (a v) (fun i => f i v) :=
  (Finset.fold_hom (m := fun b : M.Cost K => b v) (fun b c => sup_apply b c v)).symm

@[simp] lemma sup'_apply {s : Finset ι} (hs : s.Nonempty) (f : ι → M.Cost K) (v : M.Place K) :
    (s.sup' hs f) v = s.sup' hs (fun i => f i v) :=
  let g : SupHom (M.Cost K) M.R := ⟨fun a => a v, fun a b => sup_apply a b v⟩
  map_finset_sup' g hs f

end Cost

/-! ## The mean -/

/-- Weighted sum, bundled as linear map. -/
def meanLinear : M.Cost K →ₗ[M.R] M.R where
  toFun := M.mean
  map_add' := mean_add
  map_smul' := mean_smul

variable {M K}

@[simp] lemma mean_zero : M.mean (0 : M.Cost K) = 0 := map_zero (M.meanLinear K)

@[simp] lemma mean_neg (a : M.Cost K) : M.mean (-a) = -M.mean a :=
  map_neg (M.meanLinear K) a

@[simp] lemma mean_sub (a b : M.Cost K) : M.mean (a - b) = M.mean a - M.mean b :=
  map_sub (M.meanLinear K) a b

@[simp] lemma mean_nsmul (n : ℕ) (a : M.Cost K) : M.mean (n • a) = n * M.mean a :=
  M.mean_smul (n : M.R) a

@[simp] lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → M.Cost K) :
    M.mean (∑ i ∈ s, f i) = ∑ i ∈ s, M.mean (f i) :=
  map_sum (M.meanLinear K) f s

lemma mean_nonneg {a : M.Cost K} (h : 0 ≤ a) : 0 ≤ M.mean a := by
  simpa only [mean_zero] using M.mean_mono h

open scoped Classical in
omit [M.Basic] in
lemma arch_apply (r : M.R) (v : M.Place K) :
    M.arch K r v = if v.IsInf then r else 0 :=
  (MeanLaws.arch_spec r v).elim iteInduction

open scoped Classical in
omit [M.Basic] in
lemma mask_apply (p : M.ty (K.place ⟶ₛ .prop))
    (a : M.Cost K) (v : M.Place K) :
    M.mask p a v = if p v then a v else 0 :=
  (MeanLaws.mask_spec p a v).elim iteInduction

lemma onSupport_apply (a : M.Cost K) (f) (v) :
    M.onSupport a f v = if a v = 0 then 0 else f v :=
  (MeanLaws.onSupport_spec a f v).elim iteInduction

lemma exists_mask (a b : M.Cost K) :
    ∃ d : M.Cost K, ∀ v, d v = if 0 < b v then a v else 0 := by
  obtain ⟨p, hp⟩ := M.internal_cost_lt 0 b
  exact ⟨M.mask p a, fun v => by simp only [mask_apply, hp, Cost.zero_apply]⟩

/-! ## Logarithms -/

namespace Place

variable (v : M.Place K)

/-- The absolute value, bundled. -/
def abv : AbsoluteValue (M.ty K) M.R where
  toFun := v.value
  nonneg' := ValueLaws.value_nonneg v
  eq_zero' := ValueLaws.value_eq_zero v
  map_mul' := ValueLaws.value_mul v
  add_le' := ValueLaws.value_add v

lemma isNonarchimedean (h : ¬ v.IsInf) : IsNonarchimedean v.abv :=
  ValueLaws.value_add_max v h

lemma abv_ofNat (h : v.IsInf) (n) : v.abv (M.ofNat n) = M.ofNat n :=
  PrimeLaws.value_ofNat v h n

end Place

lemma logAbs_apply (x : M.ty K) (v : M.Place K) : M.logAbs x v = M.log (v.abv x) :=
  ValueLaws.logAbs_apply' x v

@[simp] lemma logAbs_zero : M.logAbs (0 : M.ty K) = 0 := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_one : M.logAbs (1 : M.ty K) = 0 := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_neg (x : M.ty K) : M.logAbs (-x) = M.logAbs x := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_inv (x : M.ty K) : M.logAbs x⁻¹ = -M.logAbs x := by
  ext; simp [logAbs_apply, M.log_inv]

lemma logAbs_mul {x y : M.ty K} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.logAbs (x * y) = M.logAbs x + M.logAbs y := by
  ext v
  rw [logAbs_apply, map_mul, M.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne',
    Cost.add_apply, logAbs_apply, logAbs_apply]

lemma logAbs_div {x y : M.ty K} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.logAbs (x / y) = M.logAbs x - M.logAbs y := by
  rw [div_eq_mul_inv, M.logAbs_mul hx (inv_ne_zero hy), logAbs_inv, ← sub_eq_add_neg]

lemma logAbs_add_le {x y : M.ty K} (h : x + y ≠ 0) :
    M.logAbs (x + y) ≤ (M.logAbs x ⊔ M.logAbs y) + (0 ⊔ M.logAbs (2 : M.ty K)) := by
  refine Cost.le_iff.mpr fun v => ?_
  rw [Cost.add_apply, Cost.sup_apply, Cost.sup_apply, Cost.zero_apply]
  simp only [logAbs_apply]
  have hm : M.log (max (v.abv x) (v.abv y)) ≤ max (M.log (v.abv x)) (M.log (v.abv y)) :=
    max_rec' (fun t => M.log t ≤ _) le_sup_left le_sup_right
  have hpos := v.abv.pos h
  by_cases hv : v.IsInf
  · have hxy : v.abv (x + y) ≤ max (v.abv x) (v.abv y) * 2 :=
      (v.abv.add_le _ _).trans (by rw [mul_two]; exact add_le_add le_sup_left le_sup_right)
    have hmax := pos_of_mul_pos_left (hpos.trans_le hxy) zero_le_two
    have htwo : v.abv 2 = 2 := by simpa using v.abv_ofNat hv 2
    rw [htwo]
    refine (M.log_le_log hpos hxy).trans ?_
    rw [M.log_mul hmax.ne' two_ne_zero]
    exact add_le_add hm le_sup_right
  exact le_add_of_le_of_nonneg
    ((M.log_le_log hpos (v.isNonarchimedean hv _ _)).trans hm) le_sup_left

lemma mean_abs_logAbs (x : M.ty K) : M.mean |M.logAbs x| = 2 * M.height x :=
  HeightLaws.mean_abs_logAbs' x

lemma height_eq_mean (x : M.ty K) : M.height x = M.mean (M.logAbs x ⊔ 0) := by
  apply mul_left_cancel₀ (two_ne_zero' M.R)
  rw [← M.mean_abs_logAbs]
  simpa using congrArg M.mean (two_nsmul_sup_eq_add_add_abs_sub (M.logAbs x) 0).symm

/-! ## Charges -/

lemma disc_nonneg : 0 ≤ M.disc K :=
  (M.mean_nonneg M.ram_nonneg).trans M.mean_ram_le

lemma hit_apply (x : M.ty K) (v : M.Place K) :
    M.hit x v = if M.logAbs x v = 0 then 0 else v.step :=
  (ChargeLaws.hit_spec x v).elim iteInduction

lemma hit_nonneg (x : M.ty K) : 0 ≤ M.hit x :=
  Cost.nonneg_iff.mpr fun v => by rw [hit_apply]; exact ite_nonneg le_rfl v.step_nonneg

namespace Place

variable (v : M.Place K)

lemma hit_le_step (x : M.ty K) : M.hit x v ≤ v.step := by
  rw [hit_apply]
  split
  · exact v.step_nonneg
  · exact le_rfl

lemma step_le_abs_logAbs (x : M.ty K) : M.logAbs x v ≠ 0 → v.step ≤ |M.logAbs x v| :=
  ChargeLaws.step_le v x

lemma step_le_logP : v.step ≤ v.logP := by
  rw [← M.ram_add_step v]
  exact le_add_of_nonneg_left (Cost.nonneg_iff.mp M.ram_nonneg v)

lemma logP_nonneg : 0 ≤ v.logP := v.step_nonneg.trans v.step_le_logP

/-- Strictly less than one log-prime's worth? Then the tame ramification
charge suffices (all steps except the last). -/
lemma logAbs_lt_round (x : M.ty K) (h : M.logAbs x v < v.logP) :
    M.logAbs x v ≤ M.ram K v := by
  rcases le_or_gt (M.logAbs x v) 0 with h' | h'
  · exact h'.trans (Cost.nonneg_iff.mp M.ram_nonneg v)
  have hx : x ≠ 0 := by rintro rfl; simp at h'
  let p : M.ty K := M.ofNat v.prime
  have hp : p ≠ 0 := by
    intro hz
    apply (h'.trans h).ne'
    simpa [show M.ofNat v.prime = (0 : M.ty K) from hz] using v.logAbs_prime
  have hh := v.step_le_abs_logAbs (x * p)
  rw [M.logAbs_mul hx hp, Cost.add_apply, v.logAbs_prime, ← sub_eq_add_neg,
    abs_of_neg (sub_neg.mpr h)] at hh
  have hh := hh (sub_neg.mpr h).ne
  linarith only [hh, M.ram_add_step v]

end Place

lemma hit_le_abs_logAbs (x : M.ty K) : M.hit x ≤ |M.logAbs x| :=
  Cost.le_iff.mpr fun v => by
    rw [hit_apply, Cost.abs_apply]
    split
    · exact abs_nonneg _
    · exact v.step_le_abs_logAbs _ ‹_›

/-! ## Degree and the internal rationals -/

lemma Place.abs_logAbs_le (v : M.Place K) (x) :
    |M.logAbs x v| ≤ M.ofNat (M.degree K) * M.height x :=
  HeightLaws.abs_logAbs_le' v x

variable [M.NumberFieldTheory .rat] (v : M.Place .rat)

omit [M.Basic] in
lemma degree_rat : M.degree .rat = 1 := HeightLaws.degree_rat' (K := .rat)

lemma Place.abs_logAbs_rat_le (x) : |M.logAbs x v| ≤ M.height x := by
  simpa [M.degree_rat] using v.abs_logAbs_le x

lemma Place.step_rat : v.step = v.logP :=
  v.step_le_logP.antisymm (by simpa [M.degree_rat] using v.logP_le)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
