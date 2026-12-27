module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-! Logarithmic growth poles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Pole

variable {F : Level}

private lemma exists_growth_coe (a : F) :
    ∃ f : Place F →₀ ℝ, growth a = ofPlaces F f ∧
    ∀ v, f v = Real.log ‖algebraMap F v.Completion a‖ := by
  let f := Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log_norm a)
  refine ⟨f, ofFun_eq _ ?_, fun _ => rfl⟩
  rintro (x|z)
  · rw [ofPlaces_inl, Sum.elim_inl, AbsPlace.abs_coe]
    rfl
  · rw [ofPlaces_inr]
    rfl

lemma growth_inl (a) (x) : growth a (.inl x) = Real.log (x.abs a) := by
  obtain ⟨F,a,rfl⟩ := Level.exists_coe a
  obtain ⟨_,h,hf⟩ := exists_growth_coe a
  rw [h, ofPlaces_inl, hf, x.abs_coe]

@[simp] lemma isPin_growth (a) : (growth a).IsPin := by
  obtain ⟨F,a,rfl⟩ := Level.exists_coe a
  obtain ⟨_,h,_⟩ := exists_growth_coe a
  rw [h]; apply isPin_ofPlaces

@[simp] lemma growth_inr (a z) : growth a (.inr z) = 0 := isPin_growth a z

lemma growth_atLevel (a : F) : (growth a).AtLevel F := by
  obtain ⟨_,h,_⟩ := exists_growth_coe a
  rw [h]; apply atLevel_ofPlaces

lemma down_growth (a : F) (v : Place F) :
    (growth a).down F v = Real.log ‖algebraMap F v.Completion a‖ := by
  rw [down_eq, growth_inl, AbsPlace.abs_coe, Level.res_above]

/-- Product formula. -/
@[simp] lemma width_growth (a) : (growth a).width = 0 := by
  obtain ⟨F,a,rfl⟩ := Level.exists_coe a
  rw [← (isPin_growth _).pin_eq, (growth_atLevel a).width_pin]
  simp_rw [down_growth, Level.mass, ← mul_div_assoc, mul_comm (Real.log _)]
  simp_rw [div_eq_mul_inv]
  rw [← finsum_mul, Place.product_formula_log, zero_mul]

@[simp] lemma growth_zero : growth 0 = 0 := by apply ext' <;> simp [growth_inl]
@[simp] lemma growth_one : growth 1 = 0 := by apply ext' <;> simp [growth_inl]

@[simp] lemma growth_neg (a) : growth (-a) = growth a := by apply ext' <;> simp [growth_inl]

lemma growth_mul {a b} (ha : a ≠ 0) (hb : b ≠ 0) : growth (a*b) = growth a + growth b := by
  apply ext'
  · intro x; simp [growth_inl, Real.log_mul, ha, hb]
  · simp

@[simp] lemma growth_inv (a) : growth a⁻¹ = -growth a := by apply ext' <;> simp [growth_inl]

lemma growth_div {a b} (ha : a ≠ 0) (hb : b ≠ 0) : growth (a/b) = growth a - growth b := by
  rw [div_eq_mul_inv, growth_mul ha (inv_ne_zero hb), growth_inv, sub_eq_add_neg]

lemma growth_pow (a) (n : ℕ) : growth (a^n) = n • growth a := by
  apply ext' <;> simp [growth_inl, Real.log_pow]

lemma growth_zpow (a) (n : ℤ) : growth (a^n) = n • growth a := by
  apply ext' <;> simp [growth_inl, Real.log_zpow]

lemma growth_eq_zero_of_pow_eq_one {a} {n : ℕ} (hn : n ≠ 0) (h : a^n = 1) :
    growth a = 0 := by
  have hh := growth_pow a n
  rw [h, growth_one] at hh
  ext x
  simpa [hn] using congrArg (eval x) hh.symm

open Classical in
lemma H_inl (x : AbsPlace) : H (.inl x) = if x.IsArch then 1 else 0 :=
  atBase_inl _ _

/-- `p.Fits a`: log-growth bounded by `p` at all places.
Always true for zero (irrespective of the convention for `growth 0`).
Anchors are ignored here. -/
def Fits (p : Pole) (a : Qbar) : Prop := ∀ x : AbsPlace, x.abs a ≤ Real.exp (p (.inl x))

variable {a b : Qbar} {p q : Pole}

lemma fits_iff (ha : a ≠ 0) : p.Fits a ↔ growth a ≤ p.pin := by
  simp [Fits, le_iff, growth_inl, Real.log_le_iff_le_exp, AbsoluteValue.pos_iff, ha]

lemma atLevel_fits (hp : p.AtLevel F) (a : F) :
    p.Fits a ↔ ∀ v : Place F, ‖algebraMap F v.Completion a‖ ≤ Real.exp (p.down F v) := by
  constructor
  · intro h v
    obtain ⟨x,rfl⟩ := AbsPlace.surjective_res F v
    rw [hp.down_res, ← AbsPlace.abs_coe]
    exact h x
  · intro h x
    simpa [AbsPlace.abs_coe, hp.down_res] using h (x.res F)

namespace Fits

@[simp] lemma zero (p) : Fits p 0 := by intro; simp [Real.exp_nonneg]

lemma one : Fits 0 1 := by intro; simp

lemma self (a) : Fits (growth a) a := by
  rcases eq_or_ne a 0 with rfl|ha
  · exact zero _
  rw [fits_iff ha, (isPin_growth _).pin_eq]

lemma mono (h : p.Fits a) (hle : p ≤ q) : q.Fits a :=
  fun x => (h x).trans (Real.exp_le_exp.mpr (hle _))

lemma neg (h : p.Fits a) : p.Fits (-a) := fun x => by simpa using h x

lemma mul (h : p.Fits a) (k : q.Fits b) : (p+q).Fits (a*b) := by
  intro x
  rw [map_mul, add_apply, Real.exp_add]
  exact mul_le_mul (h x) (k x) (x.abs.nonneg _) (Real.exp_nonneg _)

lemma pow (h : p.Fits a) (n : ℕ) : (n • p).Fits (a^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

lemma inf (h : p.Fits a) (k : q.Fits a) : (p ⊓ q).Fits a := by
  intro x
  rw [inf_apply]
  rcases le_total (p (.inl x)) (q (.inl x)) with l|l
  · rw [inf_eq_left.mpr l]; exact h x
  · rw [inf_eq_right.mpr l]; exact k x

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Qbar} (h : ∀ i ∈ s, p.Fits (f i)) :
    (p + Real.log s.card • H).Fits (∑ i ∈ s, f i) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [Finset.sum_empty]
    exact zero _
  intro x
  rw [add_apply, smul_apply, H_inl]
  split
  · rw [mul_one, Real.exp_add, Real.exp_log (by exact_mod_cast hs.card_pos), mul_comm]
    exact (x.abs.sum_le ..).trans (by simpa using Finset.sum_le_sum (fun i hi => h i hi x))
  · rename_i hx
    rw [mul_zero, add_zero]
    exact AbsPlace.abs_sum_le_of_not_isArch hx (Real.exp_nonneg _) (fun i hi => h i hi x)

lemma add (h : p.Fits a) (k : p.Fits b) : (p + Real.log 2 • H).Fits (a+b) := by
  let f : Fin 2 → Qbar := fun i => if i = 0 then a else b
  have hf : ∀ i ∈ Finset.univ, p.Fits (f i) := by
    intro i _
    unfold f; split; exact h; exact k
  simpa [f, Fin.sum_univ_two] using sum hf

lemma sub (h : p.Fits a) (k : p.Fits b) : (p + Real.log 2 • H).Fits (a-b) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma width_nonneg (h : p.Fits a) (ha : a ≠ 0) : 0 ≤ p.pin.width := by
  simpa using width_le_width ((fits_iff ha).mp h)

lemma growth_le (h : p.Fits a) (hp : 0 ≤ p) : growth a ≤ p := by
  rcases eq_or_ne a 0 with rfl|ha
  · simpa
  exact ((fits_iff ha).mp h).trans (pin_le hp)

lemma hgt_le (h : p.Fits a) (hp : 0 ≤ p) : hgt a ≤ p.width :=
  width_le_width (sup_le (h.growth_le hp) hp)

end Fits

lemma fits_posPart_growth (a) : (growth a)⁺.Fits a := (Fits.self a).mono le_sup_left

lemma posPart_growth_intCast (n : ℤ) :
    (growth n)⁺ = Real.log |(n : ℝ)| • H := by
  obtain rfl|hn := eq_or_ne n 0
  · simp
  ext (x|z)
  · rw [posPart_apply, growth_inl, smul_apply, H_inl]
    split
    · rename_i hx
      rw [hx.abs_intCast, mul_one, posPart_eq_self]
      exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs hn)
    · rename_i hx
      rw [mul_zero, posPart_eq_zero]
      exact Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_intCast_le_one hx _)
  · simp [H]

lemma posPart_growth_natCast (n : ℕ) : (growth n)⁺ = Real.log n • H := by
  simpa using posPart_growth_intCast n

lemma fits_intCast (n : ℤ) : (Real.log |(n : ℝ)| • H).Fits n :=
  posPart_growth_intCast n ▸ fits_posPart_growth _

lemma fits_natCast (n : ℕ) : (Real.log n • H).Fits n :=
  posPart_growth_natCast n ▸ fits_posPart_growth _

end Pole

open Pole

lemma hgt_nonneg (a) : 0 ≤ hgt a := width_nonneg (posPart_nonneg _)
@[simp] lemma hgt_zero : hgt 0 = 0 := by simp [hgt]
@[simp] lemma hgt_one : hgt 1 = 0 := by simp [hgt]
@[simp] lemma hgt_neg (a) : hgt (-a) = hgt a := by simp [hgt]
@[simp] lemma hgt_intCast (n : ℤ) : hgt n = Real.log |(n : ℝ)| := by simp [hgt, posPart_growth_intCast]
@[simp] lemma hgt_natCast (n : ℕ) : hgt n = Real.log n := by simp [hgt, posPart_growth_natCast]

lemma hgt_eq_zero_of_pow_eq_one {a} {n : ℕ} (hn : n ≠ 0) (h : a^n = 1) : hgt a = 0 := by
  simp [hgt, growth_eq_zero_of_pow_eq_one hn h]

lemma width_negPart_growth (a) : (growth a)⁻.width = hgt a := by
  have h := congrArg width (posPart_sub_negPart (growth a))
  rw [width_sub, width_growth] at h
  exact (sub_eq_zero.mp h).symm

@[simp] lemma hgt_inv (a) : hgt a⁻¹ = hgt a := by
  rw [hgt, growth_inv, posPart_neg]
  exact width_negPart_growth a

lemma width_abs_growth (a) : |growth a|.width = 2 * hgt a := by
  rw [← posPart_add_negPart, width_add, width_negPart_growth, two_mul]
  rfl

lemma hgt_eq_zero (a) : hgt a = 0 ↔ growth a = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [hgt, h]⟩
  have e := eq_of_le_of_width_ge (abs_nonneg (growth a)) (by simp [width_abs_growth, h])
  ext x
  simpa using congrArg (eval x) e.symm

lemma hgt_pow (a) (n : ℕ) : hgt (a^n) = n * hgt a := by
  have e : (growth (a^n))⁺ = (n : ℝ) • (growth a)⁺ := by
    ext x
    simp [growth_pow, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]
  rw [hgt, hgt, e, width_smul]

lemma hgt_mul_le (a b) : hgt (a*b) ≤ hgt a + hgt b := by
  unfold hgt
  rw [← width_add]
  exact ((fits_posPart_growth a).mul (fits_posPart_growth b)).hgt_le
    (add_nonneg (posPart_nonneg _) (posPart_nonneg _))


lemma hgt_add_le (a b) : hgt (a+b) ≤ hgt a + hgt b + Real.log 2 := by
  have ha := fits_posPart_growth a
  have hb := fits_posPart_growth b
  let p := (growth a)⁺ + (growth b)⁺
  have hf : (p + Real.log 2 • H).Fits (a+b) :=
    (ha.mono (le_add_of_nonneg_right (posPart_nonneg _))).add
      (hb.mono (le_add_of_nonneg_left (posPart_nonneg _)))
  have hp : 0 ≤ p := add_nonneg (posPart_nonneg _) (posPart_nonneg _)
  simpa [p, hgt] using hf.hgt_le (add_nonneg hp
    (smul_nonneg (Real.log_nonneg (by norm_num)) H_nonneg))

lemma AbsPlace.finite_range_abs (a : Qbar) : (Set.range fun x : AbsPlace => x.abs a).Finite := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  apply ((growth a).finite_range.image Real.exp).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨_, ⟨.inl x, rfl⟩, by rw [growth_inl, Real.exp_log ((x.abs.pos_iff).mpr ha)]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
