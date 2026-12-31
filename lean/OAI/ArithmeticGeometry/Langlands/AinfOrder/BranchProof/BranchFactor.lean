module

public import OAI.ArithmeticGeometry.Langlands.IntegerMap
public import OAI.NumberTheory.Langlands.BallField
public import OAI.ArithmeticGeometry.Langlands.SheetFactor
public import OAI.ArithmeticGeometry.Langlands.AinfPhysicalLetter

public import OAI.ArithmeticGeometry.Langlands.PlaceNorm

/-!
# Branch API proof: evaluation and sheets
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

@[elab_as_elim]
theorem ind {motive : T → Prop} (t : T)
    (zero : motive 0)
    (tensor : ∀ a b, motive (L a * R b))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive t := by
  rw [← zero_add t]
  apply add 0 t zero
  obtain ⟨t,rfl⟩ := (Algebra.IsPushout.equiv ℤ A (𝓞 K) T).surjective t
  induction t with
  | tmul a b => rw [Algebra.IsPushout.equiv_tmul]; exact tensor a b
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

theorem bound (t : T) : ‖eval p σ j t‖ ≤ 1 := by
  induction t using ind with
  | zero => simp
  | tensor a b =>
    rw [map_mul, eval_left, eval_right, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Θ j a).property).trans (norm_integer_le_one σ b)
  | add _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

theorem surj_left (x : C) (hx : ‖x‖ ≤ 1) : ∃ a : A, eval p σ j (L a) = x := by
  obtain ⟨a,ha⟩ := (boxEval_thetaIterate p j).surj x hx
  exact ⟨a,(eval_left p σ j a).trans ha⟩

theorem eval_phi (i : ℤ) (t : T) :
    eval p σ (j-i) (phi p K i t) = eval p σ j t := by
  induction t using ind with
  | zero => simp
  | tensor a b =>
    rw [map_mul, phi_left, phi_right, map_mul, map_mul, eval_left, eval_right, eval_right,
      eval_left, ← theta_boxPhi, ← boxPhi_add_apply, sub_add_cancel, theta_boxPhi]
  | add => simp_all

open unitBall

def ballEval : T →+* unitBall C :=
  (eval p σ j).codRestrict _ (bound σ j)

def resEval : T →+* resField C :=
  (residue C).comp (ballEval σ j)

theorem res_surj_left (x : resField C) : ∃ a : A, resEval σ j (L a) = x := by
  obtain ⟨y,rfl⟩ := residue_surjective C x
  obtain ⟨a,ha⟩ := surj_left σ j y y.property
  exact ⟨a, congrArg (residue C) (show ballEval σ j _ = y from Subtype.ext ha)⟩

theorem res_zero (t : T) : resEval σ j t = 0 ↔ t ∈ sheet p σ j := residue_eq_zero

theorem res_max : (RingHom.ker (resEval σ j)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro x
  obtain ⟨a,ha⟩ := res_surj_left σ j x
  exact ⟨_,ha⟩

theorem norm_p : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Padic.norm_p]

local instance : CharP (resField C) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue C), residue_eq_zero]
  change ‖((p : unitBall C) : C)‖ < _
  simp only [Subring.coe_natCast, norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem res_left (a : A) : resEval σ j (L a) = residue C (Θ j a) :=
  congrArg (residue C) (show ballEval σ j (L a) = _ from Subtype.ext (eval_left p σ j _))

theorem res_theta (n : ℕ) (a : A) :
    residue C (Θ (j+n) a) = residue C (Θ j a) ^ (p^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : (p : A) ∣ boxPhi p 1 a - a ^ p := by
      rw [boxPhi_eq, zpow_one, boxP_dvd, ← WittVector.constantCoeff_apply,
        map_sub, map_pow]
      simp [WittVector.constantCoeff_apply]
    have h := map_dvd (residue C) (map_dvd (Θ (j+n)) hd)
    rw [map_natCast, map_natCast, CharP.cast_eq_zero, zero_dvd_iff,
      map_sub, map_pow, map_sub, map_pow, sub_eq_zero, ih,
      ← theta_boxPhi, ← boxPhi_add_apply, theta_boxPhi] at h
    rwa [Nat.cast_succ, ← add_assoc, pow_succ, pow_mul]

theorem sheet_iff (τ : K →+* Cp p) (k : ℤ) (hj : j ≤ k) :
    sheet p σ j = sheet p τ k ↔
      ∀ x : 𝓞 K, ‖τ x - (σ x) ^ (p ^ (k-j).toNat : ℕ)‖ < 1 := by
  let n := (k-j).toNat
  have hjk : j+n = k := by simp [n,Int.toNat_of_nonneg (sub_nonneg.mpr hj)]
  let F := iterateFrobenius (resField C) p n
  let g := F.comp (resEval σ j)
  have hl (a : A) : resEval τ k (L a) = g (L a) := by
    rw [res_left, ← hjk, res_theta]
    simp [g,F,iterateFrobenius_def,res_left]
  have hr (x : 𝓞 K) : resEval τ k (R x) = g (R x) ↔ ‖τ x - (σ x) ^ (p^n : ℕ)‖ < 1 := by
    rw [show g _ = resEval σ j (R x) ^ (p^n : ℕ) from iterateFrobenius_def ..]
    rw [← sub_eq_zero]
    change residue C (ballEval τ k (R x)) - residue C (ballEval σ j (R x)) ^ _ = 0 ↔ _
    rw [← map_pow, ← map_sub, residue_eq_zero]
    change ‖eval p τ k _ - eval p σ j _ ^ _‖ < _ ↔ _
    rw [eval_right, eval_right]
  constructor
  · intro h x
    rw [← hr]
    obtain ⟨a,ha⟩ := res_surj_left σ j (resEval σ j (R x))
    have he : resEval τ k (R x) = resEval τ k (L a) := by
      rw [← sub_eq_zero, ← map_sub, res_zero, ← h, ← res_zero, map_sub, ha, sub_self]
    rw [he, hl]
    exact congrArg F ha
  · intro h
    have he := hom_ext hl (fun x ↦ (hr x).mpr (h x))
    ext t
    rw [← res_zero, ← res_zero, he]
    exact (map_eq_zero F).symm

theorem res_ker : (RingHom.ker (resEval σ j) : Set T) = sheet p σ j :=
  Set.ext (res_zero σ j)

variable [NumberField K]

theorem iso : Isolated (sheet p σ j) := by
  rw [← res_ker]
  exact Isolated.of_maximal _ (res_max ..)

theorem idem_same : eval p σ j (sheetIdem p (sheet p σ j)) = 1 := by
  apply (IsIdempotentElem.iff_eq_zero_or_one.mp ((iso σ j).idem.map _)).resolve_left
  intro he
  apply ((iso σ j).isolates _ (res_max σ j)).mpr (res_ker ..)
  rw [RingHom.mem_ker, res_zero]
  change ‖eval p σ j _‖ < 1
  simp [he]

theorem idem_diff {τ : K →+* Cp p} {k : ℤ} (hs : sheet p σ j ≠ sheet p τ k) :
    eval p σ j (sheetIdem p (sheet p τ k)) = 0 := by
  apply (IsIdempotentElem.iff_eq_zero_or_one.mp ((iso τ k).idem.map _)).resolve_right
  intro he
  apply hs
  rw [← res_ker σ, ← (iso τ k).isolates _ (res_max σ j), RingHom.mem_ker, res_zero]
  change ¬ ‖eval p σ j _‖ < _
  simp [he]

theorem phi_idem (i : ℤ) :
    phi p K i (sheetIdem p (sheet p σ j)) = sheetIdem p (sheet p σ (j-i)) := by
  refine idem_eq_of_maximal ((iso σ j).idem.map _) (iso σ (j-i)).idem (fun I hI ↦ ?_)
  let J := I.comap (phi p K i)
  have hJ : J.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (phi p K i).surjective
  change sheetIdem p _ ∉ J ↔ _
  rw [(iso σ j).isolates J hJ, (iso σ (j-i)).isolates I hI, Set.ext_iff, Set.ext_iff]
  conv_rhs => rw [(phi p K i).surjective.forall]
  simp only [sheet, Set.mem_ofPred_eq, eval_phi]
  rfl

end

/-!
# Branch API proof: sheet presentation

We work in the factor B isolated by one idempotent, using only evaluations
to compare integers. To generate mod the uniformizer and maximal ideal of
A_inf, we show an integer b can be replaced by its residue using the relation
b^q - b. From here `EisensteinSetup` applies.
-/

section

variable [NumberField K]

theorem uniform_exists : ∃ π e, Uniform σ π e := by
  obtain ⟨v,hv⟩ := PlaceNorm.exists_place σ
  obtain ⟨π,h⟩ := hv.uniform_exists
  exact ⟨π,_,h⟩

variable {σ j} {π : 𝓞 K} {e : ℕ}

theorem uniform (hu : Uniform σ π e) {τ : K →+* Cp p} {k : ℤ}
    (hs : sheet p σ j = sheet p τ k) : Uniform τ π e := by
  obtain ⟨v,hv⟩ := PlaceNorm.exists_place σ
  have hτ : PlaceNorm v τ := by
    refine hv.of_equiv fun x ↦ ?_
    rw [← eval_right p τ k, ← eval_right p σ j]
    change R x ∈ sheet p τ k ↔ R x ∈ sheet p σ j
    rw [hs]
  exact hτ.uniform_iff.mpr (hv.uniform_iff.mp hu)

omit [NumberField K] in
theorem res_right (b : 𝓞 K) : resEval σ j (R b) = 0 ↔ ‖σ b‖ < 1 := by
  rw [res_zero, ← eval_right p σ j]
  rfl

theorem residue_card (σ : K →+* C) (j : ℤ) :
    ∃ q : ℕ, (q : resField C) = 0 ∧
      ∀ b : 𝓞 K, resEval σ j (R b) ^ q = resEval σ j (R b) := by
  obtain ⟨v,hv⟩ := PlaceNorm.exists_place σ
  let g := Ideal.Quotient.mk v.asIdeal
  let k := (𝓞 K) ⧸ v.asIdeal
  let : Field k := Ideal.Quotient.field _
  let : Fintype k := Fintype.ofFinite _
  refine ⟨Fintype.card k, ?_, fun b ↦ ?_⟩
  · rw [← map_natCast (resEval σ j), ← map_natCast R, res_right, ← hv.mem_iff,
      ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero k
  · rw [← sub_eq_zero, ← map_pow, ← map_sub, ← map_pow, ← map_sub, res_right,
      ← hv.mem_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    exact FiniteField.pow_card (K := k) (g b)

section factor

variable {B : Type} [CommRing B] [Algebra (AinfC p) B] {f : AinfOrder p K →ₐ[AinfC p] B}
  (h : IsFactor (sheet p σ j) f)

include h

omit [NumberField K] in
theorem unit_iff (t : T) : IsUnit (f t) ↔ resEval σ j t ≠ 0 := by
  rw [h.unit, ← res_zero]

theorem dvd_int (a b : 𝓞 K) : f (R a) ∣ f (R b) ↔ ‖σ b‖ ≤ ‖σ a‖ := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨t,rfl⟩ := h.surj c
    rw [← map_mul, h.eq] at hc
    apply_fun eval p σ j at hc
    rw [map_mul, idem_same, one_mul, eval_right, map_mul, idem_same, one_mul,
      map_mul, eval_right] at hc
    rw [hc,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bound σ j t)
  · intro he
    obtain ⟨x,y,hx,hxy⟩ := box_clear_den σ he
    have hu : IsUnit (f (R x)) := by
      rw [unit_iff h, ne_eq, res_right, hx]
      exact lt_irrefl _
    rw [← hu.dvd_mul_left, ← map_mul, ← map_mul, hxy, map_mul, map_mul]
    exact dvd_mul_left ..

theorem regP : IsRegular (p : B) := by
  rw [← map_natCast (algebraMap A B)]
  exact h.regular_left (IsRegular.of_ne_zero (boxP_prime p).ne_zero)

omit h [NumberField K] in
theorem norm_pow_int (hu : Uniform σ π e) (n : ℕ) :
    ‖σ ((π ^ n : 𝓞 K) : K)‖ = pRad p ((n : ℝ)/e) := by
  change ‖σ (algebraMap (𝓞 K) K _)‖ = _
  rw [map_pow, map_pow, norm_pow, show algebraMap (𝓞 K) K π = (π : K) from rfl, hu.norm]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_div, pRad_add]

theorem power (hu : Uniform σ π e) : Associated (p : B) (f (R π) ^ e) := by
  have he : ‖σ ((π ^ e : 𝓞 K) : K)‖ = ‖σ ((p : 𝓞 K) : K)‖ := by
    rw [norm_pow_int hu, div_self (by exact_mod_cast hu.pos.ne')]
    change _ = ‖σ (algebraMap (𝓞 K) K _)‖
    rw [map_natCast, map_natCast, norm_p]
    simp [pRad, Real.rpow_neg (Nat.cast_nonneg _)]
  apply assoc_of_regular_dvd (regP h)
  · simpa using (dvd_int h _ _).mpr he.le
  · simpa using (dvd_int h _ _).mpr he.ge

local notation "m" => Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)
local notation "I" => m ⊔ Ideal.span {f (R π)}

theorem span_int (hu : Uniform σ π e) (b : 𝓞 K) :
    ∃ a : A, f (R b - L a) ∈ I := by
  obtain ⟨a,ha⟩ := res_surj_left σ j (resEval σ j (R b))
  obtain ⟨q,hq,hres⟩ := residue_card σ j
  let s := (∑ i ∈ Finset.range q, (R b)^i * (L a)^(q-1-i)) - 1
  have hs : IsUnit (f s) := by
    rw [unit_iff h]
    simp only [s, map_sub, map_sum, map_mul, map_pow, ha, map_one, geom_sum₂_self, hq]
    simp
  have he : s * (R b - L a) = R (b^q-b) - L (a^q-a) := by
    rw [show s = _ - 1 from rfl, sub_mul, geom_sum₂_mul, map_sub, map_sub, map_pow, map_pow]
    ring
  use a
  rw [← Ideal.unit_mul_mem_iff_mem _ hs, ← map_mul, he, map_sub]
  apply Ideal.sub_mem
  · apply Submodule.mem_sup_right
    rw [Ideal.mem_span_singleton, dvd_int h]
    apply hu.maximal
    rw [← res_right (σ := σ) (j := j), map_sub, map_pow, map_sub, map_pow, hres, sub_self]
  · apply Submodule.mem_sup_left
    rw [f.commutes]
    apply Ideal.mem_map_of_mem
    intro hn
    apply ((hn.map L).map (resEval σ j)).ne_zero
    rw [map_sub, map_pow, map_sub, map_pow, ha, hres, sub_self]

theorem span_order (hu : Uniform σ π e) (t : T) :
    ∃ a : A, f (t - L a) ∈ I := by
  induction t using ind with
  | zero => exact ⟨0, by simp⟩
  | tensor a b =>
    obtain ⟨c,hc⟩ := span_int h hu b
    use a*c
    rw [map_mul, ← mul_sub, map_mul]
    exact Ideal.mul_mem_left _ _ hc
  | add _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    use a+b
    rw [map_add, add_sub_add_comm, map_add]
    exact Ideal.add_mem _ ha hb

theorem setup (hu : Uniform σ π e) : EisensteinSetup p (f (R π)) e where
  pos := hu.pos
  reg := regP h
  inj := h.injective
  power := power h hu
  span_mod b := by
    obtain ⟨t,rfl⟩ := h.surj b
    obtain ⟨a,ha⟩ := span_order h hu t
    obtain ⟨d,hd,c,hc,he⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hc
    refine ⟨a,c,?_⟩
    rw [← sub_sub, ← f.commutes, ← map_sub, ← he, add_sub_cancel_right]
    exact hd

end factor

variable (j)

theorem model (hu : Uniform σ π e) : SheetModel (sheet p σ j) π e := by
  obtain ⟨B,_,_,f,h⟩ := (iso σ j).exists_factor
  exact h.model _ _ (setup h hu)

theorem digit_dvd (hu : Uniform σ π e) (n : ℕ) (x : 𝓞 K) :
    motion p (sheet p σ j) π 0 ^ n ∣ R x ↔ ‖σ x‖ ≤ pRad p ((n : ℝ)/e) := by
  obtain ⟨B,_,_,f,h⟩ := (iso σ j).exists_factor
  rw [h.dvd_digit (model j hu), ← map_pow, ← map_pow, dvd_int h, norm_pow_int hu]

theorem digit_assoc (hu : Uniform σ π e) :
    Associated (motion p (sheet p σ j) π 0 ^ e)
      ((1 - sheetIdem p (sheet p σ j)) + sheetIdem p (sheet p σ j) * p) := by
  obtain ⟨B,_,_,f,h⟩ := (iso σ j).exists_factor
  exact h.assoc_digit (setup h hu)

end

end AinfOrder.BranchProof
end OAI.ArithmeticGeometry.Langlands
