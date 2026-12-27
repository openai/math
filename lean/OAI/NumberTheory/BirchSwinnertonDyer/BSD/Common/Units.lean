module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
Divisors at finite places and principalization modulo places in S.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open NumberField FractionalIdeal Filter
open scoped nonZeroDivisors

namespace BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S T : Finset Nat.Primes}

@[expose]
def globalOrd (v : FPlace K) : Additive Kˣ →+ ℤ where
  toFun x := count K v.toPrime (spanSingleton (𝓞 K)⁰ (x.toMul : K))
  map_zero' := by simp [count_one]
  map_add' x y := by
    rw [toMul_add, Units.val_mul, ← spanSingleton_mul_spanSingleton]
    exact count_mul _ _ (spanSingleton_ne_zero_iff.mpr x.toMul.ne_zero)
      (spanSingleton_ne_zero_iff.mpr y.toMul.ne_zero)

lemma globalOrd_def (v : FPlace K) (x) :
    globalOrd v x = count K v.toPrime (spanSingleton (𝓞 K)⁰ (x.toMul : K)) := rfl

lemma globalOrd_cofinite (x : Additive Kˣ) :
    ∀ᶠ v in cofinite, globalOrd v x = 0 :=
  FPlace.equivPrime.injective.tendsto_cofinite.eventually (finite_factors _)

@[expose]
def sUnits (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) : AddSubgroup (Additive Kˣ) :=
  ⨅ (v : FPlace K) (_ : v.p ∉ S), (globalOrd v).ker

lemma mem_sUnits_ord {x : Additive Kˣ} :
    x ∈ sUnits K S ↔ ∀ (v : FPlace K), v.p ∉ S → globalOrd v x = 0 := by
  simp [sUnits]

lemma mem_sUnits_nsmul (n : ℕ) [NeZero n] {x : Additive Kˣ} :
    n • x ∈ sUnits K S ↔ x ∈ sUnits K S := by
  simp [mem_sUnits_ord, NeZero.ne n]

@[expose]
def PrincipalOut (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) : Prop :=
  ∀ d : FPlace K →₀ ℤ, ∃ x, ∀ (v : FPlace K), v.p ∉ S → globalOrd v x = d v

lemma PrincipalOut.mono (h : PrincipalOut K S) (hst : S ⊆ T) :
    PrincipalOut K T := fun d ↦ (h d).imp fun _ hx v hv ↦ hx v (mt (@hst _) hv)

@[expose] def divisorOrd (K : Type) [Field K] [NumberField K] [Places K] :
    Additive Kˣ →+ (FPlace K →₀ ℤ) where
  toFun x := .ofSupportFinite (fun v ↦ globalOrd v x) (globalOrd_cofinite x)
  map_zero' := Finsupp.ext fun v ↦ map_zero (globalOrd v)
  map_add' x y := Finsupp.ext fun v ↦ map_add (globalOrd v) x y

lemma divisorOrd_apply (x) (v : FPlace K) :
    divisorOrd K x v = globalOrd v x := rfl

abbrev DivClass (K : Type) [Field K] [NumberField K] [Places K] :=
  (FPlace K →₀ ℤ) ⧸ (divisorOrd K).range

private lemma divClass_surj :
    ∃ f : ClassGroup (𝓞 K) → DivClass K, Function.Surjective f := by
  let I := (FractionalIdeal (𝓞 K)⁰ K)ˣ
  let d : I → FPlace K →₀ ℤ := fun i ↦
    .ofSupportFinite (fun v ↦ count K v.toPrime i)
      (FPlace.equivPrime.injective.tendsto_cofinite.eventually (finite_factors i.val))
  have hd : Function.Surjective d := by
    intro a
    let b := a.equivMapDomain FPlace.equivPrime
    let j : FractionalIdeal (𝓞 K)⁰ K := b.prod fun v n ↦ v.asIdeal ^ n
    have hj : j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦
      zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
    refine ⟨Units.mk0 _ hj, Finsupp.ext fun v ↦ (count_finsuppProd K v.toPrime b).trans ?_⟩
    simp [b, Finsupp.equivMapDomain_apply, FPlace.toPrime]
  let π : I → ClassGroup (𝓞 K) := (ClassGroup.equiv K).symm ∘ QuotientGroup.mk
  let q : I → DivClass K := QuotientAddGroup.mk ∘ d
  have H (i j : I) (h : π i = π j) : q i = q j := by
    obtain ⟨x, hx⟩ := QuotientGroup.eq.mp ((ClassGroup.equiv K).symm.injective h)
    apply QuotientAddGroup.eq.mpr
    refine ⟨Additive.ofMul x, Finsupp.ext fun v ↦ ?_⟩
    rw [divisorOrd_apply, globalOrd_def, toMul_ofMul, ← coe_toPrincipalIdeal,
      hx, Units.val_mul, Units.val_inv_eq_inv_val, count_mul _ _ (inv_ne_zero i.ne_zero) j.ne_zero,
      count_inv]
    rfl
  have hπ : Function.Surjective π :=
    (ClassGroup.equiv K).symm.surjective.comp QuotientGroup.mk_surjective
  refine ⟨q ∘ Function.surjInv hπ, fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨i, rfl⟩ := hd a
  exact ⟨π i, H _ i (Function.rightInverse_surjInv hπ _)⟩

lemma finite_divClass (K : Type) [Field K] [NumberField K] [Places K] : Finite (DivClass K) := by
  obtain ⟨f,hf⟩ := divClass_surj (K := K)
  exact Finite.of_surjective f hf

lemma exists_divisor_reps (K : Type) [Field K] [NumberField K] [Places K] :
    ∃ S : Finset (FPlace K →₀ ℤ), ∀ d : FPlace K →₀ ℤ,
      ∃ e ∈ S, ∃ x, ∀ v, globalOrd v x = d v - e v := by
  have := finite_divClass K
  let s : DivClass K → FPlace K →₀ ℤ := Quotient.out
  let hf := Set.finite_range s
  refine ⟨hf.toFinset, fun d ↦ ⟨s d, hf.mem_toFinset.mpr ⟨_,rfl⟩, ?_⟩⟩
  obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_iff_sub_mem (N := (divisorOrd K).range)).mp
    (show (d : DivClass K) = s d from (Quotient.out_eq _).symm)
  exact ⟨x, fun v ↦ (congrArg (· v) hx : divisorOrd K x v = _)⟩

lemma principalOut_rat (S) : PrincipalOut ℚ S := by
  have h : Subsingleton (ClassGroup (𝓞 ℚ)) := Fintype.card_le_one_iff_subsingleton.mp Rat.classNumber_eq.le
  obtain ⟨f,hf⟩ := divClass_surj (K := ℚ)
  have := hf.subsingleton
  intro d
  obtain ⟨x,hx⟩ := (QuotientAddGroup.eq_zero_iff d).mp (Subsingleton.elim (d : DivClass ℚ) 0)
  exact ⟨x, fun v _ ↦ congrArg (· v) hx⟩

lemma exists_principalOut (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes) :
    ∃ T, S ⊆ T ∧ PrincipalOut K T := by
  classical
  obtain ⟨U,hU⟩ := exists_divisor_reps K
  refine ⟨S ∪ U.biUnion fun d ↦ d.support.image FPlace.p, Finset.subset_union_left, fun d ↦ ?_⟩
  obtain ⟨e, he,x,hx⟩ := hU d
  refine ⟨x, fun v hv ↦ ?_⟩
  have hev : e v = 0 := by
    by_contra h
    exact hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e,he,Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)⟩))
  rw [hx, hev, sub_zero]

/-- Move a divisor modulo n to one with n-power multiple principal. -/
lemma divisor_primary_with (n m : ℕ) (hm : Nat.card (ClassGroup (𝓞 K)) ≤ m)
    (d : FPlace K →₀ ℤ) :
    ∃ (e : FPlace K →₀ ℤ) (x : Additive Kˣ), ∀ v,
      globalOrd v x = (n^m : ℕ) * (d v - (n : ℤ) * e v) := by
  let f : ℕ → DivClass K := fun i ↦ (n^i • d : FPlace K →₀ ℤ)
  have := finite_divClass K
  obtain ⟨i,j,hij,hi,h⟩ : ∃ i j, i < j ∧ i ≤ m ∧ f i = f j := by
    obtain ⟨g,hg⟩ := divClass_surj (K := K)
    have hle := (Nat.card_le_card_of_surjective g hg).trans hm
    let := Fintype.ofFinite (DivClass K)
    obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (m+1) => f i.val)
      (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega)
    exact hij.lt_or_gt.elim (fun a ↦ ⟨_,_,a,by omega,h⟩) (fun a ↦ ⟨_,_,a,by omega,h.symm⟩)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨x,hx⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
  rw [pow_add, pow_succ, mul_assoc, mul_smul, ← smul_sub, mul_smul] at hx
  refine ⟨n^k • d, n^(m-i) • x, fun v ↦ ?_⟩
  rw [← divisorOrd_apply, map_nsmul, hx, ← mul_smul, ← pow_add, Nat.sub_add_cancel hi]
  simp

lemma divisor_primary (n : ℕ) (d : FPlace K →₀ ℤ) :
    ∃ (i : ℕ) (e : FPlace K →₀ ℤ) (x : Additive Kˣ), ∀ v,
      globalOrd v x = (n^i : ℕ) * (d v - (n : ℤ) * e v) := by
  exact ⟨_, divisor_primary_with n _ le_rfl d⟩

open WithZero

lemma valuation_globalOrd (v : FPlace K) (x : Additive Kˣ) :
    v.toPrime.valuation K (x.toMul : K) = exp (-globalOrd v x) := by
  have aux (a : 𝓞 K) (ha : algebraMap (𝓞 K) K a ≠ 0) :
      v.toPrime.valuation K (algebraMap (𝓞 K) K a) =
        exp (-globalOrd v (Additive.ofMul (Units.mk0 _ ha))) := by
    have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h, map_zero])
    rw [v.toPrime.valuation_of_algebraMap, v.toPrime.intValuation_if_neg ha0, globalOrd_def,
      toMul_ofMul, Units.val_mk0, ← coeIdeal_span_singleton, count_coe]
    simp [ha0]
  obtain ⟨a,b,-,h⟩ := IsFractionRing.div_surjective (𝓞 K) (x.toMul : K)
  obtain ⟨ha,hb⟩ := div_ne_zero_iff.mp (h.symm ▸ x.toMul.ne_zero)
  have eq : Additive.ofMul (Units.mk0 _ ha) - Additive.ofMul (Units.mk0 _ hb) = x :=
    Additive.toMul.injective (Units.ext (by simpa using h))
  rw [← h, map_div₀, aux a ha, aux b hb, ← exp_sub, ← eq, map_sub]
  congr 1
  abel

lemma surjective_globalOrd (v : FPlace K) : Function.Surjective (globalOrd v) := by
  intro i
  obtain ⟨x,hx⟩ := v.toPrime.valuation_surjective K (exp (-i))
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact exp_ne_zero hx.symm
  refine ⟨Additive.ofMul (Units.mk0 x hx0), neg_injective (exp_injective ?_)⟩
  rw [← valuation_globalOrd]; exact hx

lemma globalOrd_nonneg (v : FPlace K) (x : Additive Kˣ) :
    0 ≤ globalOrd v x ↔ ‖algebraMap K v.Completion (x.toMul : K)‖ ≤ 1 := by
  rw [v.norm_le_one_iff, valuation_globalOrd, ← exp_zero, exp_le_exp, neg_nonpos]

lemma globalOrd_le (v : FPlace K) (x y : Additive Kˣ) :
    globalOrd v x ≤ globalOrd v y ↔
      ‖algebraMap K v.Completion (y.toMul : K)‖ ≤ ‖algebraMap K v.Completion (x.toMul : K)‖ := by
  rw [← sub_nonneg, ← map_sub, globalOrd_nonneg, toMul_sub, Units.val_div_eq_div_val, map_div₀,
    norm_div, div_le_one (by simp)]

lemma globalOrd_eq (v : FPlace K) (x y : Additive Kˣ) :
    globalOrd v x = globalOrd v y ↔
      ‖algebraMap K v.Completion (x.toMul : K)‖ = ‖algebraMap K v.Completion (y.toMul : K)‖ := by
  rw [eq_iff_le_not_lt, not_lt, globalOrd_le, globalOrd_le, and_comm, le_antisymm_iff]

lemma mem_sUnits {x : Additive Kˣ} :
    x ∈ sUnits K S ↔ ∀ (v : FPlace K), v.p ∉ S →
      ‖algebraMap K v.Completion (x.toMul : K)‖ = 1 := by
  rw [mem_sUnits_ord]
  exact forall₂_congr fun v _ ↦ by simpa using globalOrd_eq v x 0

lemma globalOrd_rat (p : Nat.Primes) (x : Additive ℚˣ) :
    globalOrd (ratPlace p) x = padicValRat p (x.toMul : ℚ) := by
  let a : Additive ℚˣ := Additive.ofMul (Units.mk0 (p : ℚ) (by exact_mod_cast p.prop.ne_zero))
  let ord := globalOrd (ratPlace p)
  have aux (b : Additive ℚˣ) : ord b = padicValRat p (b.toMul : ℚ) * ord a := by
    rw [← smul_eq_mul, ← map_zsmul, globalOrd_eq, toMul_zsmul, Units.val_zpow_eq_zpow_val,
      map_zpow₀, norm_zpow]
    change ‖((b.toMul : ℚ) : ℚ_[p])‖ = ‖(((p : ℕ) : ℚ) : ℚ_[p])‖ ^ _
    rw [Padic.norm_eq_zpow_neg_valuation (by simp), Padic.valuation_ratCast, Rat.cast_natCast,
      Padic.norm_p, inv_zpow, zpow_neg]
  have ha : ord a = 1 := by
    obtain ⟨b,hb⟩ := surjective_globalOrd (ratPlace p) 1
    refine Int.eq_one_of_dvd_one ((globalOrd_nonneg _ a).mpr ?_) ?_
    · change ‖(((p : ℕ) : ℚ) : ℚ_[p])‖ ≤ 1
      rw [Rat.cast_natCast]; exact Padic.norm_p_lt_one.le
    · rw [← hb, aux b]; exact dvd_mul_left _ _
  rw [aux, ha, mul_one]

lemma exists_global_norm (v : FPlace K) (x : v.Completion) (hx : x ≠ 0) :
    ∃ y : Additive Kˣ, ‖algebraMap K v.Completion (y.toMul : K)‖ = ‖x‖ := by
  obtain ⟨y,hy⟩ := v.dense.exists_dist_lt x (norm_pos_iff.mpr hx)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  refine ⟨Additive.ofMul (Units.mk0 y hy0), ?_⟩
  rw [dist_comm, ← dist_zero_right x] at hy
  simpa [max_eq_right hy.le] using
    (IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne).trans (max_eq_right hy.le)

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
