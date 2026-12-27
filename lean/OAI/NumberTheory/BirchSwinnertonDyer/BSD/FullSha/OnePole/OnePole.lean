module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

/-!
# A function with a single pole

Direct elementary proof on function fields. `separation` finds a function
w with the required pole and no other pole except possibly above infinity, via
an inverse ideal. Remove the extra poles by taking a polynomial in w whose
obstruction in H¹ vanishes; the finite-dimensionality argument is
`bounded_span`, `remainder`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace OnePole

section

variable {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L]
  [Algebra R L] [IsFractionRing R L]
  (O : ValuationSubring L) (ho : ∀ r, algebraMap R L r ∈ O)

open scoped nonZeroDivisors
open FractionalIdeal

private lemma not_small (I : FractionalIdeal R⁰ L) (hI : I ≠ 0)
    (h : ∀ x ∈ I, ∀ y ∈ I⁻¹, O.valuation (x*y) < 1) : False := by
  have one : (1 : L) ∈ I * I⁻¹ := by
    rw [mul_inv_cancel₀ hI, mem_one_iff]
    exact ⟨1, map_one _⟩
  have : O.valuation 1 < 1 := FractionalIdeal.mul_induction_on
    (C := fun x => O.valuation x < 1) one h
    fun x y hx hy => (O.valuation.map_add x y).trans_lt (max_lt hx hy)
  simp at this

include ho

private lemma den {x : L} (hx : x ∈ O) :
    ∃ s : R, 1 ≤ O.valuation (algebraMap R L s) ∧
      ∃ r : R, algebraMap R L r = algebraMap R L s * x := by
  let I : FractionalIdeal R⁰ L := 1 + spanSingleton R⁰ x
  have h1 : 1 ∈ I := (FractionalIdeal.mem_add ..).mpr
    ⟨1, (mem_one_iff _).mpr ⟨1, map_one _⟩, 0, zero_mem _, add_zero _⟩
  have ix : x ∈ I := (FractionalIdeal.mem_add ..).mpr
    ⟨0, zero_mem _, x, (mem_spanSingleton _).mpr ⟨1, one_smul _ _⟩, zero_add _⟩
  have ne : I ≠ 0 := by intro h; simp [h] at h1
  by_contra! bad
  apply not_small O I ne
  intro y hy z hz
  obtain ⟨s, rfl⟩ := (mem_one_iff _).mp (show z ∈ (1 : FractionalIdeal R⁰ L) from
    mul_one z ▸ (mem_inv_iff ne).mp hz _ h1)
  have hz' : O.valuation (algebraMap R L s) < 1 := by
    by_contra! hg
    obtain ⟨r, h⟩ := (mem_one_iff _).mp ((mem_inv_iff ne).mp hz _ ix)
    exact bad s hg r h
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left _root_.zero_le ((O.valuation_le_one_iff _).mpr ?_)) hz'
  obtain ⟨u, hu, v, hv, rfl⟩ := (FractionalIdeal.mem_add ..).mp hy
  obtain ⟨u, rfl⟩ := (mem_one_iff _).mp hu
  obtain ⟨v, rfl⟩ := (mem_spanSingleton _).mp hv
  rw [Algebra.smul_def]
  exact add_mem (ho _) (mul_mem (ho _) hx)

private def center (ho : ∀ r, algebraMap R L r ∈ O) : Ideal R :=
  (IsLocalRing.maximalIdeal O).comap ((algebraMap R L).codRestrict O ho)

omit [IsDedekindDomain R] [IsFractionRing R L] in
private lemma mem_center (r : R) :
    r ∈ center O ho ↔ O.valuation (algebraMap R L r) < 1 :=
  O.valuation_lt_one_iff ⟨_, ho r⟩

private lemma separation {a : R} (ha : a ≠ 0)
    (hs : O.valuation (algebraMap R L a) < 1) :
    ∃ w : L, w ∉ O ∧ (∃ b : R, algebraMap R L b = w * algebraMap R L a) ∧
      ∀ V : ValuationSubring L, (∀ r, algebraMap R L r ∈ V) → w ∉ V → O ≤ V := by
  have ap := (mem_center O ho a).mpr hs
  have p0 : center O ho ≠ ⊥ := by intro h; rw [h] at ap; exact ha ap
  let I : FractionalIdeal R⁰ L := ↑(center O ho)
  have i0 : I ≠ 0 := coeIdeal_ne_zero.mpr p0
  obtain ⟨w, hw, hwo⟩ : ∃ w ∈ I⁻¹, w ∉ O := by
    by_contra! hall
    apply not_small O I i0
    intro x hx y hy
    obtain ⟨x, xp, rfl⟩ := (mem_coeIdeal _).mp hx
    rw [map_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right _root_.zero_le ((O.valuation_le_one_iff _).mpr (hall y hy)))
      ((mem_center O ho x).mp xp)
  have mul (r) (hr : r ∈ center O ho) : ∃ b : R, algebraMap R L b = w * algebraMap R L r :=
    (mem_one_iff _).mp ((mem_inv_iff i0).mp hw _ ((mem_coeIdeal _).mpr ⟨r, hr, rfl⟩))
  refine ⟨w, hwo, mul _ ap, fun V hv hwm => ?_⟩
  have p : (center O ho).IsPrime := by unfold center; infer_instance
  have q : (center V hv).IsPrime := by unfold center; infer_instance
  have eq : center O ho = center V hv := by
    apply (p.isMaximal p0).eq_of_le q.ne_top
    intro r hr
    obtain ⟨b, hb⟩ := mul r hr
    apply (mem_center V hv _).mpr
    by_contra! ge
    apply hwm
    apply (V.valuation_le_one_iff _).mp
    refine le_trans (le_mul_of_one_le_right _root_.zero_le ge) ?_
    rw [← map_mul, ← hb, V.valuation_le_one_iff]
    exact hv _
  intro x hx
  obtain ⟨s, hs, r, hr⟩ := den O ho hx
  rw [← not_lt, ← mem_center O ho, eq, mem_center, not_lt] at hs
  rw [← V.valuation_le_one_iff]
  refine le_trans (le_mul_of_one_le_left _root_.zero_le hs) ?_
  rw [← map_mul, ← hr, V.valuation_le_one_iff]
  exact hv _

end

open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra (Polynomial K) L]
  [IsScalarTower K (Polynomial K) L]

private def infinityAlg (K : Type) [Field K] [Algebra K L] (u : L) : Subalgebra K L :=
  (integralClosure (Algebra.adjoin K {u}) L).restrictScalars K

private lemma tail {b : L} (ht : algebraMap K[X] L X ≠ 0)
    (hb : IsIntegral K[X] b) :
    let u := (algebraMap K[X] L X)⁻¹
    ∃ n : ℕ, u ^ n * b ∈ infinityAlg K u := by
  intro u
  let R := Algebra.adjoin K {u}
  let r : R := ⟨u, Algebra.subset_adjoin rfl⟩
  have hr : IsUnit (algebraMap R L r) := isUnit_iff_ne_zero.mpr (inv_ne_zero ht)
  let S := Localization.Away r
  let i : S →+* L := IsLocalization.Away.lift r hr
  have hi (a) : i (algebraMap R S a) = algebraMap R L a :=
    IsLocalization.Away.lift_eq _ _ _
  let := i.toAlgebra
  have : IsScalarTower (↥R) S L := .of_algebraMap_eq (fun a => (hi a).symm)
  obtain ⟨x, hx⟩ := (IsLocalization.Away.algebraMap_isUnit r (S := S)).exists_right_inv
  let j := eval₂RingHom ((algebraMap R S).comp (algebraMap K R)) x
  have hj : algebraMap K[X] L = i.comp j := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, show j (C a) = _ from eval₂_C _ _,
        RingHom.comp_apply, hi]
      exact (IsScalarTower.algebraMap_apply K K[X] L a).symm
    · rw [RingHom.comp_apply, show j X = x from eval₂_X _ _]
      apply (inv_mul_eq_one₀ ht).mp
      change algebraMap R L r * i x = 1
      rw [← hi, ← map_mul, hx, map_one]
  let := j.toAlgebra
  have : IsScalarTower K[X] S L := .of_algebraMap_eq (RingHom.congr_fun hj)
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (show IsIntegral S b from hb.tower_top
    ).exists_multiple_integral_of_isLocalization (.powers r) b
  exact ⟨n, hn⟩

private lemma bounded_span (ht : algebraMap K[X] L X ≠ 0)
    [Module.Finite K[X] (integralClosure K[X] L)] {Q : Type} [AddCommGroup Q] [Module K Q]
    (q : L →ₗ[K] Q)
    (hq : ∀ b, IsIntegral K[X] b → q b = 0)
    (hc : ∀ c ∈ infinityAlg K (algebraMap K[X] L X)⁻¹, q c = 0) :
    ∃ S : Submodule K Q, S.FG ∧ ∀ b, IsIntegral K[X] b →
      ∀ n : ℕ, q ((algebraMap K[X] L X)⁻¹ ^ n * b) ∈ S := by
  let u := (algebraMap K[X] L X)⁻¹
  let B := integralClosure K[X] L
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K[X]) (M := ↥B)
  choose d hd using fun i : s => tail ht i.val.property
  let f (i : Σ i, Fin (d i)) := q (u ^ i.2.val * i.1.val.val)
  let S := Submodule.span K (Set.range f)
  refine ⟨S, Submodule.fg_span (Set.finite_range _), ?_⟩
  suffices h : ∀ b : B, ∀ n : ℕ, q (u ^ n * b.val) ∈ S from fun b hb => h ⟨b, hb⟩
  intro b
  have hm : b ∈ Submodule.span K[X] (s : Set B) := by rw [hs]; trivial
  induction hm using Submodule.span_induction with
  | zero => change ∀ n : ℕ, q (u ^ n * 0) ∈ S; simp
  | add b c _ _ ih jh =>
    intro n
    rw [Subalgebra.coe_add, mul_add, map_add]
    exact add_mem (ih n) (jh n)
  | mem b hb =>
    let i : s := ⟨b, hb⟩
    intro n
    obtain h | h := lt_or_ge n (d i)
    · exact Submodule.subset_span ⟨⟨i, ⟨n, h⟩⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_comm _ (u ^ k), mul_assoc, hc]
    · exact zero_mem _
    · refine mul_mem (pow_mem ?_ k) (hd i)
      exact isIntegral_algebraMap (A := L) (x := (⟨u, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin K {u}))
  | smul p b _ ih =>
    induction p using Polynomial.induction_on with
    | C a =>
      intro n
      change q (u ^ n * ((algebraMap K K[X] a) • b.val)) ∈ S
      rw [algebraMap_smul, mul_smul_comm, map_smul]
      exact S.smul_mem _ (ih n)
    | add p p' i j =>
      intro n
      rw [add_smul, Subalgebra.coe_add, mul_add, map_add]
      exact add_mem (i n) (j n)
    | monomial n a i =>
      rw [pow_succ, ← mul_assoc, mul_comm _ X, mul_smul]
      rintro (_|m)
      · rw [pow_zero, one_mul, hq _ (Subtype.property _)]
        exact zero_mem _
      change q (u ^ (m + 1) * ((X : K[X]) • ( _ : B).val)) ∈ S
      rw [Algebra.smul_def, pow_succ, mul_assoc, inv_mul_cancel_left₀ ht]
      exact i m

private lemma remainder (ht : algebraMap K[X] L X ≠ 0)
    [Module.Finite K[X] (integralClosure K[X] L)] {w : L}
    (hw : IsIntegral K[X] (w * algebraMap K[X] L X)) :
    ∃ (n : ℕ) (y : L), y ∈ Submodule.span K ((w ^ ·) '' Set.Iic n) ∧
      ∃ b : L, IsIntegral K[X] b ∧
        w ^ (n+1) - y - b ∈ infinityAlg K (algebraMap K[X] L X)⁻¹ := by
  let B := ((integralClosure K[X] L).restrictScalars K).toSubmodule
  let D := (infinityAlg K (algebraMap K[X] L X)⁻¹).toSubmodule
  let q := (B ⊔ D).mkQ
  obtain ⟨S, hS, all⟩ := bounded_span ht q
    (fun _ hb => (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left hb))
    (fun _ hc => (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right hc))
  let f (i : ℕ) := q (w ^ i)
  have fg : (Submodule.span K (Set.range f)).FG := by
    apply hS.of_le
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := all _ (hw.pow i) i
    rw [mul_comm w, ← mul_pow, inv_mul_cancel_left₀ ht] at this
    exact this
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  choose m hm using fun i : s => hs i.property
  obtain ⟨n, hn⟩ := (Set.finite_range m).bddAbove
  have le : Submodule.span K (Set.range f) ≤
      (Submodule.span K ((w ^ ·) '' Set.Iic n)).map q := by
    rw [he, Submodule.span_le]
    intro i hi
    exact ⟨_, Submodule.subset_span ⟨_, hn (Set.mem_range_self _), rfl⟩, hm ⟨i, hi⟩⟩
  obtain ⟨y, hy, eq⟩ := le (Submodule.subset_span (Set.mem_range_self (f := f) (n+1)))
  have : w ^ (n+1) - y ∈ B ⊔ D := (Submodule.Quotient.mk_eq_zero _).mp (by
    change q (_ - _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr eq.symm)
  obtain ⟨b, hb, c, hc, h⟩ := Submodule.mem_sup.mp this
  exact ⟨n, y, hy, b, hb, by rw [← h, add_sub_cancel_left]; exact hc⟩

lemma integral_mem {R F : Type} [CommRing R] [Field F] [Algebra R F]
    (V : ValuationSubring F) (hv : ∀ r, algebraMap R F r ∈ V)
    {x : F} (hx : IsIntegral R x) : x ∈ V := by
  let := ((algebraMap R F).codRestrict V hv).toAlgebra
  have : IsScalarTower R (↥V) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral (↥V) x from hx.tower_top)
  exact x.property

private lemma poly_mem (V : ValuationSubring L) (hv : ∀ a, algebraMap K L a ∈ V)
    (hx : algebraMap K[X] L X ∈ V) (r) : algebraMap K[X] L r ∈ V := by
  induction r using Polynomial.induction_on with
  | C a =>
    rw [show C a = algebraMap K K[X] a from rfl, ← IsScalarTower.algebraMap_apply]
    exact hv a
  | add _ _ i j => rw [map_add]; exact add_mem i j
  | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem i hx

omit [Algebra K[X] L] [IsScalarTower K K[X] L] in
private lemma infinity_mem (V : ValuationSubring L) (hv : ∀ a, algebraMap K L a ∈ V)
    {t x : L} (ht : t ∈ V) (hx : x ∈ infinityAlg K t) : x ∈ V := by
  apply integral_mem (R := ↥(Algebra.adjoin K {t})) V _ hx
  rintro ⟨r, hr⟩
  change r ∈ V
  induction hr using Algebra.adjoin_induction with
  | mem x h => obtain rfl := Set.mem_singleton_iff.mp h; exact ht
  | algebraMap => exact hv _
  | add => exact add_mem ‹_› ‹_›
  | mul => exact mul_mem ‹_› ‹_›

lemma exists_pole_core (O : ValuationSubring L) (ho : ∀ a, algebraMap K L a ∈ O)
    (hs : O.valuation (algebraMap K[X] L X) < 1) (ht : algebraMap K[X] L X ≠ 0)
    [Module.Finite K[X] (integralClosure K[X] L)]
    [IsDedekindDomain (integralClosure K[X] L)]
    [IsFractionRing (integralClosure K[X] L) L] :
    ∃ c ∉ O, ∀ V : ValuationSubring L, (∀ a, algebraMap K L a ∈ V) → c ∉ V → O ≤ V := by
  let hp := poly_mem O ho ((O.valuation_le_one_iff _).mp hs.le)
  let a : integralClosure K[X] L := ⟨algebraMap K[X] L X, isIntegral_algebraMap⟩
  have ha : a ≠ 0 := fun h => ht (congrArg Subtype.val h)
  obtain ⟨w, hw, ⟨e, he⟩, sep⟩ := separation O
    (fun b => integral_mem O hp b.property) ha hs
  obtain ⟨n, y, hy, b, hb, hc⟩ := remainder ht (w := w) (by
    change IsIntegral K[X] (w * algebraMap _ L a)
    rw [← he]; exact e.property)
  refine ⟨w ^ (n+1) - y - b, ?_, fun V hv hc' => ?_⟩
  case refine_2 =>
    have hvp := poly_mem V hv ((V.mem_or_inv_mem _).resolve_right
      (fun hi => hc' (infinity_mem V hv hi hc)))
    apply sep V (fun z => integral_mem V hvp z.property)
    intro hwm
    apply hc'
    refine sub_mem (sub_mem (pow_mem hwm _) ?_) (integral_mem V hvp hb)
    clear hc hc'
    induction hy using Submodule.span_induction with
    | mem z h => obtain ⟨_, _, rfl⟩ := h; exact pow_mem hwm _
    | zero => exact zero_mem _
    | add => exact add_mem ‹_› ‹_›
    | smul => rw [Algebra.smul_def]; exact mul_mem (hv _) ‹_›
  intro hc'
  have h0 := add_mem hc' (integral_mem O hp hb)
  rw [sub_add_cancel, ← O.valuation_le_one_iff] at h0
  rw [← O.valuation_le_one_iff, not_le] at hw
  apply (pow_lt_pow_right₀ hw (Nat.lt_succ_self n)).not_ge
  rw [← map_pow, ← sub_add_cancel (w ^ (n+1)) y]
  refine (O.valuation.map_add _ _).trans (max_le (h0.trans (one_le_pow₀ hw.le)) ?_)
  clear hc hc' h0
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    rw [map_pow]
    exact pow_le_pow_right₀ hw.le hi
  | zero => rw [map_zero]; exact zero_le
  | add _ _ _ _ i j => exact (O.valuation.map_add _ _).trans (max_le i j)
  | smul _ _ _ i =>
    rw [Algebra.smul_def, map_mul]
    exact le_trans (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (ho _))) i

end OnePole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
