module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoGeneric
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.DualNumber

/-!
# Varying canopy parameters

For ADS §qecho ("Families of rays and their frequency sums"), primary genericity.

Algebraically independent parameters can be varied to first order arbitrarily:
we get a derivation of the whole field with prescribed action on the data. This lets us run such arguments
as the chamber-rescaling argument (excluding unintended null resonances)
by literally differentiating the equations in the residue field.

Here we set up the derivations and use them to help establish the basic noncancellation
conditions from primary genericity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

section
namespace VarAlg

variable {F K ι : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]

private theorem smooth_field : Algebra.FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem smooth_adjoin (s : Set K) :
    Algebra.FormallySmooth (Algebra.adjoin F s) K := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let L := IntermediateField.adjoin F s
  let : Algebra.FormallySmooth L K := smooth_field
  let : Algebra.FormallySmooth (Algebra.adjoin F s) L := .of_isLocalization (nonZeroDivisors _)
  exact .comp _ L _

-- Lift through any nilpotent extension given a lift on a subalgebra.

omit [CharZero F] in
private theorem lift {B : Type*} [CommRing B] [Algebra F B]
    {S : Subalgebra F K} [Algebra.FormallySmooth S K] (f : S →ₐ[F] B) (π : B →ₐ[F] K)
    (h : ∀ x, π (f x) = x) (hπ : Function.Surjective π) (hk : IsNilpotent (RingHom.ker π)) :
    ∃ σ : K →ₐ[F] B, (∀ x, π (σ x) = x) ∧ ∀ x : S, σ x = f x := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower F S B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let π' : B →ₐ[S] K := { π with commutes' := h }
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id S K) π' hπ hk
  exact ⟨σ.restrictScalars F,
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id S K) π' hπ hk,
    σ.commutes⟩

private theorem lift_family (x : ι → K) (hx : AlgebraicIndependent F x)
    {B : Type*} [CommRing B] [Algebra F B] (π : B →ₐ[F] K) (hπ : Function.Surjective π)
    (hk : IsNilpotent (RingHom.ker π)) (y : ι → B) (hy : ∀ i, π (y i) = x i) :
    ∃ σ : K →ₐ[F] B, (∀ t, π (σ t) = t) ∧ ∀ i, σ (x i) = y i := by
  let g : MvPolynomial ι F →ₐ[F] B := MvPolynomial.aeval y
  have he : π.comp g = MvPolynomial.aeval x := by
    ext i
    simp only [AlgHom.coe_comp, Function.comp_apply, g, MvPolynomial.aeval_X, hy]
  let f := g.comp (hx.aevalEquiv.symm.toAlgHom)
  have hf (p) : f (hx.aevalEquiv p) = g p := by simp [f]
  have h (a) : π (f a) = a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [hf, ← AlgHom.comp_apply, he]
    exact (hx.algebraMap_aevalEquiv p).symm
  have := smooth_adjoin (F := F) (Set.range x)
  obtain ⟨σ, hσ, heq⟩ := lift f π h hπ hk
  refine ⟨σ, hσ, fun i => ?_⟩
  have e : (hx.aevalEquiv (.X i) : K) = x i :=
    (hx.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
  rw [← e, heq, hf, MvPolynomial.aeval_X]

open TrivSqZeroExt in
/-- Vary algebraically independent parameters by derivation into the same field. -/
public theorem variation (x : ι → K) (hx : AlgebraicIndependent F x) (v : ι → K) :
    ∃ D : Derivation F K K, ∀ i, D (x i) = v i := by
  have hs : Function.Surjective (fstHom F K K) := fun k => ⟨⟨k, 0⟩, rfl⟩
  have hk : IsNilpotent (RingHom.ker (fstHom F K K)) := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    refine (pow_two (RingHom.ker (fstHom F K K))).le.trans ?_
    refine Ideal.mul_le.mpr ?_
    intro a ha b hb
    change fst a = 0 at ha
    change fst b = 0 at hb
    change a * b = 0
    ext
    · rw [fst_mul, ha, zero_mul, fst_zero]
    · rw [DualNumber.snd_mul, ha, hb, zero_mul, mul_zero, add_zero, snd_zero]
  obtain ⟨σ, h, g⟩ := lift_family x hx _ hs hk (fun i => ⟨x i, v i⟩) fun _ => rfl
  change ∀ t, fst (σ t) = t at h
  let d := ((sndHom K K).restrictScalars F).comp σ.toLinearMap
  have hd (a b) : d (a * b) = a • d b + b • d a := by
    change snd (σ _) = a * snd (σ b) + b * snd (σ a)
    rw [map_mul, DualNumber.snd_mul, h, h, mul_comm _ b]
  exact ⟨Derivation.mk' d hd, fun i => congrArg snd (g i)⟩

end VarAlg
end

public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

namespace Canopy

abbrev Delta := Derivation (RF.short Loom.L) RF RF

theorem delta_word (D : Delta) {w : Word} (hw : Short w) (i : Clr) :
    D (res (w i)) = 0 :=
  D.map_algebraMap ⟨_, hw.res_mem i⟩

variable {C : Canopy} {e : K} {w : Word}

/-- The chamber-compatibility part of `Basic`. -/
@[expose] def Chambers (C : Canopy) : Prop :=
  ∀ {i j : Clr}, C.flag i ≠ 0 → |C.flag i| = |C.flag j| →
    C.τ i = C.τ j ∧ C.b i = C.b j

theorem Basic.chambers {primary : Bool} (h : C.Basic primary) : C.Chambers := @h.chamber

/-- Vary parameters of any colors in up to three chambers. -/
theorem Independent.variation (h : C.Independent e) (hc : C.Chambers)
    (s : Finset K) (hs : s.card ≤ 3)
    (dt db : K → RF) (df : Clr → RF) :
    ∃ D : Delta, ∀ i, C.flag i ≠ 0 → |C.flag i| ∈ s →
      D (res (C.τ i)) = dt |C.flag i| ∧
      D (res (C.b i)) = db |C.flag i| ∧
      D (res (C.f i 0 / e)) = df i := by
  classical
  let s' := s.filter fun x => ∃ i, C.flag i ≠ 0 ∧ |C.flag i| = x
  choose! rep good eq using
    (fun (x : K) (hx : x ∈ s') => (Finset.mem_filter.mp hx).2)
  let r := s'.image rep
  have hai : AlgebraicIndependent (RF.short Loom.L) (C.param e r) := by
    apply h.indep
    · exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans hs)
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact good x hx
    · intro i hi j hj e
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      exact congrArg rep ((eq x hx).symm.trans (e.trans (eq y hy)))
  obtain ⟨D, hD⟩ := VarAlg.variation _ hai
    (Sum.elim (fun i => dt |C.flag i|) (Sum.elim (fun i => db |C.flag i|) (fun j => df j)))
  refine ⟨D, ?_⟩
  intro i hi hsi
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ r, |C.flag i| = |C.flag j| := by
    have hc' : |C.flag i| ∈ s' := Finset.mem_filter.mpr ⟨hsi, i, hi, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem rep hc', (eq _ hc').symm⟩
  rw [(hc hi hij).1, (hc hi hij).2, hij]
  exact ⟨hD (.inl ⟨j, hj⟩), hD (.inr (.inl ⟨j, hj⟩)),
    hD (.inr (.inr ⟨i, j, hj, hij⟩))⟩

omit [Loom] in
private theorem mul0 {x y : K} (hx : Price 0 x) (hy : Price 0 y) : Price 0 (x * y) :=
  (hx.mul hy).mono (zero_add _).ge

theorem Independent.ne (h : C.Independent e) {i : Clr} (hi : C.flag i ≠ 0) :
    e ≠ 0 :=
  (div_ne_zero_iff.mp (h.unit hi).ne_zero).2

omit [Loom] in
theorem int_low {x : K} (hx : IntK x) (h : x ≠ 0) : Low 0 x := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases h.lt_or_gt with hn | hp
  · simpa [abs_of_neg hn] using
      IntK.zero.add_one_le hx.neg (neg_pos.mpr hn)
  · simpa [abs_of_pos hp] using IntK.zero.add_one_le hx hp

theorem Independent.price_F (h : C.Independent e) (hc : C.Chambers) (hw : C.Shot w) :
    ExactPrice 0 (C.F w 0 / e) := by
  obtain ⟨i, hi⟩ := hw.2
  have he : C.F w 0 / e = ∑ j, w j * (C.f j 0 / e) := by
    simp only [F, Finset.sum_div, mul_div_assoc]
  have hp (j : Clr) : Price 0 (w j * (C.f j 0 / e)) := by
    by_cases hj : w j = 0
    · rw [hj, zero_mul]
      exact .zero
    exact mul0 (hw.1.price j) (h.unit (hw.uses hj).2.1).price
  apply RF.res_ne_zero.mp
  rw [he, RF.res_sum (fun j _ => hp j)]
  obtain ⟨D, d⟩ := h.variation hc {|C.flag i|} (by simp) 0 0
    (fun j => if j = i then 1 else 0)
  intro herr
  have g := congrArg D herr
  rw [map_zero, map_sum] at g
  have e' {j} (hj : w j ≠ 0) : D (res (w j * (C.f j 0 / e))) =
      res (w j) * (if j = i then 1 else 0) := by
    have hj' := (hw.uses hj).2.1
    rw [RF.res_mul (hw.1.price j) (h.unit hj').price,
      D.leibniz, delta_word D hw.1 j, smul_zero, add_zero,
      (d j hj' (Finset.mem_singleton.mpr (hi.2.2 j hj))).2.2]
    rfl
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at g
  · rw [e' hi.1, ite_eq_left rfl, mul_one] at g
    exact RF.res_ne_zero.mpr ⟨hw.1.price i, int_low (hw.1.int i) hi.1⟩ g
  · intro j _ hji
    by_cases hj : w j = 0
    · rw [hj, zero_mul, RF.res_zero, map_zero]
    · rw [e' hj, ite_eq_right hji, mul_zero]

theorem Independent.tb (h : C.Independent e) (hc : C.Chambers)
    {i : Clr} (hi : C.flag i ≠ 0) :
    ExactPrice 0 (C.τ i) ∧ ExactPrice 0 (C.b i) := by
  obtain ⟨D, d⟩ := h.variation hc {|C.flag i|} (by simp)
    (fun _ => 1) (fun _ => 1) 0
  obtain ⟨ht, hb, _⟩ := d i hi (Finset.mem_singleton_self _)
  have ok {x} (e : D (res x) = 1) : ExactPrice 0 x := by
    apply RF.res_ne_zero.mp
    intro hz
    rw [hz, map_zero] at e
    exact zero_ne_one e
  exact ⟨ok ht, ok hb⟩

theorem Independent.price_G (h : C.Independent e) (hc : C.Chambers) (hw : C.Shot w) :
    ExactPrice 0 (C.G w 0 / e) := by
  obtain ⟨i, hi⟩ := hw.2
  let v := fun j => if C.flag j < 0 then -w j else w j
  have he : C.G w 0 = C.b i * C.F v 0 := by
    rw [G, F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : w j = 0
    · simp [v, hj]
    rw [(hc hi.2.1 (hi.2.2 j hj).symm).2, impact]
    by_cases hn : C.flag j < 0
    · rw [ite_eq_left hn, mul_neg_one, mul_neg]
      change _ = _ * ((if C.flag j < 0 then _ else _) * _)
      rw [ite_eq_left hn, ← mul_assoc, mul_neg, mul_comm (w j)]
    · rw [ite_eq_right hn, mul_one]
      change _ = _ * ((if C.flag j < 0 then _ else _) * _)
      rw [ite_eq_right hn, ← mul_assoc, mul_comm (w j)]
  have av (j) : |v j| = |w j| := by
    unfold v
    split <;> simp
  have zv (j) : v j ≠ 0 ↔ w j ≠ 0 := by
    rw [← abs_ne_zero, av, abs_ne_zero]
  have vs : Short v := by
    refine ⟨?_, fun j n => av j ▸ hw.1.bound j n⟩
    intro j
    unfold v
    split
    · exact (hw.1.int j).neg
    · exact hw.1.int j
  have hv : C.Shot v :=
    ⟨vs, i, (zv i).mpr hi.1, hi.2.1, fun j hj => hi.2.2 j ((zv j).mp hj)⟩
  rw [he, mul_div_assoc]
  simpa only [zero_add] using (h.tb hc hi.2.1).2.mul (h.price_F hc hv)

theorem Independent.price_span (h : C.Independent e) (hc : C.Chambers)
    (hw : C.Shot w) : ExactPrice 0 (C.span w / e) := by
  constructor
  · rw [span, Finset.sum_div]
    refine Price.sum fun j _ => ?_
    by_cases hj : w j = 0
    · rw [hj, zero_mul, abs_zero, zero_div]
      exact .zero
    apply Price.of_abs_le (mul0 (hw.1.price j) (h.unit (hw.uses hj).2.1).price)
    rw [← mul_div_assoc, abs_div, abs_abs, abs_div]
  · apply (h.price_F hc hw).low.of_abs_le
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (le_abs_self _)) (abs_nonneg _)

omit [Loom] in
private theorem dv {x y z : K} (hx : ExactPrice 0 (x / z)) (hy : ExactPrice 0 (y / z)) :
    ExactPrice 0 (x / y) := by
  simpa only [sub_zero, div_div_div_cancel_right₀ (div_ne_zero_iff.mp hx.ne_zero).2] using
    hx.div hy

/-- Help constructing primary canopies. No separate separation or
noncancellation assumptions are needed. -/
theorem Generic.basic (h : C.Generic) (hc : C.Chambers)
    (hflag : ∀ i, IntK (C.flag i))
    (hsingle : ∀ i j, C.flag i ≠ 0 → C.flag i = C.flag j → i = j)
    (hb : ∀ i, C.flag i ≠ 0 → 0 < C.b i)
    (hf : ∀ i, C.flag i ≠ 0 → 0 < C.f i 0)
    (hcst : ∀ i, C.flag i ≠ 0 → ∀ φ, C.f i φ = C.f i 0) :
    C.Basic true := by
  obtain ⟨e, h⟩ := h
  have f {w} (hw : C.Shot w) (φ) : C.F w φ = C.F w 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    rw [hcst i (hw.uses hi).2.1 φ]
  have g {w} (hw : C.Shot w) (φ) : C.G w φ = C.G w 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    rw [hcst i (hw.uses hi).2.1 φ]
  exact
    { flag_int := hflag
      b_pos := hb _
      b_price := fun hi => (h.tb hc hi).2
      τ_price := fun hi => (h.tb hc hi).1.price
      chamber := hc
      f_pos := fun {i} hi φ => hcst i hi φ ▸ hf i hi
      f_period := fun {i} hi φ n _ => (hcst i hi _).trans (hcst i hi φ).symm
      f_ratio := fun {i} hi φ => by
        rw [hcst i hi φ, div_self (hf i hi).ne']
        exact .one
      f_lip := fun {i} hi φ ψ => by
        rw [hcst i hi φ, hcst i hi ψ, sub_self, zero_div, zero_div]
        exact .zero
      F_ratio := fun hw φ => by
        rw [f hw φ, div_self (div_ne_zero_iff.mp (h.price_F hc hw).ne_zero).1]
        exact zero_lt_one
      F_span := fun hw φ => by
        rw [f hw φ]
        exact dv (h.price_F hc hw) (h.price_span hc hw)
      G_span := fun hw φ => by
        rw [g hw φ]
        exact dv (h.price_G hc hw) (h.price_span hc hw)
      one_chamber := by simp
      f_const := fun _ => hcst
      same_scale := fun _ i j hi hj => (dv (h.unit hi) (h.unit hj)).price
      single := fun _ => hsingle
      τ_exact := fun _ _ hi => (h.tb hc hi).1
      τ_apart := fun _ i j hi hj hne => by
        apply RF.res_ne_zero.mp
        rw [RF.res_sub (h.tb hc hi).1.price (h.tb hc hj).1.price]
        obtain ⟨D, d⟩ := h.variation hc {|C.flag i|, |C.flag j|} (by simp [hne])
          (fun t => if t = |C.flag i| then 1 else 0) 0 0
        intro he
        have f := congrArg D he
        rw [map_zero, map_sub, (d i hi (by simp)).1, (d j hj (by simp)).1,
          ite_eq_left rfl, ite_eq_right (Ne.symm hne), sub_zero] at f
        exact one_ne_zero f }

end Canopy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
