module

public import OAI.ArithmeticGeometry.Langlands.SheetMotion

/-!
# Sheet factor

Abstract the projection to the factor selected by an idempotent. Transfer
of algebraic statements between the factor and the ambient order.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

namespace AinfOrder

open NumberTheory.Langlands

open NumberField Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
local notation "A" => AinfC p
local notation "T" => AinfOrder p K

structure Isolated (S : Set T) : Prop where
  maximal : ∃ I : Ideal T, I.IsMaximal ∧ (I : Set T) = S
  idem : IsIdempotentElem (sheetIdem p S)
  isolates (I : Ideal T) (hI : I.IsMaximal) :
    sheetIdem p S ∉ I ↔ (I : Set T) = S

theorem Isolated.of_maximal [NumberField K] (P : Ideal T) (hP : P.IsMaximal) :
    Isolated (P : Set T) := by
  have h : IsIdempotentElem (sheetIdem p (P : Set T)) ∧
      ∀ I : Ideal T, I.IsMaximal →
        (sheetIdem p (P : Set T) ∉ I ↔ (I : Set T) = (P : Set T)) := by
    let Q (e : T) := IsIdempotentElem e ∧
      ∀ I : Ideal T, I.IsMaximal → (e ∉ I ↔ (I : Set T) = (P : Set T))
    apply (pickAux Q).2
    obtain ⟨e,he,h⟩ := order_isolated p K P
    refine ⟨e,he, fun I hI ↦ ?_⟩
    rw [h I hI, SetLike.coe_set_eq]
  exact ⟨⟨P,hP,rfl⟩,h.1,h.2⟩

variable {B : Type} [CommRing B] [Algebra (AinfC p) B]

structure IsFactor (S : Set T) (f : T →ₐ[A] B) : Prop extends Isolated S where
  surj : Function.Surjective f
  ker (x : T) : f x = 0 ↔ sheetIdem p S * x = 0

variable {S : Set (AinfOrder p K)} {f : AinfOrder p K →ₐ[AinfC p] B}
local notation "w" => sheetIdem p S

theorem Isolated.exists_factor (h : Isolated S) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (g : T →ₐ[A] D), IsFactor S g := by
  let I := Ideal.span {1-w}
  refine ⟨T ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ _ I, h,
    Ideal.Quotient.mk_surjective, fun x ↦ ?_⟩
  change Ideal.Quotient.mk (Ideal.span _) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    linear_combination -y * h.idem.eq
  · exact fun h ↦ ⟨x, by linear_combination h⟩

namespace IsFactor

variable (h : IsFactor S f)
include h

theorem val_one : f w = 1 := by
  rw [← sub_eq_zero, ← map_one f, ← map_sub, h.ker, mul_sub, h.idem.eq, mul_one, sub_self]

theorem unit (x : T) : IsUnit (f x) ↔ x ∉ S := by
  constructor
  · intro hu hx
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨y,rfl⟩ := h.surj b
    rw [← map_mul, ← map_one f, ← sub_eq_zero, ← map_sub, h.ker] at hb
    obtain ⟨P,hP,hS⟩ := h.maximal
    apply (h.isolates P hP).mpr hS
    rw [mul_sub, mul_one, sub_eq_zero] at hb
    rw [← hb]
    rw [← hS] at hx
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hx)
  · intro hx
    rw [← Ideal.span_singleton_eq_top]
    by_contra hn
    obtain ⟨Q,hQ,hle⟩ := Ideal.exists_le_maximal _ hn
    let P := Q.comap f
    have hP : P.IsMaximal := Ideal.comap_isMaximal_of_surjective f h.surj
    have hw : w ∉ P := by
      change f w ∉ Q
      rw [h.val_one]
      exact fun h ↦ hQ.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    apply hx
    rw [← (h.isolates P hP).mp hw]
    exact hle (Ideal.mem_span_singleton_self _)

theorem nontrivial : Nontrivial B := by
  obtain ⟨P,-,hS⟩ := h.maximal
  refine ⟨0,1,fun he ↦ (h.unit 0).mp ?_ ?_⟩
  · rw [map_zero, he]
    exact isUnit_one
  · rw [← hS]
    exact Ideal.zero_mem _

theorem eq (x y : T) : f x = f y ↔ w*x = w*y := by
  rw [← sub_eq_zero, ← map_sub, h.ker, mul_sub, sub_eq_zero]

theorem regular {x : T} (hx : IsRegular x) : IsRegular (f x) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro y z hy
  obtain ⟨y,rfl⟩ := h.surj y
  obtain ⟨z,rfl⟩ := h.surj z
  beta_reduce at hy
  rw [← map_mul, ← map_mul, h.eq, mul_left_comm _ x, mul_left_comm _ x] at hy
  exact (h.eq y z).mpr (hx.1 hy)

theorem dvd {x : T} (hx : x ∣ 1-w) (y : T) : f x ∣ f y ↔ x ∣ y := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨z,rfl⟩ := h.surj z
    rw [← map_mul, h.eq] at hz
    rw [show y = w*y + (1-w)*y by ring, hz]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hx _)
  · exact map_dvd _

variable [NumberField K]

theorem regular_left {a : A} (ha : IsRegular a) : IsRegular (algebraMap A B a) := by
  rw [← f.commutes]
  exact h.regular (AinfOrder.regular_left _ ha)

theorem injective : Function.Injective (algebraMap A B) := by
  have := h.nontrivial
  intro x y he
  by_contra hxy
  have hr : IsRegular (x-y) := IsRegular.of_ne_zero (sub_ne_zero.mpr hxy)
  exact (h.regular_left hr).ne_zero (by rw [map_sub, he, sub_self])

theorem finite : Module.Finite A B :=
  Module.Finite.of_surjective f.toLinearMap h.surj

theorem model (π : 𝓞 K) (e : ℕ) (setup : EisensteinSetup p (f (algebraMap _ _ π)) e) :
    SheetModel S π e := by
  have := h.finite
  obtain ⟨E, hm, hd, he, hker⟩ := setup.presentation
  let z := algebraMap (𝓞 K) T π
  have heq (P : A[X]) : w * aeval z P = 0 ↔ E ∣ P := by
    rw [← hker, aeval_algHom_apply f, h.ker]
  let Q (D : A[X]) := D.Monic ∧ ∀ P, w * aeval z P = 0 ↔ D ∣ P
  have hQ : Q (sheetPoly p S π) :=
    (pickAux Q).2 ⟨E,hm,heq⟩
  have hD (P) := (hQ.2 P).symm.trans (heq P)
  have hu : sheetPoly p S π = E :=
    eq_of_monic_of_dvd_of_natDegree_le hm hQ.1 ((hD _).mp dvd_rfl)
      (natDegree_le_of_dvd ((hD _).mpr dvd_rfl) hm.ne_zero)
  subst E
  refine ⟨setup.pos, h.idem, hm, hd, heq, he, fun t ↦ ?_⟩
  obtain ⟨P,-,hP⟩ := setup.represent (f t)
  exact ⟨P, (h.eq _ _).mp ((aeval_algHom_apply f _ P).symm.trans hP).symm⟩

omit h in
theorem _root_.OAI.ArithmeticGeometry.Langlands.assoc_of_regular_dvd {R : Type*} [CommRing R] {x y : R}
    (hr : IsRegular x) (hxy : x ∣ y) (hyx : y ∣ x) : Associated x y := by
  obtain ⟨a,rfl⟩ := hxy
  obtain ⟨b,hb⟩ := hyx
  have he : a*b = 1 := hr.1 (show x * _ = x * _ by rw [← mul_assoc, ← hb, mul_one])
  exact ⟨Units.mkOfMulEqOne a b he,rfl⟩

variable {π : 𝓞 K} {e : ℕ}

omit [NumberField K] in
theorem digit_val (π : 𝓞 K) : f (motion p S π 0) = f (algebraMap _ _ π) := by
  simp [motion, h.val_one]

omit [NumberField K] in
theorem dvd_digit (hm : SheetModel S π e) (n : ℕ) (t : T) :
    motion p S π 0 ^ n ∣ t ↔ f (algebraMap _ _ π) ^ n ∣ f t := by
  have hoff (m : ℕ) : motion p S π 0 ^ m ∣ 1-w := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← h.idem.one_sub.eq]
      exact mul_dvd_mul ih (hm.off _)
  rw [← h.dvd (hoff n), map_pow, digit_val h]

theorem assoc_digit (setup : EisensteinSetup p (f (algebraMap _ _ π)) e) :
    Associated (motion p S π 0 ^ e) ((1-w) + w*p) := by
  have hm := h.model _ _ setup
  have hr := (hm.motionInfo zero_lt_one (dvd_zero _)).letter.regular.pow e
  have he : f ((1-w)+w*p) = p := by simp [h.val_one]
  apply assoc_of_regular_dvd hr
  · rw [h.dvd_digit hm, he]
    exact setup.power.symm.dvd
  · have hoff : ((1-w)+w*p) ∣ 1-w := by
      refine ⟨1-w, ?_⟩
      linear_combination (p - 1 : T) * h.idem.eq
    rw [← h.dvd hoff, he, map_pow, h.digit_val]
    exact setup.power.dvd

end IsFactor

theorem idem_eq_of_maximal {R : Type*} [CommRing R] {x y : R}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : ∀ I : Ideal R, I.IsMaximal → (x ∉ I ↔ y ∉ I)) : x = y := by
  have hu : IsUnit (x+y-1) := by
    rw [← Ideal.span_singleton_eq_top]
    by_contra hn
    obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hn
    let g := Ideal.Quotient.mk I
    have he : g x + g y = 1 := by
      rw [← sub_eq_zero, ← map_one g, ← map_add, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_span_singleton_self _))
    have iff : g x = 0 ↔ g y = 0 := by
      simp only [g, Ideal.Quotient.eq_zero_iff_mem]
      exact not_iff_not.mp (h _ hI)
    have hor : g x = 0 ∨ g x = 1 := by
      rw [← sub_eq_zero (a := g x) (b := 1), ← mul_eq_zero, mul_sub, (hx.map g).eq,
        mul_one, sub_self]
    rcases hor with hz | hz
    · rw [hz, iff.mp hz, add_zero] at he
      exact zero_ne_one he
    · rw [hz] at he
      have hz' : g y = 0 := by simpa using he
      exact zero_ne_one ((iff.mpr hz').symm.trans hz)
  apply hu.isRegular.1
  change (_ : R) * x = _ * y
  linear_combination hx.eq - hy.eq

end AinfOrder
end OAI.ArithmeticGeometry.Langlands
