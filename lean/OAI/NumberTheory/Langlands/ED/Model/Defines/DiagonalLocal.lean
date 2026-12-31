module

public import OAI.NumberTheory.Langlands.ED.Model

/-!
# Equation of diagonal plus anti-diagonal
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory

variable {A : CommAlgCat.{0} K0}
variable {p q q' : C A} {x t y x' t' y' : A}

/-- A single equation defining the locus of agreement. -/
def Defines (a : A) (p q : C A) : Prop :=
  ∀ {B} (φ : A ⟶ B), φ a = 0 ↔ C.map φ p = C.map φ q

namespace Defines

/-- Vanishing test for divisibility. -/
lemma dvd {z w : A} (h : ∀ {B} (φ : A ⟶ B), φ z = 0 → φ w = 0) : z ∣ w := by
  let I := Ideal.span ({z} : Set A)
  let φ : A ⟶ CommAlgCat.of K0 (A ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ K0 I)
  have t (s) : φ s = 0 ↔ z ∣ s := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  exact (t w).mp (h φ ((t z).mpr dvd_rfl))

variable {a b : A}

lemma dvd_diag (ha : Defines a p q) (hp : Rep p x t y) (hq : Rep q x' t' y') :
    a ∣ x*t'-x'*t := by
  apply dvd
  intro B φ e
  have h := hp.map φ
  rw [(ha φ).mp e] at h
  obtain ⟨u, hx, ht, _⟩ := h.ratio (hq.map φ)
  rw [map_sub, map_mul, map_mul, ←hx, ←ht]
  ring

def chart (i : Bool) (p : C A) (x y : A) : Prop :=
  if i then Rep p x 1 y else Rep p 1 (-x) y

variable {i : Bool}

lemma chart.eqn (h : chart i p x y) : y^2 = x^3-x := by
  cases i
  · change Rep .. at h
    rw [h.eqn, branch]; ring
  exact (Rep.eqn h).trans (branch_one _)

lemma chart.map (h : chart i p x y) {B} (φ : A ⟶ B) :
    chart i (C.map φ p) (φ x) (φ y) := by
  unfold chart at *
  split <;> rename_i hi
  · rw [ite_eq_left hi] at h
    simpa using h.map φ
  rw [ite_eq_right hi] at h
  simpa using h.map φ

lemma chart.eq_iff (h : chart i p x y) (k : chart i q x' y') :
    p = q ↔ x = x' ∧ y = y' := by
  constructor
  · rintro rfl
    cases i
    · obtain ⟨u, g, e, rfl⟩ := Rep.ratio h k
      rw [mul_one] at g
      rw [g, one_mul, neg_inj] at e
      exact ⟨e, by rw [g, one_pow, one_mul]⟩
    obtain ⟨u, rfl, g, rfl⟩ := Rep.ratio h k
    rw [mul_one] at g
    simp [g]
  rintro ⟨rfl, rfl⟩
  cases i <;> exact Rep.eq h k

lemma mul_vanish {x y : A} (e : a*b = 0) (h : a ∣ x) (k : b ∣ y) : x*y = 0 :=
  zero_dvd_iff.mp (e ▸ mul_dvd_mul h k)

lemma dvd_pair (ha : Defines a p q) (h : chart i p x y) (k : chart i q x' y') :
    a ∣ x-x' ∧ a ∣ y-y' := by
  constructor
  · refine dvd (fun φ e => ?_)
    rw [map_sub, sub_eq_zero]
    exact (((h.map φ).eq_iff (k.map φ)).mp ((ha φ).mp e)).1
  refine dvd (fun φ e => ?_)
  rw [map_sub, sub_eq_zero]
  exact (((h.map φ).eq_iff (k.map φ)).mp ((ha φ).mp e)).2

lemma dvd_of_y (ha : Defines a p q) (h : chart i p x y) (k : chart i q x y') : y-y' ∣ a :=
  dvd fun φ e => (ha φ).mpr (((h.map φ).eq_iff (k.map φ)).mpr
    ⟨rfl, by rwa [map_sub, sub_eq_zero] at e⟩)

lemma diag_chart (ha : Defines a p q) (hb : Defines b p q')
    (h : chart i p x y) (k : chart i q x' y') (k' : chart i q' x' (-y')) :
    a*b = 0 ↔ x-x' = 0 := by
  constructor
  · intro e
    obtain ⟨d, u⟩ := dvd_pair ha h k
    obtain ⟨d', v⟩ := dvd_pair hb h k'
    have hx : (x-x') * (3*x^2-1) = 0 := by
      linear_combination -h.eqn + k.eqn + mul_vanish e u v + (2*x+x') * mul_vanish e d d'
    have h2 : IsUnit (2 : A) := by
      simpa only [map_ofNat] using
        (isUnit_iff_ne_zero.mpr (by norm_num : (2:K0) ≠ 0)).map (algebraMap K0 A)
    have hy : (x-x')*y = 0 := by
      apply h2.mul_left_cancel
      linear_combination mul_vanish e u d' + mul_vanish e d v
    have hz : (x-x')*x = 0 := by
      apply h2.mul_left_cancel
      linear_combination x * hx + 3 * (x-x') * h.eqn - 3*y * hy
    linear_combination -hx + 3*x * hz
  rw [sub_eq_zero]
  rintro rfl
  exact mul_vanish (by linear_combination h.eqn - k.eqn) (dvd_of_y ha h k) (dvd_of_y hb h k')

lemma finite_chart {u : Aˣ} (h : Rep p x u y) :
    chart true p (↑u⁻¹*x) ((↑u⁻¹:A)^2*y) := by
  simpa [chart] using h.scale u⁻¹

lemma other_chart {u : Aˣ} (h : Rep p u t y) :
    chart false p (-(↑u⁻¹*t)) ((↑u⁻¹:A)^2*y) := by
  simpa [chart] using h.scale u⁻¹

open IsLocalRing

lemma cases_unit [IsLocalRing A] (hp : IsCoprime x t) (hq : IsCoprime x' t')
    (hd : ¬IsUnit (x*t'-x'*t)) :
    IsUnit t ∧ IsUnit t' ∨ IsUnit x ∧ IsUnit x' := by
  obtain ⟨r, s, h⟩ := hp.map (residue A)
  obtain ⟨r', s', k⟩ := hq.map (residue A)
  simp only [← residue_ne_zero_iff_isUnit, map_sub, map_mul, not_not, sub_eq_zero] at hd ⊢
  by_cases ht : (residue A) t = 0
  · have hx : (residue A) x ≠ 0 := by intro e; simp [ht, e] at h
    have ht' : (residue A) t' = 0 := by apply (mul_eq_zero.mp _).resolve_left hx; rw [hd, ht]; simp
    exact .inr ⟨hx, by intro e; simp [ht', e] at k⟩
  refine .inl ⟨ht, fun e => ?_⟩
  rw [e] at k hd
  have hx := (mul_eq_zero.mp (hd.symm.trans (by simp))).resolve_right ht
  simp [hx] at k

lemma cross (u v : Aˣ) (x z : A) :
    ↑u⁻¹*x - ↑v⁻¹*z = 0 ↔ x*v-z*u = 0 := by
  rw [sub_eq_zero, sub_eq_zero, Units.eq_inv_mul_iff_mul_eq]
  rw [mul_left_comm, Units.inv_mul_eq_iff_eq_mul, mul_comm x, mul_comm z]

lemma diag [IsLocalRing A]
    (ha : Defines a p q) (hb : Defines b p q')
    (hp : Rep p x t y) (hq : Rep q x' t' y') (hq' : Rep q' x' t' (-y')) :
    a*b = 0 ↔ x*t'-x'*t = 0 := by
  by_cases hd : IsUnit (x*t'-x'*t)
  · have hu := (isUnit_of_dvd_unit (ha.dvd_diag hp hq) hd).mul
      (isUnit_of_dvd_unit (hb.dvd_diag hp hq') hd)
    exact iff_of_false hu.ne_zero hd.ne_zero
  rcases cases_unit hp.coprime hq.coprime hd with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩|⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  · have h := finite_chart hq'
    rw [mul_neg] at h
    rw [diag_chart ha hb (finite_chart hp) (finite_chart hq) h, cross]
  · have h := other_chart hq'
    rw [mul_neg] at h
    rw [diag_chart ha hb (other_chart hp) (other_chart hq) h]
    rw [neg_sub_neg, cross, mul_comm t, mul_comm t']

end Defines

end OAI.NumberTheory.Langlands.ED.Model
