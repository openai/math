module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tip

/-!
# Tame components
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open Nat (Primes)

open scoped West

lemma not_dvd_card_label (p : Primes) (hp : p.val ≠ 2) :
    ¬ p.val ∣ Nat.card (GLabel p) := Duplex.good p (sound_ref p hp)

lemma isUnit_card_label (p : Primes) (hp : p.val ≠ 2) :
    IsUnit (Nat.card (GLabel p) : ℤ_[p]) := Duplex.good_unit p (sound_ref p hp)

namespace Duplex

lemma free_ref {p : Primes} (hp : p.val ≠ 2) : Free p := ⟨sound_ref p hp,hp⟩

lemma unit_order (p : Primes) (hp : p.val ≠ 2) : IsUnit (order p : O p) := by
  simpa using (isUnit_card_label p hp).map (algebraMap ℤ_[p] (O p))

open Brand
open scoped PowerSeries.WithPiTopology

section
variable {R : Type*} [CommRing R]

lemma norm_one {x : (Gauss R)ˣ} : gN x = 1 ↔ x * star x = 1 := by
  rw [Units.ext_iff, Units.ext_iff, Units.val_mul]
  change x.val.norm = 1 ↔ x.val * star x.val = 1
  rw [← gN_in]
  exact ⟨fun h => by rw [h, map_one], fun h =>
    QuadraticAlgebra.algebraMap_inj.mp (h.trans (map_one _).symm)⟩
end

variable {p : Primes}

lemma real (z : O p) (hz : star z = z) : algebraMap ℤ_[p] (O p) z.re = z := by
  have h := congrArg QuadraticAlgebra.im hz
  simp at h
  have h' : (2 : ℤ_[p]) * z.im = 0 := by linear_combination -h
  ext <;> simp [mul_eq_zero.mp h' |>.resolve_left (by norm_num)]

private lemma real_vanish (z x : O p) (hz : star z = z) (hx : x ≠ 0) (he : z * x = 0) :
    z = 0 := by
  rw [← real z hz, ← Algebra.smul_def, smul_eq_zero] at he
  rw [← real z hz, he.resolve_right hx, map_zero]

lemma real_sign (u : (O p)ˣ) (hr : star u = u) (hu : u^2 = 1) : u = 1 ∨ u = -1 := by
  by_cases h : u = 1
  · exact Or.inl h
  right
  have hh : u.val^2 = 1 := congrArg Units.val hu
  have he : u.val + 1 = 0 :=
    real_vanish _ (u.val - 1) (by rw [star_add, star_one, show star u.val = _ from congrArg Units.val hr])
      (sub_ne_zero.mpr (fun e => h (Units.ext e))) (by linear_combination hh)
  exact Units.ext (eq_neg_of_add_eq_zero_left he)

/-- Tame equivariant characters. -/
noncomputable def Ch (p : Primes) : Subgroup (GLabel p →* (O p)ˣ) where
  carrier := {x | ∀ d, x (star d) = star (x d)}
  one_mem' _ := by simp
  mul_mem' hx hy d := by simp [hx d, hy d]
  inv_mem' hx d := by simp [hx d]

theorem ch_star (χ : Ch p) (d : GLabel p) : χ.1 (star d) = star (χ.1 d) := χ.prop d

@[simp] lemma star_neg_unit {R : Type*} [CommRing R] (u : (Gauss R)ˣ) :
    star (-u) = -star u := Units.ext (star_neg _)

theorem ch_sign (χ : Ch p) : χ.1 (-1) = 1 ∨ χ.1 (-1) = -1 :=
  real_sign _ (by rw [← ch_star, star_neg_unit, star_one]) (by rw [← map_pow]; simp)

variable (hp : p.val ≠ 2)
include hp

omit hp in
theorem digit_ch (χ : Ch p) (d : GLabel p) : digit p (χ.1 d) = 0 :=
  digit_torsion p Nat.card_pos.ne' (by rw [← map_pow, pow_card_eq_one', map_one])

theorem finite_ch : Finite (Ch p) := by
  refine Finite.of_injective (fun χ d => redLabelOne p (χ.1 d)) ?_
  exact fun χ ψ h => Subtype.ext (MonoidHom.ext fun d =>
    (free_ref hp).unique (congrFun h d) (by rw [digit_ch, digit_ch]))

omit hp in
private lemma apart {K : Type*} [Field K] (ht : (2 : K) ≠ 0)
    (z : Gauss K) (hz : z * star z = 1) (hn : z ≠ 1) : IsUnit (z - 1) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, gN_formula, isUnit_iff_ne_zero]
  have h := congrArg QuadraticAlgebra.re hz
  simp at h ⊢
  intro e
  have hr : z.re = 1 := by
    apply mul_left_cancel₀ ht
    linear_combination h - e
  rw [hr] at e
  simp at e
  exact hn (QuadraticAlgebra.ext hr e)

theorem ch_apart (χ : Ch p) {d : GLabel p} (hd : gN d = 1) (hn : χ.1 d ≠ 1) :
    IsUnit ((χ.1 d).val - 1) := by
  have h : χ.1 d * star (χ.1 d) = 1 := by
    rw [← ch_star, ← map_mul, norm_one.mp hd, map_one]
  rw [isUnit_gauss_padic_iff, map_sub, map_one]
  apply apart
  · apply IsUnit.ne_zero
    simpa only [map_ofNat] using (unit_two p hp).map PadicInt.toZMod
  · rw [← gRedOne_star, ← map_mul]
    exact (congrArg (gRedOne p) (congrArg Units.val h)).trans (map_one _)
  · intro e
    exact hn ((free_ref hp).unique (by rw [map_one]; exact Units.ext e)
      (by rw [digit_ch, digit_one]))

/-- The components used: detecting i and the chosen element `b` of norm one. -/
noncomputable def On (b : GLabel p) (χ : Ch p) := χ.1 gIU ≠ 1 ∧ χ.1 b ≠ 1

section Orthogonality

omit hp

lemma sum_d (χ : Ch p) (hχ : χ ≠ 1) : ∑ d, (χ.1 d).val = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, (χ.1 x).val ≠ 1 := by
    by_contra! h
    exact hχ (Subtype.ext (MonoidHom.ext (fun d => Units.ext (h d))))
  refine real_vanish _ _ ?_ (sub_ne_zero.mpr hx) ?_
  · rw [star_sum]
    refine Fintype.sum_equiv Equiv.Perm.star _ _ fun d => ?_
    exact (congrArg Units.val (ch_star χ d)).symm
  · rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun d => ?_
    exact (congrArg Units.val (map_mul χ.1 d x)).symm

private noncomputable def bar (χ : Ch p) : Ch p :=
  ⟨{ toFun := fun d => star (χ.1 d)
     map_one' := by simp
     map_mul' := by simp },
   fun d => by
     change star (χ.1 (star d)) = _
     rw [ch_star]
     rfl⟩

private lemma bar_involutive : Function.Involutive (bar (p := p)) :=
  fun _ => Subtype.ext (MonoidHom.ext fun _ => star_star _)

variable [Fintype (Ch p)]
include hp

lemma sum_ch {d : GLabel p} (hd : d ≠ 1) : ∑ χ : Ch p, (χ.1 d).val = 0 := by
  let x : Ch p := ⟨(free_ref hp).lift, (free_ref hp).lift_star⟩
  have hx : (x.1 d).val ≠ 1 :=
    fun h => hd ((free_ref hp).injective (by rw [map_one]; exact Units.ext h))
  refine real_vanish _ _ ?_ (sub_ne_zero.mpr hx) ?_
  · rw [star_sum]
    exact Fintype.sum_equiv (Function.Involutive.toPerm bar bar_involutive) _ _ fun _ => rfl
  · rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ => rfl

lemma card_ch : Fintype.card (Ch p) = order p := by
  have h : (∑ χ : Ch p, ∑ d, (χ.1 d).val) = ∑ d, ∑ χ : Ch p, (χ.1 d).val :=
    Finset.sum_comm
  rw [Fintype.sum_eq_single (1 : Ch p) (fun χ hχ => sum_d χ hχ),
    Fintype.sum_eq_single (1 : GLabel p) (fun _ hd => sum_ch hp hd)] at h
  simpa [order, Nat.card_eq_fintype_card] using h.symm

end Orthogonality

end Duplex
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
