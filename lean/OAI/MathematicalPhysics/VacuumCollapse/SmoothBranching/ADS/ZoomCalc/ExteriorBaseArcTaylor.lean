module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Priced expansions on discs

Variants of the power series lemmas for general `Hol` functions on discs
centered at zero, by rescaling. Also coefficient scaling. See also
`...Arc.More` for multidimensional versions using `iterZ`
instead of `coeffZ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

noncomputable section

variable [Zoom] [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A]
variable {p r s : ℝ} {f : K → A} {a t : K}

open Filter

theorem HolAt.iterZ_scale (n : ℕ) (a : K) (h : HolAt f (a * t)) :
    iterZ n (fun x => f (a * x)) t (fun _ => 1) =
      a ^ n • iterZ n f (a * t) (fun _ => 1) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    let g := fun x => iterZ n f x (fun _ => 1)
    have hg : HolAt g (a * t) := by
      unfold g
      clear g ih
      induction n with
      | zero => simpa using h
      | succ n ih => simp only [iterZ_succ]; exact ih.holAt_difZ_const _
    have ha : HolAt (fun x => a * x) t := (HolAt.const a).mul .id
    have de : difZ (fun x => a * x) t 1 = a := by
      simpa [difZ_id] using (HolAt.id (x := t)).difZ_const_smul a (1 : K)
    have eq : (fun y => iterZ n (fun x => f (a * x)) y (fun _ => 1)) =ᶠ[nhdsZ t]
        fun y => a ^ n • g (a * y) :=
      (ha.contAtZ.tendsto.eventually h.eventually).mono fun _ => ih
    rw [iterZ_succ, iterZ_succ, difZ_congr eq, (hg.comp ha).difZ_const_smul,
      hg.difZ_comp ha, de, hg.difZ_eq_smul, pow_succ, mul_smul]

theorem HolAt.coeffZ_scale (h : HolAt f 0) (a : K) (n : ℕ) :
    coeffZ (fun x => f (a * x)) n = a ^ n • coeffZ f n := by
  rw [coeffZ, coeffZ, HolAt.iterZ_scale n a (by simpa), mul_zero, smul_comm]

theorem Hol.coeffZ_scale (h : Hol f (disc r 0)) (a : K) (n : ℕ) :
    coeffZ (fun x => f (a * x)) n = a ^ n • coeffZ f n :=
  HolAt.coeffZ_scale ⟨_, h⟩ a n

omit [ArcTheory] in
private lemma into_disc (ht : t ∈ delta) : mon r * t ∈ disc r (0 : K) := by
  rw [mem_disc, sub_zero]
  simpa using (Price.mon r).mul_high (mem_delta.mp ht)

omit [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem Hol.arc_scaled (h : Hol f (disc r 0)) : Arc (fun t => f (mon r * t)) :=
  h ((Arc.const _).mul .id) fun _ ht => into_disc ht

theorem Hol.price_coeffZ_disc (h : Hol f (disc r 0)) (hp : ∀ t ∈ disc r 0, Price p (f t)) (n : ℕ) :
    Price (p - n * r) (coeffZ f n) := by
  have hb := h.arc_scaled.price_coeffZ (fun _ ht => hp _ (into_disc ht)) n
  rw [h.coeffZ_scale] at hb
  simpa [inv_smul_smul₀ (pow_ne_zero _ ((ExactPrice.mon r).ne_zero)), sub_eq_neg_add] using
    ((ExactPrice.mon r).pow n).inv.price.smul hb

theorem Hol.price_sub_sum_range (h : Hol f (disc r 0)) (hp : ∀ t ∈ disc r 0, Price p (f t))
    (hrs : r < s) (ht : Price s t) (n : ℕ) :
    Price (p + n * (s - r)) (f t - ∑ i ∈ Finset.range n, t ^ i • coeffZ f i) := by
  let u := t * (mon r)⁻¹
  have hu : Price (s-r) u := ht.mul (ExactPrice.mon r).inv.price
  have he : u * mon r = t := inv_mul_cancel_right₀ (ExactPrice.mon r).ne_zero _
  simpa only [mul_comm (mon r) u, h.coeffZ_scale, smul_smul, ← mul_pow, he] using
    h.arc_scaled.price_sub_sum_range (fun _ ht => hp _ (into_disc ht))
      (sub_pos.mpr hrs) hu n

theorem Hol.convs_sum_range (h : Hol f (disc r 0)) (ht : t ∈ disc r 0) :
    Convs (fun n => ∑ i ∈ Finset.range n, t ^ i • coeffZ f i) (f t) := by
  let u := t * (mon r)⁻¹
  rw [mem_disc, sub_zero] at ht
  have hu : u ∈ delta := mem_delta.mpr (by simpa using ht.mul_price (ExactPrice.mon r).inv.price)
  have he : u * mon r = t := inv_mul_cancel_right₀ (ExactPrice.mon r).ne_zero _
  simpa only [mul_comm (mon r) u, h.coeffZ_scale, smul_smul, ← mul_pow, he] using
    h.arc_scaled.convs_sum_range hu

theorem HolAt.coeffZ_linear (h : HolAt f 0) {B : Type} [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] (L : A →ₗ[K] B) (n : ℕ) :
    coeffZ (fun x => L (f x)) n = L (coeffZ f n) := by
  obtain ⟨r, h⟩ := h
  have e := h.arc_scaled.coeffZ_linear L n
  apply smul_right_injective _ (pow_ne_zero n (ExactPrice.mon r).ne_zero)
  dsimp only
  rw [← (h.linear L).coeffZ_scale, ← map_smul, ← h.coeffZ_scale]
  exact e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
