module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays.Cov

/-!
# Echo box frequencies: the size test

How prices of the box-scaled covector measurements behave under
refinement and (for nulls) transport.

The argument for transport is a convenient variation on that of
ADS qecho. We give an entirely intrinsic test: check the price of J
and ask for some time θ with both D(θ) and L(θ)E also of at least
that price. Indeed one may replace this existential test time by
coσ for the dominant σ, by the D_error estimate and Lipschitz
regularity. Then it agrees with the box test in all cases. At the
rim this even means the test after *forgetting the normal component*;
away from the poles and rim the minor component, weighted with its
box scale, is automatically controlled by angular momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc
variable [Zoom]
variable {x y : KESU} {ξ η : Cov} {σ : Dir}
variable {L L' : K → K} {p p' a b : ℝ}

/-! ## Helpers for comparing scales -/

section
variable {A : Type} [Prices A] [AddCommGroup A] [Module K A] [PriceSMul K A]
variable {u v z : K} {w : A}

lemma shrink_smul (hu : u ≠ 0) (hv : Price 0 (v/u)) (h : Price a (u • w)) :
    Price a (v • w) := by
  have g := hv.smul h
  rwa [smul_smul, div_mul_cancel₀ _ hu, zero_add] at g

lemma shrink_mul (hu : u ≠ 0) (hv : Price 0 (v/u)) (h : Price a (u * z)) :
    Price a (v * z) :=
  shrink_smul hu hv h

lemma price_mul_iff_of_ratio (hu : u ≠ 0) (hv : ExactPrice 0 (v/u)) :
    Price a (v*z) ↔ Price a (u*z) := by
  have hv' : v ≠ 0 := by
    intro e; apply hv.ne_zero; rw [e, zero_div]
  refine ⟨shrink_mul hv' ?_, shrink_mul hu hv.price⟩
  simpa only [inv_div, neg_zero] using hv.low.inv

lemma price_smul_iff (hu : ExactPrice b u) :
    Price a (u • w) ↔ Price (a-b) w := by
  rw [← inv_inv u, hu.inv.inv_smul_price_iff, sub_eq_add_neg]

lemma price_mul_iff (hu : ExactPrice b u) : Price a (u*z) ↔ Price (a-b) z :=
  price_smul_iff hu

end

lemma Width.price_mul_of_sin (hL : Width L) {t u y : K}
    (hu : Price a (L u * y)) (hs : Price a (K.sin (t-u) * y)) :
    Price a (L t * y) := by
  obtain ⟨_, ha, e⟩ := hL.lip t u
  apply hu.also
  rw [← sub_mul, e, mul_assoc]
  exact (ha.mul hs).mono (zero_add _).ge

/-! ## The three regimes and consequences -/

lemma price_view_core (hx : Core L x) :
    Price a (view L p x ξ) ↔ Price a (L x.1 • ξ) := by
  rw [view_core hx]
  exact ⟨fun h => h.1, fun h => ⟨h, .zero, .zero⟩⟩

lemma price_view_polar (hx : ¬ Core L x) (hr : ¬ Rim L p x) :
    Price a (view L p x ξ) ↔
      Price a (J x ξ) ∧ ∀ σ, Price a (L (co x σ) * w x σ ξ) := by
  rw [view_polar hx hr]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨.zero, h.2, h.1⟩⟩

lemma price_view_rim (hL : Width L) (hp : 0 < p) (hr : Rim L p x) :
    Price a (view L p x ξ) ↔ Price a (J x ξ) ∧ Price a (L (mid x) * ξ.1) := by
  rw [view_rim hL hp hr]
  exact ⟨fun h => ⟨h.2.2, h.1.1⟩, fun h => ⟨⟨h.2, .zero⟩, .zero, h.1⟩⟩

lemma Tan.price_R (h : Tan x ξ) (hy : Price a ξ.2) : Price a (R x ξ) :=
  price_abs_iff.mp (hy.krad.of_le (abs_nonneg _) h.abs_R_le)

lemma Tan.price_w (h : Tan x ξ) (g : Price a ξ) (σ : Dir) : Price a (w x σ ξ) :=
  let hy := (σ.price_val.mul (h.price_R g.2)).mono (zero_add _).ge
  ((g.1.add hy).div exactPrice_two.low).mono (sub_zero _).ge

lemma price_J (hs : Price b (s x)) (hy : Price a ξ.2) : Price (b+a) (J x ξ) := by
  have hx : Price b (KS3.xyz x.2) := price_krad_iff.mp (s_eq x ▸ hs)
  exact hx.kcross3 hy.imQ

lemma price_J_of_s (hy : Price a (s x • ξ.2)) : Price a (J x ξ) := by
  rw [J_polar, ← kcross3_smul]
  exact ((price_n x).kcross3 hy.imQ).mono (zero_add _).ge

lemma price_J_of_view (hL : Width L) (g : Price a (view L p x ξ)) :
    Price a (J x ξ) := by
  by_cases hx : Core L x
  · exact price_J_of_s (shrink_smul (hL.ne x.1) (High.price hx) (((price_view_core hx).mp g).2))
  by_cases hr : Rim L p x
  · rw [view_rim_of hx hr] at g
    exact g.2.2
  exact ((price_view_polar hx hr).mp g).1

lemma Tan.price_w_of_view (h : Tan x ξ) (hL : Width L) (hr : ¬ Rim L p x)
    (g : Price a (view L p x ξ)) (σ : Dir) : Price a (L (co x σ) * w x σ ξ) := by
  by_cases hx : Core L x
  · rw [price_mul_iff_of_ratio (hL.ne _) (hx.exact_co_rel hL σ), ← w_smul]
    exact (h.smul _).price_w ((price_view_core hx).mp g) σ
  exact ((price_view_polar hx hr).mp g).2 σ

lemma Tan.price_view (h : Tan x ξ) (hL : Width L) (g : Price a ξ) :
    Price a (view L p x ξ) := by
  by_cases hx : Core L x
  · exact (price_view_core hx).mpr (((hL.price _).smul g).mono (zero_add _).ge)
  have hj := (price_J (price_s x) g.2).mono (zero_add _).ge
  by_cases hr : Rim L p x
  · rw [view_rim_of hx hr]
    exact ⟨⟨((hL.price _).mul g.1).mono (zero_add _).ge, .zero⟩, .zero, hj⟩
  exact (price_view_polar hx hr).mpr
    ⟨hj, fun _ => ((hL.price _).mul (h.price_w g _)).mono (zero_add _).ge⟩

lemma Finer.price_view (h : Finer L' p' L p) (hp : 0 < p) (ht : Tan x ξ)
    (hr : Rim L p x → Rim L' p' x)
    (g : Price a (view L p x ξ)) : Price a (view L' p' x ξ) := by
  by_cases hx : Core L' x
  · exact (price_view_core hx).mpr (shrink_smul (h.old.ne _) (h.price_rel _)
      ((price_view_core (h.core hx)).mp g))
  by_cases hr' : Rim L' p' x
  · obtain ⟨hj, he⟩ := (price_view_rim h.old hp (h.rim hr')).mp g
    exact (price_view_rim h.new (hp.trans_le h.le) hr').mpr
      ⟨hj, shrink_mul (h.old.ne _) (h.price_rel _) he⟩
  exact (price_view_polar hx hr').mpr
    ⟨price_J_of_view h.old g, fun _ => shrink_mul (h.old.ne _) (h.price_rel _)
      (ht.price_w_of_view h.old (mt hr hr') g _)⟩

/-! ## Nulls -/

lemma Dominates.price_energy (hd : Dominates x ξ σ) (hw : Price a (w x σ ξ)) :
    Price a ξ.1 := by
  rw [← w_pair x σ ξ]
  exact hw.add (hw.of_abs_le hd)

namespace Null

lemma price_iff (h : Null x ξ) : Price a ξ ↔ Price a ξ.1 := by
  rw [price_prod_iff, ← price_krad_iff (x := ξ.2), h.krad, price_abs_iff, and_self]

lemma price_energy_iff (h : Null x ξ) (hd : Dominates x ξ σ) :
    Price a ξ.1 ↔ Price a (w x σ ξ) :=
  ⟨fun g => g.of_abs_le (h.abs_w_le σ), hd.price_energy⟩

lemma price_minor (h : Null x ξ) (hd : Dominates x ξ σ) (hj : Price a (J x ξ)) :
    Price a (s x * w x (-σ) ξ) := by
  rw [← price_abs_iff, abs_mul, abs_of_nonneg (s_nonneg x)]
  refine hj.krad.of_le (mul_nonneg (s_nonneg _) (abs_nonneg _)) (le_trans ?_ (h.minor hd))
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (s_nonneg _) (abs_nonneg _)) one_le_two

lemma price_view_core_iff (h : Null x ξ) (hx : Core L x) :
    Price a (view L p x ξ) ↔ Price a (L x.1 * ξ.1) := by
  rw [price_view_core hx, (h.smul _).price_iff]
  rfl

/-- Size by the dominant component. -/
lemma price_view_iff_dom (h : Null x ξ) (hd : Dominates x ξ σ)
    (hL : Width L) (hp : 0 < p) :
    Price a (view L p x ξ) ↔ Price a (J x ξ) ∧ Price a (L (co x σ) * ξ.1) := by
  by_cases hx : Core L x
  · rw [price_mul_iff_of_ratio (hL.ne _) (hx.exact_co_rel hL σ),
        ← h.price_view_core_iff (p := p) hx]
    exact ⟨fun g => ⟨price_J_of_view hL g, g⟩, And.right⟩
  by_cases hr : Rim L p x
  · rw [price_mul_iff_of_ratio (hL.ne _) (hr.exact_co_rel hL hp σ), price_view_rim hL hp hr]
  obtain ⟨_, hc⟩ := hL.exactAt (co x σ)
  rw [price_mul_iff hc, h.price_energy_iff hd, ← price_mul_iff hc, price_view_polar hx hr]
  refine ⟨fun g => ⟨g.1, g.2 σ⟩, fun g => ⟨g.1, fun τ => ?_⟩⟩
  rcases τ.eq_or_eq_neg σ with rfl|rfl
  · exact g.2
  · exact shrink_mul (s_ne hx) (polar_co_rel hx hL _) (h.price_minor hd g.1)

variable {θ : K}

lemma price_D_iff (h : Null x ξ) (hd : Dominates x ξ σ) (hj : Price a (J x ξ)) :
    Price a (D x θ ξ) ↔ Price a (K.sin (co x σ - θ) * ξ.1) := by
  have he := price_abs_iff.mp (hj.krad.of_le (abs_nonneg _) (h.D_error hd θ))
  exact ⟨fun g => g.also he.sub_symm, fun g => g.also he⟩

/-- Sufficient test at an arbitrary time θ. -/
lemma price_view_of (h : Null x ξ) (hL : Width L) (hp : 0 < p)
    (hj : Price a (J x ξ)) (hd : Price a (D x θ ξ)) (he : Price a (L θ * ξ.1)) :
    Price a (view L p x ξ) :=
  let ⟨_, hσ⟩ := exists_dominates x ξ
  (h.price_view_iff_dom hσ hL hp).mpr
    ⟨hj, hL.price_mul_of_sin he ((h.price_D_iff hσ hj).mp hd)⟩

/-- The invariant test. -/
lemma price_view_iff (h : Null x ξ) (hL : Width L) (hp : 0 < p) :
    Price a (view L p x ξ) ↔ Price a (J x ξ) ∧
      ∃ θ, Price a (D x θ ξ) ∧ Price a (L θ * ξ.1) := by
  constructor
  · intro g
    obtain ⟨_, hd⟩ := exists_dominates x ξ
    obtain ⟨hj, he⟩ := (h.price_view_iff_dom hd hL hp).mp g
    exact ⟨hj, _, price_abs_iff.mp (hj.krad.of_le (abs_nonneg _) (h.D_co_le hd)), he⟩
  · rintro ⟨hj, _, hd, he⟩
    exact h.price_view_of hL hp hj hd he

end Null

lemma Travel.price_view_iff (t : Travel x ξ y η) (hL : Width L) (hp : 0 < p) :
    Price a (view L p x ξ) ↔ Price a (view L p y η) := by
  rw [t.left.price_view_iff hL hp, t.right.price_view_iff hL hp]
  simp only [t.energy, t.J_eq, t.D_eq]

lemma Travel.price_view (t : Travel x ξ y η) (hL : Width L) (hp : 0 < p)
    (h : Price a (view L p x ξ)) : Price a (view L p y η) :=
  (t.price_view_iff hL hp).mp h

/-- Unlike general tangent covectors, nulls need no rim assumption here. -/
lemma Finer.price_view_null (h : Finer L' p' L p) (hp : 0 < p) (hn : Null x ξ)
    (g : Price a (view L p x ξ)) : Price a (view L' p' x ξ) :=
  let ⟨hj, _, hd, he⟩ := (hn.price_view_iff h.old hp).mp g
  hn.price_view_of h.new (hp.trans_le h.le) hj hd (shrink_mul (h.old.ne _) (h.price_rel _) he)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays
