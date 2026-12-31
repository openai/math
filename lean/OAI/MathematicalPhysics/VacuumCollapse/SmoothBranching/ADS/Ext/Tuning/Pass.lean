module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Sound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Tone compiler II: geometry and optics

* Angular clearance
* Cutoffs and widths
* The stages
* Optical axis
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

noncomputable section

/-!
# Clearance, sharp angular width

A timelike carrier `k` doesn't resonate on the cone. If
its quadratic form has price `2ℓ` (think of squared aperture),
the divisor `D` (pairing of momentum `p` with carrier)
is bounded below on the same scale. But we need analyticity
(of inversion) with angular width cost just a bit above **ℓ**,
not `2ℓ`, within the cone.

We show that under this much motion, with the quadratic form
of the momentum negligible, the divisor has much less than
order-one *relative* change. For this use Lorentz geometry
once again: in case of small divisor, estimate proximity of
directions from that smallness; then use it to gain smallness
in variation.

We allow additional homogeneity parameters, useful when
cutting off and smoothly extending symbols.
-/

section
namespace Cone
open ZoomCalc
open scoped Matrix
local notation "V" => Fin 4 → K
local notation "M" => Matrix (Fin 4) (Fin 4) K
local notation "Q" => quadForm

variable [Zoom] {g : M} {k p p' : V} {b c e f r : ℝ}

@[expose] public def D (g : M) (k p : V) : K := k ⬝ᵥ (g⁻¹ *ᵥ p)

lemma comm (hg : Healthy g) (x y : V) : D g x y = D g y x := by
  conv_lhs => rw [D, Matrix.dotProduct_mulVec, ← hg.symm.inv.eq,
    Matrix.vecMul_transpose, dotProduct_comm]
  rfl

lemma expand (hg : Healthy g) (x y : V) :
    Q g (x - y) = Q g x - 2 * D g x y + Q g y := by
  have hc := comm hg y x
  unfold D quadForm at *
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hc]
  ring

lemma D_smul (a : K) (x y : V) : D g x (a • y) = a * D g x y := by
  rw [D, Matrix.mulVec_smul, dotProduct_smul]; rfl

lemma Q_smul (a : K) (x : V) : Q g (a • x) = a ^ 2 * Q g x := by
  simp only [quadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, pow_two, mul_assoc]

lemma D_price (hg : Healthy g) (hp : Price b p) (hk : Price c k) :
    Price (c + b) (D g k p) := by
  unfold D; zprice [hp, hk, hg.inv_price]

lemma tail_low {v : V} (hv : Low r v) (hz : v 0 = 0) : Low r (Fin.tail v) := by
  intro h
  apply hv
  refine high_pi_iff.mpr (Fin.cases ?_ (fun i => ?_))
  · rw [hz]; exact High.zero
  exact h.apply i

lemma space (hg : Healthy g) {v : V} (hz : v 0 = 0) :
    0 ≤ Q g v ∧ valZ (Q g v) ≤ valZ v + valZ v := by
  by_cases hv : v = 0
  · rw [hv, quadForm, zero_dotProduct, valZ_zero, valZ_zero]
    simp
  obtain ⟨r, hr⟩ := exists_exact hv
  constructor
  · rw [← Fin.cons_self_tail v, hz]
    exact (hg.spatial_pos _ (tail_low hr.low hz).ne_zero).le
  have low : Low 0 (Q g (mon (-r) • v)) := by
    have h : Low 0 (mon (-r) • v) := by zprice [hr]
    have z : (mon (-r) • v) 0 = 0 := by rw [Pi.smul_apply, hz, smul_zero]
    rw [← Fin.cons_self_tail (mon (-r) • v), z]
    exact hg.spatial_low _ (tail_low h z)
  rw [Q_smul] at low
  zprice [low, hr]

lemma time (hg : Healthy g) (hp : ExactPrice b p) (hQ : High (2 * b) (Q g p)) :
    Low b (p 0) := by
  intro h
  let u : V := Pi.single 0 (p 0)
  have hu : High b u := by
    refine high_pi_iff.mpr fun i => ?_
    simp only [u, Pi.single_apply]; split
    · exact h
    · exact .zero
  have hz : (p - u) 0 = 0 := by simp [u]
  have hv : High (2 * b) (Q g (p - u)) := by
    have hd : High (2 * b) (D g p u) := by unfold D; zprice [hu, hp, hg.inv_price]
    have hq : High (2 * b) (Q g u) := by unfold quadForm; zprice [hu, hg.inv_price]
    rw [expand hg]; zprice [hd, hq, hQ]
  zprice [hu, hp, hv, space hg hz]

lemma tangential (hg : Healthy g) (hp : High e (Q g p)) (hp' : High e (Q g p'))
    {α r : ℝ} (hd : High α (p' - p)) (he : r ≤ e) (ha : r ≤ 2 * α) :
    High r (D g p (p' - p)) := by
  have idn := expand hg p (-(p' - p))
  have q : High r (Q g (-(p' - p))) := by unfold quadForm; zprice [hd, ha, hg.inv_price]
  have neg : D g p (-(p' - p)) = -D g p (p' - p) := by
    rw [D, Matrix.mulVec_neg, dotProduct_neg]; rfl
  rw [sub_neg_eq_add, add_sub_cancel, neg] at idn
  zprice [idn, hp, hp', he, q]

/-- `e` is cone constraint, `b` momentum valuation, `c` price bound on
carrier, `f` valuation upper bound for its quadratic form. -/
public theorem clear (hg : Healthy g) (hp : ExactPrice b p) (hQ : High e (Q g p))
    (hk : Price c k) (ht : Q g k ≤ 0) (hf : Low f (Q g k))
    (he : f - 2 * c ≤ e - 2 * b) :
    Low (f + b - c) (D g k p) ∧
    ∀ {p' : V} {r α : ℝ}, High e (Q g p') → High α (p' - p) →
      f - 2 * c ≤ 2 * (α - b) →
      Price r (D g k p) → High r (D g k p' - D g k p) := by
  have hcc : 2 * c ≤ f := by
    have h : Price (c + c) (Q g k) := D_price hg hk hk
    zprice [h, hf]
  have h₀ := time hg hp (hQ.mono (by zprice [hcc, he]))
  let a := k 0 / p 0
  let v := k - a • p
  have ha : Price (c - b) a := by dsimp [a]; zprice [hk, h₀]
  have hz : v 0 = 0 := by
    simp only [v, a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ h₀.ne_zero, sub_self]
  have hv := space hg hz
  have hQv : Q g v - Q g k = -(2 * (a * D g k p)) + a ^ 2 * Q g p := by
    rw [expand hg k (a • p), D_smul, Q_smul]
    abel
  have bound : Low f (Q g v - Q g k) ∧
      valZ (Q g v - Q g k) ≤ valZ v + valZ v := by
    zprice +sign [ht, hv, hf]
  have err : High f (a ^ 2 * Q g p) := by zprice [ha, hQ, he]
  have lo : Low (f + b - c) (D g k p) := by zprice [bound.1, hQv, err, ha]
  refine ⟨lo, ?_⟩
  intro p' r α hp' hd hα hD
  have le : r ≤ f + b - c := by zprice [lo, hD]
  have prox : Price ((c - b + r) / 2) v := by zprice [bound.2, hQv, err, ha, hD, le]
  have ang : High (f - 2 * c + 2 * b) (D g p (p' - p)) :=
    tangential hg hQ hp' hd (by zprice [he]) (by zprice [hα])
  have sp : High r (D g v (p' - p)) := by
    unfold D; zprice [prox, hd, hg.inv_price, le, hα]
  have eq : D g k p' - D g k p = D g v (p' - p) + a * D g p (p' - p) := by
    simp only [D, v, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_add_cancel]
    rw [Matrix.mulVec_sub, dotProduct_sub]
  rw [eq]
  zprice [ha, ang, le, sp]

end Cone
end

@[expose] public section

/-!
# Cutoffs and inverse formulas for tone symbols

Basic regularity of the (smoothly regularized) symbols.
Their exact formulas on the regions of interest.
Sharper optical regularity along the nominal cone.
-/

section
open ZoomCalc
open scoped Matrix

variable [Zoom]

/-! ## Regularization -/

section

variable {r : ℝ} {x : K}

theorem price_bump (r : ℝ) (x : K) : Price 0 (bump r x) :=
  Price.smoothTransition _

theorem bump_one (hx : High r x) : bump r x = 1 := by
  apply K.smoothTransition.one_of_one_le
  have : (mon (-r) * x) ^ 2 < 1 := by widthprice +sign [hx]
  linarith only [this]

theorem bump_size (hx : bump r x ≠ 0) : Price r x := by
  by_contra h
  refine hx (K.smoothTransition.zero_of_nonpos ?_)
  widthprice +sign [h]

theorem tame_eq (hx : ¬ Price r x) : tameInv r x = x⁻¹ := by
  have h : bump r x = 0 := not_ne_iff.mp (mt bump_size hx)
  rw [tameInv, h, mul_zero, add_zero, pow_two, mul_inv_rev]
  field_simp

private def bd (r : ℝ) (x : K) := x ^ 2 + mon (2 * r) * bump r x

private theorem low_bd (r : ℝ) (x : K) : Low (2 * r) (bd r x) := by
  unfold bd
  by_cases hx : High r x
  · rw [bump_one hx]
    widthprice [hx]
  have h : 0 ≤ bump r x := K.smoothTransition.nonneg _
  widthprice +sign [hx, h]

theorem tame_price (r : ℝ) (x : K) : Price (-r) (tameInv r x) := by
  by_cases hx : Price r x
  · change Price _ (x * (bd r x)⁻¹)
    widthprice [hx, low_bd r x]
  rw [tame_eq hx]
  widthprice [hx]

variable [ArcTheory] [ElemTheory]

theorem uniform_bump (r : ℝ) : UniformZ r (bump r) := by
  have h : UniformZ r (fun x : K => 2 - (mon (-r) * x) ^ 2) :=
    (UniformZ.const _).sub' (((UniformZ.const _).mul' .id).pow 2)
  refine ⟨h.lifts.smoothTransition, fun x => ?_⟩
  by_cases hx : Price r x
  · exact (UniformZ.smoothTransition.hol _).comp (h.hol x)
      ((h.hol x).mapsTo_disc (by intro y hy; widthprice [hx, hy]))
  apply (Hol.const 0).congr
  intro y hy
  exact (not_ne_iff.mp (mt bump_size (by widthprice [hx, hy]))).symm

theorem uniform_tame (r : ℝ) : UniformZ r (tameInv r) := by
  have h : UniformZ r (bd r) :=
    (UniformZ.id.pow 2).add' ((UniformZ.const _).mul' (uniform_bump r))
  refine ⟨LiftsOn.id.mul (h.lifts.inv (fun x _ => (low_bd r x).ne_zero)), fun x => ?_⟩
  by_cases hx : Price r x
  · refine Hol.id.mul ((h.hol x).inv (fun y hy => ⟨?_, low_bd r y⟩))
    unfold bd
    widthprice [hx, hy, price_bump r y]
  obtain ⟨p, hp⟩ := exists_exact (show x ≠ 0 by widthprice [hx])
  apply (Hol.id.inv (p := p) (by intro y hy; widthprice [hx, hp, hy])).congr
  intro y hy
  exact (tame_eq (by widthprice [hx, hy])).symm

end

/-! ## Momentum compactification -/

theorem root_price {x : K4} {r} (h : Price r (x ⬝ᵥ x)) : Price (r / 2) x := by
  intro i
  have hp : Price r ((x i) ^ 2) := h.of_le (sq_nonneg _) (by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ _))
  widthprice [hp]

theorem root_exact {x : K4} (hx : ExactPrice 0 x) : ExactPrice 0 (x ⬝ᵥ x) := by
  refine ⟨by widthprice [hx], ?_⟩
  rintro ⟨r, h₀, hr⟩
  widthprice [hx, h₀, root_price hr]

theorem uniform_cap' [ArcTheory] [ElemTheory] (r : ℝ) :
    UniformZ (r / 2) (fun p : K4 => bump r (p ⬝ᵥ p)) := by
  have h : UniformZ (r / 2) (fun p : K4 => p ⬝ᵥ p) := UniformZ.id.dotProduct .id
  refine ⟨h.lifts.post (uniform_bump r).lifts, fun x => ?_⟩
  by_cases hx : Price (r / 2) x
  · exact ((uniform_bump r).hol _).comp (h.hol x)
      ((h.hol x).mapsTo_disc (by intro p hp; widthprice [hx, hp]))
  apply (Hol.const 0).congr
  intro p hp
  symm
  by_contra h
  widthprice [root_price (bump_size h), hp, hx]

theorem compose [ArcTheory] {X T : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] [Reps X T] {f : X → K} {g : K → K}
    {r a b p : ℝ} (hg : UniformZ a g) (hf : UniformZ b f) (hp : Price p f)
    (hle : b ≤ r ∧ a ≤ p + r - b) : UniformZ r (fun x => g (f x)) :=
  hg.comp (hf.mono' hle.1) (fun _ _ hy => (hf.high_sub hp hy).mono hle.2)

variable [Request] [Design] [Forecast]

private def guardP (d : Page) (p : K4) : K4 :=
  bump (-d.s 1100) (p ⬝ᵥ p) • p

section
variable {d : Page} {p : K4}

private theorem guardP_eq (h : cap d p ≠ 0) : guardP d p = p := by
  rw [guardP, bump_one (by widthprice [bump_size h]), one_smul]

private theorem guardP_price (d : Page) (p : K4) : Price (-d.s 1100) (guardP d p) := by
  rw [guardP]
  by_cases h : bump (-d.s 1100) (p ⬝ᵥ p) = 0
  · rw [h, zero_smul]; exact Price.zero
  widthprice [root_price (bump_size h), price_bump (-d.s 1100) (p ⬝ᵥ p)]

theorem cap_exact (d : Page) (hp : ExactPrice 0 p) : cap d p = 1 :=
  bump_one (by widthprice [hp])

theorem rad_price (d : Page) (p : K4) : Price (-d.s 1000) (rad d p) :=
  tame_price _ _

theorem rad_exact (d : Page) (hp : ExactPrice 0 p) :
    rad d p = (p ⬝ᵥ p)⁻¹ :=
  tame_eq (by widthprice [root_exact hp])

theorem rad_exact_price (d : Page) (hp : ExactPrice 0 p) : ExactPrice 0 (rad d p) := by
  rw [rad_exact d hp]
  widthprice [root_exact hp]

end

open Lucid OpticK Avg

/-! ## Exact formulas on the illuminated cone -/

section
variable {d : Page} {s : Scene} {z : Phase 4} {j : Label}

theorem χ_one (hp : ExactPrice 0 z.2) (hq : Price (d.s 18000) (s.quad z.1 z.2)) :
    χ d s z = 1 := by
  rw [χ, cap_exact d hp, bump_one (by widthprice [rad_exact_price d hp, hq]),
    mul_one, KC.ofK_one]

theorem χ_off (hp : ExactPrice 0 z.2) (hz : z ∉ zone d s) : χ d s z = 0 := by
  have h : bump (d.s 16000) (rad d z.2 * s.quad z.1 z.2) = 0 := by
    by_contra h
    apply hz
    show Price _ (s.quad z.1 z.2)
    widthprice [rad_exact_price d hp, bump_size h]
  rw [χ, h, mul_zero, KC.ofK_zero]

theorem χ_price (d : Page) (s : Scene) (z) : Price 0 (χ d s z) := by
  rw [χ]
  exact price_ofK_iff.mpr (by
    simpa only [add_zero] using (show Price 0 (cap d z.2) from price_bump ..).mul
      (price_bump (d.s 16000) (rad d z.2 * s.quad z.1 z.2)))

theorem focus_exact {p : K4} (hp : ExactPrice 0 p) {D : K} (hD : Low (d.s 11000) D) :
    focus d p D = D⁻¹ := by
  have hr := rad_exact_price d hp
  rw [focus, cap_exact d hp, one_mul, tame_eq (by widthprice [hr, hD])]
  have hd := hD.ne_zero
  have := hr.ne_zero
  field_simp

theorem face_divisor (hg : Healthy (s.nom z.1)) (hf : OnFace d s j z.1)
    (hp : ExactPrice 0 z.2) (hz : z ∈ zone d s) :
    Low (d.s 11000) (divisor s j z.1 z.2) := by
  have hq : Price (d.s 14000) (quadForm (s.nom z.1) z.2) := hz
  simpa only [add_zero, sub_zero] using! (Cone.clear hg hp
    (hq.high (show d.s 12000 < _ by widthprice [])) hf.exact.price hf.timelike.le hf.low
    (by widthprice [])).1

theorem focus_price (hg : Healthy (s.nom z.1)) (hf : OnFace d s j z.1)
    (hp : ExactPrice 0 z.2) :
    Price (-d.s 20000) (focus d z.2 (divisor s j z.1 z.2)) := by
  have h : Price 0 (divisor s j z.1 z.2) := by
    rw [divisor]; widthprice [hp, hf.exact, hg.inv_price]
  rw [focus, cap_exact d hp, one_mul]
  widthprice [rad_exact_price d hp, h, tame_price (d.s 20000)
    (rad d z.2 * divisor s j z.1 z.2 ^ 2)]

end

/-! ## Width at large cost -/

variable {ρ : Type} {d : Page} {m : (ρ → K) → Scene} {s : Scene} {j : Label}

omit [Request] [Design] [Forecast] in
theorem stage_width {A R : Type} [Arcs A] [Reps A R] {r} {f : Stage ρ → A}
    (h : UniformZ r f) :
    UniformZ r (fun y : Screen ρ => f (y.1, y.2.1)) :=
  h.comp (UniformZ.id.fst.pair UniformZ.id.snd.fst)
    (fun _ _ hy => hy.fst.pair hy.snd.fst)

theorem Suit.freq (h : Suit d m) (u v) (j) : (m u).freq j = (m v).freq j := by
  rw [Scene.freq, h.fixed u v]; rfl

theorem Suit.omega (h : Suit d m) (u v) (j) : (m u).omega j = (m v).omega j := by
  rw [Scene.omega, h.freq u v]; rfl

variable [ArcTheory] [ElemTheory]

private theorem cap_u (d : Page) :
    UniformZ (d.s 130000) (fun y : Screen ρ => cap d y.2.2) :=
  ((uniform_cap' _).mono' (show -d.s 1000 / 2 ≤ d.s 130000 by widthprice []))
    |>.pre_snd.pre_snd

private theorem GP (d : Page) :
    UniformZ (d.s 20) (fun y : Screen ρ => guardP d y.2.2) :=
  (((uniform_cap' (-d.s 1100)).mono' (by widthprice [])).ksmul .id).pre_snd.pre_snd

variable [Finite ρ]

private theorem rad_u (d : Page) :
    UniformZ (d.s 2000) (fun y : Screen ρ => rad d (guardP d y.2.2)) := by
  refine compose (p := -d.s 1200) (uniform_tame _) ((GP d).dotProduct (GP d))
    (fun y => ?_) (by widthprice [])
  widthprice [guardP_price d y.2.2]

theorem Suit.χ_light (h : Suit d m) (a : ℝ) :
    KeyLight d m a (fun y => χ d (m y.1) y.2) := by
  refine ⟨?_, fun _ _ _ _ _ hp hq => (Arc.const 1).congr fun t ht =>
    (χ_one (hp t ht) (hq t ht)).symm⟩
  let Q (y : Screen ρ) := (m y.1).quad y.2.1 (guardP d y.2.2)
  have hq : UniformZ (d.s 2000) Q :=
    ((GP d).dotProduct ((stage_width h.inv).mulVec (GP d))).mono' (by widthprice [])
  have e : (fun y : Screen ρ => χ d (m y.1) y.2) = (fun y =>
      KC.ofK (cap d y.2.2 * bump (d.s 16000) (rad d (guardP d y.2.2) * Q y) : K)) := by
    funext y
    by_cases hn : cap d y.2.2 = 0
    · simp only [χ, hn, zero_mul]
    dsimp only [Q]; rw [guardP_eq hn]; rfl
  rw [e]
  refine ((cap_u _).mul' (compose (p := -d.s 2000) (uniform_bump _)
    ((rad_u d).mul' hq) (fun y => ?_) (by widthprice []))).ofK
  unfold Q Scene.quad
  widthprice [guardP_price d y.2.2, rad_price d (guardP d y.2.2),
    (h.healthy y.1 y.2.1).inv_price]

theorem Suit.response_width [HullTheory] (h : Suit d m)
    (hj : Price (-d.s 120000) (back j)) :
    UniformZ (d.s 130000) (fun y : Screen ρ => response d (m y.1) j y.2) := by
  let D (y : Screen ρ) := divisor (m y.1) j y.2.1 (guardP d y.2.2)
  let R (y : Screen ρ) := rad d (guardP d y.2.2)
  have hd : UniformZ (d.s 2000) D :=
    ((stage_width (h.p j)).dotProduct ((stage_width h.inv).mulVec (GP d))).mono'
      (by widthprice [])
  have ht : UniformZ (d.s 130000) (fun y => tameInv (d.s 20000) (R y * D y ^ 2)) := by
    refine compose (p := -d.s 123000) (uniform_tame _)
      ((rad_u d).mul' (hd.pow 2)) (fun y => ?_) (by widthprice [])
    dsimp only [R, D, divisor]
    widthprice [h.p_price hj y.1 y.2.1, (h.healthy y.1 y.2.1).inv_price,
      guardP_price d y.2.2, rad_price d (guardP d y.2.2)]
  have e : (fun y : Screen ρ => response d (m y.1) j y.2) = (fun y =>
      (KC.I * ((m 0).omega j : KC) * 2)⁻¹ *
        KC.ofK (cap d y.2.2 * R y * D y * tameInv (d.s 20000) (R y * D y ^ 2))) := by
    funext y
    rw [response, focus, h.omega y.1 0]
    by_cases hn : cap d y.2.2 = 0
    · simp only [hn, zero_mul]
    dsimp only [R, D]; rw [guardP_eq hn]
  rw [e]
  have le : d.s 2000 ≤ d.s 130000 := by widthprice []
  exact (UniformZ.const _).mul' ((((cap_u d).mul' ((rad_u d).mono' le)).mul'
    (hd.mono' le)).mul' ht).ofK

/-! ## Extension regular across angular probes

For sharp cost we replace the response off-face. We are free to do
this because a stripe requires actual clearance at each nonzero
value, at the *precise* aperture assigned to the stamp. Thus a
cutoff suffices, adapted to that aperture.

If `b` is a little above twice the aperture exponent,
restrict to
`- mon (-b) * sq > 1 + p ⬝ᵥ p`.
Here `p` denotes the carrier, not the momentum.
-/

def shade (b : ℝ) (s : Scene) (j : Label) (x : K4) : K :=
  K.smoothTransition (-(mon (-b) * s.sq j x) - (1 + s.p j x ⬝ᵥ s.p j x))

section
omit [ArcTheory] [ElemTheory] [Request] [Design] [Forecast]
variable {x : K4} {b : ℝ}

theorem shade_one (hp : Price 0 (s.p j x)) (ht : s.sq j x < 0)
    (hq : ¬ Price b (s.sq j x)) : shade b s j x = 1 := by
  apply K.smoothTransition.one_of_one_le
  widthprice +sign [hp, ht, hq]

private theorem shade_active (h : shade b s j x ≠ 0) :
    s.sq j x ≤ 0 ∧ ∃ c, c ≤ 0 ∧ Price c (s.p j x) ∧ Low (b + 2 * c) (s.sq j x) := by
  let n := s.p j x ⬝ᵥ s.p j x
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ht : 0 < -(mon (-b) * s.sq j x) - (1 + n) :=
    lt_of_not_ge fun he => h (K.smoothTransition.zero_of_nonpos he)
  obtain ⟨r, hr⟩ := exists_exact (show 1 + n ≠ 0 by widthprice +sign [hn])
  refine ⟨?_, r / 2, ?_, root_price (show Price r n by widthprice +sign [hn, hr]), ?_⟩
  all_goals widthprice +sign [hn, ht, hr]

end

omit [ElemTheory] in
theorem Suit.sq [HullTheory] (h : Suit d m) (j : Label) :
    UniformZ (d.s 20) (fun y : Stage ρ => (m y.1).sq j y.2) :=
  (h.p j).dotProduct (h.inv.mulVec (h.p j))

theorem shade_width [HullTheory] (h : Suit d m) (hj : Price (-d.s 120000) (back j))
    {b} (hb : b ≤ d.s 11000) :
    UniformZ (d.s 130000) (fun y : Stage ρ => shade b (m y.1) j y.2) := by
  refine compose (p := -d.s 124000) UniformZ.smoothTransition
    ((((UniformZ.const _).mul' (h.sq j)).neg').sub'
      ((UniformZ.const _).add' ((h.p j).dotProduct (h.p j))))
    (fun y => ?_) (by widthprice [])
  widthprice [hb, h.p_price hj y.1 y.2, h.sq_price hj y.1 y.2]

section
omit [ElemTheory]

private theorem quad_close (h : Suit d m) {w y : Screen ρ}
    (hp : Price 0 w.2.2) (hy : High (d.s 130000) (y - w)) :
    High (d.s 20000) ((m y.1).quad y.2.1 y.2.2 - (m w.1).quad w.2.1 w.2.2) := by
  have u : UniformZ (d.s 20) (fun y : Screen ρ => (m y.1).quad y.2.1 y.2.2) :=
    UniformZ.id.snd.snd.dotProduct ((stage_width h.inv).mulVec UniformZ.id.snd.snd)
  refine ((u.hol w).high_sub_disc (fun v hv => show Price 0 _ from ?_)
    (show y ∈ _ from hy.mono (by widthprice [])) mem_disc_self hy).mono
      (by widthprice [])
  have hm : High (d.s 20) (v.2.2 - w.2.2) := hv.snd.snd
  rw [Scene.quad]
  widthprice [hp, hm, (h.healthy v.1 v.2.1).inv_price]

theorem zone_wide (h : Proper d s) {Ω} (ho : See d Ω) {r} (hr : d.s 130000 ≤ r) :
    Wide r (Ω \ zone d s) := by
  intro z hz y hy
  have hc := (mem_disc.mp hy).mono hr
  refine ⟨ho.wide _ hz.1 hc, fun hq => hz.2 ?_⟩
  have h0 : High (d.s 130000) ((0 : Unit → K) - 0) := by widthprice []
  have hd := quad_close h.suit (w := (0, z)) (y := (0, y)) (ho.momentum z hz.1).price
    (h0.pair hc)
  change Price (d.s 14000) (s.quad z.1 z.2)
  dsimp only at hd
  change Price (d.s 14000) (s.quad y.1 y.2) at hq
  widthprice [hd, hq]

variable [HullTheory]

private theorem D_u (h : Suit d m) (j : Label) :
    UniformZ (d.s 20) (fun y : Screen ρ => divisor (m y.1) j y.2.1 y.2.2) :=
  (stage_width (h.p j)).dotProduct ((stage_width h.inv).mulVec UniformZ.id.snd.snd)

private theorem D_close (h : Suit d m) (hj : Price (-d.s 120000) (back j))
    {w y : Screen ρ} (hp : Price 0 w.2.2) (hy : High (d.s 130000) (y - w)) :
    High (d.s 20000) (divisor (m y.1) j y.2.1 y.2.2 - divisor (m w.1) j w.2.1 w.2.2) := by
  refine (((D_u h j).hol w).high_sub_disc (fun v hv => show Price (-d.s 122000) _ from ?_)
    (show y ∈ _ from hy.mono (by widthprice [])) mem_disc_self hy).mono
      (by widthprice [])
  have hm : High (d.s 20) (v.2.2 - w.2.2) := hv.snd.snd
  rw [divisor]
  widthprice [hp, hm, (h.healthy v.1 v.2.1).inv_price, h.p_price hj v.1 v.2.1]

private def deep (d : Page) (m : (ρ → K) → Scene) (y : Screen ρ) : Prop :=
  ExactPrice 0 y.2.2 ∧ Price (d.s 18000) ((m y.1).quad y.2.1 y.2.2)

private theorem D_stable (h : Suit d m) (hj : Price (-d.s 120000) (back j))
    {w} (hw : deep d m w) {a b : ℝ} (hb : b ≤ d.s 11000) (ha : b ≤ 2 * a)
    (hshade : shade b (m w.1) j w.2.1 ≠ 0) :
    ∃ r ≤ d.s 11000, ∀ {y}, deep d m y →
      High (d.s 130000) (y.1 - w.1) → High (d.s 130000) (y.2.1 - w.2.1) →
      High a (y.2.2 - w.2.2) →
      ExactPrice r (divisor (m y.1) j y.2.1 y.2.2) := by
  obtain ⟨ht, c, hc, hp, hq⟩ := shade_active hshade
  obtain ⟨hl, hs⟩ := Cone.clear (h.healthy w.1 w.2.1) hw.1
    (hw.2.high (show d.s 16000 < _ by widthprice []))
    hp ht hq (by widthprice [hb])
  change Low _ (divisor (m w.1) j w.2.1 w.2.2) at hl
  obtain ⟨r, hr⟩ := exists_exact hl.ne_zero
  have le : r ≤ d.s 11000 := by widthprice [hl, hb, hc, hr]
  refine ⟨r, le, ?_⟩
  intro y hy h₁ h₂ hm
  let v : Screen ρ := (w.1, w.2.1, y.2.2)
  have hv : High (d.s 130000) (y - v) :=
    h₁.pair (h₂.pair (show High _ (y.2.2 - y.2.2) by widthprice []))
  have pv : Price 0 v.2.2 := hy.1.price
  have qv : High (d.s 16000) ((m v.1).quad v.2.1 v.2.2) := by
    widthprice [quad_close h pv hv, hy.2]
  have dv : High r (divisor (m v.1) j v.2.1 v.2.2 - divisor (m w.1) j w.2.1 w.2.2) :=
    hs qv hm (by widthprice [ha]) hr.price
  widthprice [dv, hr, le, D_close h hj pv hv]

end

def beam (d : Page) (m : (ρ → K) → Scene) (b : ℝ) (j : Label) (y : Screen ρ) : KC :=
  (shade b (m y.1) j y.2.1 : KC) * response d (m y.1) j y.2

variable [HullTheory]

theorem Suit.beam_light (h : Suit d m) (hj : Price (-d.s 120000) (back j))
    {a b : ℝ} (h₁ : d.s 10000 ≤ a) (hb : b ≤ d.s 11000) (ha : b ≤ 2 * a) :
    KeyLight d m a (beam d m b j) := by
  have hu := shade_width h hj hb
  refine ⟨(stage_width hu).ofK.mul' (h.response_width hj), ?_⟩
  intro γ hg hm hx hp he hq
  by_cases no : ∀ t ∈ delta, shade b (m (γ t).1) j (γ t).2.1 = 0
  · exact (Arc.const 0).congr fun t ht => by
      dsimp only [beam]; rw [no t ht, KC.ofK_zero, zero_mul]
  have deep' : ∀ t ∈ delta, deep d m (γ t) := fun t ht => ⟨he t ht, hq t ht⟩
  have pair {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
      {r} {x y z : A} (hy : y ∈ disc r x) (hz : z ∈ disc r x) : High r (y - z) := by
    rw [← sub_sub_sub_cancel_right y z x]
    exact (mem_disc.mp hy).sub hz
  push Not at no
  obtain ⟨t, ht, hy⟩ := no
  obtain ⟨r, hr, st⟩ := D_stable h hj (deep' t ht) hb ha hy
  let D (t : K) := divisor (m (γ t).1) j (γ t).2.1 (γ t).2.2
  have ex : ∀ s ∈ delta, ExactPrice r (D s) := fun s hs =>
    st (deep' s hs) (pair (hm s hs) (hm t ht))
      (pair (hx s hs) (hx t ht)) (pair (hp s hs) (hp t ht))
  have hd : Arc D := by
    refine (D_u h _).hol (γ 0) hg (fun s hs => ?_)
    have le : d.s 20 ≤ d.s 130000 := by widthprice []
    exact ((mem_disc.mp (hm s hs)).mono le).pair
      (((mem_disc.mp (hx s hs)).mono le).pair
        ((mem_disc.mp (hp s hs)).mono (by widthprice [h₁])))
  have hsh := hu.hol ((γ 0).1, (γ 0).2.1) (hg.fst.pair hg.snd.fst)
    (fun s hs => (mem_disc.mp (hm s hs)).pair (hx s hs))
  have hinv := hd.inv (fun s hs => (ex s hs).price) (ex 0 zero_mem_delta).low
  refine hsh.ofK.mul (((Arc.const (KC.I * ((m 0).omega j : KC) * 2)⁻¹).mul
    hinv.ofK).congr ?_)
  intro s hs
  dsimp only
  rw [response, h.omega (γ s).1 0, focus_exact (he s hs) ((ex s hs).low.mono hr)]

/-- Supply a backdrop equal to the response wherever this stripe is used. -/
theorem Film.Hall.shine {t : Tune} {σ β ι : Type} {c : Film t σ β ρ ι}
    {H : Score.Hall σ β ρ} (h : c.Hall H) (n : MI σ) (hj : InRange c.page j) :
    ∃ f : Screen ρ → KC, H.ether (fun _ => f) ∧
      ∀ y, c.Clear n j (y.1, y.2.1) →
        f y = response c.page (c.scene y.1) j y.2 := by
  obtain ⟨a, ha, hi, hk⟩ := h.factors
  let b := min (2 * a) (c.page.s 11000)
  have lt : 2 * c.toll n < b := by
    unfold b
    rcases toll_cases (c := c) (n := n) with e|⟨i, hi', e⟩
    · widthprice [e, ha]
    · widthprice [e, hi i hi', h.licensed.toll n]
  refine ⟨_, hk _ (h.licensed.suit.beam_light hj.carrier ha (b := b)
    (min_le_right ..) (min_le_left ..)), ?_⟩
  intro y hy
  have hs := shade_one hy.face.exact.price hy.face.timelike
    (b := b) (by widthprice [hy.exact, lt])
  dsimp only at hs
  rw [beam, hs, KC.ofK_one, one_mul]

end

section
open ZoomCalc
open scoped Matrix

/-! ## Joint liftability on the lattice -/

variable [Zoom]

private def flag (j : Label) : K := bump 1 (back j ⬝ᵥ back j)

private theorem flag_zero {j : Label} (hj : CartInt j) (hn : back j ≠ 0) : flag j = 0 := by
  by_contra h
  have hp := root_price (bump_size h)
  apply hn
  funext i
  by_contra hi
  have lo : Low 0 (back j i) := low_int (cartInt_k.mp (cartInt_pi.mp hj i.succ)) hi
  widthprice [hp i, lo]

private theorem flag_one {j : Label} (hj : back j = 0) : flag j = 1 := by
  rw [flag, hj, zero_dotProduct]; exact bump_one High.zero

variable {A R : Type} [Reps A R] {U : Set A} {j : A → Label}

theorem lift_dot {p q : A → K4} (hp : LiftsOn p U) (hq : LiftsOn q U) :
    LiftsOn (fun y => p y ⬝ᵥ q y) U :=
  LiftsOn.sum fun _ _ => (hp.apply _).mul (hq.apply _)

private theorem lift_back (hj : LiftsOn j U) : LiftsOn (fun y => back (j y)) U :=
  LiftsOn.pi fun i => hj.apply i.succ

variable [ArcTheory] [ElemTheory]

private theorem lift_flag (hj : LiftsOn j U) : LiftsOn (fun y => flag (j y)) U :=
  (lift_dot (lift_back hj) (lift_back hj)).post (uniform_bump 1).lifts

theorem lift_omega (s : Scene) (hj : LiftsOn j U) (hi : ∀ y ∈ U, CartInt (j y)) :
    LiftsOn (fun y => ((s.omega (j y) : KC))⁻¹) U := by
  have hm := LiftsOn.const (U := U) (2 * K.pi * s.scale.mask)⁻¹
  have hh := LiftsOn.const (U := U) (2 * K.pi * (s.scale.hard / s.scale.delta))⁻¹
  have ht := (hj.apply 0).post (uniform_tame 1).lifts
  refine (hh.add ((lift_flag hj).mul ((hm.mul ht).sub hh))).ofK.congr ?_
  intro y hy
  dsimp only
  rw [← KC.ofK_inv, Scene.omega, Scene.freq]
  split
  · rename_i h
    have inv : tameInv 1 (j y 0) = (j y 0)⁻¹ := by
      by_cases he : j y 0 = 0
      · rw [he, tameInv, zero_mul, inv_zero]
      exact tame_eq (by widthprice [low_int (cartInt_k.mp (cartInt_pi.mp (hi y hy) 0)) he])
    rw [flag_one h, one_mul, add_sub_cancel, inv, ← mul_inv, mul_assoc (2 * K.pi)]
  · rename_i h; rw [flag_zero (hi y hy) h, zero_mul, add_zero]

variable [Request] [Design] [Forecast] [HullTheory] {ρ : Type} [Finite ρ]
  {d : Page} {m : (ρ → K) → Scene} {z : A → Stage ρ}

theorem Suit.lift_p (h : Suit d m) (hj : LiftsOn j U)
    (hi : ∀ y ∈ U, CartInt (j y)) (hz : LiftsOn z U) :
    LiftsOn (fun y => (m (z y).1).p (j y) (z y).2) U := by
  have hJ : LiftsOn (fun y => ((m (z y).1).jac (z y).2)ᵀ) U :=
    LiftsOn.matrix fun i k => (hz.post h.jac.lifts).entry k i
  have hc := (LiftsOn.const (m 0).scale.delta).smul (hJ.mulVec (lift_back hj))
  refine (hc.add ((lift_flag hj).smul (LiftsOn.const time))).congr ?_
  intro y hy
  dsimp only
  rw [Scene.p]
  split
  · rename_i e
    rw [e, flag_one e, one_smul, Matrix.mulVec_zero, smul_zero, zero_add]
  · rename_i e
    rw [flag_zero (hi y hy) e, zero_smul, add_zero, Scene.carrier, h.fixed (z y).1 0]

theorem Suit.lift_response (h : Suit d m) (hj : LiftsOn j U)
    (hi : ∀ y ∈ U, CartInt (j y)) (hz : LiftsOn z U) {p : A → K4} (hp : LiftsOn p U) :
    LiftsOn (fun y => response d (m (z y).1) (j y) ((z y).2, p y)) U := by
  have hd := lift_dot (h.lift_p hj hi hz) ((hz.post h.inv.lifts).mulVec hp)
  have hc := (lift_dot hp hp).post (uniform_bump (-d.s 1000)).lifts
  have hr := (lift_dot hp hp).post (uniform_tame (d.s 1000)).lifts
  have hf := ((hc.mul hr).mul hd).mul
    ((hr.mul (hd.pow 2)).post (uniform_tame (d.s 20000)).lifts)
  refine LiftsOn.mul ?_ hf.ofK
  simp_rw [show ∀ y, (m (z y).1).omega (j y) = _ from fun y => h.omega (z y).1 0 _,
    mul_inv_rev]
  exact (LiftsOn.const _).mul ((lift_omega _ hj hi).mul (.const _))

end

/-!
# Tone compiler: the packet-boundary stages

Grammar facts at the two packet boundaries, the nominal header,
and assembly at a stack (apart from the fast movement theorem).
-/

section

open ZoomCalc DSL

variable [Zoom] [Request] [Design] [Forecast]
variable [ArcTheory] [HullTheory]
variable {t : Tune} {σ β ρ ι : Type} [Finite ρ]
variable {c : Film t σ β ρ ι} {G : GroundGrammar σ β ρ} {D : Set (MI σ)}
  {H : Score.Hall σ β ρ}

namespace Film.Licensed

omit [HullTheory] in
theorem speed_entry (h : c.Licensed D) (g : Foundation c.page D G) (i j) :
    G 0 (c.speed i j) := by
  let f : Ground β ρ := fun _ z => c.shift z j
  have u : UniformZ _ c.shift := h.suit.shift
  have m : G 0 f := g.admit _ ((u.apply j).ofK.mono' (by widthprice []))
  have e : c.speed i j = Ground.dx i f := by
    funext b z
    let v : Stage ρ := (0, Pi.single i 1)
    symm
    calc
      _ = difZ (f b) z v := by
        refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
        cases z; simp [v, Prod.smul_mk, Prod.mk_add_mk]
      _ = _ := by
        rw [show difZ (f b) z v = _ from
          ((u.apply j).holAt z).difZ_linear (Algebra.linearMap K KC) v]
        rw [(u.holAt z).difZ_apply]
        rfl
  exact e.symm ▸ g.dx g.alg.down.zero m i

theorem sound (h : c.Licensed D) (g : Foundation c.page D G) :
    Sound D c.seat.packet.pre (c.hum G) :=
  hum_sound h.charts (fun _ _ => h.add) g.alg
    (fun _ hd _ hf => g.uniform hd hf) (fun _ hd _ hf => g.dx hd hf)
    (h.speed_entry g)

theorem uniform (h : c.Licensed D) (g : Foundation c.page D G) {n f}
    (hn : n ∈ D) (hf : c.hum G n f) (b) :
    UniformZ (c.page.s 800000) (f b) :=
  Mood.uniform hf h.charts b (fun _ hm => g.uniform hn hm b)

omit [ArcTheory] in
theorem silent_sound (h : c.Licensed D) (g : Foundation c.page D G) :
    Sound D c.seat.packet.post ((c.silent G).raise (ι := t.key)) := by
  have th : GroundTheory D (C := Fin 0) Fin.elim0
      (fun _ : Ticket (Fin 0) 0 => G) := {
    alg _ := g.alg
    dx := g.dx
    mono _ _ hm := hm
    edge {_ i} := Fin.elim0 i }
  rw [h.slow.post]
  exact (silent_ground (fun _ _ => h.add) th).raise.sound 0

omit [ArcTheory] in
theorem bridge [IntegrationTheory] (h : c.Licensed D) (g : Foundation c.page D G) :
    Link D c.seat.packet.pre c.seat.packet.post (c.hum G) (c.silent G).raise :=
  link h.badge.disjoint h.lifts (fun _ hn => g.alg.stable hn)

end Film.Licensed

namespace Film.Hall

theorem stage (h : c.Hall H) (g : Foundation c.page H.D G) :
    H.Stage c.seat.packet.pre (c.hum G) where
  sound := h.licensed.sound g
  vigil := {
    uniform hn hf b := (h.licensed.uniform g hn hf b).mono' h.w
    reach _ hn _ hf b _ _ _ := ((h.licensed.uniform g hn hf b.1).mono' h.ow).hol _ }

theorem after [IntegrationTheory] (h : c.Hall H) (g : Foundation c.page H.D G) :
    H.Stage c.seat.packet.post (c.silent G).raise where
  sound := h.licensed.silent_sound g
  vigil := (h.stage g).vigil.sub (fun _ _ => (h.licensed.bridge g).lift)

end Film.Hall

namespace Film.Machine

variable {B : Score.Board t σ β ρ} {p : t.Color → Palette β ρ}
variable {Gs : Ticket t.Color B.cap → GroundGrammar σ β ρ}

omit [ArcTheory] [HullTheory] [Finite ρ] in
theorem counted (h : c.Machine B p Gs) (ok : B.OK) :
    Foundation c.page B.D (fun n => Gs (Ticket.fresh B.cap (B.count n)) n) where
  alg := {
    down := ok.hall.down
    one := (h.foundation _).alg.one
    stable hn := (h.foundation _).alg.stable hn
    mul hn hf hg := (h.foundation _).alg.mul hn
      (h.theory.mono (Ticket.fresh_mono _ (ok.counts.left hn))
        (ok.hall.down.mem hn (fun _ => Nat.le_add_right ..)) hf)
      (h.theory.mono (Ticket.fresh_mono _ (ok.counts.right hn))
        (ok.hall.down.mem hn (fun _ => Nat.le_add_left ..)) hg) }
  dx hn := (h.foundation _).dx hn
  uniform hn := (h.foundation _).uniform hn
  admit := (h.foundation _).admit

theorem step [IntegrationTheory] (h : c.Machine B p Gs) (ok : B.OK) :
    B.Step c.seat.packet c.room
      (fun i => c.hum (Gs i)) (fun i => (c.silent (Gs i)).raise) where
  link := h.hall.licensed.bridge (h.counted ok)
  lift _ hn _ := (h.hall.licensed.bridge (h.foundation 0)).lift hn
  spill _ hn _ hf := by
    have k := h.hall.licensed
    have j := k.bridge (h.foundation ⊤)
    refine ⟨_, j.lower hn hf, fun b => (k.uniform (h.foundation _) hn hf b).sub'
      (k.uniform (h.foundation _) hn (j.lift hn (j.lower hn hf)) b), ?_⟩
    intro b θ x hx
    exact Eq.symm <| Mood.spill hf k.lifts (b := b.1) (z := (b.2, x)) hx θ

theorem insert_of [IntegrationTheory] (h : c.Machine B p Gs)
    (fit : ∀ G, Foundation c.page B.D G →
      c.part.Fit B.toHall (c.hum G) (c.silent G).raise)
    (move : ∀ {i a m n f}, Ticket.Enabled i a → Move.Legal (p a).band m →
      n ∈ B.D → c.hum (Gs (Ticket.step i a)) n f → c.hum (Gs i) n ((p a).apply m f)) :
    B.Inserts c.part c.room
      (fun J => J = fun i => (c.silent (Gs i)).raise)
      (fun P _ => B.Holds (c.hum (Gs 0)) P ∧ P = fun i => c.hum (Gs i)) := by
  intro ok room J post e _
  subst J
  have k := h.step ok
  refine ⟨_, k.faster room post ?_, k, fit _ (h.counted ok), .refl, rfl⟩
  exact {
    sound := fun i => h.hall.licensed.sound (h.foundation i)
    mono := fun le hn hf => Mood.mono hf fun _ => h.theory.mono le hn
    edge := by
      intro i a op n f hi hm
      have hm' := hm.2
      rw [h.edges] at hm'
      obtain ⟨m, hm₀, rfl⟩ := hm'
      exact move hi hm₀ }

end Film.Machine

omit [HullTheory]

theorem Film.Licensed.strip_tint [Lucid.ScopeTheory]
    (h : c.Licensed D) {n P i k θ} {A : Lucid.Ether β ρ}
    {Ω : Score.Cases β ρ → Avg.Port} {b z f}
    (hf : Lucid.tint A (c.Mood n P) Ω f)
    (cover : A.Covers Ω (c.page.s 300000))
    (hz : z ∈ Ω b) (wide : Avg.Wide (c.page.s 300000) (Ω b))
    (slot : (c.total (θ, b.2, z.1)) 0 ∈ c.badge.slot i k)
    (hw : ∀ g, P g → Hol (g b.1) (disc (c.page.s 300000) (b.2, z.1))) :
    Hol (fun w : K4 × K4 =>
      waveZ (-((c.charge n i) • k)) (back (c.shift (b.2, w.1))) * f b (θ, w))
      (disc (c.page.s 300000) z) := by
  intro γ hγ hm
  refine hf.arc_mul (b := b.1) (u := fun t => (θ, b.2, γ t)) ?_ ?_ ?_
  · exact fun _ ht => wide _ hz (hm ht)
  · exact fun _ hs => cover _ hs b z hz hγ hm
  intro g hg
  refine h.strip hg slot b.1 hw ((Arc.const b.2).pair hγ.fst) ?_
  exact fun _ ht => High.pair (by rw [sub_self]; exact High.zero) (High.fst (hm ht))

/-! ## Nominal header -/

section

omit [ArcTheory]

variable {d : Page} {s : Scene} {m : (ρ → K) → Scene}

omit [Request] [Design] [Forecast] in
theorem Scene.metric_det (s : Scene) (x) : (s.metric x).det = (s.nom x).det :=
  ((algebraMap K KC).map_det _).symm

theorem Proper.det (h : Proper d s) (x) : ExactPrice 0 (s.metric x).det := by
  rw [s.metric_det]
  exact ExactPrice.ofK ⟨det_price (h.healthy x).price, (h.healthy x).det_low⟩

theorem Proper.background (h : Proper d s) (x) {w : ℝ} (hw : 0 ≤ w) :
    Logic.Background w (s.metric x) where
  symmetric := (h.healthy x).symm.map _
  price i j := ((h.healthy x).price i j).ofK.mono (neg_nonpos.mpr hw)
  negative := by rw [s.metric_det, KC.ofK_re]; exact (h.healthy x).det_neg
  lower := by rw [s.metric_det, KC.ofK_re]; exact (h.healthy x).det_low.mono hw

omit [Finite ρ] in
theorem Suit.metric (h : Suit d m) :
    UniformZ (d.s 20) (fun z : Stage ρ => (m z.1).metric z.2) :=
  .matrix (fun i j => (h.nom.entry i j).ofK)

end

section

omit [Request] [Design] [Forecast]

/-- Uniform complex square root in the right half plane, when
input has constant valuation. -/
theorem csqrt_uniform [ElemTheory] {X T : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] [Reps X T]
    {p w : ℝ} {f : X → KC} (h : UniformZ w f)
    (hp : ∀ x, ExactPrice p (f x)) (hpos : ∀ x, 0 < (f x).re) :
    UniformZ w (fun x => KC.sqrt (f x)) where
  lifts := h.lifts.csqrt (fun _ _ => hpos _)
  hol x := (hol_csqrt (hp x).low).comp (h.hol x)
    (fun y hy => ⟨h.mapsTo_disc (fun _ => (hp _).price) x hy, hpos y⟩)

end

variable {d : Page} {m : (ρ → K) → Scene}

theorem Suit.volume [ElemTheory] (h : Suit d m) :
    UniformZ (d.s 20) (fun z : Stage ρ => Raw.vol (m z.1).metric z.2) :=
  csqrt_uniform h.metric.det.neg'
    (fun z => ((h.proper z.1).det _).neg)
    (fun z => by
      rw [KC.neg_re, neg_pos]
      exact ((h.proper z.1).background _ le_rfl).negative)

omit [ArcTheory] [Finite ρ] in
theorem Film.Licensed.zero (h : c.Licensed D) (d : MI.Down D) : c.charge 0 = 0 := by
  exact Film.charge_zero d (fun _ _ => h.add)

theorem Film.Hall.header [ElemTheory] (h : c.Hall H) (g : Foundation c.page H.D G) :
    H.Head (t := t) (c.silent G).raise c.metric := by
  have m := h.licensed.suit
  have k {f : Stage ρ → KC} (hf : UniformZ (c.page.s 20) f) :
      ((c.silent G).raise (ι := t.key)).sliced 0 (fun b z => f (b.2, z.2)) :=
    ⟨fun _ => f, ⟨g.admit _ (hf.mono' (by widthprice [])),
      fun n => (n (h.licensed.zero g.alg.down)).elim⟩, rfl⟩
  exact {
    ok := fun i j => k (m.metric.entry i j)
    det := k (m.metric.det.inv (fun z => (m.proper z.1).det _))
    vol := k m.volume
    vac := fun b x => (m.proper b.2).background x h.ok.w_pos.le
    opt := fun b x _ => (m.proper b.2).background x
      (div_nonneg h.ok.ow_pos.le (by norm_num)) }

end

/-!
# Optical axis

* Passes and preservation under the optical multiplier. Reduction to
  stripes; their ray multiplier belongs to the ether (after extension),
  allowing transfer of grammar checks.
* Securing the quantitative optical target. Small probes under the wave
  allowed in any direction, hence partial derivatives are given, up to
  lower-order errors, by the wave covector times i. This realizes the
  divisor.

Shared with the vacuum axis: evaluation of a ray multiplier on a
stripe. Since only that ray contributes, this becomes a pointwise
product. At zero ray, the oscillatory output is simply zero.
-/

section
open ZoomCalc DSL Lucid Avg
variable [Zoom] [Request] [Design] [Forecast]

variable {t : Tune} {σ β ρ ι : Type} {c : Film t σ β ρ ι}
  {n : MI σ} {P : Ground β ρ → Prop} {f : Sheet β t.key ρ} {j : Label}

section
variable [FourierTheory] [IntegrationTheory]

/-- Evaluation of a ray multiplier on a stripe, focused.
The expression on the right is a pointwise product. -/
theorem Film.Stripe.paint (hs : c.Stripe n j f)
    (h : c.Mood n P f) (hl : Lifts c.shift)
    (b : Panel β ρ) (θ : Clocks t.key) (x : K4)
    (R : Label → KC) (hr : ∀ k, R (ray k) = R k) :
    synthZ (fun k => R k * Clock.mode (Clocks.focus c.note (f.slice b) θ) k x) (θ c.note)
      = R j * f.slice b (θ, x) := by
  let z := (b.2, x)
  let F (X : Label) := Clocks.focus c.note (f.slice b) θ (X, x)
  have hu : UniformZ (c.page.s 135000) F := by
    have e : F = fun X => c.demod f (X + c.shift z) b.1 z :=
      funext fun X => h.focus_eq ..
    rw [e]
    exact UniformZ.translate ⟨h.lifts_demod hl b.1 z, (h.play b.1 z).hol⟩ _
  have e := synthZ_fourierCoeffZ_of_hol hu.lifts (h.periodic b θ x) hu.hol
  have p : synthZ (fourierCoeffZ F) (θ c.note) = f.slice b (θ, x) :=
    (congrFun e _).trans (Clocks.focus_self ..)
  change _ = R j • f.slice b (θ, x)
  rw [← p, ← synthZ_smul]
  refine congrFun (synthZ_congr (fun k hk => ?_)) _
  change _ = R j * Clock.mode (Clocks.focus c.note (f.slice b) θ) k x
  rw [h.mode hl b θ hk]
  by_cases hn : c.coeff f b.1 k (b.2, x) = 0
  · rw [hn, mul_zero, mul_zero, mul_zero]
  rw [hs.eq_ray h hl hk hn, hr]

end

theorem response_zero (d : Page) (s : Scene) : response d s 0 = 0 := by
  have h : s.omega 0 = 0 := by
    rw [Scene.omega, Scene.freq, ite_eq_left (show back 0 = 0 by rfl), Pi.zero_apply,
      mul_zero, mul_zero]
  funext z
  rw [response, h, KC.ofK_zero, mul_zero, zero_mul, inv_zero, zero_mul]
  rfl

/-! ## Grammar checks -/

variable {H : Score.Hall σ β ρ} {G : GroundGrammar σ β ρ}

theorem Film.Hall.dark (h : c.Hall H) : H.ether 0 := by
  obtain ⟨_, _, _, ha⟩ := h.factors
  exact ha (fun _ => 0) ⟨UniformZ.const _, fun _ _ _ _ _ _ _ => Arc.const _⟩

section
variable [Finite ρ]

section
variable [FourierTheory] [IntegrationTheory]

omit [Finite ρ] in
theorem Film.Hall.pass (h : c.Hall H) (g : Foundation c.page H.D G) (hn : n ∈ H.D)
    (hf : c.Mood n (G n) f) (b : Panel β ρ) (θ : Clocks t.key) :
    (microscope c.page (c.scene b.2)).Pass (H.Ω b)
      (fun k z => Clock.mode (Clocks.focus c.note (f.slice b) θ) k z.1) := by
  have hl := h.licensed.lifts
  constructor
  · intro z k _ hk hk₀ hn
    by_contra he
    have hc := hf.clear_mode h.licensed hl hk₀ hk he
    exact hn.elim (fun e => e hc.range) (fun e => e hc.face)
  · intro z k p hk hp hv
    have hm := g.uniform hn (hf.coeff_ground hl (g.alg.stable hn) k) b.1
    simp only [hf.mode hl b θ hk.int, ← mul_assoc]
    refine hp.2.mul (hm.hol (b.2, z.1) ((Arc.const b.2).pair hv.arc.fst) ?_)
    exact fun _ ht => (show High _ (b.2 - b.2) by rw [sub_self]; exact High.zero).pair
      (High.fst (hp.1 ht))

theorem Film.Hall.check_stripe [LucidTheory] [ArcTheory] [ElemTheory] [HullTheory]
    (h : c.Hall H) (g : Foundation c.page H.D G) (hn : n ∈ H.D)
    (hf : c.Mood n (G n) f) (hs : c.Stripe n j f) :
    Scope.Check H.ether (c.hum G n) H.Ω c.note
      (fun b _ => microscope c.page (c.scene b.2)) (fun b _ => response c.page (c.scene b.2)) f := by
  refine ⟨hf.periodic, h.pass g hn hf, ?_⟩
  obtain ⟨L, hL, eq⟩ : ∃ L : Screen ρ → KC, H.ether (fun _ => L) ∧
      ∀ y, (j ≠ 0 → c.Clear n j (y.1, y.2.1)) →
        L y = response c.page (c.scene y.1) j y.2 := by
    by_cases hj : InRange c.page j
    · obtain ⟨L, hL, eq⟩ := h.shine n hj
      exact ⟨L, hL, fun y hy => eq y (hy hj.ne)⟩
    refine ⟨0, h.dark, fun y hy => ?_⟩
    have : j = 0 := by_contra fun he => hj (hy he).range
    rw [this, response_zero]; rfl
  have e : Scope.paintVista c.note (fun b _ => response c.page (c.scene b.2)) (record f) =
      Backdrop.showOn (fun _ => L) * record f := by
    funext b ⟨θ, u, z⟩
    refine (hs.paint hf h.licensed.lifts (b, u) θ z.1
      (fun k => response c.page (c.scene u) k z) (fun k => by rw [response_ray])).trans ?_
    change _ * f b (θ, u, z.1) = L (u, z) * f b (θ, u, z.1)
    by_cases hy : f b (θ, u, z.1) = 0
    · rw [hy, mul_zero, mul_zero]
    rw [eq _ (fun he => (hs.clear hf h.licensed h.licensed.lifts he hy).2.2)]
  rw [e]
  exact Lucid.simple hL hf (h.ok.fluid.good hL) hf.good

end

variable [ArcTheory] [ElemTheory] [HullTheory]

theorem Film.Hall.lifted (h : c.Hall H) :
    Scope.Lifted (β := β) (ι := t.key) c.note (fun b _ => response c.page (c.scene b.2)) := by
  intro b
  exact h.licensed.suit.lift_response LiftsOn.id.fst (fun _ => id)
    (LiftsOn.id.snd.snd.fst.pair LiftsOn.id.snd.snd.snd.fst)
    LiftsOn.id.snd.snd.snd.snd

theorem Film.Hall.optical_of [FourierTheory] [IntegrationTheory] [Hull.SepTheory]
    [LucidTheory] [ScopeTheory]
    (h : c.Hall H) (g : Foundation c.page H.D G)
    (metric : Panel β ρ → MF)
    (ready : ∀ b, (microscope c.page (c.scene b.2)).Ready (zone c.page (c.scene b.2)) (H.Ω b)
      (response c.page (c.scene b.2)) (χ c.page (c.scene b.2)) 0
      (Score.Q (metric b)) H.ow H.gain) :
    c.line.Optical H (c.hum G) metric := by
  have st := h.stage g
  have lk := h.licensed.bridge g
  rw [c.seat.pre_hum, c.seat.post_hum] at lk
  refine Scope.axis (a := c.note) (ι := t.key) (M := fun _ _ => 0)
    (χ := fun b _ => χ c.page (c.scene b.2))
    (R := fun b _ => response c.page (c.scene b.2))
    (Z := fun b _ => zone c.page (c.scene b.2))
    (S := fun b _ => microscope c.page (c.scene b.2))
    h.ok.fluid st.vigil.broad
    (fun _ hn _ => lk.before (isLowerSet_Iio _) .rfl Set.Iio_subset_Iic_self hn)
    (fun _ hn _ => lk.before (isLowerSet_Iic _) Set.Iio_subset_Iic_self .rfl hn)
    h.ok.wide (fun b _ => ready b) (fun _ _ _ _ => rfl) ?_ ?_ h.lifted ?_ ?_
  · obtain ⟨a, _, _, hl⟩ := h.factors
    exact tint.of_backdrop h.ok.fluid st.sound.one (hl _ (h.licensed.suit.χ_light a))
      (fun _ _ _ => rfl) (fun _ _ _ => χ_price ..)
  · exact fun _ _ => tint.of_backdrop h.ok.fluid st.sound.one h.dark
      (fun _ _ _ => rfl) (p := 0) (fun _ _ _ => Price.zero)
  · intro b θ k z hit p ht hv L hL
    exact h.covers L hL b z hit.here hv.arc
      (fun _ hr => (mem_disc.mp (ht.1 hr)).mono (by widthprice []))
  · intro n hn f hf _
    refine Scope.check_hull (stripe_hull h.licensed.badge.disjoint
      h.licensed.lifts (g.alg.stable hn) hf)
      (fun _ hi => st.vigil.uniform hn hi.1) h.lifted ?_
    rintro i ⟨hi, j, hs⟩
    exact h.check_stripe g hn hi hs

end

/-! ## Scope fees and linearity -/

theorem shrinks (d : Page) (s : Scene) : (pilot d s).Shrinks := by
  intro Ω Ω' ho f hf
  exact Scope.admit_mono hf ho

theorem linear (d : Page) (s : Scene) (Ω) :
    Score.LinearOn ((pilot d s).guard Ω) (pilot d s).device Ω where
  admit_smul r h := Scope.admit_smul h r
  J_smul r _ z _ := congrFun (Scope.paint_smul (response d s) r _) z
  J_sub _ _ z _ := congrFun (Scope.paint_sub (response d s) _ _) z

variable {d : Page} {s : Scene} {Ω : Port} {w : ℝ}

theorem weight [ClockTheory] (d : Page) :
    Clock.Weight {j | InRange d j} (d.s 140000) := by
  refine ((Clock.weight_box (0 : Label) (fun _ => d.s 135000)).of_subset ?_).mono ?_
  · intro j (hj : InRange d j) i
    simpa using hj.price i
  · simp only [max_eq_left (show 0 ≤ d.s 135000 by widthprice []), Finset.sum_const,
      Finset.card_univ, Key, Fintype.card_fin, nsmul_eq_mul]
    widthprice []

theorem hit_face {z} (hit : (microscope d s).Hit Ω j z) :
    InRange d j ∧ OnFace d s j z.1 :=
  ⟨hit.freq, by_contra hit.not_miss⟩

variable [ArcTheory] [ElemTheory] [HullTheory] [ClockTheory]

theorem fees (h : Proper d s) (ho : See d Ω) (hw : d.s 140000 ≤ w) :
    (microscope d s).Fees Ω (response d s) w where
  weight := (weight d).mono hw
  lifts z _ := (h.suit (ρ := Unit)).lift_response LiftsOn.id (fun _ => id)
    (LiftsOn.const (0, z.1)) (LiftsOn.const z.2)
  nonneg := by widthprice [hw]
  dc z _ := congrFun (response_zero d s) z
  price {j z} hit := by
    obtain ⟨hj, hf⟩ := hit_face hit
    have sp := hj.fast hit.int h.scale
    have fp := focus_price (h.healthy z.1) hf (ho.momentum _ hit.here)
    rw [response]
    widthprice [fp, sp.omega, sp.ge, hw]

theorem ready_of (h : Proper d s) (ho : See d Ω) (hw : d.s 140000 ≤ w)
    {Q : OH} {ε : ℝ}
    (aim : ∀ j z, (microscope d s).Hit Ω j z → z ∈ zone d s →
      Scope.Target ((microscope d s).test j z) Ω z (response d s j z) Q ε) :
    (microscope d s).Ready (zone d s) Ω (response d s) (χ d s) 0 Q w ε where
  toFees := fees h ho hw
  wide := zone_wide h ho (by widthprice [hw])
  support _ hz := χ_off (ho.momentum _ hz.1) hz.2
  χ_price _ _ := (χ_price ..).mono (by widthprice [hw])
  M_price _ _ _ _ := Price.zero
  aim := aim _ _

end

open ZoomCalc Lucid Avg OpticK
open scoped Matrix
variable [Zoom]

/-! ## Wavefield derivatives -/

namespace Scene

/-- Clock phase, in cycles. -/
def phase (s : Scene) (j : Label) (x : K4) :=
  (s.scale.mask * j 0) * x 0 + s.scale.hard * (back j ⬝ᵥ s.map x)

theorem phase_eq (s : Scene) (j : Label) (x) : pairZ j (s.shift x) = s.phase j x := by
  rw [shift, roll_pair]
  have e : pairZ (back j) (s.scale.hard • s.map x) =
      back j ⬝ᵥ (s.scale.hard • s.map x) := by simp only [pairZ_pi, pairZ_k, dotProduct]
  rw [e, dotProduct_smul, smul_eq_mul, phase]
  ring

theorem wave_phase (s : Scene) (j : Label) :
    s.wave j = fun x => KC.wave (s.phase j x) := by funext; rw [wave, waveZ, phase_eq]

end Scene

variable [Request] [Design] [Forecast] {d : Page} {s : Scene} {j : Label}

theorem Proper.phase (h : Proper d s) (j) : UniformZ (d.s 20) (s.phase j) :=
  ((UniformZ.const _).mul' (UniformZ.id.apply 0)).add'
    ((UniformZ.const _).mul' ((UniformZ.const _).dotProduct h.map))

section
variable [ArcTheory]

theorem Proper.dmap (h : Proper d s) (x v) :
    difZ s.map x v = s.jac x *ᵥ v := by
  have e : (∑ i, v i • (Pi.single i 1 : K4)) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  rw [← e, (h.map.holAt x).difZ_dir_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(h.map.holAt x).difZ_dir_smul, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  rfl

theorem Proper.dphase (h : Proper d s) (j x v) :
    HasDifZ (s.phase j) x v (s.freq j * (s.k j x ⬝ᵥ v)) := by
  have hd : HasDifZ s.map x v (s.jac x *ᵥ v) := by
    rw [← h.dmap]; exact (h.map.holAt x).hasDifZ v
  have h' := ((HasDifZ.const (s.scale.mask * j 0)).mul ((HasDifZ.id (x := x) (v := v)).apply 0)).add
    ((HasDifZ.const s.scale.hard).mul ((HasDifZ.const (back j)).dotZ hd))
  simp only [zero_mul, zero_dotProduct, zero_add] at h'
  suffices (s.scale.mask * j 0) * v 0 + s.scale.hard * (back j ⬝ᵥ (s.jac x *ᵥ v)) =
      s.freq j * (s.k j x ⬝ᵥ v) from this ▸ h'
  unfold Scene.k Scene.freq
  have t : time ⬝ᵥ v = v 0 := by simp [time]
  split
  · rename_i h0; rw [h0, zero_dotProduct, mul_zero, add_zero, t]
  rw [Scene.carrier, add_dotProduct, smul_dotProduct, smul_dotProduct, t,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, smul_eq_mul, smul_eq_mul]
  have ha := h.scale.hard.ne_zero
  have hb := h.scale.delta.ne_zero
  field_simp
  ring

variable [ElemTheory]

theorem Proper.wave_hol (h : Proper d s) (j x) : HolAt (s.wave j) x := by
  rw [s.wave_phase]
  exact (UniformZ.wave.holAt _).comp ((h.phase j).holAt x)

theorem Proper.dwave (h : Proper d s) (j x v) :
    difZ (s.wave j) x v = KC.I * (s.omega j : KC) * (s.k j x ⬝ᵥ v : K) * s.wave j x := by
  rw [s.wave_phase, (h.dphase j x v).wave.difZ, Scene.omega]
  simp only [KC.ofK_mul, KC.ofK_ofNat]
  ring

end

/-! ## Complexified metric -/

abbrev Mat := Matrix (Fin 4) (Fin 4) K

section
omit [Request] [Design] [Forecast]

theorem price_vec {r} {p : K4} (h : Price r p) : Price r (vec p) :=
  fun i => (h i).ofK

theorem vec_zero : vec 0 = 0 := funext fun _ => KC.ofK_zero

theorem vec_single (i) : vec (Pi.single i 1) = Pi.single i 1 := by
  funext j
  rw [vec, Pi.single_apply, Pi.single_apply]; split
  · exact KC.ofK_one
  · exact KC.ofK_zero

def matrix : Mat →+* KM := (algebraMap K KC).mapMatrix

theorem vec_dot (p q : K4) : ((p ⬝ᵥ q : K) : KC) = vec p ⬝ᵥ vec q :=
  (algebraMap K KC).map_dotProduct ..

theorem vec_mul (g : Mat) (p : K4) :
    vec (g *ᵥ p) = matrix g *ᵥ vec p :=
  funext ((algebraMap K KC).map_mulVec g p)

theorem matrix_inv {g : Mat} (h : g.det ≠ 0) :
    (matrix g)⁻¹ = matrix g⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), map_one]

theorem matrix_price {g : Mat} {r} (h : Price r g) : Price r (matrix g) :=
  fun i j => (h i j).ofK

end

theorem Proper.metric_inv (h : Proper d s) (x) :
    (s.metric x)⁻¹ = matrix (s.nom x)⁻¹ :=
  matrix_inv (h.healthy x).det_low.ne_zero

theorem Proper.inv_price (h : Proper d s) (x) : Price 0 (s.metric x)⁻¹ := by
  rw [h.metric_inv]
  exact matrix_price (h.healthy x).inv_price

theorem Proper.divisor (h : Proper d s) (j x p) :
    (divisor s j x p : KC) = vec (s.p j x) ⬝ᵥ ((s.metric x)⁻¹ *ᵥ vec p) := by
  rw [Tuning.divisor, vec_dot, vec_mul, h.metric_inv]

omit [Request] [Design] [Forecast] in
theorem inv_close {m g : KM} (hm : m.det ≠ 0) (hg : g.det ≠ 0)
    (hp : Price 0 m⁻¹) {r : ℝ} (hr : 0 < r) (hf : Price r (g - m)) :
    Price r (g⁻¹ - m⁻¹) := by
  have e : g⁻¹ * (g - m) * m⁻¹ = m⁻¹ - g⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), one_mul,
      mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm), mul_one]
  widthprice [hp, hf, hr, e]

/-! ## The Hamilton field at a hit -/

theorem jac_id (d : Page) (s : Scene) (j : Label) (x) : (window d s j).jac x = 1 := by
  ext a b : 1
  change ((difZ (fun y => y a) x (Pi.single b 1) : K) : KC) = _
  rw [((HasDifZ.id (x := x) (v := Pi.single b 1)).apply a).difZ,
    Pi.single_apply, Matrix.one_apply]
  split
  · exact KC.ofK_one
  · exact KC.ofK_zero

theorem metric_id (d : Page) (s : Scene) (j : Label) (g) : (window d s j).metric g = g := by
  funext x; rw [Axis.Window.metric, jac_id, Matrix.transpose_one, one_mul, mul_one]
  exact one_smul KC _

theorem volume_id (d : Page) (s : Scene) (j : Label) (g) :
    (window d s j).volume g = Raw.vol g := by
  funext x; rw [Axis.Window.volume, jac_id, Matrix.det_one, mul_one]
  change 1 ^ 2 * Raw.vol g x = _
  rw [one_pow, one_mul]

variable {g : MF}

section
omit [Request] [Design] [Forecast]

theorem dm [ArcTheory] {x} (h : HolAt g x) (i) :
    difZ g x (Pi.single i 1) = EE.Spot.dm g x i := by
  ext a b : 1
  exact ((h.hasDifZ (Pi.single i 1)).entryZ a b).difZ.symm

private theorem Q_dot (g : MF) :
    Score.Q g = fun z => vec z.2 ⬝ᵥ ((g z.1)⁻¹ *ᵥ vec z.2) := by
  funext z
  simp only [Score.Q, Score.form, vec, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

private theorem dvec (z v : Phase 4) : HasDifZ (fun y => vec y.2) z v (vec v.2) :=
  hasDifZ_pi_iff.mpr fun i =>
    ((HasDifZ.id (x := z) (v := v)).snd.apply i).linear (Algebra.linearMap K KC)

variable [ArcTheory]

private theorem dq (h : Axis.Regular g) (z v : Phase 4) :
    difZ (Score.Q g) z v =
      let u := (g z.1)⁻¹
      vec v.2 ⬝ᵥ (u *ᵥ vec z.2) +
        vec z.2 ⬝ᵥ ((-(u * difZ g z.1 v.1 * u)) *ᵥ vec z.2 + u *ᵥ vec v.2) := by
  rw [Q_dot]
  obtain ⟨_, hu⟩ := h.regular
  exact ((dvec z v).dotZ ((((HasDifZ.id (x := z) (v := v)).fst.comp
    (hu.holAt z.1)).matrix_invZ (h.det z.1)).mulVecZ (dvec z v))).difZ

private theorem dpq (h : Axis.Regular g) (z : Phase 4) :
    OpticK.dp (Score.Q g) z = (2 : KC) • ((g z.1)⁻¹ *ᵥ vec z.2) := by
  funext i
  simp only [OpticK.dp, dq h, vec_single, difZ_dir_zero, mul_zero, zero_mul, neg_zero,
    Matrix.zero_mulVec, zero_add, Pi.smul_apply, smul_eq_mul]
  rw [two_mul, single_dotProduct, one_mul, Matrix.dotProduct_mulVec, dotProduct_single,
    mul_one, ← Matrix.mulVec_transpose, (h.symm z.1).inv.eq]

private theorem dxq_price (h : Axis.Regular g) {z : Phase 4}
    (hp : Price 0 z.2) (hu : Price 0 (g z.1)⁻¹)
    {r : ℝ} (hf : Price r (EE.Spot.dm g z.1)) :
    Price r (OpticK.dx (Score.Q g) z) := by
  intro i
  obtain ⟨_, hm⟩ := h.regular
  simp only [OpticK.dx, dq h, vec_zero, zero_dotProduct, zero_add, Matrix.mulVec_zero, add_zero,
    dm (hm.holAt z.1)]
  widthprice [price_vec hp, hu, hf i]

end

local notation:max "DQ" g:arg => OpticK.dp (Score.Q g)
local notation:max "XQ" g:arg => OpticK.dx (Score.Q g)

variable [ArcTheory] {Ω : Port} {z : Phase 4}

private theorem velocity (h : Proper d s) (hg : (plan d s).Background g)
    (hit : (microscope d s).Hit Ω j z) (hp : Price 0 z.2) :
    Price 0 (DQ g z) ∧ Price (-d.s 161000) (XQ g z) ∧
    Price (d.s 50000)
      (vec (s.k j z.1) ⬝ᵥ DQ g z - 2 * (divisor s j z.1 z.2 : KC)) := by
  obtain ⟨hj, hf⟩ := hit_face hit
  have fits := hg.fits j ⟨hit.int, hj⟩ (window d s j) rfl 0 (show Price 0 (0 : KC) from Price.zero)
  have hd := fits.value z.1 hf
  have hw := fits.first z.1 hf
  rw [metric_id] at hd hw
  change Price (10 ^ 9 * d.s 50000) (g z.1 - s.metric z.1) at hd
  change Price (-d.s 160000 - d.s 50000) _ at hw
  have reg : Axis.Regular g := ⟨hg.regular, hg.symm, fun x he => by
    simpa [he] using hg.negative x⟩
  have hi := h.inv_price z.1
  have hclose := inv_close (h.det z.1).ne_zero (reg.det z.1) hi (by widthprice []) hd
  have hu : Price 0 (g z.1)⁻¹ := by widthprice [hi, hclose]
  rw [dpq reg]
  have vp : Price 0 ((g z.1)⁻¹ *ᵥ vec z.2) := by widthprice [hu, price_vec hp]
  refine ⟨by widthprice [vp], dxq_price reg hp hu (hw.mono (by widthprice [])), ?_⟩
  have km : Price (d.s 300000) (vec (s.k j z.1) - vec (s.p j z.1)) := by
    intro i
    rw [Pi.sub_apply, vec, vec, ← KC.ofK_sub]
    exact (hj.close hit.int h.scale z.1 i).ofK
  rw [h.divisor, dotProduct_smul, smul_eq_mul, ← mul_sub,
    ← sub_add_sub_cancel _ (vec (s.p j z.1) ⬝ᵥ ((g z.1)⁻¹ *ᵥ vec z.2)),
    ← sub_dotProduct, ← dotProduct_sub, ← Matrix.sub_mulVec]
  widthprice [km, vp, hclose, price_vec hp, price_vec hf.exact.price]

/-! ## Probing -/

omit [Request] [Design] [Forecast] [ArcTheory] in
theorem Scene.wave_exact (s : Scene) (j x) : ExactPrice 0 (s.wave j x) :=
  ExactPrice.wave _

variable [ElemTheory]

private theorem probe (h : Proper d s) (ho : See d Ω) (hz : z ∈ Ω)
    (j : Label) {v : Phase 4} (hv : Price (d.s 160000) v) :
    ∃ p ∈ (microscope d s).test j z, p.Valid Ω z ∧ p.dir = v ∧
      p.rate = -(KC.I * (s.omega j : KC) * (s.k j z.1 ⬝ᵥ v.1 : K)) := by
  let γ (t : K) := z + t • v
  have hγ : γ 0 = z := by simp [γ]
  have hd : HasDifZ γ 0 1 v := by
    simpa using (HasDifZ.const z).add ((HasDifZ.id (x := (0 : K)) (v := 1)).smul (.const v))
  have hm : Set.MapsTo γ delta (disc (d.s 160000) z) := by
    intro t ht
    simp only [mem_disc, γ, add_sub_cancel_left]
    widthprice [ht, hv]
  let f (t : K) := s.wave j (γ t).1
  have ex (t) : ExactPrice 0 (f t) := s.wave_exact ..
  have hh : HolAt γ 0 := (HolAt.const _).add (HolAt.id.smul (HolAt.const _))
  have hf : HolAt f 0 := (h.wave_hol j _).comp hh.fst
  have ne := (ex 0).ne_zero
  refine ⟨⟨γ, fun t => f 0 * (f t)⁻¹⟩, ⟨hm, ?_⟩, ?_, hd.difZ, ?_⟩
  · refine (Arc.const (f 0)).congr (fun t _ => ?_)
    change _ = f 0 * (f t)⁻¹ * f t
    rw [mul_assoc, inv_mul_cancel₀ (ex t).ne_zero, mul_one]
  · refine ⟨(Arc.const _).add (Arc.id.smul (Arc.const _)), fun _ ht =>
      ho.wide _ hz ((mem_disc.mp (hm ht)).mono (by widthprice [])),
      hγ, mul_inv_cancel₀ ne, fun t _ => ?_, (HolAt.const _).mul (hf.inv ne)⟩
    show Price _ (f 0 * (f t)⁻¹)
    widthprice [ex 0, ex t]
  · have hdf : HasDifZ f 0 1 (KC.I * (s.omega j : KC) * (s.k j z.1 ⬝ᵥ v.1 : K) * f 0) := by
      simpa only [hγ, h.dwave, f] using hd.fst.comp (h.wave_hol j _)
    change difZ (fun t => f 0 * (f t)⁻¹) 0 1 = _
    rw [((HasDifZ.const _).mul (hdf.inv ne)).difZ]
    field_simp
    ring

local notation "ramp" s:arg j:arg => (KC.I * ((Scene.omega s j) : KC))

private theorem slope (h : Proper d s) (ho : See d Ω) (hz : z ∈ Ω)
    {p : ℝ} {c : KC} {L : Phase 4 →ₗ[K] KC}
    (hp : ∀ a ∈ (microscope d s).test j z, a.Valid Ω z →
      Price p (L a.dir + a.rate * c)) {v} (hv : Price 0 v) :
    Price (p - d.s 160000) (L v - (s.k j z.1 ⬝ᵥ v.1 : K) * (ramp s j * c)) := by
  obtain ⟨a, ht, ha, dir, rate⟩ := probe h ho hz j (v := mon (d.s 160000) • v)
    (by widthprice [hv])
  have h' := hp a ht ha
  rw [dir, rate, map_smul, KC.smul_def, Prod.smul_fst, dotProduct_smul, smul_eq_mul,
    KC.ofK_mul] at h'
  have hm : Price p ((mon (d.s 160000) : KC) *
      (L v - (s.k j z.1 ⬝ᵥ v.1 : K) * (ramp s j * c))) := by
    convert h' using 1
    ring
  widthprice [hm]

private theorem slope_X (h : Proper d s) (ho : See d Ω) (hz : z ∈ Ω)
    (hd : Price 0 (DQ g z)) (hx : Price (-d.s 161000) (XQ g z))
    {p : ℝ} {c : KC} {L : Phase 4 →ₗ[K] KC}
    (hp : ∀ a ∈ (microscope d s).test j z, a.Valid Ω z →
      Price p (L a.dir + a.rate * c)) :
    Price (p - d.s 162000)
      (atX (Score.Q g) z L - (vec (s.k j z.1) ⬝ᵥ DQ g z) * (ramp s j * c)) := by
  rw [atX, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Price.sum (fun i _ => ?_)
  have hi : Price 0 (Pi.single i 1 : K4) := by
    intro k; rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  have h₁ := slope h ho hz hp (hi.pair Price.zero)
  have h₂ := slope h ho hz hp (Price.zero.pair hi)
  simp only [dotProduct_single, mul_one] at h₁
  simp only [dotProduct_zero, KC.ofK_zero, zero_mul, sub_zero] at h₂
  rw [sub_right_comm, mul_comm (vec _ i), mul_assoc, ← mul_sub]
  unfold vec
  widthprice [h₁, h₂, hd i, hx i]

private theorem target (h : Proper d s) (hg : (plan d s).Background g)
    (ho : See d Ω) (hit : (microscope d s).Hit Ω j z) (hz : z ∈ zone d s)
    {ε} (he : ε ≤ d.s 20000) :
    Scope.Target ((microscope d s).test j z) Ω z (response d s j z) (Score.Q g) ε := by
  obtain ⟨hj, hf⟩ := hit_face hit
  have hp := ho.momentum z hit.here
  have lo := face_divisor (h.healthy _) hf hp hz
  let D : KC := 2 * (divisor s j z.1 z.2 : KC)
  have ld : Low (d.s 11000) D := by unfold D; widthprice [lo]
  have fast := hj.fast hit.int h.scale
  have hr : ExactPrice (-s.speed j) (ramp s j) := by widthprice [fast.omega]
  have ai : response d s j z = (ramp s j)⁻¹ * D⁻¹ := by
    rw [response, focus_exact hp lo, KC.ofK_inv]
    unfold D
    rw [mul_inv, mul_inv (2 : KC), mul_assoc]
  rw [ai]
  refine ⟨by widthprice [hr, ld], ?_⟩
  intro p c L hc tests
  obtain ⟨hd, hx, hclose⟩ := velocity h hg hit hp.price
  let d' := vec (s.k j z.1) ⬝ᵥ DQ g z
  let t := atX (Score.Q g) z L
  change Price (d.s 50000) (d' - D) at hclose
  have he' : Price (p - d.s 162000) (t - d' * (ramp s j * c)) :=
    slope_X h ho hit.here hd hx tests
  have split (z : KC) (nz : z ≠ 0) :
      c - z⁻¹ * D⁻¹ * t = D⁻¹ * ((D - d') * c - z⁻¹ * (t - d' * (z * c))) := by
    have := ld.ne_zero
    field_simp
    ring
  rw [split _ hr.ne_zero]
  widthprice [hc, hr, ld, he, hclose, he', fast.ge]

theorem ready [ClockTheory] [HullTheory] (h : Proper d s) (hg : (plan d s).Background g)
    (ho : See d Ω) {w ε} (hw : d.s 140000 ≤ w) (he : ε ≤ d.s 20000) :
    (microscope d s).Ready (zone d s) Ω (response d s) (χ d s) 0 (Score.Q g) w ε :=
  ready_of h ho hw (fun _ _ hit hz => target h hg ho hit hz he)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning
