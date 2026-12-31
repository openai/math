module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Radius
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Dilation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Taylor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Sites

Pointwise estimates and prices on the screen. Part of [V] K8
(`Corner.Eval`).

Fix a site x in the diamond. Scales s (`screenScale`, regularized
distance to axis), p = 1/(ks). Conormal estimates (`cn` cost) charge
1/s per spatial derivative. k=a⁻⁴.

Both s and p are bounded, and
* in the inner region (`On` inner), s ≲ a³;
* in the outer region, p ≲ a.

Consider a mode on the face (`charged`: with aⁿ, n = order).
Read at face coordinates (`face`): x if outer, spatially dilated by k
if inner. A rough price for the mode in that region is `gain`, a^(n/4),
with subpower losses as usual. Further, we have sharp estimates
(`Site.tail`, `Site.sharp`) for vanishing opposite terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate

open Set Filter Topology

open scoped Dominance Price
open Focus Focus.Rows Gauge
variable {K : Scale}
local notation "k" => (K.val)

/-- All-order symbol in the subpower gauge at x, cost m, size s. -/
abbrev Rate (K : Scale) {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : ℋ E) (m : ℋ (ι → ℝ)) (s : ℋ ℝ) (u : ℋ (E → F)) :=
  K.g.Sym ⊤ u x m s

section
variable {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Fit (K : Scale) [Axes F κ] (x : ℋ E) (m : ℋ (ι → ℝ))
    (n : ℋ (κ → ℝ)) (u : ℋ (E → F)) :=
  K.g.Fits ⊤ u x m n

/-- Change symbols by equality. -/
theorem via {x : ℋ E} {m : ℋ (ι → ℝ)} {s : ℋ ℝ} {u v : ℋ (E → F)}
    (hu : Rate K x m s u) (h : ∀ [Cur] y, v y = u y) : Rate K x m s v :=
  hu.congr (Ev.all (Eventually.of_forall h))

end

theorem ev_forall_finset {ι : Type} {s : Finset ι} {p : ℋ (ι → Prop)}
    (h : ∀ i ∈ s, Ev (p i)) : Ev (∀ i ∈ s, p i) :=
  (eventually_all_finset s (p := fun i c => @p c i)).mpr h

/-! ## Prices -/

/-- Alias of stepSize transparent for pricing. -/
abbrev step (k' : ℝ) : ℝ := k' ^ (-(1/4 : ℝ))

def gain (k' : ℝ) (n : ℕ) : ℝ := (step k' ^ (1/4 : ℝ)) ^ n
def root (k' : ℝ) (n : ℕ) : ℝ := (step k' ^ (1/8 : ℝ)) ^ n
attribute [price_unfold] step gain root

theorem gain_dom {j n : ℕ} (h : j ≤ n) : K.g.Dom (gain k n) (gain k j) := by dominance

theorem gain_one (n : ℕ) : K.g.Dom (gain k n) 1 := by dominance

@[simp] theorem gain_zero (k' : ℝ) : gain k' 0 = 1 := pow_zero _

theorem one_rootInv (n : ℕ) : K.g.Dom (1 : ℋ ℝ) (root k n)⁻¹ := by dominance

def cn (k' : ℝ) (x : Pt) (i : Fin 4) : ℝ :=
  if i = 0 then 1 else (screenScale k' x)⁻¹

def face : Face → ℝ → Pt → Pt
 | .outer, _ => id
 | .inner, k' => dilate k'

/-- Coefficient including power prefactor. -/
def charged (k' : ℝ) (i : Tone) (U : Sheet) : W := step k' ^ i.n • coef i U

/-! ## Sites: local boxes and prices in the diamond -/

local notation "a" => (step K.val)

theorem apos (K : Scale) [Cur] : 0 < step K.val := Real.rpow_pos_of_pos K.pos _

theorem a_four (K : Scale) [Cur] : step K.val ^ 4 = K.val⁻¹ := by
  rw [step, ← Real.rpow_mul_natCast K.pos.le]
  norm_num
  rw [Real.rpow_neg_one]

/-- Price factors for a mode at a given order n. If previous terms
of opposite order < j vanish, gain also the opposite factor to j. -/
def cash : Face → ℝ → Pt → ℝ
 | .outer, k', x => (k'⁻¹ / screenScale k' x) ^ (1/4 : ℝ)
 | .inner, k', x => screenScale k' x ^ (1/4 : ℝ)

def flip : Face → Face
 | .outer => .inner
 | .inner => .outer

structure Site (h : Hub) (_K : Scale) (x : ℋ Pt) : Prop where
  good : h.Good
  dom : Ev (x ∈ h.dom)

/-- May expand at face f. -/
def On (K : Scale) (x : ℋ Pt) : Face → Prop
 | .outer => Ev (step K.val ^ 3 / 2 < rad x)
 | .inner => Ev (rad x < 3 * step K.val ^ 3)

theorem screen_pos (K : Scale) [Cur] (y : Pt) : 0 < screenScale K.val y :=
  mul_pos (inv_pos.mpr K.pos) (rho_pos _)

variable {h : Hub} {x : ℋ Pt} {f : Face}
local notation "s" => (screenScale k x)
local notation "p" => (k⁻¹ / s)
local notation "m" => (cn k x)

theorem inner_or_outer (K : Scale) (x : ℋ Pt) :
    On K x .inner ∨ On K x .outer := by
  unfold On; rw [← Ev.or_iff]; evt []; price [apos K]

theorem On.rim (o : On K x .outer) : Ev (1 < k * rad x) := by
  have h : Ev (k⁻¹ < a^3/2) := by dominance
  change Ev _ at o
  evt [o, h]
  price [K.pos]

theorem On.tail_ok (o : On K x f) : f = .outer → Ev (1 ≤ k * rad x) := by
  rintro rfl; exact o.rim.mono fun h => h.le

theorem On.pos (o : On K x .outer) : Ev (0 < rad x) :=
  o.rim.mono (fun h0 => by price [K.pos])

/-- Radius germ matching, also at the boundary of the exterior region. -/
theorem germ_s [Cur] {y : Pt} (hr : 1 ≤ k * rad y) :
    screenScale k =ᶠ[𝓝 y] rad := by
  have h1 : 1 ≤ rad (dilate k y) := by rwa [rad_dilate K.pos.le]
  have hc : ContinuousAt (dilate k) y := cat_dilate.continuousAt
  filter_upwards [hc.eventually (rho_germ h1)] with z hz
  rw [screenScale, hz, rad_dilate K.pos.le, inv_mul_cancel_left₀ K.pos.ne']

theorem On.s_rad (o : On K x .outer) : Ev (s = rad x) :=
  o.rim.mono (fun h1 => (germ_s h1.le).eq_of_nhds)

theorem s_range [Cur] :
    (k⁻¹ + rad x)/4 ≤ s ∧ s ≤ k⁻¹ + rad x := by
  have h0 := rho_range (dilate k x)
  rw [rad_dilate K.pos.le] at h0
  unfold screenScale
  price [K.pos]

namespace Site

variable (t : Site h K x)
include t

theorem rad_le : Ev (rad x ≤ 1) := by
  evt [t.dom] with hx
  price [h.rad_dom hx, t.good.small]

theorem cyl : Ev (dilate k x ∈ h.cyl) :=
  t.dom.mono (fun hx => Hub.dilate_cyl.mpr (h.dom_cyl hx))

theorem zone (o : On K x f) : Ev (face f k x ∈ f.zone h) := by
  cases f with
  | outer => exact t.dom.and o.pos
  | inner => exact t.cyl

theorem lit (o : On K x f) (l : Front) :
    Ev (face f k x ∈ (Strand.front f l).lit h k) := by
  cases f with
  | outer => exact (t.zone o).and o
  | inner =>
    refine t.cyl.and ?_
    change Ev (rad (dilate k x) < 3 / a)
    change Ev _ at o
    evt [o]
    rw [rad_dilate K.pos.le]
    price [K.pos, apos K, a_four K]

theorem s_small : K.g.Dom s 1 := by
  refine Dom.of_const (C := 2) ?_
  evt [t.rad_le] with h0
  price [s_range (x := x) (K := K), rad_nonneg x, K.one_lt]

end Site

theorem s_large : K.g.Dom k⁻¹ s := by
  refine Dom.of_const (C := 4) ?_
  evt []
  price [s_range (x := x) (K := K), rad_nonneg x, K.pos]

theorem p_small : K.g.Dom p 1 := by dominance only [s_large (x := x) (K := K)]

theorem s_pos : Ev (0 < s) := Ev.all (screen_pos K _)

theorem On.s_outer (o : On K x .outer) : K.g.Dom (a^3) s := by
  refine Dom.of_const (C := 2) ?_
  have sr := o.s_rad
  change Ev _ at o
  evt [o, sr]
  price [apos K]

theorem On.s_inner (o : On K x .inner) : K.g.Dom s (a^3) := by
  refine Dom.of_const (C := 4) ?_
  have h0 : Ev (k⁻¹ < a^3) := by dominance
  change Ev _ at o
  evt [o, h0]
  price [s_range (x := x) (K := K), rad_nonneg x, K.pos]

theorem Site.s_pos (_t : Site h K x) : Ev (0 < s) := Transmit.s_pos
theorem Site.s_large (_t : Site h K x) : K.g.Dom k⁻¹ s := Transmit.s_large

theorem Site.cash_small (t : Site h K x) (f : Face) : K.g.Dom (cash f k x) 1 := by
  cases f <;> simp only [cash]
  · dominance only [t.s_large, t.s_pos]
  · dominance only [t.s_small, t.s_pos]

theorem Site.cn_lo (t : Site h K x) (j : Fin 4) : K.g.Dom (1 : ℋ ℝ) (m j) := by
  unfold cn
  by_cases e : j = 0
  · simp [e, Dom.refl]
  · simp only [ite_eq_right e]
    dominance only [t.s_small, t.s_pos]

theorem Site.cn_hi (t : Site h K x) (j : Fin 4) : K.g.Dom (m j) k := by
  unfold cn
  by_cases e : j = 0
  · simp only [ite_eq_left e]; dominance
  · simp only [ite_eq_right e]
    dominance only [t.s_large]

theorem On.cash_gain (o : On K x f) (n : ℕ) :
    K.g.Dom (cash f k x ^ n) (gain k n) := by
  cases f <;> simp only [cash]
  · dominance only [o.s_outer, s_pos (K := K) (x := x)]
  · dominance only [o.s_inner, s_pos (K := K) (x := x)]

/-! ## Dilation -/

open Corner.Dilation

theorem fit_dilate {m₁ m₂ : ℋ (Fin 4 → ℝ)} {r : ℋ ℝ}
    (h0 : ∀ i, K.g.Dom (m₂ i * factor r i) (m₁ i)) :
    Fit K x m₁ m₂ (dilate r) := by
  refine Fits.of_linear (dil r) ?_
  intro i j
  simp only [dil_axis, map_smul, Axes.coord_axis]
  by_cases e : j = i
  · simpa [e] using h0 i
  · simp [e, Dom.zero]

theorem fit_inner :
    Fit K x m (innerCost (dilate k x)) (dilate k) := by
  apply fit_dilate
  intro i
  apply Dom.of_le
  evt []
  unfold innerCost factor cn
  split
  · simp
  · unfold screenScale
    have h := inv_anti₀ (rho_pos _) (rho_range (dilate k x)).2
    have hp := inv_pos.mpr (lt_of_lt_of_le (rho_pos _) (rho_range (dilate k x)).2)
    rw [mul_inv_rev, inv_inv, Real.norm_of_nonneg (mul_pos hp K.pos).le]
    exact (mul_le_mul_of_nonneg_right h K.pos.le).trans (le_abs_self _)

private theorem inv_inner : K.g.Dom (k⁻¹ * (1 + rad (dilate k x))) s := by
  refine Dom.of_const (C := 4) ?_
  evt []
  unfold screenScale
  price [rho_range (dilate k x), rad_nonneg (dilate k x), K.pos]

theorem Site.scale (t : Site h K x) :
    Rate K x m s (screenScale k) := by
  apply ((Sym.const (Dom.refl («a» := k⁻¹))).mul ((sym_rho t.cyl).comp fit_inner)).mono
  exact inv_inner

theorem Site.pp (t : Site h K x) :
    Rate K x m p (fun y => k⁻¹ / screenScale k y) := by
  simp only [div_eq_mul_inv]
  exact (Sym.const Dom.refl).mul (t.scale.inv (by dominance only []) (t.s_pos.mono fun e => e.ne'))

theorem Site.weight (t : Site h K x) :
    Rate K x m 1 (Coil.weight h k) :=
  (sym_inner_cut t.cyl).comp fit_inner

/-! ## Blend -/

theorem veil_one [Cur] {y : Pt} (hy : rad y ≤ a^3) : veil k y = 1 :=
  Real.smoothTransition.one_of_one_le (by
    change 1 ≤ 2 - rad y / a^3
    linarith only [(div_le_one (pow_pos (apos K) 3)).mpr hy])

theorem veil_zero [Cur] {y : Pt} (hy : 2*a^3 ≤ rad y) : veil k y = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ (pow_pos (apos K) 3)).mpr hy))

theorem veil_one_germ (hn : ¬On K x .outer) : Ev (veil k =ᶠ[𝓝 x] (fun _ => 1)) := by
  unfold On at hn
  evt [Ev.not_iff.mpr hn] with hx
  have hl : rad x < a^3 := by price [apos K]
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hl)] with y hy
    using veil_one hy.le

theorem veil_zero_germ (hn : ¬On K x .inner) : Ev (veil k =ᶠ[𝓝 x] (fun _ => 0)) := by
  unfold On at hn
  evt [Ev.not_iff.mpr hn] with hx
  have hl : 2*a^3 < rad x := by price [apos K]
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hl)] with y hy
    using veil_zero hy.le

theorem rate_veil (t : Site h K x) : Rate K x m 1 (veil k) := by
  by_cases ho : On K x .outer
  swap; · exact (Sym.fixed 1).congr (veil_one_germ ho)
  by_cases hi : On K x .inner
  swap; · exact (Sym.fixed 0).congr (veil_zero_germ hi)
  have r : Rate K x m s rad := t.scale.congr (ho.rim.mono (fun h₁ => (germ_s h₁.le).symm))
  have b₁ : Rate K x m 1 (fun y => 2 - rad y / a^3) := by
    simp only [div_eq_mul_inv]
    exact (Sym.fixed _).sub ((r.mul (Sym.const Dom.refl)).mono (by dominance only [hi.s_inner]))
  apply b₁.smooth (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
  apply Safe.of_compact (isCompact_Icc («a» := -1) («b» := 2))
  unfold On at hi
  evt [hi]
  have hp := pow_pos (apos K) 3
  have := (div_lt_iff₀ hp).mpr hi
  exact ⟨by linarith only [this], sub_le_self _ (div_nonneg (rad_nonneg _) hp.le)⟩

/-! ## PH estimates -/

theorem log_dom {r : ℋ ℝ} (lo : Ev (k⁻¹ ≤ r)) (hi : Ev (r ≤ k)) :
    K.g.Dom (Real.log r) 1 := /-impl-/ by
  have e : Ev (|Real.log r| ≤ Real.log k) := by
    evt [lo, hi]
    have hp := inv_pos.mpr K.pos
    have := Real.log_le_log hp lo
    rw [Real.log_inv] at this
    exact abs_le.mpr ⟨this, Real.log_le_log (hp.trans_le lo) hi⟩
  dominance only [e, K.log_mag]

variable {u : ℋ W} {n : ℕ}

/-- Scaled remainder for an opposite-order truncation. -/
def remainder (h : Hub) (k' : ℝ) (f : Face) (n : ℕ) (u : W) (j : ℕ) : W :=
  step k' ^ n • (u - ∑ i ∈ Finset.range j, term h f n u i)

/-- After returning to site coordinates and paying the prefactor aⁿ:
tail after j opposite terms is priced by cash^n times opposite_cash^j.
Works on either face whenever both rim expansions apply (R ≥ 1). -/
theorem Site.tail (t : Site h K x) (hf : Ev (1 ≤ k * rad x))
    (hu : PH K.g h f n u) (j : ℕ) :
    Rate K x m (cash f k x ^ n * cash (flip f) k x ^ j)
      (remainder h k f n u j ∘ face f k) := /-impl-/ by
  have sr : Ev (s = rad x) := hf.mono fun e => (germ_s e).eq_of_nhds
  cases f with
  | outer =>
    have low : Ev (k⁻¹ ≤ rad x) := hf.mono fun e => by price [K.pos]
    have pos := low.mono fun e => (inv_pos.mpr K.pos).trans_le e
    have raw := hu.expansion.sharp_tail t.good j (t.dom.and pos)
      (log_dom low (t.rad_le.mono fun e => e.trans K.one_lt.le))
    have costs : Ev (m = cost x) := sr.mono fun e => by unfold cn cost; rw [e]
    apply ((Sym.const (Dom.refl («a» := a^n))).smul (raw.cost fun i =>
      Dom.refl.congr_right (costs.mono fun e => congrFun e.symm i))).mono
    simp only [cash, flip, Face.power, Face.slope]
    dominance only [sr, pos, t.s_pos]
  | inner =>
    have far : Ev (1 ≤ rad (dilate k x)) := by
      evt [hf]; rwa [rad_dilate K.pos.le]
    have high : Ev (rad (dilate k x) ≤ k) := by
      evt [t.rad_le] with hr
      rw [rad_dilate K.pos.le]
      exact mul_le_of_le_one_right K.pos.le hr
    have low := far.mono fun e => (inv_lt_one_of_one_lt₀ K.one_lt).le.trans e
    have raw := hu.expansion.sharp_tail t.good j (t.cyl.and far) (log_dom low high)
    apply (((Sym.const (Dom.refl («a» := a^n))).smul
      (raw.cost (innerCost_far far))).comp fit_inner).mono
    have eq : Ev (rad (dilate k x) = k * s) := by
      evt [sr]; rw [sr, rad_dilate K.pos.le]
    simp only [cash, flip, Face.power, Face.slope]
    dominance only [eq, t.s_pos]

/-- Gain opposite order j if those terms vanish.
In the inner core no terms condition is needed. -/
theorem Site.sharp (t : Site h K x) (ok : f = .outer → Ev (1 ≤ k * rad x))
    (hu : PH K.g h f n u) (j : ℕ)
    (hz : ∀ i, i < j → Ev (term h f n u i = 0)) :
    Rate K x m (cash f k x ^ n * cash (flip f) k x ^ j)
      ((a^n • u) ∘ face f k) := by
  by_cases hf : Ev (1 ≤ k * rad x)
  · apply (t.tail hf hu j).congr
    have z : Ev (∀ i ∈ Finset.range j, term h f n u i = 0) :=
      ev_forall_finset (fun _ hi => hz _ (Finset.mem_range.mp hi))
    evt [z]
    rw [remainder, Finset.sum_eq_zero z, sub_zero]
  -- Exception: inner core. No terms estimate is needed: PH
  -- has direct bounds there, and opposite price is order one.
  cases f with
  | outer => exact (hf (ok rfl)).elim
  | inner =>
    have hr : Ev (rad (dilate k x) ≤ 1) := by
      evt [Ev.not_iff.mpr hf] with hh
      rw [rad_dilate K.pos.le]
      exact (lt_of_not_ge hh).le
    have raw := hu.expansion.core rfl _ (t.cyl.and hr)
    apply (((Sym.const (Dom.refl («a» := a^n))).smul
      (raw.cost (innerCost_near hr))).comp fit_inner).mono
    have hs : K.g.Dom s k⁻¹ := by
      refine Dom.of_const (C := 2) ?_
      evt [hr]
      unfold screenScale
      price [rho_range (dilate k x), rho_pos (dilate k x), K.pos]
    simp only [cash, flip, mul_one]
    dominance only [t.s_large, t.s_pos, hs]

theorem Site.charge (t : Site h K x) (o : On K x f) {U : ℋ Sheet} {i : Tone}
    (hu : PH K.g h f i.n (coef i U)) :
    Rate K x m (gain k i.n) (charged k i U ∘ face f k) :=
  (t.sharp o.tail_ok hu 0 (by intros; omega)).mono (by simpa using o.cash_gain i.n)

/-- Taylor estimates from the bulk. -/
theorem Site.taylor (t : Site h K x) (hu : Regular K.g h.dom u) (j : ℕ) :
    Rate K x m (s^j)
      (u - ∑ l ∈ Finset.range j, k⁻¹ ^ l • (spatial l u ∘ dilate k)) := /-impl-/ by
  have hp : Ev (0 < k⁻¹ ∧ k⁻¹ ≤ 1) := by evt []; price [K.one_lt]
  have eq [Cur] (y : Pt) : dilate k⁻¹ (dilate k y) = y := by
    rw [← dilate_mul, inv_mul_cancel₀ K.pos.ne', dilate_one]
  have hx : Ev (dilate k⁻¹ (dilate k x) ∈ h.dom) := by
    evt [t.dom] with h₁; rwa [eq]
  apply via (((hu.taylor t.good j hp hx).comp fit_inner).mono (inv_inner.pow j))
  intro _ y; simp [eq]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Transmit
