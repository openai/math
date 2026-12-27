module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

open P3 Jensen Potential MeasureTheory Metric Real

/-! ### A polynomial threshold -/

namespace Tariff

/-- For large x we can pay the polynomial d.P at size v+logarithmic,
using x. Polynomial threshold in v. -/
structure Yardstick (d : Tariff) where
  poly : Growth
  one_le : ∀ v, 1 ≤ poly v
  pay : ∀ x v, poly v ≤ x → d.P (v + ell (100*x)) ≤ x

lemma yardstick (d : Tariff) : Nonempty (Yardstick d) := by
  have h := ((((Poly.const ell (2:ℝ)).mul
    ((Poly.const ell (ell 100)).add (.refl ell))).growth d.P)).eventually_lt_mul
    Filter.tendsto_id zero_lt_one
  obtain ⟨A,h⟩ := Filter.eventually_atTop.mp h
  refine ⟨1 + Growth.const A + d.P.comp (2 * Growth.id),
    fun v => ?_, fun x v hx => ?_⟩
  · simp; linarith [d.P.nonneg (2 * max 0 v), abs_nonneg A]
  · simp at hx
    have hx₁ : A ≤ x := by
      linarith [le_abs_self A, d.P.nonneg (2 * max 0 v)]
    rcases le_total v (ell (100*x)) with hv|hv
    · have hx' := h x hx₁
      rw [one_mul] at hx'
      exact (d.P.mono (by linarith [ell_mul 100 x])).trans (lt_of_abs_lt hx').le
    · exact (d.P.mono (by linarith [le_max_right 0 v])).trans
        ((le_add_of_nonneg_left (by positivity)).trans hx)

lemma G_lower_bound (d : Tariff) (p : Loft) (z : ℂ) : 1 ≤ d.G p z := by
  unfold G
  linarith [le_max_right (-z.re) 0, d.P.nonneg (addenda p z)]

lemma G_at_least_zero (d : Tariff) (p : Loft) (z : ℂ) : 0 ≤ d.G p z :=
  zero_le_one.trans (d.G_lower_bound p z)

namespace Yardstick

variable {d : Tariff} (Y : Yardstick d) {T x : ℝ} {p : Loft} {z : ℂ}

lemma bill (hx : Y.poly (T + ell p.M) ≤ x) (hz : ‖z‖ ≤ 100*x) :
    d.P (T + addenda p z) ≤ x := by
  unfold addenda
  rw [← add_assoc]
  refine (d.P.mono (add_le_add le_rfl ?_)).trans (Y.pay _ _ hx)
  exact ell_le_iff.mpr (by rw [abs_norm]; exact hz.trans (le_abs_self _))

lemma G_le (hT : 0 ≤ T) (hx : Y.poly (T + ell p.M) ≤ x) (hz : ‖z‖ ≤ 100*x) :
    d.G p z ≤ 102*x := by
  have hb : d.P (addenda p z) ≤ x :=
    (d.P.mono (le_add_of_nonneg_left hT)).trans (Y.bill hx hz)
  have : max (-z.re) 0 ≤ ‖z‖ := max_le
    ((neg_le_abs _).trans (Complex.abs_re_le_norm z)) (norm_nonneg _)
  unfold G
  linarith [Y.one_le (T + ell p.M)]

lemma sunny (hx : Y.poly (T + ell p.M) ≤ x) (hz : |z.im| ≤ z.re) :
    d.Sunny T p (x+z) := by
  have h₀ := (abs_nonneg _).trans hz
  have hx₀ := (Y.one_le _).trans hx
  have hx' : x ≤ (x+z).re := by simpa
  refine .inl (Y.bill (hx.trans hx') ?_)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg ((zero_le_one.trans hx₀).trans hx')]
  simp; linarith

end Yardstick

/-! ### Geometric sum over n; constants for the two estimates

Rate parameter here a; final estimate at a−1 after allowing
a multiplicative constant.
-/

def geo (d : Tariff) : ℝ := ∑' n : ℤ, exp (-d.ε * |(n:ℝ)|)

lemma geo_sum (d : Tariff) : Summable (fun n : ℤ => exp (-d.ε * |(n:ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> refine summable_exp_nat_mul_of_ge (neg_lt_zero.mpr d.ε_pos) (by simp)

lemma geo_pos (d : Tariff) : 0 < d.geo :=
  d.geo_sum.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

def slow (d : Tariff) (T : ℝ) : ℝ := d.geo * exp (d.c*T)
def fast (d : Tariff) (a T : ℝ) : ℝ := d.geo * exp (-a*T)

lemma slow_pos (d : Tariff) (T : ℝ) : 0 < d.slow T :=
  mul_pos d.geo_pos (exp_pos _)

lemma fast_pos (d : Tariff) (a T : ℝ) : 0 < d.fast a T :=
  mul_pos d.geo_pos (exp_pos _)

end Tariff

variable {P : Probe.{0}} [P.Saturated]
  {Z : ℤ → Entire (Ban ℂ P)} {f : ∀ n, Z n ⟶ Z n}

/-- A family of sealed pivots, with the coefficient summability
hypothesis as well. -/
structure Printed (a : ℝ) (d : Tariff) (T : ℝ) (p : Loft)
    (f : ∀ n, Z n ⟶ Z n) : Prop where
  nuc : ∀ n, NSeries (f n - 𝟙 _)
  seals : ∀ n : ℤ, Seal a d T |(n:ℝ)| p (fun z => (Entire.eval z).map (f n) - 𝟙 _)

private lemma joint (d : Tariff) {z : ℂ} {t L : ℝ}
    (h : ∀ n, ocost ((Entire.eval z).map (f n) - 𝟙 _) (-t) ≤
      ENNReal.ofReal (exp (-d.ε * |(n:ℝ)|) * L)) :
    jointCost f z t ≤ ENNReal.ofReal (d.geo * L) := by
  rw [ENNReal.ofReal_mul d.geo_pos.le, Tariff.geo,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) d.geo_sum,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  exact h n

namespace Printed

variable {a T : ℝ} {d : Tariff} {p : Loft}

lemma plane (h : Printed a d T p f) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    jointCost f (p.iy + z) t ≤ ENNReal.ofReal
      (d.slow T * (p.M + d.G p z + t) * (d.G p z + t)) := by
  rw [Tariff.slow, mul_assoc d.geo, mul_assoc d.geo]
  refine joint d fun n => ((h.seals n).plane z t ht).trans_eq ?_
  rw [Tariff.plane, ← mul_assoc, ← mul_assoc, ← exp_add]
  ring_nf

lemma lit (h : Printed a d T p f) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (hz : d.Sunny T p z) :
    jointCost f (p.iy + z) t ≤ ENNReal.ofReal
      (d.fast a T * exp (t/4) / (1+‖z‖)^6) := by
  rw [Tariff.fast, mul_assoc d.geo, mul_div_assoc]
  refine joint d fun n => ((h.seals n).lit z t ht hz).trans_eq ?_
  rw [Tariff.lit, show 1+‖z‖ = exp (ell ‖z‖) by simp, ← exp_nat_mul, ← exp_add,
    ← exp_sub, ← exp_add]
  push_cast
  ring_nf

private lemma smooth {g t : ℝ} (hg : 1 ≤ g) (ht : 0 ≤ t) :
    g+t ≤ 8*g*exp (t/8) := by
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (t/8)) (zero_le_one.trans hg)]

lemma plane_smooth (h : Printed a d T p f) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    jointCost f (p.iy + z) t ≤ ENNReal.ofReal
      (d.slow T * 64 * (p.M + d.G p z) * d.G p z * exp (t/4)) := by
  have hg := d.G_lower_bound p z
  have := p.nonneg
  have := d.slow_pos T
  have := d.G_at_least_zero p z
  refine (h.plane z t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ d.slow T * (8 * (p.M + d.G p z) * exp (t/8)) * (8 * d.G p z * exp (t/8)) := by
      gcongr
      · exact smooth (by linarith) ht
      · exact smooth hg ht
    _ = _ := by rw [show t/4=t/8+t/8 by ring, exp_add]; ring

lemma decay (h : Printed a d T p f) {x : ℝ} (hx : 0 ≤ x)
    (hs : ∀ z : ℂ, |z.im| ≤ z.re → d.Sunny T p (x + z)) :
    Jensen.Decay f (p.iy + x) (d.fast a T) := by
  intro z hz t ht
  have hz₀ := (abs_nonneg _).trans hz
  have hn : ‖z‖ ≤ ‖(x:ℂ)+z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp
    nlinarith
  rw [add_assoc]
  have := d.fast_pos a T
  exact (h.lit _ t ht (hs _ hz)).trans (ENNReal.ofReal_le_ofReal (by gcongr))

lemma high (h : Printed a d T p f) (Y : Tariff.Yardstick d) {x : ℝ}
    (hx : Y.poly (T + ell p.M) ≤ x) :
    Jensen.Decay f (p.iy + x) (d.fast a T) :=
  h.decay (zero_le_one.trans ((Y.one_le _).trans hx)) (fun _ hz => Y.sunny hx hz)

lemma low (h : Printed a d T .ground f) (hT : 0 ≤ T) {x : ℝ} (hx : T/2 ≤ x) :
    Jensen.Decay f x (d.fast a T) := by
  have : 0 ≤ x := by linarith
  rw [← zero_add (x:ℂ), ← Loft.iy_ground]
  refine h.decay this fun z hz => .inr ⟨rfl,?_⟩
  simp [Sun]
  constructor <;> linarith [abs_nonneg z.im]

lemma sector (h : Printed a d T p f) : Sector f where
  nuc := h.nuc
  decay := by
    let Y := d.yardstick.some
    exact ⟨_, _, d.fast_pos a T, h.high Y le_rfl⟩
  growth := by
    let X := Growth.id + Growth.const ‖p.iy‖
    let g := 1 + X + d.P.comp (Growth.const (ell p.M) + X)
    refine ⟨Growth.const (d.slow T) * (Growth.const p.M + g + Growth.id)
      * (g + Growth.id), fun w t ht => ?_⟩
    let z := w - p.iy
    have hz : ‖z‖ ≤ X (‖w‖+t) := by
      refine (norm_sub_le w p.iy).trans ?_
      simp [X, ht]
    have hg : d.G p z ≤ g (‖w‖+t) := by
      have hm : max (-z.re) 0 ≤ ‖z‖ := max_le
        ((neg_le_abs _).trans (Complex.abs_re_le_norm z)) (norm_nonneg _)
      have he : ell ‖z‖ ≤ ‖z‖ := by simpa using ell_le ‖z‖
      simp only [Tariff.G, addenda, g, Growth.add_apply, Growth.one_apply,
        Growth.comp_apply, Growth.const_apply]
      exact add_le_add (add_le_add le_rfl (hm.trans hz)) (d.P.mono (add_le_add
        (le_abs_self _) (he.trans hz)))
    have : t ≤ max 0 (‖w‖+t) :=
      (le_add_of_nonneg_left (norm_nonneg w)).trans (le_max_right ..)
    have := d.slow_pos T
    have := p.nonneg
    have := d.G_at_least_zero p z
    have := g.nonneg (‖w‖+t)
    have he : p.iy + z = w := by unfold z; abel
    refine ((he ▸ h.plane z t ht)).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Growth.mul_apply, Growth.add_apply, Growth.const_apply, Growth.id_apply]
    gcongr <;> exact le_abs_self _

/-! ### Disk estimates -/

lemma move {C u : ℝ} (h : Printed (a+1) d T .ground f) (hT : 2 ≤ T)
    (hC : Bounds.{0,0} C) (hw : C * d.geo ≤ T) (hu : T ≤ u) :
    ∫⁻ z in closedBall (u : ℂ) (u/4), absSum f z ≤ ENNReal.ofReal (exp (-a*T)) := by
  let x := u/2
  have hx : 1 ≤ x := by unfold x; linarith
  have hx' : T/2 ≤ x := by unfold x; linarith
  have hc := hC.sector h.nuc (d.fast_pos _ _).le (h.low (by linarith) hx') hx
  rw [← Complex.ofReal_add, show x+x=u by unfold x; ring, show x/2=u/4 by unfold x; ring]
    at hc
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Tariff.fast, ← mul_assoc, ← le_div_iff₀ (exp_pos _), ← exp_sub,
    show -a*T - -(a+1)*T=T by ring]
  exact hw.trans (le_trans (by linarith) (add_one_le_exp T))

end Printed

def Tariff.localC (d : Tariff) (T : ℝ) : ℝ :=
  d.slow T * 64 * (102*102)

lemma Tariff.localC_pos (d : Tariff) (T : ℝ) : 0 < d.localC T := by
  have := d.slow_pos T
  unfold Tariff.localC
  positivity

def Tariff.large (d : Tariff) (C a T : ℝ) : ℝ :=
  C * (d.localC T + d.fast a T)

lemma Tariff.large_pos (d : Tariff) {C : ℝ} (hC : 0 < C) (a T : ℝ) :
    0 < d.large C a T :=
  mul_pos hC (add_pos (d.localC_pos T) (d.fast_pos _ _))

lemma Printed.disk {C a T r : ℝ} {d : Tariff} {p : Loft}
    (h : Printed a d T p f) (hT : 0 ≤ T)
    (hC : Bounds.{0,0} C) (Y : Tariff.Yardstick d)
    (hr : Y.poly (T + ell p.M) ≤ r) :
    (∫⁻ z in closedBall p.iy r, absSum f z ≤
      ENNReal.ofReal (d.large C a T * r^3 * (r+p.M))) ∧
    ∑' n, riesz (ld (f n)) (closedBall p.iy r) ≤
      ENNReal.ofReal (d.large C a T * r * (r+p.M)) := by
  have hr₁ := (Y.one_le _).trans hr
  have : 0 < r := zero_lt_one.trans_le hr₁
  have := p.nonneg
  have := d.localC_pos T
  have := d.fast_pos a T
  have := hC.pos
  let R := d.localC T * (r+p.M) * r
  have hR : 0 ≤ R := by unfold R; positivity
  have hg (w : ℂ) (hw : w ∈ closedBall p.iy (100*r)) (t : ℝ) (ht : 0 ≤ t) :
      jointCost f w t ≤ ENNReal.ofReal (R * exp (t/4)) := by
    let z := w - p.iy
    have he : p.iy + z = w := by unfold z; abel
    have gz := Y.G_le hT hr (z := z) (by rwa [mem_closedBall, dist_eq_norm] at hw)
    have : p.M + d.G p z ≤ 102 * (r+p.M) := by linarith
    rw [← he]
    refine (h.plane_smooth z t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have := d.slow_pos T
    have := d.G_at_least_zero p z
    calc
      _ ≤ d.slow T * 64 * (102 * (r+p.M)) * (102*r) * exp (t/4) := by gcongr
      _ = _ := by unfold R Tariff.localC; ring
  obtain ⟨ha,hm⟩ := hC.disk h.nuc (d.fast_pos _ _).le (h.high Y hr) hr₁ hR hg
  have hk : C * (R + d.fast a T) ≤ d.large C a T * r * (r+p.M) := by
    calc
      _ ≤ C * (R + d.fast a T * ((r+p.M)*r)) := by
        gcongr
        exact le_mul_of_one_le_right (d.fast_pos _ _).le
          (one_le_mul_of_one_le_of_one_le (by linarith) hr₁)
      _ = _ := by unfold R Tariff.large; ring
  refine ⟨ha.trans (ENNReal.ofReal_le_ofReal ?_),hm.trans (ENNReal.ofReal_le_ofReal hk)⟩
  exact (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans_eq (by ring)

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
