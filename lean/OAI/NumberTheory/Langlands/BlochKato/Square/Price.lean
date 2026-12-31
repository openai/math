module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
import Mathlib.Analysis.Convex.Slope

/-!
# Price bounds from tallies

For compact effective relative ages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open Filter Topology

private theorem mono_of_lower {f : ℝ → ℝ} {m : ℝ}
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (b : ℝ) (h : ∀ᶠ z in atTop, z * m + b ≤ f z)
    {x y} (hx : 0 ≤ x) (hxy : x ≤ y) :
    f x - x*m ≤ f y - y*m := by
  obtain rfl|hxy := hxy.eq_or_lt
  · exact le_rfl
  let r := (f y - f x) / (y-x)
  suffices m ≤ r by
    unfold r at this
    rw [le_div_iff₀ (sub_pos.mpr hxy)] at this
    linarith
  by_contra! hr
  obtain ⟨z,hz,hyz,hz'⟩ :=
    (h.and ((eventually_gt_atTop y).and
      (eventually_gt_atTop ((f y - y*r - b) / (m-r))))).exists
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hz'
  have hy : (f z - f y) / (z-y) ≤ r :=
    hc.slope_anti_adjacent hx (hx.trans (hxy.trans hyz).le) hxy hyz
  rw [div_le_iff₀ (sub_pos.mpr hyz)] at hy
  linarith

namespace Payload

open Analysis.Langlands

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S} {M : Age.Score G} (h : Payload A M)
include h
variable {f : Age G} (hf : 0 ≤ f) (hc : f.Compact)
include hf hc

theorem price_lower (w : Width) :
    vol w - vol (w - Surface.moment f) ≤ A.number f.toProfile (w true) (w false) := by
  rw [vol_eq true, vol_eq true]
  simpa [Age.mass_toProfile hc hf, Age.moment_toProfile hc hf] using
    h.market.lower f.jordan_toProfile (w true) (w false)

private theorem plane {d e} (hd : Age.H f ≤ d) (he : Age.V f ≤ e) :
    e * Age.H f + (d - Age.H f) * Age.V f ≤ A.number f.toProfile e d := by
  have lo := h.market.lower f.jordan_toProfile e d
  rw [Age.mass_toProfile hc hf, Age.moment_toProfile hc hf,
    max_eq_left ((Age.H_nonneg hf).trans hd),
    max_eq_left ((Age.V_nonneg hf).trans he),
    max_eq_left (sub_nonneg.mpr he), max_eq_left (sub_nonneg.mpr hd)] at lo
  linarith

theorem price_upper (w : Width) :
    A.number f.toProfile (w true) (w false) ≤ vol w - vol (w - Surface.moment f) + M.Q f := by
  suffices h' : ∀ d e, A.number f.toProfile e d ≤
      max e 0 * max d 0 - max (e - Age.V f) 0 * max (d - Age.H f) 0 + M.Q f by
    rw [vol_eq true, vol_eq true]
    exact h' ..
  intro d e
  rcases le_or_gt d (Age.H f) with hd|hd
  · rw [max_eq_right (sub_nonpos.mpr hd), mul_zero, sub_zero]
    exact (h.market.upper ..).trans (le_add_of_nonneg_right (M.Q_nonneg f))
  rcases le_or_gt e (Age.V f) with he|he
  · rw [max_eq_right (sub_nonpos.mpr he), zero_mul, sub_zero]
    exact (h.market.upper ..).trans (le_add_of_nonneg_right (M.Q_nonneg f))
  have he0 := (Age.V_nonneg hf).trans he.le
  rw [max_eq_left ((Age.H_nonneg hf).trans hd.le),
    max_eq_left he0,
    max_eq_left (sub_nonneg.mpr he.le), max_eq_left (sub_nonneg.mpr hd.le)]
  have h' : A.number f.toProfile e d - e * Age.H f ≤
      (d - Age.H f) * Age.V f + M.Q f := by
    apply ge_of_tendsto (h.tallies f hf hc d hd)
    filter_upwards [eventually_ge_atTop e] with t ht
    exact mono_of_lower (h.market.concave_left f.jordan_toProfile d) _
      ((eventually_ge_atTop _).mono fun z hz => h.plane hf hc hd.le hz) he0 ht
  linarith

theorem price_sharp :
    Tendsto (fun t : ℝ => vol ((fun _ => t) - Surface.moment f) -
      (vol (fun _ => t) - A.number f.toProfile t t)) atTop (𝓝 (M.Q f)) := by
  obtain ⟨d,hd⟩ := exists_gt (Age.H f)
  have hd0 := (Age.H_nonneg hf).trans hd.le
  have low : Tendsto
      (fun t => A.number f.toProfile t d - t * Age.H f - (d - Age.H f) * Age.V f)
      atTop (𝓝 (M.Q f)) := by
    simpa only [add_sub_cancel_left] using
      (h.tallies f hf hc d hd).sub_const ((d - Age.H f) * Age.V f)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop d, eventually_ge_atTop (Age.V f)] with t ht ht'
    have plane' : ∀ᶠ z in atTop, z * Age.V f + (t - Age.V f) * Age.H f ≤
        A.number f.toProfile t z := by
      filter_upwards [eventually_ge_atTop (Age.H f)] with z hz
      linarith [h.plane hf hc hz ht']
    have mo := mono_of_lower (h.market.concave_right f.jordan_toProfile t)
      _ plane' hd0 ht
    dsimp only [vol, Pi.sub_apply, Surface.moment_h, Surface.moment_v]
    rw [max_eq_left (hd0.trans ht), max_eq_left (sub_nonneg.mpr (hd.le.trans ht)),
      max_eq_left (sub_nonneg.mpr ht')]
    linarith
  · filter_upwards with t
    linarith [h.price_upper hf hc (fun _ => t)]

omit h hf hc in
theorem trunc_nonneg {f : Age G} (hf : 0 ≤ f) (r : ℝ) :
    0 ≤ f.trunc r := by
  rw [Age.le_iff]
  intro z
  rw [Age.trunc_apply]
  split
  · exact hf z
  · exact le_rfl

omit h hf hc in
theorem trunc_le {f : Age G} (hf : 0 ≤ f) (r : ℝ) :
    f.trunc r ≤ f := by
  rw [Age.le_iff]
  intro z
  rw [Age.trunc_apply]
  split
  · exact le_rfl
  · exact hf z

omit hc in
/-- For positive slack in both costs, late truncations admit the
P1 section. -/
theorem price_strict (hn : M.Null f) {d e} (hd : Age.H f < d) (he : Age.V f < e) :
    ∀ᶠ n : ℕ in atTop, A.number (f.trunc n).toProfile e d < e*d := by
  let c := (d - Age.H f) * (e - Age.V f)
  have hc : M.Q f < c := by
    rw [hn.Q]
    exact mul_pos (sub_pos.mpr hd) (sub_pos.mpr he)
  filter_upwards [(h.sound.converges_trunc f).tendsto_Q.eventually (gt_mem_nhds hc)]
    with n hn
  have up := h.price_upper (trunc_nonneg hf n) (f.compact_trunc n) (wp true e d)
  rw [wp_self, vol_wp, max_eq_left ((Age.H_nonneg hf).trans hd.le),
    max_eq_left ((Age.V_nonneg hf).trans he.le)] at up
  have lo : c ≤ vol (wp true e d - Surface.moment (f.trunc n)) :=
    mul_le_mul
      ((sub_le_sub_left (Age.H_mono (trunc_le hf n)) d).trans (le_max_left _ _))
      ((sub_le_sub_left (Age.V_mono (trunc_le hf n)) e).trans (le_max_left _ _))
      (sub_nonneg.mpr he.le) (le_max_right _ _)
  rw [show wp true e d false = d from rfl] at up
  change M.Q (f.trunc n) < c at hn
  linarith

omit hf hc in
theorem vol_trunc (w : Width) (f : Age G) :
    Tendsto (fun n : ℕ => vol (w - Surface.moment (f.trunc n)))
      atTop (𝓝 (vol (w - Surface.moment f))) :=
  let c := h.sound.converges_trunc f
  ((tendsto_const_nhds.sub c.tendsto_H).max tendsto_const_nhds).mul
    ((tendsto_const_nhds.sub c.tendsto_V).max tendsto_const_nhds)

end Payload

end OAI.NumberTheory.Langlands.BlochKato.Square
