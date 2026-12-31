module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Fiddle.BStaveFiddle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit

/-!
# Estimates on the primitives defining a warp

Integration constructs global calibrations on each ruling, after the
rates have been extended to unit speed away from the interval of
interest, as in `B.Stave.Fiddle` (ADS bchirp, *The phases of a single
family*, slope and Legendre transform).

This file proves the elementary one-dimensional estimates and inverts
the slope globally, with quantified analytic width, rendering over ℝ.
This gives `Fiddle.Theory`.

* `Quality.r_sub`, `.y_sub`, `.aff_sub`, `.g_sub`: each coordinate change
  is close to the identity on the whole line. Global estimates
  use a cutoff at infinity.
* `Quality.hol_aff`: analyticity of the inverse, on uniform discs
  including the spectator variables. Strict monotonicity alone
  wouldn't control its analytic width; use precise estimated speed
  on a slightly larger tube.
* `Quality.sec_g_pair`: distortion, seen from the rate ratio. Here
  pricing that ratio directly is important, not pricing numerator
  and denominator separately!
* `Quality.calibrate`: offsets, not just derivatives, match on the
  setup interval. This will apply to the two components of
  the primitive of half the inverse screen metric, and gives
  exact Legendre calibration.
* `reads_cross`: liftable inverse via first crossing of a sign.
  Gives a real renderer for the warp, including its slope inversions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Fiddle

set_option autoImplicit false

public section

section
open DSL Ultra ZoomCalc Set

variable [Zoom] {ρ : Type} {δ cost : ℝ}
local notation "V" => (ρ → K)

local notation "D" => V × Coord K

/-- Freeze all variables except ruling time. -/
theorem lifts_slice {F : D → K} (h : Lifts F) (v : V) (l : Launch K) :
    Lifts (fun t => F (v, l, t)) :=
  h.comp (.pair (.const v) (.pair (.const l) .id)) (mapsTo_univ ..)

variable [IntegrationTheory]

/-- Analytic dependence of a primitive, with no price/endpoint restrictions.
Same width: holding the fraction of the integration interval fixed ensures
the integrand point remains in a single disc. -/
theorem uniform_int {F : D → K} (h : UniformZ δ F) :
    UniformZ δ (fun z : D => ∫ᶻ t in 0..z.2.2, F (z.1, z.2.1, t)) where
  lifts := liftsOn_boxZ (.const _) (.snd (.snd .id))
    (h.lifts.comp (.pair (.fst (.fst .id)) (.pair (.fst (.snd (.fst .id))) (.snd .id)))
      (mapsTo_univ ..))
  hol z g hg hg' := by
    refine arc_boxZ (.const _) hg.snd.snd
      (fun t _ => (lifts_slice h.lifts ..).mono (subset_univ _)) ?_
    intro x hx
    rw [unitZ_set_k] at hx
    have px : Price 0 x := Price.one.of_le hx.1 hx.2
    have box (b : K) : Cart.boxMap 0 b x = b * x := by
      change 0 + (b - 0) * x = _
      rw [zero_add, sub_zero]
    simp only [box]
    apply h.hol (z.1, z.2.1, z.2.2 * x) (hg.fst.pair (hg.snd.fst.pair (hg.snd.snd.mul (.const x))))
    intro t ht
    have hgt := mem_disc.mp (hg' ht)
    apply hgt.fst.pair (hgt.snd.fst.pair _)
    rw [← sub_mul]
    exact (hgt.snd.snd.mul_price px).mono (add_zero δ).ge

variable {f : (ρ → K) → Fiddle K}

namespace Quality
variable (h : Quality δ cost f) (v : (ρ → K)) (l : Launch K)
include h

theorem uniform_r : UniformZ δ (fun z : D => (f z.1).r z.2) := by
  unfold Fiddle.r
  constructor
  · exact (h.anchor.lifts.comp (.pair (.fst .id) (.fst (.snd .id))) (mapsTo_univ ..)).add
      (uniform_int h.dr).lifts
  intro z
  have hMaps : MapsTo (fun y : D => (y.1, y.2.1)) (disc δ z) (disc δ (z.1, z.2.1)) := by
    intro y hy
    exact (mem_disc.mp hy).fst.pair (mem_disc.mp hy).snd.fst
  exact ((h.anchor.hol (z.1, z.2.1)).comp (.pair (.fst .id) (.fst (.snd .id)))
    hMaps).add
    ((uniform_int h.dr).hol z)

theorem uniform_y : UniformZ δ (fun z : D => (f z.1).y z.2) :=
  uniform_int h.dy

/-- Integrand for the x-calibration. -/
theorem uniform_x_rate : UniformZ δ (fun z : D => (f z.1).r z.2 * (f z.1).dy z.2) where
  lifts := h.uniform_r.lifts.mul h.dy.lifts
  hol z := (h.uniform_r.hol z).mul (h.dy.hol z)

theorem uniform_x : UniformZ δ (fun z : D => (f z.1).x z.2) :=
  uniform_int h.uniform_x_rate

theorem dr_slice (s) : HasDifZ (fun t => (f v).r (l, t)) s 1 ((f v).dr (l, s)) := by
  simpa only [Fiddle.r, zero_add] using (HasDifZ.const ((f v).anchor l)).add
    (hasDifZ_primitive (a := 0) (b := s) (lifts_slice h.dr.lifts v l) (subset_univ _) .univ)

theorem dy_slice (s) : HasDifZ (fun t => (f v).y (l, t)) s 1 ((f v).dy (l, s)) := by
  unfold Fiddle.y
  have hd := hasDifZ_primitive (a := 0) (b := s) (lifts_slice h.dy.lifts v l) (subset_univ _) .univ
  exact hd

theorem dx_slice (s) : HasDifZ (fun t => (f v).x (l, t)) s 1 ((f v).r (l, s) * (f v).dy (l, s)) := by
  unfold Fiddle.x
  have hd := hasDifZ_primitive (a := 0) (b := s) (lifts_slice h.uniform_x_rate.lifts v l) (subset_univ _) .univ
  exact hd

end Quality

/-- Primitive evaluated at its left endpoint. -/
theorem int_self {F : K → K} (h : Lifts F) (a) : ∫ᶻ t in a..a, F t = 0 :=
  add_left_cancel ((boxZ_add_k (a := a) (h.mono (subset_univ _))).trans (add_zero _).symm)

/-- Unoriented mean value theorem. -/
theorem secant {F G : K → K} (lift : Lifts F) (dif : ∀ x, HasDifZ F x 1 (G x))
    (s t : K) : ∃ u ∈ uIcc s t, F s - F t = G u * (s - t) := by
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨u, hu, e⟩ := mean_valueZ h (lift.mono (subset_univ _)) (fun x _ => dif x)
    exact ⟨u, mem_uIcc.mpr (.inr (Ioo_subset_Icc_self hu)), e⟩
  · exact ⟨t, left_mem_uIcc, by rw [sub_self, sub_self, mul_zero]⟩
  · obtain ⟨u, hu, e⟩ := mean_valueZ h (lift.mono (subset_univ _)) (fun x _ => dif x)
    exact ⟨u, mem_uIcc.mpr (.inl (Ioo_subset_Icc_self hu)),
      by rw [← neg_sub, e, ← mul_neg, neg_sub]⟩

/-- Estimate the deviation from unit speed. Tail calibration makes
this global, without paying for the length of a large interval. -/
theorem price_drift {F G : K → K} (lift : Lifts F) (dif : ∀ x, HasDifZ F x 1 (G x))
    (hδ : 0 ≤ δ) (ini : Price (-δ) (F 0)) (speed : ∀ x, Price (-δ) (G x))
    (tail : ∀ x, ¬ Price (-δ) x → G x = 1) (s : K) :
    Price (-(2 * δ)) (F s - s) := by
  apply Price.close
  intro q hq
  let p := q + δ
  have hqp : q ≤ p := le_add_of_nonneg_right hδ
  have hp : p < -δ := by unfold p; linarith
  -- Inside a cutoff, just bound F and s separately.
  have inner (x : K) (hx : Price p x) : Price q (F x - x) := by
    obtain ⟨u, _, e⟩ := secant lift dif x 0
    rw [sub_zero] at e
    rw [sub_eq_iff_eq_add.mp e]
    exact (((speed u).mul hx).mono (by unfold p; linarith) |>.add (ini.mono (hqp.trans hp.le))).sub
      (hx.mono hqp)
  -- Carry to full tail
  have carry (x : K) (hx : Price p x) (hu : ∀ u ∈ uIcc s x, mon p ≤ |u|) :
      Price q (F s - s) := by
    obtain ⟨u, hu', e⟩ := secant lift dif s x
    rw [tail u (fun g => (hu u hu').not_gt (g.high hp).abs_lt_mon), one_mul] at e
    rw [sub_eq_sub_iff_sub_eq_sub.mp e]
    exact inner x hx
  rcases le_total (mon p) s with h | h
  · refine carry _ (.mon p) ?_
    rw [uIcc_of_ge h]
    exact fun u hu => hu.1.trans (le_abs_self _)
  rcases le_total s (-mon p) with g | g
  · refine carry _ (Price.mon p).neg ?_
    rw [uIcc_of_le g]
    exact fun u hu => (le_neg.mp hu.2).trans (neg_le_abs _)
  exact inner s (Price.of_mon (abs_le.mpr ⟨g, h⟩))

/-- With drift under control, IVT gives surjection. -/
theorem surj_drift {F : K → K} (lift : Lifts F) {p} (h : ∀ x, Price p (F x - x)) :
    Function.Surjective F := by
  intro y
  let m := mon (p - 1)
  have he (x : K) : |F x - x| < m :=
    ((h x).high (sub_lt_self _ zero_lt_one)).abs_lt_mon
  have ha : F (y - m) ≤ y := by
    have := (abs_lt.mp (he (y - m))).2
    linarith
  have hb : y ≤ F (y + m) := by
    have := (abs_lt.mp (he (y + m))).1
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_valueZ (lift.mono (subset_univ _))
    (mem_uIcc.mpr (.inl ⟨ha, hb⟩))
  exact ⟨x, hx⟩

namespace Quality
variable (h : Quality δ cost f) (v : ρ → K) (l : Launch K)
include h

theorem r_zero : (f v).r (l, 0) = (f v).anchor l := by
  rw [Fiddle.r, int_self (lifts_slice h.dr.lifts v l), add_zero]

theorem y_zero : (f v).y (l, 0) = 0 := int_self (lifts_slice h.dy.lifts v l) 0

theorem x_zero : (f v).x (l, 0) = 0 := int_self (lifts_slice h.uniform_x_rate.lifts v l) 0

theorem r_sub (a) : Price (-(2 * δ)) ((f v).r a - a.2) :=
  price_drift (lifts_slice h.uniform_r.lifts v a.1) (h.dr_slice v a.1) h.nonneg
    (by rw [h.r_zero]; exact (h.legal v).anchor _)
    (fun _ => ((h.legal v).speeds _).dr_price)
    (fun _ ht => ((h.legal v).tails ht).1) a.2

theorem y_sub (a) : Price (-(2 * δ)) ((f v).y a - a.2) :=
  price_drift (lifts_slice h.uniform_y.lifts v a.1) (h.dy_slice v a.1) h.nonneg
    (by rw [h.y_zero]; exact .zero)
    (fun _ => ((h.legal v).speeds _).dy_price)
    (fun _ ht => ((h.legal v).tails ht).2) a.2

theorem sec_r (s t) : ∃ u ∈ uIcc s t,
    (f v).r (l, s) - (f v).r (l, t) = (f v).dr (l, u) * (s - t) :=
  secant (lifts_slice h.uniform_r.lifts v l) (h.dr_slice v l) s t

theorem strictMono_r : StrictMono (fun s => (f v).r (l, s)) := by
  intro t s hts
  obtain ⟨u, _, e⟩ := h.sec_r v l s t
  rw [← sub_pos, e]
  exact mul_pos ((h.legal v).speeds _).dr_pos (sub_pos.mpr hts)

theorem r_aff (y) : (f v).r (l, (f v).aff (l, y)) = y :=
  Function.invFun_eq (surj_drift (lifts_slice h.uniform_r.lifts v l) (fun _ => h.r_sub v _) y)

theorem aff_r (s) : (f v).aff (l, (f v).r (l, s)) = s :=
  Function.leftInverse_invFun (h.strictMono_r v l).injective s

theorem strictMono_aff : StrictMono (fun y => (f v).aff (l, y)) := by
  intro x y hxy
  rwa [← (h.strictMono_r v l).lt_iff_lt, h.r_aff, h.r_aff]

theorem aff_sub (a) : Price (-(2 * δ)) ((f v).aff a - a.2) := by
  have g := h.r_sub v (a.1, (f v).aff (a.1, a.2))
  rw [h.r_aff] at g
  exact g.sub_symm

theorem g_sub (a) : Price (-(2 * δ)) ((f v).warp.g a - a.2) :=
  (h.y_sub v (a.1, (f v).aff a)).sub_trans (h.aff_sub v a)

end Quality

/-! ## Local inversion with sharp valuation

Our inverse exists globally by order considerations. To certify analytic
width we pose its defining equation under a joint perturbation. Differential
ratios in the scalar unknown have an *exact* price on a good width tube:
this upgrades rough global estimates to a two-sided, precisely calibrated
comparison inside that tube. Thus `arc_implicit` applies.
-/

section
omit [IntegrationTheory]

/-- Either price ball or disc contains the interval between any two of its
points. We only need absolute value comparison with one endpoint. -/
theorem abs_or {a b c : K} (hc : c ∈ uIcc a b) :
    |c| ≤ |a| ∨ |c| ≤ |b| := by
  suffices |c| ≤ max |a| |b| from le_max_iff.mp this
  have ha := abs_le.mp (le_max_left |a| |b|)
  have hb := abs_le.mp (le_max_right |a| |b|)
  rcases mem_uIcc.mp hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact abs_le.mpr ⟨ha.1.trans h₁, h₂.trans hb.2⟩
  · exact abs_le.mpr ⟨hb.1.trans h₁, h₂.trans ha.2⟩

theorem disc_uIcc {a b x : K} {p} (ha : a ∈ disc p x) (hb : b ∈ disc p x) :
    uIcc a b ⊆ disc p x := by
  intro c hc
  have hc' : c - x ∈ uIcc (a - x) (b - x) := by
    simpa only [mem_uIcc, sub_le_sub_iff_right] using hc
  rcases abs_or hc' with h | h
  · exact (mem_disc.mp ha).of_abs_le h
  · exact (mem_disc.mp hb).of_abs_le h

/-- Combining a slope-tube and a spectator perturbation. -/
theorem tube {z z' : D} {s s' : K} {q r : ℝ}
    (hz : z' ∈ disc q z) (hs : s' ∈ disc r s) (hr : r ≤ q) :
    (z'.1, z'.2.1, s') ∈ disc r (z.1, z.2.1, s) :=
  let hd := (mem_disc.mp hz).mono hr
  hd.fst.pair (hd.snd.fst.pair (mem_disc.mp hs))

/-- Schwarz with prices on *increments*. -/
theorem price_dif_centered [ArcTheory] [Finite ρ] {F : D → K} {x : D} {p q r : ℝ}
    (hf : Hol F (disc r x)) (hb : MapsTo F (disc r x) (disc p (F x)))
    {dx} (hx : Price q dx) : Price (p + q - r) (difZ F x dx) := by
  have h := (hf.sub (.const (F x))).price_difZ_disc
    (fun _ hy => (mem_disc.mp (hb hy)).price) mem_disc_self hx
  have d := ((hf.at_disc mem_disc_self).hasDifZ dx).sub (.const (F x))
  rwa [d.difZ, sub_zero] at h

end

namespace Quality

variable [ArcTheory] [Finite ρ] (h : Quality δ cost f)
include h

theorem r_var {z z' : D} (hz : z' ∈ disc (8 * δ) z) :
    High (5 * δ) ((f z'.1).r z'.2 - (f z.1).r z.2) := by
  have hu := (h.uniform_r.hol z).sub (.snd (.snd .id))
  have a := hu.high_sub_disc (fun _ _ => h.r_sub ..)
    (disc_anti (by linarith only [h.nonneg]) hz) mem_disc_self (mem_disc.mp hz)
  have b : High (5 * δ) (z'.2.2 - z.2.2) :=
    (mem_disc.mp hz).snd.snd.mono (by linarith only [h.nonneg])
  rw [sub_sub_sub_comm] at a
  rw [← sub_add_cancel ((f z'.1).r z'.2 - _) (z'.2.2 - z.2.2)]
  exact (a.mono (by linarith)).add b

theorem aff_var {z z' : D} (hz : z' ∈ disc (8 * δ) z) :
    High (4 * δ) ((f z'.1).aff z'.2 - (f z.1).aff z.2) := by
  have wt : High (5 * δ) (z'.2.2 - z.2.2) :=
    (mem_disc.mp hz).snd.snd.mono (by linarith only [h.nonneg])
  have wm := h.r_var (tube hz (mem_disc_self (x := (f z.1).aff (z.2.1, z.2.2))) le_rfl)
  obtain ⟨u, _, e⟩ := h.sec_r z'.1 z'.2.1 ((f z'.1).aff (z'.2.1, z'.2.2)) ((f z.1).aff z.2)
  rw [h.r_aff] at e wm
  have hw := wt.sub_trans wm.sub_symm
  have lo := ((h.legal z'.1).speeds (z'.2.1, u)).dr_low
  rw [e] at hw
  have a := hw.div lo
  rw [mul_div_cancel_left₀ _ lo.ne_zero] at a
  exact a.mono (by linarith)

omit [IntegrationTheory] in
/-- Exact speed price persists throughout a slightly narrower width. -/
theorem speed_var {z z' : D} (hz : z' ∈ disc (4 * δ) z)
    {e} (he : ExactPrice e ((f z.1).dr z.2)) :
    ExactPrice e ((f z'.1).dr z'.2) := by
  have a := (h.dr.hol z).high_sub_disc (fun u _ => ((h.legal u.1).speeds _).dr_price)
    (disc_anti (by linarith only [h.nonneg]) hz) mem_disc_self (mem_disc.mp hz)
  have le := he.price.le ((h.legal z.1).speeds _).dr_low
  rw [← add_sub_cancel ((f z.1).dr z.2) ((f z'.1).dr z'.2)]
  exact he.add (a.mono (by linarith only [h.nonneg, le]))

/-- Tube residual: secant against the implicit solution, with fixed
secant price. -/
theorem aff_exact {z z' : D} (hz : z' ∈ disc (8 * δ) z)
    {e} (he : ExactPrice e ((f z.1).dr (z.2.1, (f z.1).aff z.2)))
    {s} (hs : s ∈ disc (4 * δ) ((f z.1).aff z.2)) :
    ∃ d : K, ExactPrice e d ∧
      (f z'.1).r (z'.2.1, s) - z'.2.2 = d * (s - (f z'.1).aff z'.2) := by
  obtain ⟨u, hu, e⟩ := h.sec_r z'.1 z'.2.1 s ((f z'.1).aff (z'.2.1, z'.2.2))
  rw [h.r_aff] at e
  have hut := disc_uIcc hs (mem_disc.mpr (h.aff_var hz)) hu
  exact ⟨_, h.speed_var (tube hz hut (by linarith only [h.nonneg])) he, e⟩

theorem hol_aff (z : D) :
    Hol (fun z' : D => (f z'.1).aff z'.2) (disc (8 * δ) z) := by
  intro g hg hg'
  let c := (f z.1).aff z.2
  obtain ⟨e, he⟩ := exists_exact (((h.legal z.1).speeds (z.2.1, c)).dr_pos.ne')
  refine arc_implicit (4 * δ) (e + 4 * δ)
    (fun t s => (f (g t).1).r ((g t).2.1, s) - (g t).2.2) (.const c)
    (h.aff_var (hg' zero_mem_delta))
    (fun t _ => sub_eq_zero.mpr (h.r_aff ..)) ?_ ?_ ?_
  · intro y hy hy'
    refine (h.uniform_r.hol (z.1, z.2.1, c) (hg.fst.pair (hg.snd.fst.pair hy)) ?_).sub hg.snd.snd
    intro t ht
    exact disc_anti (by linarith only [h.nonneg])
      (tube (hg' ht) (hy' t ht) (by linarith only [h.nonneg]))
  · intro t ht s hs
    obtain ⟨d, hd, eq⟩ := h.aff_exact (hg' ht) he hs
    rw [eq]
    exact hd.price.mul ((mem_disc.mp hs).sub_trans (h.aff_var (hg' ht)).sub_symm).price
  · intro t ht s hs q _ hp
    obtain ⟨d, hd, eq⟩ := h.aff_exact (hg' ht) he hs
    have hr := hp.div hd.low
    rw [eq, mul_div_cancel_left₀ _ hd.ne_zero] at hr
    exact hr.sub_symm.mono (by linarith)

theorem price_dif_r (z : D) {dz} (hp : Price 0 dz) :
    Price (-(3 * δ)) (difZ (fun z' : D => (f z'.1).r z'.2) z dz) :=
  (price_dif_centered
    ((h.uniform_r.hol z).mono (disc_anti (show δ ≤ 8 * δ by linarith only [h.nonneg])))
    (fun _ hz => mem_disc.mpr (h.r_var hz)) hp).mono (by linarith)

theorem price_dif_aff (z : D) {dz} (hp : Price 0 dz) :
    Price (-(4 * δ)) (difZ (fun z' : D => (f z'.1).aff z'.2) z dz) :=
  (price_dif_centered (h.hol_aff z) (fun _ hz => mem_disc.mpr (h.aff_var hz)) hp).mono (by linarith)

end Quality

/-! ## Calculus in one ruling -/

section
omit [IntegrationTheory]

theorem dif_slice {F : Coord K → K} {a d}
    (h : HasDifZ (fun t => F (a.1, t)) a.2 1 d) : difZ F a (0, 1) = d := by
  apply HasDifZ.difZ
  intro p
  obtain ⟨q, hq⟩ := h p
  refine ⟨q, fun t ht ht' => ?_⟩
  have e : a + t • (0, 1) = (a.1, a.2 + t • 1) :=
    Prod.ext (show a.1 + t • 0 = a.1 by rw [smul_zero, add_zero]) rfl
  rw [e]
  exact hq t ht ht'

theorem hol_slice {F : D → K} {v l t}
    (h : Hol F (disc δ (v, l, t))) : HolAt (fun s => F (v, l, s)) t := by
  have hm : MapsTo (fun s => (v, l, s)) (disc δ t) (disc δ (v, l, t)) := by
    intro s hs
    refine High.pair ?_ (High.pair ?_ (mem_disc.mp hs)) <;>
      rw [sub_self] <;> exact .zero
  exact (h.comp (.pair (.const _) (.pair (.const _) .id)) hm).at_disc mem_disc_self

theorem chain_scalar [ArcTheory] {F G : K → K} {x a b}
    (hf : HasDifZ F x 1 a) (hg : HolAt G (F x))
    (hd : HasDifZ G (F x) 1 b) :
    HasDifZ (fun t => G (F t)) x 1 (a * b) := by
  rw [← hd.difZ, ← smul_eq_mul, ← hg.difZ_eq_smul]
  exact hf.comp hg

end

namespace Quality
variable [ArcTheory] [Finite ρ] (h : Quality δ cost f) (v : ρ → K) (l : Launch K)
include h

theorem daff_slice (s) : HasDifZ (fun t => (f v).aff (l, t)) s 1
    ((f v).dr (l, (f v).aff (l, s)))⁻¹ := by
  have ha : HolAt (fun t => (f v).aff (l, t)) s := hol_slice (h.hol_aff _)
  have d := ha.hasDifZ 1
  have hd := chain_scalar d (hol_slice (h.uniform_r.hol _)) (h.dr_slice v l _)
  simp only [h.r_aff] at hd
  rw [← eq_inv_of_mul_eq_one_left (hd.uniq .id)]
  exact d

theorem dg_slice (s) : HasDifZ (fun t => (f v).warp.g (l, t)) s 1
    ((f v).dy (l, (f v).aff (l, s)) / (f v).dr (l, (f v).aff (l, s))) := by
  rw [div_eq_inv_mul]
  have d := chain_scalar (h.daff_slice v l s) (hol_slice (h.uniform_y.hol _)) (h.dy_slice v l _)
  exact d

theorem dleg_slice (s) : HasDifZ (fun t => (f v).leg (l, t)) s 1 ((f v).warp.g (l, s)) := by
  have dx := chain_scalar (h.daff_slice v l s) (hol_slice (h.uniform_x.hol _)) (h.dx_slice v l _)
  rw [h.r_aff, mul_left_comm _ s, ← div_eq_inv_mul] at dx
  have d := (HasDifZ.id.mul (h.dg_slice v l s)).sub dx
  rw [add_sub_cancel_right, one_mul] at d
  exact d

end Quality

/-! ## Lifting an inverse, by first crossing rather than set-theoretic inversion

Raw zero sets or raw inverses need not work at all (a model need not be
continuous). On each half line take the infimum where the expected strict
sign is attained. This also prevents uncontrolled behavior far beyond any
power scale from affecting the reading.
-/

section
omit [IntegrationTheory]

noncomputable def onset (g : ℝ → ℝ) := sInf {x | 0 ≤ x ∧ 0 < g x}

noncomputable def cross (g : ℝ → ℝ) := onset g - onset (fun x => -g (-x))

theorem moderate_interval {x y : Hy ℝ} (h : Moderate y)
    (h' : Ev (x ∈ Icc 0 y)) : Moderate x :=
  h.of_bound (.of_abs_le (h'.mono fun hx =>
    (abs_of_nonneg hx.1).trans_le (hx.2.trans (le_abs_self _))))

theorem reads_onset {F : K → K} {g : Hy (ℝ → ℝ)} {a}
    (h : StrictMono F) (ha : F a = 0) (m : Models F g) : Reads (max a 0) (onset g) := by
  have pos (t : K) (ht : max a 0 < t) : Ev (0 ≤ rep t ∧ 0 < g (rep t)) := by
    obtain ⟨hat, h0t⟩ := max_lt_iff.mp ht
    exact (((Reads.rep t).ev_pos h0t).mono le_of_lt).and
      ((m.reads_univ (.rep t)).ev_pos (ha ▸ h hat))
  have bound (t : K) (ht : max a 0 < t) : Ev (onset g ∈ Icc 0 (rep t)) := by
    refine (pos t ht).mono ?_
    intro i hi
    exact ⟨le_csInf ⟨_, hi⟩ (fun _ h => h.1), csInf_le ⟨0, fun _ h => h.1⟩ hi⟩
  obtain ⟨s, hs⟩ := exists_gt (max a 0)
  obtain ⟨d, rd⟩ := (moderate_interval (Reads.rep s).moderate (bound s hs)).exists_value
  have hd : d = max a 0 := by
    apply le_antisymm
    · exact le_of_forall_gt_imp_ge_of_dense fun t ht =>
        rd.le (.rep t) ((bound t ht).mono fun h => h.2)
    -- Any strict upper bound for d also bounds a and zero:
    -- there's a positive-sign witness in between the boundary and that bound.
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    have hex : Ev (∃ x : ℝ, (0 ≤ x ∧ 0 < g x) ∧ x < rep t) := by
      refine ((pos s hs).and (rd.ev_lt (.rep t) ht)).mono ?_
      intro i hi
      exact exists_lt_of_csInf_lt ⟨_, hi.1⟩ hi.2
    obtain ⟨x, hx⟩ := ev_exists.mp hex
    have mx : Moderate x :=
      moderate_interval (Reads.rep t).moderate (hx.mono fun h => ⟨h.1.1, h.2.le⟩)
    obtain ⟨b, rb⟩ := mx.exists_value
    refine le_trans ?_ (rb.le (.rep t) (hx.mono fun h => h.2.le))
    refine max_le ?_ (rb.nonneg (hx.mono fun h => h.1.1))
    rw [← h.le_iff_le, ha]
    exact (m.reads_univ rb).nonneg (hx.mono fun h => h.1.2.le)
  exact hd ▸ rd

theorem reads_cross {F : K → K} {g : Hy (ℝ → ℝ)} {a}
    (h : StrictMono F) (ha : F a = 0) (m : Models F g) : Reads a (cross g) := by
  have hn : StrictMono (fun t => -F (-t)) := fun _ _ hlt => neg_lt_neg (h (neg_lt_neg hlt))
  rw [← posPart_sub_negPart a]
  exact (reads_onset h ha m).sub (reads_onset hn (by rw [neg_neg, ha, neg_zero])
    (fun _ _ _ hx => (m.reads_univ hx.neg).neg))
end

namespace Quality
variable (h : Quality δ cost f)
include h

theorem reads_aff (v l t) {r : Hy (ℝ → ℝ)} {y : Hy ℝ}
    (hr : Models (fun s => (f v).r (l, s)) r) (ht : Reads t y) :
    Reads ((f v).aff (l, t)) (cross (fun x => r x - y)) :=
  reads_cross (show StrictMono (fun s => (f v).r (l, s) - t) from
    fun _ _ hlt => sub_lt_sub_right (h.strictMono_r v l hlt) _)
    (sub_eq_zero.mpr (h.r_aff ..))
    (fun _ _ _ hx => (hr.reads_univ hx).sub ht)

theorem lifts_aff : Lifts (fun z : D => (f z.1).aff z.2) := by
  obtain ⟨g, m⟩ := h.uniform_r.lifts
  refine ⟨fun z => cross (fun x => g (z.1, z.2.1, x) - z.2.2), ?_⟩
  intro z _ y hy
  exact h.reads_aff z.1 z.2.1 z.2.2 (r := fun x => g (y.1, y.2.1, x))
    (fun _ _ _ hx => m.reads_univ (hy.fst.pair (hy.snd.fst.pair hx))) hy.snd.snd

end Quality

/-! ## Returning to warp fields -/

namespace Deck
omit [IntegrationTheory]
variable {f : Fiddle K} {c : Chart K} (h : f.Deck c) {a b : Coord K}
include h

theorem r (hab : c.Same a b) (s) : f.r (a.1, s) = f.r (b.1, s) := by
  simp only [Fiddle.r, h.anchor hab, h.dr hab]

theorem y (hab : c.Same a b) (s) : f.y (a.1, s) = f.y (b.1, s) := by
  simp only [Fiddle.y, h.dy hab]

theorem aff (hab : c.Same a b) (s) : f.aff (a.1, s) = f.aff (b.1, s) := by
  simp only [Fiddle.aff, h.r hab]

theorem x (hab : c.Same a b) (s) : f.x (a.1, s) = f.x (b.1, s) := by
  simp only [Fiddle.x, h.r hab, h.dy hab]

theorem g (hab : c.Same a b) (s) : f.warp.g (a.1, s) = f.warp.g (b.1, s) := by
  simp only [Fiddle.warp, h.y hab, h.aff hab]

theorem leg (hab : c.Same a b) (s) : f.leg (a.1, s) = f.leg (b.1, s) := by
  simp only [Fiddle.leg, h.g hab, h.aff hab, h.x hab]

theorem on_diag (hab : c.Same a b) {F : Coord K → K}
    (hF : ∀ s, F (a.1, s) = F (b.1, s)) : F a = F b := by
  change F (a.1, a.2) = F (b.1, b.2)
  rw [hF, h.snd hab]

end Deck

namespace Quality
variable (h : Quality δ cost f) (v : ρ → K)
include h

theorem aff_bend (a) : (f v).aff ((f v).warp.bend a) = a.2 :=
  h.aff_r v a.1 a.2

theorem g_bend (a) : (f v).warp.g ((f v).warp.bend a) = (f v).y a := by
  change (f v).y (a.1, (f v).aff ((f v).warp.bend a)) = _
  rw [h.aff_bend]

theorem plus_bend (a) : (f v).warp.plus ((f v).warp.bend a) = (f v).plus a := by
  change (f v).plus (a.1, (f v).aff ((f v).warp.bend a)) = _
  rw [h.aff_bend]

theorem minus_bend (a) : (f v).warp.minus ((f v).warp.bend a) = (f v).minus a := by
  change (f v).minus (a.1, (f v).aff ((f v).warp.bend a)) = _
  rw [h.aff_bend]

theorem leg_bend (a) :
    (f v).leg ((f v).warp.bend a) = (f v).r a * (f v).y a - (f v).x a := by
  rw [Fiddle.leg, h.aff_bend, h.g_bend]
  rfl

theorem strictMono_y (l) : StrictMono (fun s => (f v).y (l, s)) := by
  intro t s hts
  obtain ⟨u, _, e⟩ := secant (lifts_slice h.uniform_y.lifts v l) (h.dy_slice v l) s t
  rw [← sub_pos, e]
  exact mul_pos ((h.legal v).speeds _).dy_pos (sub_pos.mpr hts)

theorem legal_warp {c} (hc : (f v).Deck c) : (f v).warp.Legal c where
  slope_aff := h.r_aff v
  aff_slope := h.aff_r v
  strictMono_slope := h.strictMono_r v
  strictMono_g l := (h.strictMono_y v l).comp (h.strictMono_aff v l)
  plus _ := (h.legal v).plus _
  minus _ := (h.legal v).minus _
  antitone_plus l := ((h.legal v).antitone_plus l).comp_monotone (h.strictMono_aff v l).monotone
  monotone_minus l := ((h.legal v).monotone_minus l).comp (h.strictMono_aff v l).monotone
  deck_slope hab := hc.on_diag hab (hc.r hab)
  deck_g hab := by
    rw [h.g_bend, h.g_bend]
    exact hc.on_diag hab (hc.y hab)
  deck_plus hab := by
    rw [h.plus_bend, h.plus_bend]
    exact hc.on_diag hab (hc.plus hab)
  deck_minus hab := by
    rw [h.minus_bend, h.minus_bend]
    exact hc.on_diag hab (hc.minus hab)

/-- Value estimate for integrating the x-rate. -/
theorem x_price (l) {s} (hs : Price (-(2 * δ)) s) : Price (-(5 * δ)) ((f v).x (l, s)) := by
  obtain ⟨u, hu, e⟩ := secant (lifts_slice h.uniform_x.lifts v l) (h.dx_slice v l) s 0
  have pu : Price (-(2 * δ)) u := (abs_or hu).elim hs.of_abs_le Price.zero.of_abs_le
  have pr := (h.r_sub v (l, u)).add pu
  rw [sub_add_cancel] at pr
  rw [h.x_zero, sub_zero, sub_zero] at e
  rw [e]
  exact ((pr.mul ((h.legal v).speeds _).dy_price).mul hs).mono (by linarith)

theorem g_price (a) (ha : Price 0 a.2) : Price (-(2 * δ)) ((f v).warp.g a) := by
  rw [← sub_add_cancel ((f v).warp.g a) a.2]
  exact (h.g_sub v a).add (ha.mono (by linarith only [h.nonneg]))

theorem leg_price (a) (ha : Price 0 a.2) : Price (-(5 * δ)) ((f v).leg a) := by
  have pa : Price (-(2 * δ)) ((f v).aff a) := by
    rw [← sub_add_cancel ((f v).aff a) a.2]
    exact (h.aff_sub v a).add (ha.mono (by linarith only [h.nonneg]))
  exact ((ha.mul (h.g_price v a ha)).mono (by linarith only [h.nonneg])).sub
    (h.x_price v a.1 pa)

/-- Calibration. First match the slope over the entire interval,
so the x-rate for its FTC step can already use this identification. -/
theorem calibrate {a R Y X} (m : (f v).Match a R Y X) :
    R a.2 = (f v).warp.slope a ∧
    Y a.2 = (f v).warp.g ((f v).warp.bend a) ∧
    X a.2 = (f v).warp.slope a * (f v).warp.g ((f v).warp.bend a) -
      (f v).leg ((f v).warp.bend a) := by
  rw [h.leg_bend, h.g_bend]
  change R a.2 = (f v).r a ∧ _ ∧ X a.2 = (f v).r a * (f v).y a - _
  rw [sub_sub_cancel]
  have hr (s) (hs : s ∈ uIcc 0 a.2) : R s = (f v).r (a.1, s) := by
    have hsub := uIcc_subset_uIcc left_mem_uIcc hs
    have e := integralZ_eq_sub (m.lifts_r.mono hsub)
      ((lifts_slice h.dr.lifts v a.1).mono (subset_univ _))
      (fun _ ht => m.r _ (hsub (uIoo_subset_uIcc_self ht)))
    rw [Fiddle.r, e, ← m.anchor, add_sub_cancel]
  refine ⟨hr _ right_mem_uIcc, ?_, ?_⟩
  · have e := integralZ_eq_sub m.lifts_y
      ((lifts_slice h.dy.lifts v a.1).mono (subset_univ _))
      (fun _ ht => m.y _ (uIoo_subset_uIcc_self ht))
    rw [Fiddle.y, e, m.y_zero, sub_zero]
  · have hd s (hs : s ∈ uIoo 0 a.2) :
        HasDifZ X s 1 ((f v).r (a.1, s) * (f v).dy (a.1, s)) := by
      have hs' := uIoo_subset_uIcc_self hs
      rw [← hr s hs']
      exact m.x s hs'
    have e := integralZ_eq_sub m.lifts_x
      ((lifts_slice h.uniform_x_rate.lifts v a.1).mono (subset_univ _)) hd
    rw [Fiddle.x, e, m.x_zero, sub_zero]

variable [ArcTheory] [Finite ρ] {w : ℝ}

theorem rich (hw : 8 * δ ≤ w) : (f v).Rich w where
  legal := h.legal_warp v
  g_price l _ hp := (h.g_price v (l, _) hp).mono (by linarith only [hw, h.nonneg])
  leg_price l _ hp := (h.leg_price v (l, _) hp).mono (by linarith only [hw, h.nonneg])
  dif_leg a := dif_slice (h.dleg_slice v a.1 a.2)
  deck_g := Deck.g
  deck_leg := Deck.leg
  dif_slope a := dif_slice (h.dr_slice v a.1 a.2)
  stretch a := by
    apply dif_slice
    have d := h.daff_slice v a.1 ((f v).r (a.1, a.2))
    rw [h.aff_r] at d
    exact d
  ratio a := by
    apply dif_slice
    have d := h.dg_slice v a.1 ((f v).r (a.1, a.2))
    rw [h.aff_r] at d
    exact d
  g := h.g_bend v
  leg := h.leg_bend v
  plus := h.plus_bend v
  minus := h.minus_bend v
  calibrate := h.calibrate v

/-- Substitute the inverse in joint-regular fields. -/
theorem via_aff {F : D → K} (hF : UniformZ δ F) (hw : 8 * δ ≤ w) :
    UniformZ w (fun z : D => F (z.1, z.2.1, (f z.1).aff z.2)) where
  lifts := hF.lifts.comp (.pair (.fst .id) (.pair (.fst (.snd .id)) h.lifts_aff))
    (mapsTo_univ ..)
  hol z := by
    refine Hol.mono ?_ (disc_anti hw)
    have hm : MapsTo (fun z' : D => (z'.1, z'.2.1, (f z'.1).aff z'.2))
        (disc (8 * δ) z) (disc δ (z.1, z.2.1, (f z.1).aff z.2)) := by
      intro z' hz
      exact tube hz (mem_disc.mpr ((h.aff_var hz).mono (by linarith only [h.nonneg])))
        (by linarith only [h.nonneg])
    exact (hF.hol _).comp (.pair (.fst .id) (.pair (.fst (.snd .id)) (h.hol_aff z))) hm

theorem uniform_g (hw : 8 * δ ≤ w) :
    UniformZ w (fun z : D => (f z.1).warp.g z.2) :=
  h.via_aff h.uniform_y hw

theorem uniform_leg (hw : 8 * δ ≤ w) :
    UniformZ w (fun z : D => (f z.1).leg z.2) := by
  have hg := h.uniform_g hw
  have hx := h.via_aff h.uniform_x hw
  exact ⟨(LiftsOn.id.snd.snd.mul hg.lifts).sub hx.lifts,
    fun z => (Hol.id.snd.snd.mul (hg.hol z)).sub (hx.hol z)⟩

/-- Price bounds on the rate ratio translate to the same price bounds
on *every* nonzero secant. This is where no slack should be spent on
the distortion. -/
theorem sec_g_pair (l y z) :
    Price 0 (((f v).warp.g (l, y) - (f v).warp.g (l, z)) / (y - z)) ∧
    Price (-cost) ((y - z) / ((f v).warp.g (l, y) - (f v).warp.g (l, z))) := by
  rw [← inv_div (a := (f v).warp.g (l, y) - _)]
  obtain rfl | hne := eq_or_ne y z
  · rw [sub_self, sub_self, div_zero, inv_zero]
    exact ⟨.zero, .zero⟩
  obtain ⟨u, _, e⟩ := secant (lifts_slice (h.uniform_g le_rfl).lifts v l) (h.dg_slice v l) y z
  rw [e, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
  have c := (h.legal v).speeds (l, (f v).aff (l, u))
  exact ⟨c.ratio, c.ratio_low.inv⟩

theorem quality_warp {c : V → Chart K}
    (hc : ∀ v, (f v).Deck (c v)) (hw : 8 * δ ≤ w) :
    Warp.Quality w cost c (fun v => (f v).warp) where
  legal v := h.legal_warp v (hc v)
  slope := ⟨h.uniform_r.lifts, fun z => (h.uniform_r.hol z).mono
    (disc_anti (by linarith only [h.nonneg, hw]))⟩
  aff := ⟨h.lifts_aff, fun z => (h.hol_aff z).mono (disc_anti hw)⟩
  g := h.uniform_g hw
  plus := h.via_aff h.plus hw
  minus := h.via_aff h.minus hw
  dif_slope z _ hp := (h.price_dif_r z hp).mono (by linarith only [h.nonneg, hw])
  dif_aff z _ hp := (h.price_dif_aff z hp).mono (by linarith only [h.nonneg, hw])
  sec_g v l y z := (h.sec_g_pair v l y z).1
  sec_g_inv v l y z := (h.sec_g_pair v l y z).2

theorem toGood (hw : 8 * δ ≤ w) : Good w cost f where
  rich v := h.rich v hw
  leg := h.uniform_leg hw
  warp hc := h.quality_warp hc hw

end Quality

/-! ## Fading the rates

The rate bounds and the ratio bounds survive mixing with 1.
For the ratio we exploit betweenness; although the ratio after
mixing need not itself be mixed with 1 in the same proportion, its
valuation window is unchanged.
-/

omit [IntegrationTheory]

private theorem prices_between {x y : K} {p q : ℝ} (hp : p ≤ 0) (hq : 0 ≤ q)
    (hx : 0 < x) (px : Price p x) (lx : Low q x) (hy : y ∈ uIcc 1 x) :
    Price p y ∧ Low q y := by
  rcases mem_uIcc.mp hy with ⟨a, b⟩ | ⟨a, b⟩
  · refine ⟨px.of_le (zero_le_one.trans a) b,
      (ExactPrice.one.low.mono hq).of_abs_le ?_⟩
    rw [abs_one]; exact a.trans (le_abs_self _)
  · refine ⟨(Price.one.mono hp).of_le (hx.le.trans a) b, lx.of_abs_le ?_⟩
    rw [abs_of_pos hx]; exact a.trans (le_abs_self _)

private theorem mix_pos {x t : K} (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 < x) :
    0 < t * x + (1 - t) :=
  add_pos_of_pos_of_nonneg (mul_pos ht hx) (sub_nonneg.mpr ht')

private theorem mix_ratio {x y t : K} (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 < x) :
    (t * y + (1 - t)) / (t * x + (1 - t)) ∈ uIcc 1 (y / x) := by
  have mx := mix_pos ht ht' hx
  rw [mem_uIcc, one_le_div₀ mx, div_le_one₀ mx, div_le_div_iff₀ mx hx, div_le_div_iff₀ hx mx]
  have hp := sub_nonneg.mpr ht'
  rcases le_total x y with h | h
  · exact .inl ⟨by gcongr, by linarith only [mul_le_mul_of_nonneg_left h hp]⟩
  · exact .inr ⟨by linarith only [mul_le_mul_of_nonneg_left h hp], by gcongr⟩

private theorem mix {y t : K} (ht : 0 < t) (ht' : t ≤ 1) :
    t * y + (1 - t) ∈ uIcc 1 y := by
  simpa only [mul_one, add_sub_cancel, div_one] using
    mix_ratio (y := y) ht ht' zero_lt_one

theorem speeds_one (hd : 0 ≤ δ) (hc : 0 ≤ cost) : Speeds δ cost 1 1 where
  dr_pos := zero_lt_one
  dy_pos := zero_lt_one
  dr_price := Price.one.mono (neg_nonpos.mpr hd)
  dy_price := Price.one.mono (neg_nonpos.mpr hd)
  dr_low := ExactPrice.one.low.mono hd
  dy_low := ExactPrice.one.low.mono hd
  ratio := by rw [div_one]; exact .one
  ratio_low := by rw [div_one]; exact ExactPrice.one.low.mono hc

theorem speeds_fade {t dr dy : K} (hd : 0 ≤ δ) (hc : 0 ≤ cost) (ht : t ∈ Icc 0 1)
    (h : t ≠ 0 → Speeds δ cost dr dy) :
    Speeds δ cost (t * dr + (1 - t)) (t * dy + (1 - t)) := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simpa only [zero_mul, sub_zero, zero_add] using speeds_one hd hc
  have s := h ht₀.ne'
  have hd' := neg_nonpos.mpr hd
  have r := prices_between hd' hd s.dr_pos s.dr_price s.dr_low (mix ht₀ ht.2)
  have y := prices_between hd' hd s.dy_pos s.dy_price s.dy_low (mix ht₀ ht.2)
  have q := prices_between le_rfl hc (div_pos s.dy_pos s.dr_pos) s.ratio s.ratio_low
    (mix_ratio ht₀ ht.2 s.dr_pos)
  exact ⟨mix_pos ht₀ ht.2 s.dr_pos, mix_pos ht₀ ht.2 s.dy_pos,
    r.1, y.1, r.2, y.2, q.1, q.2⟩

end

section
open DSL Ultra ZoomCalc

/-! ## Real rendering

Use the boundary reading for the inverse; render primitives directly
by interval integral (in the special sense allowing nonmeasurable inputs
— see `Base.Integration.Render`).
-/

noncomputable section

private def rawInt (g : Coord ℝ → ℝ) (a : Coord ℝ) : ℝ :=
  Render.intervalIntegral 0 a.2 (fun t => g (a.1, t))

private def rawR (f : Fiddle ℝ) (a : Coord ℝ) : ℝ :=
  f.anchor a.1 + rawInt f.dr a

private def rawAff (f : Fiddle ℝ) (a : Coord ℝ) : ℝ :=
  cross (fun s => rawR f (a.1, s) - a.2)

private def rawX (f : Fiddle ℝ) : Coord ℝ → ℝ :=
  rawInt (fun a => rawR f a * f.dy a)

private def rawWarp (f : Fiddle ℝ) : Warp ℝ where
  slope := rawR f
  aff := rawAff f
  g a := rawInt f.dy (a.1, rawAff f a)
  plus a := f.plus (a.1, rawAff f a)
  minus a := f.minus (a.1, rawAff f a)

private def rawRenderer : Renderer where
  warp := rawWarp
  leg f a := a.2 * (rawWarp f).g a - rawX f (a.1, rawAff f a)

end

section
variable [Zoom] [RenderIntegrationTheory]

private theorem models_int {F : Coord K → K} {g : Hy (Coord ℝ → ℝ)}
    (h : Models F g) : Models (fun a : Coord K => ∫ᶻ t in 0..a.2, F (a.1, t)) (rawInt g) := by
  intro a _ b hb
  unfold rawInt
  apply render_boxZ_k .zero hb.snd
  exact fun _ _ _ ht => h.reads_univ (hb.fst.pair ht)

variable {f : Fiddle K} {g : Hy (Fiddle ℝ)}

private theorem models_r (h : f.Renders g) : Models f.r (rawR g) :=
  fun _ _ _ ha => (h.anchor.reads_univ ha.fst).add ((models_int h.dr).reads_univ ha)

private theorem models_x (h : f.Renders g) : Models f.x (rawX g) :=
  models_int (F := fun a => f.r a * f.dy a) (g := fun a => rawR g a * g.dy a)
    (fun _ _ _ ha => ((models_r h).reads_univ ha).mul (h.dy.reads_univ ha))

private theorem renders_warp (h : f.Renders g)
    (ha : Models f.aff (rawAff g)) : f.warp.Renders (rawWarp g) where
  slope := models_r h
  aff := ha
  g := fun _ _ _ hb => (models_int h.dy).reads_univ (hb.fst.pair (ha.reads_univ hb))
  plus := fun _ _ _ hb => h.plus.reads_univ (hb.fst.pair (ha.reads_univ hb))
  minus := fun _ _ _ hb => h.minus.reads_univ (hb.fst.pair (ha.reads_univ hb))

end

variable [IntegrationTheory] [RenderIntegrationTheory]

private theorem raw_valid : rawRenderer.Valid where
  valid := by
    intro _ ρ _ δ cost f h v g m
    have ha : Models (f v).aff (rawAff g) := by
      intro a _ y hy
      exact h.reads_aff v a.1 a.2 (r := fun s => rawR g (y.1, s))
        (fun _ _ _ hs => (models_r m).reads_univ (hy.fst.pair hs)) hy.snd
    have w := renders_warp m ha
    exact ⟨w, fun _ _ _ hb => (hb.snd.mul (w.g.reads_univ hb)).sub
      ((models_x m).reads_univ (hb.fst.pair (ha.reads_univ hb)))⟩

theorem makeTheory [ArcTheory] : Theory where
  good := fun h hw => Quality.toGood h hw
  renderer := ⟨_, raw_valid⟩
  fade := speeds_fade

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Fiddle.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Fiddle
