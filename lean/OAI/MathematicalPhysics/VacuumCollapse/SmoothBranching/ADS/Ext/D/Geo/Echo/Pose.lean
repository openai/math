module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Widths through a short chord

A criterion used for both the mobility and velocity tests in annular
geometry (cf. ADS dann). Short chords have depth and angle scales.
In addition, the markers may have a much shorter taper scale at depth zero.

We specify:

* when a width is plausible for a mobility test;
* a velocity pose: an analytic trajectory of observation points, for
  which we also specify a price on the change of axial angle.

These are error criteria; they don't assert that any chord is actually
near the observation. One can thus apply them to many chords at once,
and with varying chord lengths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide

variable [Zoom]

/-- Extra taper-width requirement. `c` is the cost of the taper.
It's enough to pay a little more than the price of `x` itself as long
as the poses are also paying the base depth cost. -/
def TaperWidth (c ζ : ℝ) (x : K) (r : ℝ) : Prop :=
  c + ζ ≤ r ∨ Low (r - ζ) x

/-- Plausible widths for mobility.
`ℓ` is the cost of chord length, `2ℓ` of chord depth.
`c` is the taper cost; it can e.g. be `2ℓ`, when the extra
taper requirement is automatic. `ζ` is overhead.
Only x,Y widths of `p` matter. -/
structure Plausible (ℓ c ζ : ℝ) (p : Stool) : Prop where
  depth : 2 * ℓ + ζ ≤ p.r
  angle : ℓ + ζ ≤ p.s
  taper : TaperWidth c ζ p.x p.r

/-- Actual longitude (as opposed to Z in pocket units). -/
def az (a : Ann K) (u : K4) : K := u 1 * a.pocketUnit / 3

/-- Velocity pose. Also pays price `ω` for actual longitude;
often this will just be obtained by paying price ζ for change of Z.
The positions are in pocket coordinates. -/
structure Pose (a : Ann K) (ℓ c ζ ω : ℝ) (u : K → K4) : Prop where
  arc : Arc u
  band : Set.MapsTo u delta a.pocketBand
  width : ∃ p, Plausible ℓ c ζ p ∧ Set.MapsTo u delta p.rows
  angle : ∀ t ∈ delta, High ω (az a (u t) - az a (u 0))

/-- Admitting a velocity pose. Here `x` is Cartesian. -/
def Sees (a : Ann K) (ℓ c ζ ω : ℝ) (x : K → K4) : Prop :=
  ∃ u, Pose a ℓ c ζ ω u ∧ Set.EqOn x (a.pocketChart ∘ u) delta

variable {a : Ann K} {ℓ c ζ ω L C Z W r s : ℝ}

namespace TaperWidth
variable {x y : K}

theorem mono (h : TaperWidth C Z x r)
    (hc : c ≤ C) (hz : ζ ≤ Z) (hr : r ≤ s) : TaperWidth c ζ x s := by
  rcases h with h | h
  · exact .inl ((add_le_add hc hz).trans (h.trans hr))
  · exact .inr (h.mono (sub_le_sub hr hz))

theorem of_near (h : TaperWidth c ζ x r) (hy : High (r - ζ) (y - x)) :
    TaperWidth c ζ y r := by
  refine h.imp_right fun hx => ?_
  simpa using hx.add hy

theorem of_mem (h : TaperWidth c ζ x r) (hz : 0 ≤ ζ) (hy : y ∈ disc r x) :
    TaperWidth c ζ y r :=
  h.of_near ((mem_disc.mp hy).mono (sub_le_self _ hz))

theorem cap (h : TaperWidth c ζ x r) (hs : c + ζ ≤ s) :
    TaperWidth c ζ x (min r s) := by
  rcases le_total r s with l | l
  · rwa [min_eq_left l]
  · rw [min_eq_right l]
    exact .inl hs

/-- Transfer when child cost is the lesser of parent cost and
jump price plus overhead. In the narrow-taper case we use positivity
and the price and sign of the depth jump near depth zero. -/
theorem child (h : TaperWidth c ζ x r) {d j : ℝ}
    (hr : d + ζ ≤ r) (hj : d ≤ j)
    (gap : d < c → High d y → 0 ≤ x ∧ x ≤ y ∧ Low j (y - x)) :
    TaperWidth c ζ y (min r (j + ζ)) := by
  have hmin := le_min hr (add_le_add_left hj ζ)
  rcases le_or_gt c d with hc|hc
  · exact .inl ((add_le_add_left hc ζ).trans hmin)
  by_cases hy : Low d y
  · exact .inr (hy.mono (le_sub_iff_add_le.mpr hmin))
  obtain ⟨x0,xy,hjump⟩ := gap hc (not_low_iff.mp hy)
  have ya := abs_of_nonneg (le_trans x0 xy)
  rcases le_total r (j + ζ) with hrj|hrj
  · rw [min_eq_left hrj]
    exact h.imp_right fun hx => hx.of_abs_le (by rwa [abs_of_nonneg x0, ya])
  · right
    rw [min_eq_right hrj, add_sub_cancel_right]
    apply hjump.of_abs_le
    rw [abs_of_nonneg (sub_nonneg.mpr xy), ya]
    exact sub_le_self _ x0

end TaperWidth

variable {p q : Stool} {v : K4}

namespace Plausible

theorem of_normal (hc : c ≤ 2 * ℓ) (hr : 2 * ℓ + ζ ≤ p.r) (hs : ℓ + ζ ≤ p.s) :
    Plausible ℓ c ζ p :=
  ⟨hr, hs, .inl ((add_le_add_left hc _).trans hr)⟩

theorem rates (h : Plausible ℓ c ζ p) (hz : 0 ≤ ζ) (hl : ζ < ℓ) : Rates p ζ ℓ :=
  ⟨hz, hl, h.depth, h.angle⟩

theorem mono (h : Plausible L C Z p) (hl : ℓ ≤ L) (hc : c ≤ C) (hz : ζ ≤ Z) :
    Plausible ℓ c ζ p :=
  ⟨le_trans (by gcongr) h.depth, le_trans (by gcongr) h.angle, h.taper.mono hc hz le_rfl⟩

theorem sub (h : Plausible ℓ c ζ p) (hz : 0 ≤ ζ) (hv : q.center ∈ p.rows)
    (hr : p.r ≤ q.r) (hs : p.s ≤ q.s) : Plausible ℓ c ζ q :=
  ⟨h.depth.trans hr, h.angle.trans hs, (h.taper.of_mem hz hv.1).mono le_rfl le_rfl hr⟩

theorem cap (h : Plausible ℓ c ζ p)
    (hr : 2 * ℓ + ζ ≤ r) (hc : c + ζ ≤ r) (hs : ℓ + ζ ≤ s) :
    Plausible ℓ c ζ (p.dress (min p.r r) (min p.s s)) :=
  ⟨le_min h.depth hr, le_min h.angle hs, h.taper.cap hc⟩

theorem taper_at (h : Plausible ℓ c ζ p) (hz : 0 ≤ ζ) (hv : v ∈ p.rows) :
    TaperWidth c ζ (v 2) p.r :=
  h.taper.of_mem hz hv.1

end Plausible

variable {u : K → K4}

namespace Pose

theorem constant (hv : v ∈ a.pocketBand) : Pose a ℓ c ζ ω (fun _ => v) := by
  let p : Stool := ⟨v 2, v 3, 0, max (2*ℓ + ζ) (c + ζ), ℓ + ζ⟩
  have hp : Plausible ℓ c ζ p :=
    ⟨le_max_left .., le_rfl, .inl (le_max_right ..)⟩
  have hr : v ∈ p.rows := by simp [p, Stool.rows]
  exact ⟨Arc.const _, fun _ _ => hv, ⟨p, hp, fun _ _ => hr⟩, by simp⟩

theorem mono (h : Pose a L C Z W u)
    (hl : ℓ ≤ L) (hc : c ≤ C) (hz : ζ ≤ Z) (hw : ω ≤ W) : Pose a ℓ c ζ ω u where
  arc := h.arc
  band := h.band
  width := by
    obtain ⟨p, hp, hr⟩ := h.width
    exact ⟨p, hp.mono hl hc hz, hr⟩
  angle t ht := (h.angle t ht).mono hw

theorem sees (h : Pose a ℓ c ζ ω u) : Sees a ℓ c ζ ω (a.pocketChart ∘ u) :=
  ⟨_, h, fun _ _ => rfl⟩

end Pose

theorem Sees.mono {x : K → K4} (h : Sees a L C Z W x)
    (hl : ℓ ≤ L) (hc : c ≤ C) (hz : ζ ≤ Z) (hw : ω ≤ W) : Sees a ℓ c ζ ω x := by
  obtain ⟨u, p, e⟩ := h
  exact ⟨_, p.mono hl hc hz hw, e⟩

/-- Sufficient longitude cost, typically already paid by a pose test. -/
theorem high_az {w d : ℝ} (ha : a.Regular w) {v' : K4} (h : High d (v' 1 - v 1))
    (hd : ω + 2*w ≤ d) : High ω (az a v' - az a v) := by
  have hu : Price (-w + -w) a.pocketUnit := by
    rw [Spine.pocketUnit, div_eq_mul_inv]
    exact ha.len.val.mul ha.a.inv
  have h3 : Low 0 (3 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  unfold az
  rw [← sub_div, ← sub_mul]
  exact ((h.mul_price hu).div h3).mono (by linarith)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo
