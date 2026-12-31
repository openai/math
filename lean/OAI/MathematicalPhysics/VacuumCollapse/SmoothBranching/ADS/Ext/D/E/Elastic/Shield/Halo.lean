module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Shield.Shield
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Halo: angular mask

A cutoff in pocket angle, realized as a liftable Cartesian function
invariant under time and axial rotations. Use in axial slots (ADS
`dann`; compare F.D8 for Loom). It need only work through the shutter;
we descend a periodic function then cut off before the chart boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Shield

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide Place
open scoped Classical

variable [Zoom]

section
variable (a : Ann K)

private def period : K := a.a * (2*K.pi)

private theorem turn_orbit {t : K} (ht : Turn t) (y : K) :
    orbit (period a) (y+a.a*t) = orbit (period a) y := by
  rw [show a.a * t = period a * (t/(2*K.pi)) by
    rw [period, mul_assoc, mul_div_cancel₀ _ (mul_pos (by norm_num) K.pi_pos).ne']]
  exact orbit.period ht

private def mark (X : KV 4) : KC :=
  orbit (period a) (a.a * (Classical.epsilon fun q => q ∈ a.band ∧ a.chart q = X) 3)

private def weight (X : KV 4) : K :=
  min 1 (max 0 (2 - |a.pitch X - a.p₀| * a.near⁻¹))

private def haloMark (X : KV 4) : KC := (weight a X : KC) * mark a X

variable {a} {w : ℝ} (h : a.Regular w)
include h

private theorem mark_chart {q} (hq : q ∈ a.band) :
    mark a (a.chart q) = orbit (period a) (a.a * q 3) := by
  let k := Classical.epsilon fun v => v ∈ a.band ∧ a.chart v = a.chart q
  have hk : k ∈ a.band ∧ a.chart k = a.chart q :=
    Classical.epsilon_spec (show ∃ v ∈ a.band, a.chart v = a.chart q from ⟨q, hq, rfl⟩)
  have ht : Turn (k 3 - q 3) := ((h.chart_eq hk.1 hq).mp hk.2).2.2.2
  change orbit (period a) (a.a * k 3) = _
  simpa only [← mul_add, add_sub_cancel] using turn_orbit a ht (a.a * q 3)

private theorem weight_tube {X} (nz : weight a X ≠ 0) :
    |a.pitch X - a.p₀| < 2*a.near := by
  by_contra! ge
  apply nz
  rw [weight, max_eq_left, min_eq_right (by norm_num)]
  rwa [← div_eq_mul_inv, sub_nonpos, le_div_iff₀ h.near.pos]

private theorem room : 2*a.near < a.wide := by
  linarith only [h.near_small, h.near.pos]

private theorem haloMark_lifts [Geo.Locate] : Lifts (haloMark a) := by
  have tube : LiftsOn (mark a) a.tube := by
    apply h.toRegular.liftsOn_tube
    exact ((orbit.lifts _).comp ((LiftsOn.const a.a).mul (LiftsOn.id.apply 3))
      (Set.mapsTo_univ ..)).congr (fun _ hq => (mark_chart h hq).symm)
  have g := (h.pitch_lifts.sub (.const a.p₀)).abs
  have s : Lifts (weight a) :=
    (LiftsOn.const _).min ((LiftsOn.const _).max ((LiftsOn.const _).sub (g.mul (.const _))))
  refine LiftsOn.glue₂ (.lt g (.const a.wide)) (.lt (.const (2*a.near)) g) ?_ ?_ ?_
  · exact fun _ _ => or_iff_not_imp_left.mpr (fun h' => (room h).trans_le (not_lt.mp h'))
  · exact ((s.mono (Set.subset_univ _)).ofK).mul (tube.mono (fun _ h => h.2))
  · refine (LiftsOn.const 0).congr fun _ hx => ?_
    rw [haloMark, not_ne_iff.mp (mt (weight_tube h) hx.2.not_gt)]
    simp

private theorem haloMark_move (X t z) :
    haloMark a (AxK.shiftT t (AxK.rot z X)) = haloMark a X := by
  have e : weight a (AxK.shiftT t (AxK.rot z X)) = weight a X := by
    simp only [weight, h.pitch_time, h.pitch_rot]
  rw [haloMark, e, haloMark]
  by_cases nil : weight a X = 0
  · simp [nil]
  obtain ⟨q, hq, rfl⟩ := h.onto (show X ∈ a.tube from (weight_tube h nil).trans (room h))
  have hm : slide t z q ∈ a.band := by
    change a.Wide (q 2 + 0)
    rwa [add_zero]
  rw [← h.chart_slide hq, mark_chart h hq, mark_chart h hm,
      show slide t z q 3 = q 3 from add_zero _]

private theorem haloMark_pocket {p : KV 4} (hp : |p 2| ≤ a.a*a.quiet/2) :
    haloMark a (a.pocketChart p) = orbit (period a) (p 3) := by
  have hb : a.pocket p ∈ a.band := Door.band h hp
  have hn : |a.pitch (a.pocketChart p) - a.p₀| < a.near :=
    h.quiet_near (Door.quiet h (show |a.level (a.pocketChart p)| ≤ _ by
      rwa [Door.level_chart h hb]))
  have wt : weight a (a.pocketChart p) = 1 := by
    apply min_eq_left
    apply le_max_of_le_right
    rw [← div_eq_mul_inv, le_sub_comm, div_le_iff₀ h.near.pos]
    linarith only [hn]
  rw [haloMark, wt, Ann.pocketChart, Function.comp_apply, mark_chart h hb,
      show a.a * a.pocket p 3 = p 3 from mul_div_cancel₀ _ h.a.pos.ne']
  simp

omit h in
private theorem lowPos {w : ℝ} {x : K} (hx : Pos w x) : Low w x := by
  simpa using hx.inv.inv (inv_ne_zero hx.pos.ne')

private theorem period_low : Low w (period a) := by
  have lo : Low 0 (2*K.pi) := by
    simpa only [K.pi, map_mul, map_ofNat] using
      (ExactPrice.real (show 2*Real.pi ≠ 0 by positivity)).low
  simpa [period] using (lowPos h.a).mul lo

private theorem room_low : Low (w+w) (a.a*a.quiet/2) := by
  rw [div_eq_mul_inv, ← one_div]
  have lo : Low 0 ((1:K)/2) := by
    simpa only [map_div₀, map_one, map_ofNat] using
      (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low
  simpa only [add_zero] using ((lowPos h.a).mul (lowPos h.quiet)).mul lo

end

variable [Request] [Design] [Forecast]

/-- Angular cutoff centered at `y`, at price `r` beyond the δ price. -/
@[no_expose] def halo (b : Book) (r : ℝ) (y : K) (X : KV 4) : K :=
  stroke (b.d+r) (haloMark b.ann X - orbit (period b.ann) y)

namespace halo

theorem range (b : Book) (r : ℝ) (y : K) (X : KV 4) : halo b r y X ∈ Set.Icc (0:K) 1 :=
  stroke.range ..

variable {b : Book} (h : b.ann.Regular b.w)
include h

theorem lifts [Geo.Locate] (r : ℝ) : Lifts (Function.uncurry (halo b r)) :=
  (stroke.lifts _).comp
    (((haloMark_lifts h).comp LiftsOn.id.snd (Set.mapsTo_univ ..)).sub
      ((orbit.lifts _).comp LiftsOn.id.fst (Set.mapsTo_univ ..))) (Set.mapsTo_univ ..)

theorem move (r y X t z) : halo b r y (AxK.shiftT t (AxK.rot z X)) = halo b r y X := by
  rw [halo, haloMark_move h, halo]

variable (d : b.w < b.d) {r : ℝ} {y : K} {p : KV 4}
include d

private theorem chart (hp : b.Shutter p) :
    halo b r y (b.ann.pocketChart p) =
      stroke (b.d+r) (orbit (period b.ann) (p 3) - orbit (period b.ann) y) := by
  rw [halo, haloMark_pocket h]
  have gt := hp.depth.high (show b.w+b.w < _ by linarith only [d])
  have pos := mul_pos h.a.pos h.quiet.pos
  simpa only [abs_of_pos (half_pos pos)] using (gt.abs_lt (room_low h)).le

theorem support (hp : b.Shutter p) (nz : halo b r y (b.ann.pocketChart p) ≠ 0) :
    ∃ τ, Turn τ ∧ Price (b.d+r) (p 3 - (y+b.ann.a*τ)) := by
  rw [chart h d hp] at nz
  obtain ⟨t, ht, hp⟩ := orbit.locate (period_low h).ne_zero (stroke.support nz)
  refine ⟨2*K.pi*t, ?_, ?_⟩
  · rwa [Turn, mul_div_cancel_left₀ _ (mul_pos (by norm_num) K.pi_pos).ne']
  · rw [← mul_assoc b.ann.a]; exact hp

theorem one (hp : b.Shutter p) {τ} (ht : Turn τ)
    (near : High (b.d+r) (p 3 - (y+b.ann.a*τ))) :
    halo b r y (b.ann.pocketChart p) = 1 := by
  rw [chart h d hp, ← turn_orbit _ ht y]
  exact stroke.one (orbit.high near)

theorem arc [ElemTheory] (hr : 0 ≤ r) {p : K → KV 4}
    (pa : Arc p) (pd : ∀ t ∈ delta, b.Shutter (p t))
    (mv : ∀ t ∈ delta, High (b.d+r) (p t 3 - p 0 3)) (y) :
    Arc (fun t => halo b r y (b.ann.pocketChart (p t))) := by
  have orb := orbit.arc (period_low h) (pa.apply 3) (fun t ht =>
    (mv t ht).price.mono (d.le.trans (le_add_of_nonneg_right hr)))
  refine Arc.congr ?_ (fun t ht => (chart h d (pd t ht)).symm)
  exact stroke.arc (orb.sub (.const _)) (fun t ht => by
    simpa only [sub_sub_sub_cancel_right] using orbit.high (c := period b.ann) (mv t ht))

theorem cmp (hp : b.Shutter p) {q} (hq : b.Shutter q)
    (mv : High (b.d+r) (p 3 - q 3)) (y) :
    halo b r y (b.ann.pocketChart p) ≤ 4 * halo b r y (b.ann.pocketChart q) := by
  rw [chart h d hp, chart h d hq]
  apply stroke.cmp
  rw [sub_sub_sub_cancel_right]
  exact orbit.high mv

end halo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Shield
