module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze.Whorl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Prices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Near the aperture, on the lens

* Spacing and clearance
* Preparing the alignment

Here the geometry is still seen directly in the incident coordinates.
See ADS `roptic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve ZoomCalc.KGrow

/-!
## High-end freshness and clearance

Tracking the moving spacing through the gap. Across the aperture,
analyze the sign and depth through a neighborhood of a position on
the legacy lens, using the fall estimates and the two profiles from
`Whorl`. This gives `fresh` and `clear` for `Vista`; there remains work
on arc wages when the spacing calls for aligning the apertures.
-/

/-!
### Prices through the gap transition
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed
variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable {a : Wave} {b : Vane} (h : Watch a b)
attribute [local instance] beacon
namespace Watch
include h

abbrev gapFee (a : Wave) := Calendar.feeOf a.p.cutgap

open Ext.Stage G.Stage Desk Calendar

theorem cut_price : Stamp (gapFee a) a.p.cutgap := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  unfold gapFee
  rw [hp]; exact stamp_gap

theorem cut_bounds : 1.7*a.mw ≤ gapFee a ∧ gapFee a ≤ 2.2*a.mw := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  unfold gapFee Wave.mw
  rw [hp, mul_comm 1.7, mul_comm 2.2]; exact gapFee_bounds

theorem minor (n : a.y.age.val ≤ 18) : (s 274 : ℝ) ≤ a.y.fee.wide := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  have ey := yr_age hi
  rw [← hy] at ey
  rw [hy]
  change _ ≤ Calendar.wide i
  rw [fee_wide_mild hl hi.next (by omega)]
  have := si_le 274 (274+yr i) (by decide) (by omega) (by omega)
  simpa only [Int.cast_add, Int.cast_ofNat] using this

theorem at_mass (n : a.y.age.val = 19) : a.y.fee.wide = s 800 := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  have ey := yr_age hi
  rw [← hy] at ey
  rw [hy]
  exact fee_wide_mass hl hi.next (by omega)

theorem hot (n : 19 ≤ a.y.age.val) : a.mw ≤ a.y.fee.wide := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  have ey := yr_age hi
  rw [← hy] at ey
  unfold Wave.mw
  rw [hp, hy]
  exact (wide_hot hl hi.next (by omega)).1

theorem at_gap (n : a.y.age.val = 20) : a.y.fee.wide = gapFee a + s 294 := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  have ey := yr_age hi
  rw [← hy] at ey
  unfold gapFee
  rw [hp, hy]
  exact fee_wide_gap hl hi.next (by omega)

theorem next_gap (n : a.y.age.val = 19) : a.z.fee.wide = gapFee a + s 294 := by
  have m := h.valid.next.age
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  have ey := yr_age hi
  rw [← hy] at ey
  have ez := yr_age hi.next
  rw [← hz] at ez
  unfold gapFee
  rw [hp,hz]
  exact fee_wide_gap hl hi.next.next (by omega)

theorem next_mild (n : a.y.age.val ≤ 18) : a.z.fee.wide ≤ s 800 := by
  have m := h.valid.next.age
  rcases show a.z.age.val ≤ 18 ∨ a.z.age.val = 19 by omega with k|k
  · price [h.valid.pattern'.wide_mild k]
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.valid.fits
  have ez := yr_age hi.next
  rw [← hz] at ez
  rw [hz]
  exact (fee_wide_mass hl hi.next.next (by omega)).le

theorem after_gap (n : 20 ≤ a.y.age.val) : gapFee a < a.y.fee.wide := by
  by_cases early : a.short
  · unfold Wave.short at early
    price [h.at_gap (by omega)]
  · price [h.valid.wide_long early, h.cut_bounds, h.dw]

theorem before_gap (n : a.y.age.val ≤ 19) : a.y.fee.wide < gapFee a := by
  have := h.valid.short (by unfold Wave.short; omega)
  rcases show a.y.age.val ≤ 18 ∨ a.y.age.val = 19 by omega with k|k
  · price [h.valid.pattern.wide_mild k, this, h.cut_bounds]
  price [h.at_mass k, this, h.cut_bounds]

theorem dw_early (n : a.y.age.val ≤ 20) : a.p.dw = 1 := h.valid.short n

theorem coat : a.p.dw*s 273.5 < a.y.fee.wide := by
  rcases le_or_gt a.y.age.val 18 with n|n
  · price [h.dw_early (by omega),h.minor n]
  price [h.hot n,h.valid.ladder]

theorem δ_tiny : a.δ < a.d 273.5 := h.valid.δ.lt (h.valid.dp _) h.coat

theorem hot_tiny (n : 19 ≤ a.y.age.val) : a.δ < a.p.pow (0.99*s 800) :=
  h.valid.δ.lt (h.valid.pow _) (by price [h.hot n,h.valid.ladder])

theorem δ_pos : 0 < a.δ := h.valid.δ.pos

omit h [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem narrow {r : ℝ} {x : K} (hx : Stamp r x) : Stamp r (1e-12*x) := by
  have e : Stamp 0 (1e-12 : K) := .of_exact (by kgrow []) (by norm_num)
  simpa only [zero_add] using e.mul hx

theorem cut_tiny (n : a.y.age.val ≤ 19) : a.p.cutgap < 1e-12*a.δ :=
  h.cut_price.lt (narrow h.valid.δ) (h.before_gap n)

theorem after_tiny (n : 20 ≤ a.y.age.val) : a.δ < 1e-12*a.p.cutgap :=
  h.valid.δ.lt (narrow h.cut_price) (h.after_gap n)

theorem δ_lt {r : ℝ} {x : K} (hx : High r x) (hr : a.y.fee.wide ≤ r) :
    |x| < 1e-12*a.δ := by
  have e := narrow h.valid.δ
  exact (hx.mono hr).abs_lt e.low |>.trans_eq (abs_of_pos e.pos)

end Watch
end

/-!
### Exposure estimates
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed
variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def knot (a : Wave) (v : K) (u : TS K) : X :=
  vec4 (u.1 - a.shift v) (a.p.lens.x u 0) u.c (a.p.lens.x u 2)

open Classical in
def side (u : TS K) : Bool := decide (0 < u.2.2 2)

/-- The part of the toric photon sphere to expose, and a fat perturbation. -/
structure Crest (a : Wave) (u : TS K) (v w : K) (z : X) : Prop where
  tube : u ∈ a.p.tube
  foot : u.foot = u
  unit : u.I = 1 ∨ 0.2401 ≤ u.c
  c : u.c ∈ Icc 0.239 1.1
  high : a.D u.c ≤ 53.2 * a.δ
  fat : High a.y.x (w-v) ∧ High a.y.x (z-a.sky v u)

variable {a : Wave} {b : Vane} (h : Watch a b)
attribute [local instance] beacon
namespace Watch

variable {u : TS K} {v w : K} {z : X}
include h

theorem phase (v) : Vane.phase a.y v = a.p.slow * a.shift v := by
  unfold Wave.shift Vane.phase
  split
  · rw [mul_div_cancel₀ _ h.valid.slow.ne_zero]
  · rw [mul_zero]

theorem mark_knot (v u) :
    markPt a v (knot a v u) = vec4 (a.p.slow*u.1) (a.p.lens.x u 0) u.c (a.p.lens.x u 2) := by
  unfold markPt
  rw [h.phase]
  congr 1
  exact show _ + a.p.slow * (u.1-a.shift v) = _ by ring

theorem radius (ht : u ∈ a.p.tube) (hu : u.foot = u) : |a.p.R u-u.c| ≤ a.d 290 := by
  have k := h.optic.worthy.radial u ht
  have hr : u.2.1 1 = 3 := by rw [← hu]; rfl
  rw [hr] at k
  unfold Port.R
  rw [div_sub' h.valid.ps.ne_zero, abs_div, abs_of_pos h.valid.ps.pos,
    div_le_iff₀' h.valid.ps.pos]
  wax h [k]

section
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]

theorem screen_knot (ht : u ∈ a.p.tube) (hu : u.foot = u) (hi : u.I = 1)
    (hc : |u.c - 0.24| ≤ 0.0005) (hy : |a.p.lens.x u 2| ≤ 0.0005) (v) :
    screen a (side u) v (knot a v u) = a.sky v u := by
  obtain ⟨j,m⟩ := h.project ⟨ht,hu,by wax h [hc]⟩ hi hc hy
  have : side u = j := by
    have e := m.up
    cases j <;> simp [mark,side] at e ⊢
    · exact e.le
    · exact e
  rw [this,screen,h.mark_knot,← m.radius]; rfl

end

omit [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] h in
theorem bound_lat (ht : u ∈ a.p.tube) : |u.2.1 2| ≤ 1.5 := by
  obtain ⟨hi,hc,hy,_⟩ := ht
  have hp : |u.2.1 2| < K.pi/2 := by ksolve [hy, TS.pi_bounds]
  have hh : |u.2.2 0 / K.cos (u.2.1 2)| ≤ u.I := by
    rw [← sq_le_sq₀ (abs_nonneg _) u.I_nonneg,sq_abs,u.I_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [abs_div, abs_of_pos (TS.lat_cos_pos hp), div_le_iff₀' (TS.lat_cos_pos hp)] at hh
  have : u.c ≤ K.cos (u.2.1 2) := by
    rw [TS.c, div_le_iff₀ (show 0 < u.I by ksolve [hi.1])]
    exact (neg_le_abs _).trans hh
  ksolve [hc,this,TS.lat_cos hp, TS.pi_bounds]

variable [GenericTheory]

theorem close_x (ht : u ∈ a.p.tube) (i) : |a.p.lens.x u i - u.2.1 i| ≤ a.d 370 :=
  xyz (h.optic.worthy.close u ht) i

omit [GenericTheory] in
theorem crest_tiny (e : Crest a u v w z) (i) : |z i - a.sky v u i| < a.d 780 :=
  h.lt _ (e.fat.2.apply i) (by price [h.valid.ladder])

theorem crest_top (e : Crest a u v w z) : b.Top z := by
  wax h [h.crest_tiny e 2,h.crest_tiny e 3,e.c,e.high,h.δ_tiny,h.valid.peak,
    h.radius e.tube e.foot,h.close_x e.tube 2,bound_lat e.tube]

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]

theorem rough (hz : b.Collar z) (w) :
    |b.x w z - (0.24-z 2) + kap*(z 3)^2| ≤ 0.001*(z 3)^2 + a.d 285 := by
  wax h [hz,h.drop hz w,h.gap_small (flat (markPt a w z))] with groove

theorem crest_rough (e : Crest a u v w z) (hz : b.Collar z) (p : 0 < b.q w z) :
    u.I = 1 ∧ lipRoom a 0.01 (knot a v u) ∧ lipRoom a 0.01 (a.sky v u) := by
  have bx : 0 < b.x w z := by wax h [p,h.bias_bounds w z] with Vane.q
  have near : |z 2-0.24| ≤ 100*a.d 273.5 ∧ (z 3)^2 ≤ 1000*a.d 273.5 := by
    wax h [e.high,h.δ_tiny,h.valid.peak,h.radius e.tube e.foot,h.crest_tiny e 2,h.rough hz w,bx]
  have y : |z 3| ≤ a.d 272 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (h.valid.dp _).pos.le,sq_abs]
    wax h [near]
  have c : |u.c-0.24| ≤ a.d 273 := by
    wax h [near,h.radius e.tube e.foot,h.crest_tiny e 2]
  refine ⟨e.unit.resolve_right (by wax h [c]),?_⟩
  wax h [near,c,y,h.crest_tiny e 2,h.crest_tiny e 3] with knot

theorem x_price (hz : b.Collar z) (w) : Price 0 (b.x w z) := by
  apply Price.of_mon
  rw [mon_zero]; wax h [h.rough hz w,hz]

theorem x_cauchy {x : X} {r : ℝ} (hx : lipRoom a 1.5 x)
    (hr : net a ≤ r) (s : High r (w-v)) (d : High r (z-x)) :
    High (r-net a) (b.x w z - b.x v x) := by
  have air {y} (hy : y ∈ disc (net a) (v,x)) : Air a b v y.1 x y.2 :=
    h.toAir (High.fst hy) (High.snd hy)
  have hol : Hol (fun y => b.x y.1 y.2) (disc (net a) (v,x)) :=
    fun _ ag m => h.arc_bx (by wax h [hx]) ag.fst ag.snd fun _ ht => air (m ht)
  have e : High r ((w,z)-(v,x)) := s.pair d
  rw [← zero_add r]
  refine hol.high_sub_disc ?_ (e.mono hr) mem_disc_self e
  exact fun y hy => h.x_price (h.collar.mpr (h.bend hx (air hy) (by wax h))) y.1

theorem crest_x (e : Crest a u v w z) (hx : lipRoom a 1.5 (a.sky v u)) :
    High a.z.fee.wide (b.x w z - b.x v (a.sky v u)) :=
  (h.x_cauchy hx (by price [h.valid.ladder]) e.fat.1 e.fat.2).mono (by price [h.valid.ladder])

variable [FilterTheory] [AxK.Theory] {x : X}

theorem plumb (i v) (hx : lipRoom a 0.1 x) :
    depth a b i v x ≤ depth a b i v (flat x) - 0.14*(x 3)^2 +
      (bif i then 0 else 1e-9*a.p.cutgap) := by
  rcases le_or_gt (pitch a) (|x 3|) with far|near
  · have fee : 5*(a.p.m*|x 3|) ≤ 0.01*(x 3)^2 := by wax h [far]
    have e := h.fall i v (x:=x) (by wax h [hx])
    cases i <;> simp only [cond] <;> wax h [e,fee]
  have neck : Neck a x := by wax h [hx,near]
  rw [h.shape i v neck]
  have drop : 0.17*(x 3)^2 ≤ kap*(x 3*factor a b i v x)^2 := by
    wax h [h.factor_close i v neck]
  cases i
  · have s := h.level_slope false v (x:=flat x) (by wax h [hx]) rfl
    simp only [cond]
    let S := difZ (depth a b false v) (flat x) eY
    rcases le_total (|x 3|) (a.p.pow (0.8*ADS.s 800)) with q|q
    · have t : x 3*S ≤ 1e-10*a.p.cutgap := by wax h [s,q]
      wax h [t,drop]
    · have t : x 3*S ≤ 0.01*(x 3)^2 := by wax h [s,q]
      wax h [t,drop]
  · rw [h.flat_level v (by wax h [hx]) rfl]
    simp only [cond]; wax h [drop]

theorem plumb_cost (i v) (hx : lipRoom a 0.1 x) :
    depth a b i v x ≤ a.D (x 2) + 2.01*a.p.cutgap - 0.14*(x 3)^2 := by
  have e := h.plumb i v hx
  have f := h.level_cost i v (x:=flat x) (by wax h [hx]) rfl
  cases i <;> simp only [cond] at e <;> wax h [e,f]

theorem plumb_true (v) (hx : lipRoom a 0.1 x) :
    depth a b true v x ≤ a.D (x 2) - 0.14*(x 3)^2 := by
  have e := h.plumb true v hx
  simp only [cond] at e
  wax h [e,h.level v (x:=flat x) (by wax h [hx]) rfl]

theorem plumb_flame (v) (hx : lipRoom a 0.1 x)
    (low : flame a.p (markPt a v x) ≤ 0.9*a.d 351) :
    depth a b false v x ≤ a.D (x 2) - 0.00008*a.p.cutgap := by
  have e := h.plumb false v hx
  simp only [cond] at e
  wax h [e,(h.back_level v (x:=flat x) (by wax h [hx]) rfl).2 low]

omit [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [AxK.Theory] in
theorem flare (hz : b.Collar z) (hy : |z 3| ≤ a.d 500) (p : |w-v| ≤ a.d 500)
    (t : |z 0-x 0| ≤ a.d 500) (r : |z 1-x 1| ≤ a.d 500) :
    |flame a.p (stampPt a b w z) - flame a.p (markPt a v x)| ≤ a.d 490 := by
  have ph : |Vane.phase a.y w - Vane.phase a.y v| ≤ a.d 500 := by
    unfold Vane.phase; split
    · exact p
    · wax h
  have e : |a.p.slow*b.launch w z 0 - a.p.slow*x 0| ≤ a.d 499 := by
    rw [← mul_sub]
    wax h [t,h.small hz w,hy]
  have c (i : Fin 4) (k) :=
    K.abs_cos_sub_cos_le (stampPt a b w z i - k) (markPt a v x i - k)
  have q : |stampPt a b w z 0 - markPt a v x 0| ≤ a.d 495 := by wax h [e,ph] with stampPt
  have l : |stampPt a b w z 1 - markPt a v x 1| ≤ a.d 495 := by wax h [r,h.small hz w,hy] with stampPt
  have f (i) (k) (h' : |stampPt a b w z i - markPt a v x i| ≤ a.d 495) :
      |K.cos (stampPt a b w z i - k) - K.cos (markPt a v x i - k)| ≤ a.d 495 :=
    (c i k).trans (by simpa using h')
  unfold flame
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_left]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_sub_comm _ _).le.trans (f _ _ q))
    (f _ _ l)).trans (by wax h))

variable (e : Crest a u v w z) (hz : b.Collar z) (p : 0 < b.q w z)
include e hz p

omit [FilterTheory] [AxK.Theory] in
theorem meets :
    lipRoom a 0.1 (knot a v u) ∧
    b.x w z ≤ depth a b (side u) v (knot a v u) + 1e-12*a.δ := by
  obtain ⟨uni,km,sky⟩ := h.crest_rough e hz p
  refine ⟨by wax h [km],?_⟩
  rw [depth,h.screen_knot e.tube e.foot uni (by wax h [km] with knot)
    (by wax h [km] with knot)]
  have x := h.crest_x e (by wax h [sky])
  wax h [h.δ_lt x (by price [h.valid.ladder])]

theorem meets_true (late : 20 ≤ a.y.age.val) : side u = true := by
  obtain ⟨km,k⟩ := h.meets e hz p
  by_contra! neg
  have side' : side u = false := Bool.eq_false_iff.mpr neg
  rw [side'] at k
  have coarse := h.plumb_cost false v km
  have both : b.a w z < 10*a.p.cutgap ∧ |knot a v u 3| ≤ a.d 501 := by
    have t : b.a w z < 10*a.p.cutgap ∧ (knot a v u 3)^2 ≤ 100*a.p.cutgap := by
      wax h [p,h.bias_bounds w z,k,coarse,e.high,h.after_tiny late] with knot,Vane.q
    refine ⟨t.1, ?_⟩
    rw [← sq_le_sq₀ (abs_nonneg _) (h.valid.dp _).pos.le,sq_abs]
    wax h [t]
  have f := both.1
  rw [h.a_eq] at f
  have launch : flame a.p (stampPt a b w z) ≤ 2*a.d 352 := h.bias_flame f
  have low : flame a.p (markPt a v (knot a v u)) ≤ 0.9*a.d 351 := by
    have r := h.flare (v:=v) (w:=w) (x:=knot a v u) hz
      (by wax h [h.crest_tiny e 3,both.2] with knot)
      (h.lt _ e.fat.1 (by price [h.valid.ladder])).le
      (by wax h [h.crest_tiny e 0] with knot)
      (by wax h [h.crest_tiny e 1] with knot)
    rw [abs_sub_comm] at r
    exact (sub_le_iff_le_add.mp (le_trans (le_abs_self _) r)).trans
      ((add_le_add le_rfl launch).trans (by wax h))
  wax h [p,h.bias_bounds w z,k,h.plumb_flame v km low,e.high,h.after_tiny late] with knot,Vane.q

theorem bound_meet :
    b.x w z ≤ a.D u.c + 1e-9*a.δ - 0.14*(a.p.lens.x u 2)^2 := by
  obtain ⟨km,k⟩ := h.meets e hz p
  rcases le_or_gt a.y.age.val 19 with n|n
  · wax h [k,h.plumb_cost (side u) v km,h.cut_tiny n] with knot
  rw [h.meets_true e hz p n] at k
  wax h [k,h.plumb_true v km,h.δ_pos] with knot

theorem meets_focus :
    (a.p.lens.x u 2)^2 ≤ 400*a.δ ∧ b.a w z ≤ 53.3*a.δ := by
  wax h [p,h.bound_meet e hz p,h.bias_bounds w z,e.high,h.δ_pos] with Vane.q

omit hz p

theorem crest_needed (r) (r0 : 0 ≤ r) (d : a.D u.c + 1e-9*a.δ ≤ r*a.δ) :
    b.Needed r w z := by
  refine ⟨h.crest_top e, fun hz => ?_⟩
  rw [h.launches.now]
  rcases lt_or_ge 0 (b.q w z) with p|p
  · wax h [d,h.bound_meet e hz p,h.bias_bounds w z] with Vane.q
  exact p.trans (mul_nonneg r0 h.δ_pos.le)

theorem crest_fresh :
    b.Needed 53.6 w z ∧
    (a.D u.c ≤ 0.005*a.δ → b.Needed 0.01 w z) ∧
    (a.D u.c ≤ -(0.0001*a.δ) → b.Needed 0 w z) :=
  ⟨h.crest_needed e _ (by wax h) (by wax h [e.high,h.δ_pos]),
   fun d => h.crest_needed e _ (by wax h) (by wax h [d,h.δ_pos]),
   fun d => h.crest_needed e _ (by wax h) (by wax h [d,h.δ_pos])⟩

end Watch
end

/-!
### Freshness through a neighborhood
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed
variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def pylon (u : TS K) (d : NK) : TS K :=
  TS.of u.1 (u.2.1 0) (3+d.1) (u.2.1 2) (u.2.2 0) d.2 (u.2.2 2)

variable {a : Wave} {b : Vane} (h : Watch a b)
attribute [local instance] beacon
namespace Watch

section
variable {u : TS K} {d : NK}
include h

theorem pylon_in (ht : u ∈ a.p.tube) (hd : High (net a) d) :
    pylon u d ∈ a.p.tube := by
  obtain ⟨hi,hc,hy,_⟩ := ht
  have f := h.lt (s 760) hd.fst le_rfl
  have p := h.lt (s 760) hd.snd le_rfl
  refine ⟨hi,hc,hy,?_,?_⟩
  · change |3+d.1-3| ≤ _
    wax h [f]
  · change |d.2| ≤ _*u.I
    wax h [p,hi]

omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] h in
theorem pylon_zero (u) : pylon u 0 = u.foot := by
  unfold pylon; dsimp only [Prod.fst_zero]; rw [add_zero]
  rfl

theorem foot_in (ht : u ∈ a.p.tube) : u.foot ∈ a.p.tube :=
  pylon_zero u ▸ h.pylon_in ht .zero

theorem net_base (ht : u ∈ a.p.tube) :
    Hol a.p.lens.base (disc (net a) u) := by
  have cost : a.p.fee u.c ≤ net a := by
    unfold Port.fee Port.w Harbor.width
    split <;> price [h.dw]
  intro x ax near
  refine (h.optic.worthy.hol _ ht (ax.pair (.const (0,0))) fun _ ht' =>
      ⟨High.mono (near ht') cost,mem_disc_self,mem_disc_self⟩).congr ?_
  intro t _
  have e : vec3 (0:K) 0 0 = 0 := by funext i; fin_cases i <;> rfl
  simp [Lens.send,e]

theorem net_pylon (ht : u ∈ a.p.tube) :
    Hol (fun d => a.p.lens.base (pylon u d)) (disc (net a) 0) := by
  intro z az near
  apply h.net_base (h.foot_in ht) (g:=fun t => pylon u (z t))
  · unfold pylon TS.of
    exact (Arc.const _).pair ((arc_pi_iff.mpr (TS.three (.const _)
        ((Arc.const _).add az.fst) (.const _))).pair
      (arc_pi_iff.mpr (TS.three (.const _) az.snd (.const _))))
  intro t t'
  have k : High (net a) (z t) := by simpa using show High _ (z t - 0) from near t'
  refine high_prod_iff.mpr ⟨high_same u.1, high_prod_iff.mpr
    ⟨high_pi_iff.mpr (TS.three (high_same _) ?_ (high_same _)),
     high_pi_iff.mpr (TS.three (high_same _) ?_ (high_same _))⟩⟩
  · change High _ (3+(z t).1-3)
    simpa using k.fst
  · change High _ ((z t).2-0)
    simpa using k.snd

variable [ArcTheory] [GenericTheory]

theorem foot_x (ht : u ∈ a.p.tube)
    (hu : High (a.w 1) (u.2.1 1-3,u.2.2 1)) (i) :
    High (a.w 1 - net a) (a.p.lens.x u i - a.p.lens.x u.foot i) := by
  let d : NK := (u.2.1 1-3,u.2.2 1)
  let f (z) := a.p.lens.x (pylon u z) i - u.foot.2.1 i
  have hol : Hol f (disc (net a) 0) :=
    ((h.net_pylon ht).snd.fst.apply i).sub (.const _)
  have bound : ∀ z ∈ disc (net a) 0, Price 0 (f z) := by
    intro z hz
    have k : High (net a) z := by simpa using show High _ (z-0) from hz
    have t := h.close_x (h.pylon_in ht k) i
    have r := h.lt (s 760) k.fst le_rfl
    apply Price.of_mon
    rw [mon_zero]
    unfold f
    have e : ∀ j, |(pylon u z).2.1 j - u.foot.2.1 j| ≤ a.d 760 := by
      apply TS.three
      · change |u.2.1 0-u.2.1 0| ≤ _
        wax h
      · change |3+z.1-3| ≤ _
        wax h [r]
      · change |u.2.1 2-u.2.1 2| ≤ _
        wax h
    wax h [e i,t]
  have k : High (a.w 1) (d-0) := by rw [sub_zero]; exact hu
  have t := hol.high_sub_disc bound (k.mono (by price [h.valid.ladder])) mem_disc_self k
  have e : pylon u d = u :=
    TS.same rfl rfl (show 3+(_-3) = _ by ring) rfl rfl rfl rfl
  unfold f at t
  simpa only [pylon_zero,e,sub_sub_sub_cancel_right,zero_add] using t

theorem sky_foot (v) (ht : u ∈ a.p.tube) (hu : High (a.w 1) (u.2.1 1-3,u.2.2 1)) :
    High a.y.x (a.sky v u - a.sky v u.foot) := by
  apply high_pi_iff.mpr
  intro i
  fin_cases i
  · exact high_same (u.1-_)
  · exact (h.foot_x ht hu 0).mono (by price [h.valid.ladder])
  · change High _ (a.p.R u - a.p.R u.foot)
    rw [Port.R,Port.R, ← sub_div, sub_sub_sub_cancel_right]
    exact ((h.foot_x ht hu 1).div h.valid.ps.low).mono (by price [h.valid.ladder])
  · exact (h.foot_x ht hu 2).mono (by price [h.valid.ladder])

variable [FilterTheory] [IntegrationTheory] [ElemTheory] [TransferTheory] [AxK.Theory]

theorem fresh (v : K) (u : TS K) :
    u ∈ a.p.tube → u.c ∈ Icc 0.239 1.1 →
    High (a.w 1) (u.2.1 1 - 3,u.2.2 1) →
    (u.I = 1 ∨ 0.2401 ≤ u.c) →
    a.D u.c ≤ 53.2 * a.δ →
    b.Needed 53.6 v (a.sky v u) ∧
    (a.D u.c ≤ 0.005 * a.δ → b.Needed 0.01 v (a.sky v u)) ∧
    (a.D u.c ≤ -(0.0001 * a.δ) → b.Needed 0 v (a.sky v u)) :=
  fun ht hc hu hi hd => h.crest_fresh (u:=u.foot)
    ⟨h.foot_in ht,u.foot_foot,hi,hc,hd,high_same v,h.sky_foot v ht hu⟩

end
end Watch
end

/-!
### Clearance for new hits
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed
variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable {a : Wave} {b : Vane} (h : Watch a b)
attribute [local instance] beacon

namespace Watch
include h

variable {x y z : X} {u : TS K}

theorem slide_loose {r : K} (hx : x 3 = 0) (hy : y 3 = 0)
    (t : |y 0 - x 0| ≤ 21*r) (p : |y 1-x 1| ≤ 21*r) (d : |y 2-x 2| ≤ 21*r) :
    |groove a y - groove a x| ≤ 100*r := by
  have c := h.slide hx hy
  have n : 0 ≤ r := by wax h [t]
  have s : _ ≤ _ := c.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add t p) (by wax h))
    (mul_le_mul_of_nonneg_left d (by wax h)))
  wax h [s,d,n]

theorem loose (v) {r : K} (hx : b.Collar x) (hy : b.Collar y)
    (px : |x 3| ≤ r) (py : |y 3| ≤ r)
    (d : ∀ i, |y i - x i| ≤ r) :
    |b.x v y - b.x v x| ≤ 100*r := by
  have e0 : |paper a v (b.launch v y) 0 - paper a v (b.launch v x) 0| ≤ 21*r := by
    unfold paper markPt
    change |_+_-(_+_)| ≤ _
    rw [add_sub_add_left_eq_sub,← mul_sub]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by wax h)).trans
      (by wax h [px,py,(h.small hx v).1,(h.small hy v).1,d 0])
  rw [h.x_eq,h.x_eq]
  apply h.slide_loose rfl rfl e0
  · wax h [px,py,(h.small hx v).2.1,(h.small hy v).2.1,d 1]
  · wax h [px,py,(h.small hx v).2.2,(h.small hy v).2.2,d 2]

theorem plus_near (v) (hx : lipRoom a 0.1 x) :
    |depth a b true v x - a.D (x 2)| ≤ 10*|x 3| := by
  have f := h.fall true v (x:=x) (by wax h [hx])
  rw [h.level v (x:=flat x) (by wax h [hx]) rfl] at f
  have q : (x 3)^2 ≤ |x 3| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_left (abs_nonneg _) (by wax h [hx])
  have t : a.p.m*|x 3| ≤ |x 3| := mul_le_of_le_one_left (abs_nonneg _) (by wax h)
  wax h [q,t,f]

theorem plus_spray (v)
    (ht : u ∈ a.p.tube) (hi : u.I = 1) (hu : u.foot = u)
    (pos : 0 < u.2.2 2)
    (hx : lipRoom a 0.1 (knot a v u))
    (hz : b.Collar z)
    (p : |a.p.lens.x u 2| ≤ 1e-9*a.D u.c)
    (d : ∀ i, |z i - a.sky v u i| ≤ 1e-9*a.D u.c) :
    0.99999*a.D u.c ≤ b.x v z := by
  have eq := h.screen_knot ht hu hi
    (by wax h [hx] with knot) (by wax h [hx] with knot) v
  rw [show side u = true by simp [side,pos]] at eq
  have f := h.plus_near v hx
  rw [depth,eq] at f
  have col : b.Collar (a.sky v u) := eq ▸ h.in_view true v (by wax h [hx])
  have est := h.loose v (r:=2e-9*a.D u.c) col hz
    (by wax h [p]) (by wax h [p,d 3]) (fun i => (d i).trans (by wax h [p]))
  wax h [p,est,f] with knot

theorem clear_hit (v : K) (u : TS K) (z : KV 4) :
    u ∈ a.p.tube → u.I = 1 → u.foot = u →
    0.093 ≤ u.c → 51.99 * a.δ ≤ a.D u.c →
    size (z - a.sky v u) ≤ a.D u.c * a.d 610 →
    |a.p.lens.x u 2| ≤ (a.y.X ^ 2)⁻¹ → 0 < u.2.2 2 →
    (|a.D u.c| ≤ 3 * a.d 273 → 20 ≤ a.y.age.val →
      2 - K.cos (a.p.slow*u.1 - a.p.patch.1) - K.cos (a.p.lens.x u 0 - a.p.patch.2) ≤ a.d 353) →
    b.Awash v z := by
  intro ht hi hu hc lo d y pos favorable
  have w : 0 < a.D u.c ∧ a.D u.c ≤ 1 := by wax h [hc,lo,h.δ_pos,h.valid.peak]
  have f i : |z i - a.sky v u i| ≤ a.D u.c * a.d 610 := (component _ i).trans d
  have near i : |z i - a.sky v u i| ≤ a.d 610 :=
    (f i).trans (mul_le_of_le_one_left (by wax h) w.2)
  rw [← inv_pow] at y
  have y1 := y.trans ((h.valid.X.pow 2).lt (h.valid.dp 780) (by price [h.valid.ladder])).le
  have y2 := y.trans ((h.valid.X.pow 2).lt (narrow h.valid.δ) (by price [h.valid.ladder])).le
  have r := h.radius ht hu
  have zy : |z 3| ≤ a.d 500 := by wax h [near 3,y1]
  have zr : |z 2-u.c| ≤ a.d 289 := by wax h [near 2,r]
  refine ⟨by wax h [hc,zr], by wax h [zr,w,h.valid.peak], by wax h [zy], ?_⟩
  intro top
  have du : |a.D u.c| ≤ 3*a.d 273 := by wax h [top,zr,w,h.valid.peak]
  have hu' : |u.c-0.24| ≤ 4*a.d 273 := by wax h [du,h.valid.peak]
  have hz : b.Collar z := by wax h [hu',zr,zy]
  have hx := h.plus_spray v ht hi hu pos (by wax h [hu',y1] with knot) hz
    (by wax h [lo,y2,h.δ_pos]) (fun i => (f i).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by wax h) w.1.le))
  have ha : b.a v z ≤ 0.001*a.δ := by
    rcases le_or_gt a.y.age.val 19 with n|n
    · wax h [h.cut_tiny n,h.bias_bounds v z]
    have fl : flame a.p (markPt a v (knot a v u)) ≤ a.d 353 := by
      rw [h.mark_knot]
      exact favorable du n
    have shift := h.flare (v:=v) (w:=v) (x:=knot a v u) hz zy (by wax h)
      ((near 0).trans (by wax h)) ((near 1).trans (by wax h))
    have e : b.a v z = 0 := (h.a_eq v z).trans (h.bias_off
      ((sub_le_iff_le_add.mp (le_trans (le_abs_self _) shift)).trans
        ((add_le_add le_rfl fl).trans (by wax h))))
    wax h [e,h.δ_pos]
  rw [h.launches.now]
  wax h [ha,hx,lo,h.δ_pos] with Vane.q

end Watch
end

/-!
## Rectangular wages and live latitude

For the aperture solver probes in `Vista`.

* Moving on credit.
* Physical projection of the moving cylinder; claims on a fattened prism.
* Comparing the live latitude to the reference ("ice").
* Velocities and sign near a crossing.
-/

-- Optional typeclass shortcuts

section
namespace Rapid
open ZoomCalc ZoomCalc.Cart Harbor Ultra G

variable [Zoom]

open Lean in
local macro "deck" " [" ts:term,+ "]" : command => do
  let cmds ← ts.getElems.mapM fun t =>
    `(@[reducible] scoped instance (priority := 1300) : $t := by infer_instance)
  return ⟨mkNullNode (cmds.map (·.raw))⟩

local macro "cache_deck " t:term:max : command =>
  `(deck [AddCommGroup $t, AddCommMonoid $t, AddGroup $t,
      Zero $t, Add $t, Sub $t, Neg $t, Module K $t, SMul K $t,
      Arcs $t, Prices $t, Cart $t])

cache_deck (Label K)
cache_deck (Cylinder K)
cache_deck (TS K)
cache_deck (Rolls K)

end Rapid
end

open scoped Rapid

/-!
### Rectangles for the grazing move
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

variable [Zoom]

/-- A movement with credit. If we can carry the whole arc along,
the resulting movement is good for that much extra as well. -/
def Ride {A} [Arcs A] (r : ℝ) (s : Set A) (x y : A) : Prop :=
  ∃ z : K → A, Arc z ∧ MapsTo z delta s ∧ z 0 = x ∧
    ∃ t ∈ delta, High r t ∧ z t = y

namespace Ride
variable {A B} [Arcs A] [Arcs B] {r p : ℝ} {s : Set A} {t : Set B}
variable {x y : A} (h : Ride r s x y) {f : A → B}

include h

theorem left : x ∈ s :=
  let ⟨_,_,m,e,_⟩ := h; e ▸ m zero_mem_delta

theorem right : y ∈ s :=
  let ⟨_,_,m,_,_,t,_,e⟩ := h; e ▸ m t

theorem map (g : Hol f s) (m : MapsTo f s t) :
    Ride r t (f x) (f y) := by
  obtain ⟨z,a,n,rfl,t,h,k,rfl⟩ := h
  exact ⟨_,g a n,m.comp n,rfl,t,h,k,rfl⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B] [ArcTheory]

theorem high (g : Hol f s) (b : ∀ z ∈ s, Price p (f z)) :
    High (p+r) (f y - f x) := by
  obtain ⟨z,a,n,rfl,t,h,⟨q,hq,k⟩,rfl⟩ := h
  have d := (g a n).price_sub (fun _ ht => b _ (n ht)) h zero_mem_delta
    (by rw [sub_zero]; exact k)
  exact d.high (by gcongr)

theorem diff (g : Hol f s) (b : ∀ z ∈ s, Price p (f z - f x)) :
    High (p+r) (f y - f x) := by
  have e := h.high (g.sub (.const (f x))) b
  simpa only [sub_self,sub_zero] using e

end Ride

/-- A scale just above r. -/
def Ticket (r : ℝ) (f : ℝ → Prop) := ∀ᶠ q in (nhdsWithin r (Ioi r)), f q

namespace Ticket

variable {r : ℝ} {p s : ℝ → Prop}

omit [Zoom] in
theorem and (h : Ticket r p) (g : Ticket r s) : Ticket r (fun q => p q ∧ s q) :=
  Eventually.and h g

theorem scale {B} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {p : ℝ} {x : B} (h : High (p+r) x) :
    Ticket r (fun q => ∀ t ∈ delta, High p (t • mon (-q) • x)) := by
  obtain ⟨w,hw,g⟩ := h
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show r < w-p by linarith))] with q (hq : q < w-p)
  intro t ht
  exact ((mem_delta.mp ht).price.smul ((Price.mon _).smul g)).high (by linarith)

theorem ride {A} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {s : Set A} {x y : A} (g : 0 ≤ r) (k : Ticket r p)
    (m : ∀ q, p q → ∀ t ∈ delta, x + t • mon (-q) • (y-x) ∈ s) : Ride r s x y := by
  obtain ⟨q,hp,hq⟩ := (Eventually.and k (eventually_mem_nhdsWithin)).exists
  have t := (Price.mon q).high (show r < q from hq)
  refine ⟨_,Arc.line _ _,fun _ => m q hp _, by rw [zero_smul,add_zero],
    mon q,mem_delta.mpr (t.mono g),t,?_⟩
  rw [mon_neg,smul_inv_smul₀ (mon_pos q).ne',add_sub_cancel]

end Ticket

attribute [local irreducible] HasDifZ High Low

structure Pitch (m j t : ℝ) (x y : Label K) : Prop where
  c : High m (y.c-x.c)
  v : High m (y.v-x.v)
  θ : High m (y.θ-x.θ)
  ψ : High j (y.ψ-x.ψ)
  t' : High t (y.t-x.t)

namespace Pitch

variable {m j t : ℝ} {x y z : Label K}

theorem refl : Pitch m j t x x :=
  ⟨high_same _,high_same _,high_same _,high_same _,high_same _⟩

theorem symm (e : Pitch m j t x y) : Pitch m j t y x :=
  ⟨flip e.c,flip e.v,flip e.θ,flip e.ψ,flip e.t'⟩

theorem trans (e : Pitch m j t x y) (f : Pitch m j t y z) : Pitch m j t x z :=
  ⟨follow e.c f.c,follow e.v f.v,follow e.θ f.θ,follow e.ψ f.ψ,follow e.t' f.t'⟩

theorem mono {b c d} (e : Pitch m j t x y)
    (w : b ≤ m ∧ c ≤ j ∧ d ≤ t) : Pitch b c d x y :=
  ⟨e.c.mono w.1,e.v.mono w.1,e.θ.mono w.1,e.ψ.mono w.2.1,e.t'.mono w.2.2⟩

theorem of_high {r} (h : High r (y-x)) (w : m ≤ r ∧ j ≤ r ∧ t ≤ r) :
    Pitch m j t x y :=
  Pitch.mono ⟨h.fst,h.snd.fst,h.snd.snd.fst.fst,h.snd.snd.fst.snd,h.snd.snd.snd⟩ w

theorem ticket {r} (e : Pitch (m+r) (j+r) (t+r) x y) :
    Ticket r (fun q => ∀ s ∈ delta, Pitch m j t x (x + s • mon (-q) • (y-x))) := by
  filter_upwards [Ticket.scale e.c, Ticket.scale e.v, Ticket.scale e.θ,
    Ticket.scale e.ψ, Ticket.scale e.t'] with q c v θ ψ t
  intro s hs
  have k : ∀ {x y : K} {r}, High r y → High r (x+y-x) := by simp
  exact ⟨k (c s hs),k (v s hs),k (θ s hs),k (ψ s hs),k (t s hs)⟩

theorem ride {r} (e : Pitch (m+r) (j+r) (t+r) x y)
    (hr : 0 ≤ r) : Ride r {z | Pitch m j t x z} x y :=
  Ticket.ride hr e.ticket fun _ h => h
theorem along (e : Pitch m j t x y) : Ride 0 {z | Pitch m j t x z} x y :=
  Pitch.ride (by simpa only [add_zero]) le_rfl

theorem boosted [ArcTheory] {r} (h : Ride r {z | Pitch m j t x z} x y) :
    Pitch (m+r) (j+r) (t+r) x y :=
  ⟨h.diff Hol.id.fst (fun _ e => e.c.price), h.diff Hol.id.snd.fst (fun _ e => e.v.price),
   h.diff Hol.id.snd.snd.fst.fst (fun _ e => e.θ.price),
   h.diff Hol.id.snd.snd.fst.snd (fun _ e => e.ψ.price),
   h.diff Hol.id.snd.snd.snd (fun _ e => e.t'.price)⟩

end Pitch

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def soil (a : Wave) : ℝ :=
  if 19 ≤ a.y.age.val then 0.2*a.mw else a.p.dw*s 772

abbrev breeze (a : Wave) := a.p.dw*s 376
abbrev stride (a : Wave) := breeze a - a.mw
abbrev Step (a : Wave) := Pitch (soil a) (breeze a) (stride a)
abbrev rowboat (a : Wave) (x : Label K) := {y | Step a x y}

abbrev boost (a : Wave) := a.j - breeze a
abbrev Slipstream (a : Wave) := Pitch (a.w 40) a.j a.crystalTime

def seas (a : Wave) : Set K :=
  {c | ∃ x, |x - 0.24| ≤ a.d 272 ∧ High (net a) (c-x)}

abbrev wet (a : Wave) := slab (seas a)

variable {a : Wave} {b : Vane} (h : Watch a b)

attribute [local instance] beacon
namespace Watch
include h
variable {x y : Label K}

omit [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] h in
theorem soil_hot (n : 19 ≤ a.y.age.val) : soil a = 0.2*a.mw :=
  ite_eq_left n

theorem soils :
    a.p.dw*s 772 ≤ soil a ∧ soil a ≤ 0.2*a.mw ∧ soil a * c 200 < a.y.x := by
  unfold soil
  split
  · rename_i n
    price [h.hot n,h.valid.ladder]
  price [h.valid.ladder]

theorem speeds :
    a.p.dw*s 379 < a.j ∧ a.j * c 200 < a.y.x ∧
    (s 260 : ℝ) / s 800 * a.y.fee.wide < boost a := by
  unfold boost Wave.j
  split
  · rename_i n
    rcases lt_or_eq_of_le n with n'|n'
    · price [h.dw_early n,h.valid.ladder,h.before_gap (by omega),h.cut_bounds]
    price [h.dw_early n,h.valid.ladder,h.at_gap n',h.cut_bounds]
  · rename_i n
    price [h.valid.ladder,h.valid.wide_long n]

theorem min_wc :
    net a ≤ soil a ∧ stride a ≤ breeze a ∧ breeze a ≤ soil a := by
  price [h.dw,h.soils]

theorem boost_pos : 0 < boost a := by
  price [h.speeds,h.dw]

theorem gridHigh (e : Slipstream a x y) :
    Ride (boost a) (rowboat a x) x y :=
  Pitch.ride (e.mono (by price [h.speeds.2.1,h.soils.2.2,h.soils.1,h.dw])) h.boost_pos.le

theorem heads (hx : x ∈ wet a) :
    |x.c-0.24| ≤ 2*a.d 272 := by
  obtain ⟨c,t,g⟩ := hx
  wax h [t,h.lt (s 760) g le_rfl]

theorem head_core (hx : x ∈ wet a) :
    x.c ∈ Icc 0.239 0.241 := by wax h [h.heads hx]

theorem wet_step (hx : x ∈ wet a) (e : Step a x y) :
    y ∈ wet a :=
  let ⟨c,t,g⟩ := hx; ⟨c,t,follow g (e.c.mono h.min_wc.1)⟩

theorem ridge_wet (hx : x ∈ slab a.ridge) : x ∈ wet a :=
  ⟨_,by wax h [h.valid.ridge_D hx,h.δ_tiny,h.valid.peak],high_same x.c⟩

theorem toStep (g : High (soil a) (y-x)) : Step a x y :=
  .of_high g (by price [h.min_wc])

theorem rowboat_wide (x) : WideZ (rowboat a x) :=
  ⟨_, fun _ hy _ hz => Pitch.trans hy (h.toStep hz)⟩

theorem wet_wide : WideZ (wet a) := ⟨_, fun _ hx _ hz => h.wet_step hx (h.toStep hz)⟩

end Watch
end

open ZoomCalc in attribute [local irreducible] HasDifZ High Low

/-!
### Cylinder projections and movements
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

section

variable [Zoom]

def plain (x : Label K) : Label K := (x.c, 0, (x.θ,0), 0)
def cool (z : Cylinder K) : Cylinder K := (plain z.1, z.2)
def keel (z : Cylinder K) : TS K := track (cool z,1)

end

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def laden (a : Wave) := {z : Cylinder K | z.1 ∈ wet a ∧ High (soil a) z.2}

def Floats (a : Wave) (z w : Cylinder K) :=
  Step a z.1 w.1 ∧ High (soil a) (w.2-z.2)

abbrev raft (a : Wave) (z : Cylinder K) := {w | Floats a z w}

namespace Floats

omit [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable {a : Wave} {z w y : Cylinder K}

theorem refl : Floats a z z := ⟨.refl, by rw [sub_self]; exact .zero⟩

theorem symm (e : Floats a z w) : Floats a w z :=
  ⟨e.1.symm,by rw [← neg_sub]; exact e.2.neg⟩

theorem trans (e : Floats a z w) (f : Floats a w y) : Floats a z y :=
  ⟨e.1.trans f.1, by rw [← sub_add_sub_cancel y.2 w.2]; exact f.2.add e.2⟩

end Floats

section
variable (a : Wave)

abbrev car (z : Cylinder K) : Rolls K :=
  ((z.1.atT (a.clock z.1), z.2), 1)

def hull (z : Cylinder K) : TS K := a.p.lens.base (a.train z)
def heel (z : Cylinder K) : TS K := a.p.lens.base (keel z)
def prow (z : Cylinder K) : X := a.sky z.1.v (a.train z)
def cargo (z : Cylinder K) : KV 3 := (hull a z).2.2
def lat (z : Cylinder K) := prow a z 3
def still (z : Cylinder K) := (heel a z).2.1 2
/-- Variation beyond the longitude shift. -/
def tailwind (z : Cylinder K) : TS K :=
  hull a z - heel a z - (0,vec3 z.1.ψ 0 0,0)
end

variable {a : Wave} {b : Vane} (h : Watch a b)
attribute [local instance] beacon
namespace Watch

variable {z w : Cylinder K}
include h

theorem raft_disc {z} : disc (soil a) z ⊆ raft a z :=
  fun _ hz => ⟨h.toStep (High.fst hz), High.snd hz⟩

theorem raft_ok (hz : z ∈ laden a) : raft a z ⊆ laden a :=
  fun w hw => ⟨h.wet_step hz.1 hw.1,by
    rw [← sub_add_cancel w.2 z.2]
    exact hw.2.add hz.2⟩

variable [GenericTheory]

theorem normal (hz : z ∈ laden a) : size z.2 ≤ a.d 760 := by
  exact (le_abs_self _).trans (h.lt _ (high_size.mpr hz.2) h.min_wc.1).le

theorem car_ok (hz : z ∈ laden a) : car a z ∈ Track.belt :=
  ⟨show z.1.c ∈ _ by wax h [h.head_core hz.1],(h.normal hz).trans (by wax h),
    show (1:K) ∈ _ by wax h⟩

omit h [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] [GenericTheory] in
theorem laden_cool (hz : z ∈ laden a) : cool z ∈ laden a := ⟨hz.1,hz.2⟩

theorem cool_ok (hz : z ∈ laden a) : (cool z,1) ∈ Track.belt := h.car_ok hz

variable [TrackTheory]

theorem train_I (hz : z ∈ laden a) : (a.train z).I = 1 :=
  TrackTheory.laws.I _ (h.car_ok hz)
theorem train_c (hz : z ∈ laden a) : (a.train z).c = z.1.c :=
  TrackTheory.laws.c _ (h.car_ok hz)

theorem train_in (hz : z ∈ laden a) : a.train z ∈ a.p.tube := by
  unfold Port.tube
  simp only [mem_ofPred_eq,h.train_I hz,h.train_c hz]
  refine ⟨by wax h, by wax h [h.head_core hz.1], ?_, ?_, ?_⟩
  · exact (TrackTheory.laws.image (h.car_ok hz)).2.1.trans (by wax h)
  · change |3+z.2.1-3| ≤ _
    wax h [h.lt _ hz.2.fst h.min_wc.1]
  · change |1*z.2.2| ≤ _
    wax h [h.lt _ hz.2.snd h.min_wc.1]

omit [AlmanacTables] [Morn] [Shed] [Legacy] h [GenericTheory] [TrackTheory] in
theorem keel_train (a : Wave) (z) : keel z = a.train (cool z) := by
  unfold keel Wave.train Wave.clock
  rw [show (cool z).1.v = 0 from rfl, Wave.shift_zero,add_zero]

theorem keel_in (hz : z ∈ laden a) : keel z ∈ a.p.tube := by
  rw [keel_train a]
  exact h.train_in (laden_cool hz)

omit [AlmanacTables] [Morn] [Shed] [Legacy] h [GenericTheory] in
theorem train_keel (z : Cylinder K) :
    a.train z = Lens.send (keel z) (a.clock z.1) z.1.ψ := by
  have e := TrackTheory.laws.deck (plain z.1) (z.1.atT (a.clock z.1)) z.2 1 rfl (by
    change IntK ((z.1.θ-z.1.θ)/_)
    rw [sub_self,zero_div]; exact .zero)
  change a.train z = Lens.send (keel z) (a.clock z.1 - 0) (z.1.ψ-0-(z.1.θ-z.1.θ)) at e
  simpa only [sub_self,sub_zero] using e

theorem wind_size (hz : z ∈ laden a) :
    size (tailwind a z) ≤ a.p.pow (1.9*s 800) := by
  have e := h.optic.variation _ (h.keel_in hz) (a.clock z.1) z.1.ψ
  unfold Lens.shift at e
  rw [sub_sub_sub_comm] at e
  unfold tailwind hull heel
  rw [train_keel]
  generalize keel z = q at *
  obtain ⟨_,_,_⟩ := q
  simpa only [Lens.send,Prod.mk_sub_mk,add_sub_cancel_left,sub_self] using e

theorem wind_price (hz : z ∈ laden a) : Price (1.9*a.mw) (tailwind a z) := by
  rw [show (1.9*a.mw) = a.p.dw * (1.9*s 800) by price []]
  exact price_size.mp ((h.valid.pow _).price.of_le (size_nonneg _) (h.wind_size hz))

theorem wind_lat (hz : z ∈ laden a) :
    |lat a z - still a z| ≤ a.p.pow (1.9*s 800) := by
  have t : |lat a z - still a z - 0| ≤ _ := xyz (h.wind_size hz) 2
  rwa [sub_zero] at t

omit h [GenericTheory] [TrackTheory] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem cool_step (g : Floats a z w) : High (soil a) (cool w - cool z) :=
  (g.1.c.pair ((high_same 0).pair ((g.1.θ.pair (high_same 0)).pair (high_same 0)))).pair g.2

theorem keel_high {p} (hz : z ∈ laden a) (hw : w ∈ laden a) (g : High p (cool w-cool z)) :
    High p (keel w - keel z) := by
  have d : High p ((cool w,(1:K))-(cool z,1)) := g.pair (high_same 1)
  have u := (show Price 0 (1e10:K) by kgrow []).mul_high (high_size.mpr d)
  rw [zero_add] at u
  refine high_size.mp (u.of_abs_le ?_)
  rw [abs_of_nonneg (size_nonneg _)]
  exact (TrackTheory.laws.lip _ _ (h.cool_ok hw) (h.cool_ok hz)).trans (le_abs_self _)

theorem keel_step (hz : z ∈ laden a) (g : Floats a z w) :
    High (soil a) (keel w - keel z) :=
  h.keel_high hz (h.raft_ok hz g) (cool_step g)

omit h [GenericTheory] [TrackTheory] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
  [Block] [Request] [Design] [Forecast] in
theorem arc_cool {z : K → Cylinder K} (g : Arc z) : Arc (fun t => cool (z t)) :=
  (g.fst.fst.pair ((Arc.const _).pair
    ((g.fst.snd.snd.fst.fst.pair (.const _)).pair (.const _)))).pair g.snd

theorem hol_keel (hz : z ∈ laden a) : Hol keel (raft a z) :=
  fun _ g m => TrackTheory.laws.hol _ (h.cool_ok hz)
    ((arc_cool g).pair (.const _)) fun _ ht =>
      ((cool_step (m ht)).mono (by price [h.soils,h.dw])).pair (high_same 1)

theorem hol_heel (hz : z ∈ laden a) : Hol (heel a) (raft a z) :=
  fun _ g m => h.net_base (h.keel_in hz) (h.hol_keel hz g m) fun _ ht =>
    (h.keel_step hz (m ht)).mono h.min_wc.1

omit [GenericTheory] [TrackTheory] in
theorem clock_high (g : Floats a z w) :
    High (breeze a) (a.p.slow * (a.clock w.1 - a.clock z.1)) := by
  unfold Wave.clock
  rw [add_sub_add_comm,mul_add]
  apply High.add
  · exact (h.valid.slow.price.mul_high g.1.t').mono (by price [])
  · unfold Wave.shift
    split
    · rw [← sub_div,mul_div_cancel₀ _ h.valid.slow.ne_zero]
      exact g.1.v.mono h.min_wc.2.2
    · rw [sub_self,mul_zero]; exact .zero

omit h [GenericTheory] [TrackTheory] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem arc_clock {x : K → Label K} (g : Arc x) :
    Arc (fun t => a.clock (x t)) := by
  refine g.snd.snd.snd.add ?_
  unfold Wave.shift
  split
  · simp only [div_eq_mul_inv]
    exact g.snd.fst.mul (.const _)
  · exact .const _

omit [GenericTheory] in
theorem change_send (z w) :
    Lens.send (keel w - keel z + a.train z)
      ((a.p.slow * (a.clock w.1 - a.clock z.1))/a.p.slow)
      (w.1.ψ-z.1.ψ) = a.train w := by
  rw [train_keel,train_keel,mul_div_cancel_left₀ _ h.valid.slow.ne_zero]
  refine TS.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> wax h with Lens.send

theorem hol_hull (hz : z ∈ laden a) : Hol (hull a) (raft a z) := by
  intro x g m
  refine (h.optic.worthy.hol _ (h.train_in hz)
    ((((h.hol_keel hz g m).sub (.const (keel z))).add (.const (a.train z))).pair
      ((g.fst.snd.snd.fst.snd.sub (.const z.1.ψ)).pair
       ((Arc.const a.p.slow).mul ((arc_clock (a:=a) g.fst).sub (.const (a.clock z.1)))))) ?_).congr
       fun t _ => congrArg a.p.lens.base (h.change_send z (x t))
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · refine mem_disc.mpr ?_
    rw [add_sub_cancel_right]
    refine (h.keel_step hz (m ht)).mono ?_
    unfold Port.fee Port.w Harbor.width
    split <;> price [h.dw,h.soils]
  · refine mem_disc.mpr ?_
    rw [sub_zero]
    exact (m ht).1.ψ.mono (by unfold Port.azimuth; price [h.dw])
  · refine mem_disc.mpr ?_
    rw [sub_zero]
    exact (h.clock_high (m ht)).mono (by unfold Port.delay; price [h.dw])

theorem hol_wind (hz : z ∈ laden a) : Hol (tailwind a) (raft a z) := by
  refine ((h.hol_hull hz).sub (h.hol_heel hz)).sub ?_
  intro _ g _
  exact (Arc.const _).pair ((arc_pi_iff.mpr (TS.three
    g.fst.snd.snd.fst.snd (.const _) (.const _))).pair (.const _))

variable [ArcTheory]

theorem wind_high {r} (hz : z ∈ laden a) (e : Ride r (raft a z) z w) :
    High (1.9*a.mw + r) (tailwind a w - tailwind a z) :=
  e.high (h.hol_wind hz) fun _ m => h.wind_price (h.raft_ok hz m)

omit [TrackTheory] in
theorem shift_d {u : TS K} (hu : u ∈ a.p.tube) (v) :
    size (difZ a.p.lens.shift u v) ≤ size v * a.d 259 := by
  obtain ⟨d,k,e⟩ := scaled v
  conv_lhs => rw [← e, (h.hol_shift hu).difZ_dir_smul, size_smul]
  rw [abs_of_nonneg (size_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.optic.worthy.close_dif _ hu d k) (size_nonneg _)

omit [TrackTheory] in
theorem base_d {u : TS K} (hu : u ∈ a.p.tube) {v} (hv : Price 0 v) :
    Price 0 (difZ a.p.lens.base u v) := by
  have k : Price 0 (difZ a.p.lens.shift u v) := price_size.mp
    ((price_size.mpr hv).of_le (size_nonneg _) ((h.shift_d hu v).trans
      (mul_le_of_le_one_right (size_nonneg _) (by wax h))))
  unfold Lens.shift at k
  rw [((h.hol_base hu).hasDifZ v |>.sub
    ((HasDifZ.const _).pair HasDifZ.id.snd)).difZ] at k
  simpa only [sub_add_cancel] using k.add (Price.zero.pair hv.snd)

theorem heel_d (hz : z ∈ laden a) {v : Cylinder K} (hv : Price 0 v) :
    Price 0 (difZ (heel a) z v) := by
  have c : HasDifZ (fun z => (cool z,(1:K))) z v (cool v,0) :=
    (HasDifZ.id.fst.fst.pair ((HasDifZ.const _).pair
      ((HasDifZ.id.fst.snd.snd.fst.fst.pair (.const _)).pair (.const _)))).pair HasDifZ.id.snd
    |>.pair (.const _)
  have cp : Price 0 (cool v,(0:K)) :=
    (hv.fst.fst.pair (Price.zero.pair
      ((hv.fst.snd.snd.fst.fst.pair .zero).pair .zero))).pair hv.snd |>.pair .zero
  have k := h.cool_ok hz
  have t : HolAt track (cool z,(1:K)) := ⟨_,TrackTheory.laws.hol _ k⟩
  have u := h.keel_in hz
  unfold heel keel
  rw [((c.comp t).comp (h.hol_base u)).difZ]
  apply h.base_d u
  obtain ⟨d,m,e⟩ := scaled (cool v,(0:K))
  have q := (show Price 0 (1e10:K) by kgrow []).of_le (size_nonneg _) (TrackTheory.laws.bound _ d k m)
  rw [← e,t.difZ_dir_smul]
  simpa only [zero_add] using (price_size.mpr cp).smul (price_size.mp q)

theorem heel_credit {p} (hp : soil a ≤ p) (hz : z ∈ laden a)
    (g : High p (cool w - cool z)) :
    High p (heel a w - heel a z) := by
  have k := laden_cool hz
  have s := ((h.hol_heel k).mono h.raft_disc).high_sub_of_difZ
    (fun _ hu _ => h.heel_d (h.raft_ok k (h.raft_disc hu))) (g.mono hp) mem_disc_self g
  rw [zero_add] at s
  exact s

end Watch

abbrev Rush (a : Wave) (r : ℝ) := Pitch (soil a+r) (breeze a+r) (stride a+r)

structure Skim (a : Wave) (r : ℝ) (z w : Cylinder K) : Prop where
  rush : Rush a r z.1 w.1
  keel : High (soil a + r) (w.2-z.2)

namespace Skim
omit [AlmanacTables] [Morn] [Shed] [Legacy] [Bell]
variable {z w y : Cylinder K} {r : ℝ}

theorem ride (e : Skim a r z w) (hr : 0 ≤ r) : Ride r (raft a z) z w := by
  refine Ticket.ride hr (e.rush.ticket.and (Ticket.scale e.keel)) fun q n t ht =>
    ⟨n.1 t ht,?_⟩
  rw [Prod.snd_add, add_sub_cancel_left]
  exact n.2 t ht

theorem floats (e : Skim a r z w) (hr : 0 ≤ r) : Floats a z w :=
  (e.ride hr).right

theorem symm (e : Skim a r z w) : Skim a r w z :=
  ⟨e.rush.symm, by rw [← neg_sub]; exact e.keel.neg⟩

theorem trans (e : Skim a r z w) (f : Skim a r w y) : Skim a r z y :=
  ⟨e.rush.trans f.rush, by rw [← sub_add_sub_cancel _ w.2]; exact f.keel.add e.keel⟩

theorem label {x y : Label K} (e : Rush a r x y) :
    Skim a r (x,0) (y,0) :=
  ⟨e,by dsimp; rw [sub_self]; exact .zero⟩

theorem zero (e : Floats a z w) : Skim a 0 z w :=
  ⟨by unfold Rush; simp only [add_zero]; exact e.1, by rw [add_zero]; exact e.2⟩

end Skim

namespace Watch
variable {z w : Cylinder K}
include h

omit h [AlmanacTables] [Morn] [Shed] in
theorem prow_t (a : Wave) (z) :
    prow a z 0 = z.1.t := add_sub_cancel_right _ _

theorem skim_of_high {r p} (g : High p (w-z)) (hp : soil a+r ≤ p) :
    Skim a r z w :=
  ⟨.of_high g.fst (by price [hp,h.min_wc]),g.snd.mono hp⟩

variable [GenericTheory] [ArcTheory] [TrackTheory]

theorem heel_skim {r} (hr : 0 ≤ r) (hz : z ∈ laden a) (e : Skim a r z w) :
    High (soil a+r) (heel a w - heel a z) := by
  refine h.heel_credit (by price [hr]) hz ?_
  exact (e.rush.c.pair ((high_same 0).pair
    ((e.rush.θ.pair (high_same 0)).pair (high_same 0)))).pair e.keel

theorem adjusted {r} (hr : 0 ≤ r) (hz : z ∈ laden a) (e : Skim a r z w) :
    High (soil a+r) (hull a w - hull a z -
      ((0,vec3 w.1.ψ 0 0,0) - (0,vec3 z.1.ψ 0 0,0))) := by
  have f := ((h.wind_high hz (e.ride hr)).mono
    (show soil a + r ≤ _ by price [h.soils,h.dw])).add (h.heel_skim hr hz e)
  unfold tailwind at f
  rw [sub_sub_sub_comm,sub_sub_sub_comm (hull a w), sub_right_comm,sub_add_cancel] at f
  exact f

theorem cargos {r} (hr : 0 ≤ r) (hz : z ∈ laden a) (e : Skim a r z w) :
    High (soil a+r) (cargo a w - cargo a z) := by
  have f := (h.adjusted hr hz e).snd.snd
  change High _ (cargo a w - cargo a z - (0-0)) at f
  rwa [sub_self,sub_zero] at f

theorem lat_skim {r} (hr : 0 ≤ r) (hz : z ∈ laden a) (e : Skim a r z w) :
    High (soil a+r) (lat a w - lat a z) := by
  have f := (h.adjusted hr hz e).snd.fst.apply 2
  change High _ (lat a w - lat a z - (0-0)) at f
  rwa [sub_self,sub_zero] at f

theorem long_skim {r p} (hr : 0 ≤ r) (hz : z ∈ laden a) (e : Skim a r z w)
    (hp : p ≤ soil a+r) (ang : High p (w.1.ψ-z.1.ψ)) :
    High p (prow a w 1 - prow a z 1) := by
  have f := (h.adjusted hr hz e).snd.fst.apply 0
  change High _ (prow a w 1 - prow a z 1 - (w.1.ψ-z.1.ψ)) at f
  simpa only [sub_add_cancel] using (f.mono hp).add ang

theorem radius_skim {r} (hr : 0 ≤ r) (hz : z ∈ laden a) (e : Skim a r z w) :
    High (net a+r) (prow a w 2 - prow a z 2) := by
  have f := (h.adjusted hr hz e).snd.fst.apply 1
  change High _ ((hull a w).2.1 1 - (hull a z).2.1 1 - (0-0)) at f
  rw [sub_self,sub_zero] at f
  change High _ (((hull a w).2.1 1-3) / _ - ((hull a z).2.1 1-3) / _)
  rw [← sub_div,sub_sub_sub_cancel_right]
  exact (f.div h.valid.ps.low).mono (by price [h.dw,h.soils])

theorem prow_skim {r p q} (hr : 0 ≤ r) (hz : z ∈ laden a) (e : Skim a r z w)
    (ang : p ≤ breeze a+r) (sp : q ≤ net a+r) :
    b.Moves p q z.1.v w.1.v (prow a z) (prow a w) := by
  have i : p ≤ soil a+r := by price [ang,h.min_wc]
  refine ⟨e.rush.v.mono i,?_,h.long_skim hr hz e i (e.rush.ψ.mono ang),
    (h.radius_skim hr hz e).mono sp,(h.lat_skim hr hz e).mono (by price [sp,h.min_wc])⟩
  rw [h.launches.μ,prow_t,prow_t]
  exact (h.valid.slow.price.mul_high e.rush.t').mono (by price [ang])

theorem prow_air (hz : z ∈ laden a) (e : Floats a z w) :
    Air a b z.1.v w.1.v (prow a z) (prow a w) :=
  h.prow_skim le_rfl hz (.zero e) (by price [h.dw]) (by price [])

omit [ArcTheory]

theorem hol_prow (hz : z ∈ laden a) : Hol (prow a) (raft a z) := by
  intro y g m
  have f := (h.hol_hull hz g m).snd.fst
  refine av4 ?_ (f.apply 0) ?_ (f.apply 2)
  · exact g.fst.snd.snd.snd.congr fun _ _ => (prow_t _ _).symm
  · unfold Port.R
    simp only [div_eq_mul_inv]
    exact ((f.apply 1).sub (.const _)).mul (.const _)

theorem train_lifts : LiftsOn a.train (laden a) := by
  have clock : LiftsOn (fun z => a.clock z.1) (laden a) := by
    refine LiftsOn.id.fst.snd.snd.snd.add ?_
    unfold Wave.shift
    split
    · simp only [div_eq_mul_inv]
      exact LiftsOn.id.fst.snd.fst.mul (.const _)
    · exact .const _
  have car : LiftsOn (car a) (laden a) :=
    ((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
      (LiftsOn.id.fst.snd.snd.fst.pair clock))).pair LiftsOn.id.snd).pair (.const _)
  exact TrackTheory.laws.lifts.comp car fun _ => h.car_ok

theorem hull_lifts : LiftsOn (hull a) (laden a) :=
  h.optic.worthy.lifts.comp h.train_lifts fun _ => h.train_in

theorem heel_lifts : LiftsOn (heel a) (laden a) := by
  have c : LiftsOn cool (laden a) :=
    (LiftsOn.id.fst.fst.pair ((LiftsOn.const _).pair
      ((LiftsOn.id.fst.snd.snd.fst.fst.pair (.const _)).pair (.const _)))).pair LiftsOn.id.snd
  unfold heel
  rw [funext (keel_train a)]
  exact h.hull_lifts.comp c fun _ => laden_cool

end Watch

section
variable (a : Wave)

def live (x : Label K) := lat a (x,0)
def ice (x : Label K) := still a (x,0)
def view (x : Label K) :=
  vec4 x.t (prow a (x,0) 1) x.c (live a x)

end

namespace Watch

omit [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

variable {x y : Label K}

theorem in_laden (hx : x ∈ wet a) :
    (x,0) ∈ laden a := ⟨hx,.zero⟩

theorem aboard (e : Step a x y) : Floats a (x,0) (y,0) :=
  ⟨e, by dsimp; rw [sub_self]; exact .zero⟩

end Watch

namespace Watch
variable [GenericTheory] [TrackTheory] {x y : Label K}
include h

theorem live_cold (hx : x ∈ wet a) :
    |live a x - ice a x| ≤ a.p.pow (1.9*s 800) := h.wind_lat (in_laden hx)

theorem live_lifts : LiftsOn (live a) (wet a) :=
  (h.hull_lifts.snd.fst.apply 2).comp (LiftsOn.id.pair (.const _)) fun _ => in_laden

theorem ice_lifts : LiftsOn (ice a) (wet a) :=
  (h.heel_lifts.snd.fst.apply 2).comp (LiftsOn.id.pair (.const _)) fun _ => in_laden

theorem view_lifts : LiftsOn (view a) (wet a) :=
  lv4 LiftsOn.id.snd.snd.snd
    ((h.hull_lifts.snd.fst.apply 0).comp (LiftsOn.id.pair (.const _)) fun _ => in_laden)
    LiftsOn.id.fst h.live_lifts

theorem hol_live (hx : x ∈ wet a) : Hol (live a) (rowboat a x) :=
  fun _ g m => (h.hol_prow (in_laden hx) (g.pair (.const _)) fun _ t => aboard (m t)).apply 3

theorem hol_ice (hx : x ∈ wet a) : Hol (ice a) (rowboat a x) :=
  fun _ g m => (h.hol_heel (in_laden hx) (g.pair (.const _)) fun _ t =>
    aboard (m t)).snd.fst.apply 2

theorem hol_view (hx : x ∈ wet a) : Hol (view a) (rowboat a x) :=
  fun _ g m => av4 g.snd.snd.snd
    ((h.hol_prow (in_laden hx) (g.pair (.const _)) fun _ t => aboard (m t)).apply 1)
    g.fst (h.hol_live hx g m)

theorem base_in (hx : x ∈ wet a) : a.base x ∈ a.p.tube :=
  h.train_in (in_laden hx)
theorem base_c (hx : x ∈ wet a) : (a.base x).c = x.c :=
  h.train_c (in_laden hx)
theorem base_I (hx : x ∈ wet a) : (a.base x).I = 1 :=
  h.train_I (in_laden hx)

omit [GenericTheory] [TrackTheory] h [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem base_foot (a : Wave) (x) : (a.base x).foot = a.base x :=
  TS.foot_eq.mpr ⟨add_zero _,mul_zero _⟩

theorem knot_eq (hx : x ∈ wet a) : knot a x.v (a.base x) = view a x := by
  unfold knot
  rw [h.base_c hx, show (a.base x).1 - a.shift x.v = x.t from add_sub_cancel_right _ _]
  rfl

variable [ArcTheory]

theorem ice_high {p} (hp : soil a ≤ p) (hx : x ∈ wet a)
    (u : High p (y.c-x.c)) (v : High p (y.θ-x.θ)) :
    High p (ice a y - ice a x) := by
  have g : High p (cool (y,0)-cool (x,0)) :=
    (u.pair ((high_same 0).pair ((v.pair (high_same 0)).pair (high_same 0)))).pair
      (by exact show High _ ((0:NK)-0) by rw [sub_self]; exact .zero)
  exact (h.heel_credit hp (in_laden hx) g).snd.fst.apply 2

theorem live_step (hx : x ∈ wet a) (e : Step a x y) :
    High (soil a) (live a y - live a x) := by
  rw [← add_zero (soil a)]
  exact h.lat_skim le_rfl (in_laden hx) (.zero (aboard e))

theorem view_air (hx : x ∈ wet a) (e : Step a x y) :
    Air a b x.v y.v (view a x) (view a y) := by
  obtain ⟨v,t,p,_,l⟩ := h.prow_air (in_laden hx) (aboard e)
  rw [prow_t,prow_t] at t
  exact ⟨v,t,p,e.c.mono h.min_wc.1,l⟩

end Watch
end

/-!
### Crossing sign and slope
-/

open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed
variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable {a : Wave} {b : Vane} (h : Watch a b)

open Classical in
def glance (x : Label K) := decide (0 < K.cos x.θ)

abbrev Eyes (a : Wave) (x : Label K) := |live a x| ≤ 1e-7

abbrev wing : K := K.sqrt (1-0.24^2)

def Pace (v : Label K) :=
  v.c = 0 ∧ v.v = 0 ∧ v.θ ∈ Icc 0.192 0.193 ∧ |v.ψ| ≤ 0.001 ∧ |v.t| ≤ 1

attribute [local instance] beacon

abbrev py (a : Wave) (x : Label K) := (a.base x).2.2 2
abbrev yoke (a : Wave) (x : Label K) := (a.base x).2.1 2
abbrev markG (x : Label K) := mark K (glance x)

namespace Watch

variable {x y v : Label K}
include h

theorem span_near (hx : x ∈ wet a) :
    |span x.c-wing| ≤ 1e-7 ∧ span x.c ∈ Icc 0.97 0.972 := by
  wax h [h.heads hx] with span

variable [TrackTheory] [GenericTheory]

theorem pin (hx : x ∈ wet a) :
    K.sin (yoke a x) = span x.c * K.sin x.θ :=
  TrackTheory.laws.sin _ (h.car_ok (in_laden hx))

theorem yoke_cos (hx : x ∈ wet a) :
    0 < K.cos (yoke a x) :=
  TS.lat_cos_pos (by wax h [(h.base_in hx).2.2.1,TS.pi_bounds])

theorem pin_py (hx : x ∈ wet a) :
    py a x * K.cos (yoke a x) = span x.c * K.cos x.θ := by
  have e : py a x = 1 * (span x.c * K.cos x.θ)/K.cos (yoke a x) :=
    TrackTheory.laws.py _ (h.car_ok (in_laden hx))
  rwa [one_mul,eq_div_iff (h.yoke_cos hx).ne'] at e

theorem py_bound (hx : x ∈ wet a) : |py a x| ≤ 1 :=
  (TS.py_le _).trans (h.base_I hx).le

theorem side_eq (hx : x ∈ wet a) : side (a.base x) = glance x := by
  have : 0 < py a x ↔ 0 < K.cos x.θ := by
    rw [← mul_pos_iff_of_pos_right (h.yoke_cos hx),h.pin_py hx]
    exact mul_pos_iff_of_pos_left (by wax h [h.span_near hx])
  unfold side glance
  exact decide_eq_decide.mpr this

theorem eyes_yoke (hx : x ∈ wet a) (g : Eyes a x) :
    |yoke a x| ≤ 2e-7 := by
  have e : |live a x - yoke a x| ≤ a.d 370 := h.close_x (h.base_in hx) 2
  wax h [g,e]

theorem eyes_cos (hx : x ∈ wet a) (g : Eyes a x) :
    0.999999 ≤ |K.cos x.θ| := by
  have l := K.abs_sin_sub_sin_le (yoke a x) 0
  rw [K.sin_zero,sub_zero,sub_zero,h.pin hx,abs_mul] at l
  have t : |K.sin x.θ| ≤ 3e-7 := by wax h [l,h.eyes_yoke hx g,h.span_near hx]
  rw [← sq_le_sq₀ (by wax h) (abs_nonneg _),sq_abs]
  wax h [t,K.sin_sq_add_cos_sq x.θ]

theorem eyes_ang (hx : x ∈ wet a) (g : Eyes a x) :
    |K.cos x.θ - markG x| ≤ 1e-6 := by
  unfold markG glance
  by_cases e : 0 < K.cos x.θ <;> simp only [e,decide_true,decide_false,mark,cond]
  all_goals wax h [e,h.eyes_cos hx g]

theorem anchor_out (hx : x ∈ wet a) : ¬ Eyes a x.anchor := by
  intro g
  have e : 0.999999 ≤ |K.cos (K.pi/2)| := h.eyes_cos (show x.anchor ∈ _ from hx) g
  rw [K.cos_pi_div_two,abs_zero] at e
  wax h [e]

theorem eyes_same (hx : x ∈ wet a) (g : Eyes a x)
    (e : |y.θ - x.θ| ≤ 0.01) : glance y = glance x :=
  decide_eq_decide.mpr (by
    constructor <;> intro l <;>
      wax h [l,e,h.eyes_cos hx g,K.abs_cos_sub_cos_le y.θ x.θ])

theorem eyes_step (hx : x ∈ wet a) (g : Eyes a x)
    (e : Step a x y) : glance y = glance x :=
  h.eyes_same hx g ((h.lt _ e.θ h.min_wc.1).le.trans (by wax h))

theorem eyes_py (hx : x ∈ wet a) (g : Eyes a x) :
    |py a x - markG x * wing| ≤ 1e-5 := by
  have c := K.abs_cos_sub_cos_le (yoke a x) 0
  rw [K.cos_zero,sub_zero] at c
  have py1 : |py a x - span x.c * K.cos x.θ| ≤ 2e-7 := by
    rw [← h.pin_py hx,← mul_one_sub,abs_mul,abs_sub_comm 1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.py_bound hx)).trans
      (c.trans (h.eyes_yoke hx g))
  have t := h.eyes_ang hx g
  unfold markG at *
  have q : |span x.c * K.cos x.θ - span x.c * mark K (glance x)| ≤ 1e-6 := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by wax h [h.span_near hx])).trans t
  generalize glance x = i at *
  cases i <;> simp only [mark,cond] at q ⊢ <;> wax h [q,py1,h.span_near hx]

omit [AlmanacTables] [Morn] [Shed] [Legacy] h [TrackTheory] [GenericTheory] in
theorem pφ (a : Wave) (x) : (a.base x).2.2 0 = -x.c :=
  show -x.c * 1 = -x.c from mul_one _

theorem eyes_halo (hx : x ∈ wet a) (g : Eyes a x) {k}
    (e : High 0 (k - cargo a (x,0))) : Vane.Halo k := by
  have n i : |k i - (a.base x).2.2 i| ≤ 1e-6 := by
    have u : |k i - cargo a (x,0) i| < 1e-10 := fleck (e.apply i)
    have m : |cargo a (x,0) i - (a.base x).2.2 i| ≤ a.d 370 := by
      obtain ⟨q,r,s⟩ := (seven.mp (h.optic.worthy.close _ (h.base_in hx))).2.2
      fin_cases i; exact q; exact r; exact s
    wax h [u,m]
  have s : |markG x*wing| = wing := by
    unfold markG
    cases glance x <;> simp only [mark,cond] <;> wax h
  exact ⟨by wax h [n 0,pφ a x,h.heads hx],
    by wax h [n 1,(TS.foot_eq.mp (base_foot a x)).2],
    by wax h [n 2,h.eyes_py hx g,s]⟩

omit [AlmanacTables] [Morn] [Shed] [Legacy] h [TrackTheory] [GenericTheory] in
theorem d_car (x : Label K) (p : Pace v) :
    HasDifZ (fun x => car a (x,0)) x v ((v,0),0) := by
  have dId : HasDifZ (fun x => x) x v v := HasDifZ.id
  have t : HasDifZ (fun x => a.shift x.v) x v 0 := by
    unfold Wave.shift
    split
    · have d : HasDifZ Label.v x v 0 := by rw [← p.2.1]; exact dId.snd.fst
      simp only [div_eq_mul_inv]
      simpa only [zero_mul,mul_zero,zero_add] using d.mul (.const a.p.slow⁻¹)
    · exact .const _
  have c : HasDifZ a.clock x v v.t := by
    simpa only [add_zero] using dId.snd.snd.snd.add t
  exact ((dId.fst.pair (dId.snd.fst.pair
    (dId.snd.snd.fst.pair c))).pair (.const _)).pair (.const _)

omit h [TrackTheory] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] [Request] [Design] [Forecast] [Block] in
theorem pace_size (p : Pace v) : size (((v,0),0) : Rolls K) ≤ 1 := by
  have k : |v.c| ≤ 1 ∧ |v.v| ≤ 1 ∧ |v.θ| ≤ 1 ∧ |v.ψ| ≤ 1 ∧ |v.t| ≤ 1 := by
    obtain ⟨q,r,⟨s,t⟩,u,w⟩ := p
    ksolve [q,r,s,t,u,w]
  have zero : |(0:K)| ≤ 1 := by norm_num
  refine size_le_iff.mpr ⟨zero_le_one,?_⟩
  rintro (((_|_|(_|_)|_)|(_|_))|_)
  exacts [k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2,zero,zero,zero]

variable [ArcTheory] [ElemTheory]

omit [ArcTheory] in
theorem d_yoke (hx : x ∈ wet a) (p : Pace v) {q} (dy : HasDifZ (yoke a) x v q) :
    q = py a x * v.θ := by
  have dId : HasDifZ (fun x => x) x v v := .id
  have c : HasDifZ Label.c x v 0 := by rw [← p.1]; exact dId.fst
  have ang : HasDifZ Label.θ x v v.θ := dId.snd.snd.fst.fst
  have k : HasDifZ (fun x => span x.c) x v 0 := by
    unfold span
    simp only [sq]
    have t : 0 < 1-x.c*x.c := by wax h [h.head_core hx]
    simpa only [mul_zero,zero_mul,add_zero,sub_self,zero_div] using
      ((HasDifZ.const 1).sub (c.mul c)).sqrt t
  have m := dy.sin.congr (((h.wet_wide.near hx).mono fun y hy => h.pin hy))
  apply mul_left_cancel₀ (h.yoke_cos hx).ne'
  have e := m.difZ.symm.trans (k.mul ang.sin).difZ
  rw [e, zero_mul,zero_add, ← mul_assoc, ← h.pin_py hx]
  ring

theorem base_wind (hx : x ∈ wet a) (p : Pace v) :
    ∃ q, HasDifZ a.base x v q ∧ size q ≤ 1e10 ∧
      q.2.1 2 = py a x * v.θ ∧ |q.2.1 0| ≤ 3 := by
  let q := difZ track (car a (x,0)) ((v,0),0)
  have t := h.car_ok (in_laden hx)
  have d : HasDifZ a.base x v q :=
    (d_car (a:=a) x p).comp ⟨_, TrackTheory.laws.hol _ t⟩
  have e := h.d_yoke hx p (d.snd.fst.apply 2)
  refine ⟨_,d,TrackTheory.laws.bound _ _ t (pace_size p),e,?_⟩
  have k : (a.base x).2.2 ⬝ᵥ q.2.1 =
      1 * (v.θ-x.c*v.ψ+0*0) := TrackTheory.laws.contact _ ((v,0),0) t
  rw [dotProduct,Fin.sum_univ_three,pφ, (TS.foot_eq.mp (base_foot a x)).2,zero_mul,
    add_zero,zero_mul,add_zero, one_mul,e] at k
  have r : |py a x * (py a x * v.θ)| ≤ 0.2 := by wax h [h.py_bound hx,p] with Pace
  have s : |x.c*v.ψ| ≤ 0.001 := by wax h [p,h.head_core hx] with Pace
  have t : |-x.c * q.2.1 0| ≤ 0.4 := by wax h [k,r,s,p] with Pace
  wax h [t,h.head_core hx]

theorem d_view (hx : x ∈ wet a) (p : Pace v) :
    ∃ q, HasDifZ (view a) x v q ∧ size q ≤ 8 ∧ |q 3 - py a x*v.θ| ≤ 1e-10 := by
  obtain ⟨q,d,m,e,r⟩ := h.base_wind hx p
  let f := difZ a.p.lens.base (a.base x) q
  have t := h.base_in hx
  have df := d.comp (h.hol_base t)
  have df0 := (h.hol_base t).hasDifZ q
  have g := h.shift_d t q
  unfold Lens.shift at g
  rw [(df0.sub ((HasDifZ.const _).pair HasDifZ.id.snd)).difZ] at g
  have lo i : |f.2.1 i - q.2.1 i| ≤ 1e-10 :=
    (xyz g i).trans (by wax h [m,size_nonneg q])
  have id : HasDifZ (fun x => x) x v v := .id
  refine ⟨vec4 v.t (f.2.1 0) v.c (f.2.1 2), dVec id.snd.snd.snd
    (df.snd.fst.apply 0) id.fst (df.snd.fst.apply 2),?_,by rw [← e]; exact lo _⟩
  rw [four]
  have z : |py a x*v.θ| ≤ 1 := by wax h [h.py_bound hx,p] with Pace
  wax h [r,e,lo 0,lo 2,z,p] with Pace

theorem d_live (hx : x ∈ wet a) (p : Pace v) :
    ∃ q, HasDifZ (live a) x v q ∧ |q - py a x * v.θ| ≤ 1e-10 :=
  let ⟨_,g,_,h⟩ := h.d_view hx p
  ⟨_,g.apply 3,h⟩

omit [AlmanacTables] [Morn] [Shed] [Legacy] h [GenericTheory] [ArcTheory] [ElemTheory] in
theorem py_plain (a : Wave) (x : Label K) :
    py a (plain x) = py a x := by
  unfold py Wave.base
  rw [train_keel (z:= (x,0)),keel_train a]; rfl

theorem d_ice (hx : x ∈ wet a) (p : Pace v) :
    ∃ q, HasDifZ (ice a) x v q ∧ |q - py a x * v.θ| ≤ 1e-10 := by
  have hx' : plain x ∈ wet a := hx
  have p' : Pace (plain v) := ⟨p.1,rfl,p.2.2.1,
    show |(0:K)| ≤ _ by wax h, show |(0:K)| ≤ _ by wax h⟩
  obtain ⟨q,g,t⟩ := h.d_live hx' p'
  rw [py_plain] at t
  have dp : HasDifZ plain x v (plain v) := by
    have id : HasDifZ (fun x => x) x v v := .id
    exact id.fst.pair ((HasDifZ.const _).pair
      ((id.snd.snd.fst.fst.pair (.const _)).pair (.const _)))
  refine ⟨q,?_,t⟩
  rw [show ice a = fun x => live a (plain x) by
    funext x
    unfold ice still heel
    rw [keel_train a]; rfl]
  rw [← g.difZ]
  exact dp.comp ⟨_, (h.hol_live hx').mono fun _ e => h.toStep e⟩

end Watch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze
