module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze.Sun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Peak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Lit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Sounding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Horizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorEllBounded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# The aperture profile

Equatorial data, lamp, and depth aperture profile in the ADS sky.
See ADS `roptic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve

/-!
## The equatorial data, their lamp and invoices
-/

attribute [local irreducible] SmoothBranching.ADS.ZoomCalc.DrawsAt

/-!
### Grazing: cutting off and paying for low derivatives
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

section
open scoped ContDiff
open Filter Topology

open Real.smoothTransition in
private theorem stepBound (n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n Real.smoothTransition x‖ ≤ C := by
  have d : ContDiff ℝ n Real.smoothTransition :=
    Real.smoothTransition.contDiff (n:=n)
  by_cases hn : n = 0
  · subst n
    refine ⟨1, fun x => ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (nonneg _)] using le_one x
  obtain ⟨C, c⟩ := isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.exists_bound_of_continuousOn
    (d.continuous_iteratedFDeriv (m:=n) le_rfl).continuousOn
  have cp : 0 ≤ C := (norm_nonneg _).trans (c 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, fun x => ?_⟩
  by_cases hx : x ∈ Icc 0 1
  · exact c x hx
  obtain ⟨a, h⟩ : ∃ a, Real.smoothTransition =ᶠ[𝓝 x] fun _ => a := by
    rcases lt_or_ge x 0 with l|l
    · exact ⟨0, (gt_mem_nhds l).mono fun _ e => zero_of_nonpos e.le⟩
    · have t : 1 < x := lt_of_not_ge fun e => hx ⟨l, e⟩
      exact ⟨1, (lt_mem_nhds t).mono fun _ e => one_of_one_le e.le⟩
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne hn]
  simpa using cp

theorem drawStep [Zoom] (x : K) : DrawsAt K.smoothTransition Real.smoothTransition x := by
  have m : ModelsOn K.smoothTransition Real.smoothTransition univ :=
    fun _ _ _ h => h.smoothTransition
  refine m.drawsAt (fun _ _ _ _ n => ⟨?_, ?_⟩) .univ
  · exact .of_forall (by intro; exact (Real.smoothTransition.contDiff (n:=n)).contDiffAt)
  · obtain ⟨C, c⟩ := stepBound n
    refine (Moderate.const C).of_bound (.of_abs_le (.of_forall ?_))
    intro
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (c _).trans (le_abs_self _)

end

section
variable [Zoom]

variable {x y : K} {r : ℝ}

theorem high_exp (h : High r x) (hr : 0 ≤ r) : High r (K.exp x - 1) := by
  have i := (h.mono hr).expOK
  have j := (h.mono hr).neg.expOK
  apply (h.add h).of_abs_le
  have d := K.exp_add i j
  rw [add_neg_cancel,K.exp_zero] at d
  have l := mul_le_mul_of_nonneg_left (K.add_one_le_exp j) (K.exp_nonneg i)
  have s := fleck (h.mono hr)
  have a : x.exp ≤ 2 := by ksolve [d,l,s,K.add_one_le_exp i]
  ksolve [d,l,s,K.add_one_le_exp i,a]

def Relative (r : ℝ) (x y : K) := ∃ e, High r e ∧ y = x*(1+e)

theorem flat_relative (h : High r (y-x)) (hr : 0 ≤ r) :
    Relative r x.flatGlue y.flatGlue := by
  have b := h.mono hr
  by_cases s : High 0 x
  · have u : High 0 y := sub_add_cancel y x ▸ b.add s
    rw [K.flatGlue_small s,K.flatGlue_small u]
    exact ⟨0,High.zero,(zero_mul _).symm⟩
  have a : Low 0 x := s
  have c : Low 0 y := fun i => s (sub_sub_cancel y x ▸ i.sub b)
  have l : |y-x| < |x| := lt_of_not_ge (fun g => s (b.of_abs_le g))
  rcases le_or_gt x 0 with d|d
  · rw [K.flatGlue_zero d,K.flatGlue_zero (show y ≤ 0 by ksolve [d,l])]
    exact ⟨0,High.zero,(zero_mul _).symm⟩
  have e : 0 < y := by ksolve [d,l]
  rw [K.flatGlue_pos_case d,K.flatGlue_pos_case e]
  have t : High r (x⁻¹ - y⁻¹) := by
    rw [show x⁻¹ - y⁻¹ = (y-x)/x/y by field_simp]
    simpa using (h.div a).div c
  refine ⟨_,high_exp t hr,?_⟩
  rw [add_sub_cancel,← K.exp_add (.of_nonpos (by simpa using d.le)) (t.mono hr).expOK]
  congr 1
  ring

theorem Relative.move (h : Relative r x y) (hx : Price 0 x) : High r (y-x) := by
  obtain ⟨_,a,rfl⟩ := h
  simpa [mul_add] using hx.mul_high a

theorem Relative.scale (h : Relative r x y) (z : K) : Relative r (z*x) (z*y) := by
  obtain ⟨_,a,rfl⟩ := h
  exact ⟨_,a,(mul_assoc ..).symm⟩

theorem Relative.div {u v : K} (h : Relative r x y) (s : High r (v-u))
    (i : ExactPrice 0 u) (j : Low 0 v) : Relative r (x/u) (y/v) := by
  obtain ⟨t,a,rfl⟩ := h
  have k : High r ((t*u - (v-u))/v) := by
    simpa using ((show High r _ by simpa using a.mul_price i.price).sub s).div j
  refine ⟨_,k,?_⟩
  have := i.ne_zero
  have := j.ne_zero
  field_simp
  ring

theorem step_relative (h : High r (y-x)) (hr : 0 ≤ r) :
    Relative r x.smoothTransition y.smoothTransition := by
  apply (flat_relative h hr).div _ _ (Low.glue_denom y)
  · have k : High r ((1-y)-(1-x)) := by
      rw [show (1-y)-(1-x) = -(y-x) by ring]
      exact h.neg
    rw [add_sub_add_comm]
    exact ((flat_relative h hr).move (.flatGlue _)).add
      ((flat_relative k hr).move (.flatGlue _))
  · exact ⟨(Price.flatGlue _).add (.flatGlue _),Low.glue_denom _⟩
end

variable [Zoom] [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def hem (p : Port) (x : X) := 5 * (x 2 - 0.24) / band p

def trim (p : Port) (x : X) :=
  K.smoothTransition (2 + hem p x) * K.smoothTransition (2 - hem p x)

def hemR [UIdx] (x : V 4) := 5 * (x 2 - 0.24) / (d ^ (s 270:ℝ))

def trimR [UIdx] (x : V 4) :=
  Real.smoothTransition (2 + hemR x) * Real.smoothTransition (2 - hemR x)

/-- Global glint claim. -/
abbrev Wick (p : Port) := Glint p (fun _ => True)

variable {p : Port} (g : Good p) {x y : X}

namespace Good
include g

theorem trim_on (hx : |x 2 - 0.24| ≤ 0.19*band p) : trim p x = 1 := by
  have t : |hem p x| ≤ 1 := by skies g [hx] unfolding hem
  unfold trim
  rw [K.smoothTransition.one_of_one_le,K.smoothTransition.one_of_one_le,one_mul]
  all_goals skies g [t]

omit g [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem trim_off (hx : 2 < |hem p x|) : trim p x = 0 := by
  rcases lt_abs.mp hx with h|h
  · rw [trim,K.smoothTransition.zero_of_nonpos (a := 2 - hem p x) (by ksolve [h]),mul_zero]
  · rw [trim,K.smoothTransition.zero_of_nonpos (a := 2 + hem p x) (by ksolve [h]),zero_mul]

theorem cold (hx : ¬ Warm p x) (b : Breeze p x y) : 2 < |hem p y| := by
  have t : p.dw * s 271 ≤ deep p := by price [g.dw]
  skies g [hx,g.lt _ b.radius t] unfolding hem

theorem hem_draw (x : X) : DrawsAt (hem p) (p.atWorld hemR) x :=
  ((DrawsAt.const (.ofNat 5)).mul ((DrawsAt.id.apply 2).sub (.const readDec))).div
    (.const (g.reads_pow (s 270))) (by skies g [])

theorem trim_out {y : Hy (V 4)} (hx : 2 < |hem p x|) (ry : Reads x y) :
    Ev (p.atWorld trimR y = 0) := by
  filter_upwards [(Reads.ofNat 2).ev_lt (((g.hem_draw x).reads ry).abs) hx]
  intro i hi
  let r := p.atWorld hemR y
  change 2 < |r| at hi
  change Real.smoothTransition (2 + r) * Real.smoothTransition (2 - r) = 0
  rcases lt_abs.mp hi with l|l
  · rw [Real.smoothTransition.zero_of_nonpos (show 2-r ≤ 0 by linarith),mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (show 2+r ≤ 0 by linarith),zero_mul]

-- Cheap one-coordinate width to certify slope in early steps.

variable [ElemTheory]

theorem trim_hol (x : X) :
    Hol (trim p) {y | High (p.dw * s 270) (y 2 - x 2)} := by
  intro y a b
  have c := (Arc.const 5).mul ((a.apply 2).sub (.const 0.24))
  have e : Arc (fun t => hem p (y t)) := by
    simpa only [hem,div_eq_mul_inv] using c.mul (.const (band p)⁻¹)
  have pr t (ht : t ∈ delta) : Price 0 (hem p (y t) - hem p (y 0)) := by
    rw [hem,hem,← sub_div,← mul_sub,sub_sub_sub_cancel_right]
    have h₀ : High _ (y 0 2 - x 2) := b zero_mem_delta
    have h : High _ (y t 2 - x 2) := b ht
    have j := ((priced (x := 5) (by skies g [])).mul (h.sub h₀).price).div (g.cost (s 270)).low
    simpa using j
  refine (((Arc.const 2).add e).smoothTransition (by simpa)).mul
    (((Arc.const 2).sub e).smoothTransition ?_)
  exact fun t ht => by simpa using (pr t ht).neg

theorem wickTrim : Wick p (trim p) trimR where
  wage x _ _ a b := g.trim_hol x a (fun _ ht => ((b ht).radius).mono (by price [g.dw]))
  period _ _ _ h := by simp only [trim,hem,Pi.add_apply,h.2.2.1,add_zero]
  draw x _ :=
    ((drawStep _).comp ((DrawsAt.const (.ofNat 2)).add (g.hem_draw x))).mul
      ((drawStep _).comp ((DrawsAt.const (.ofNat 2)).sub (g.hem_draw x)))

theorem lightWick {f : Invoice} {r : Raw} (h : Glint p (Warm p) f r) :
    Wick p (fun x => trim p x * f x) (fun x => trimR x * r x) := by
  constructor
  · intro x _ y a b
    by_cases t : Warm p x
    · exact (g.wickTrim.wage x trivial a b).mul (h.wage x t a b)
    exact (Arc.const 0).congr (fun u hu => by simp only [trim_off (g.cold t (b hu)),zero_mul])
  · intro x v _ hv
    rw [g.wickTrim.period x v trivial hv]
    by_cases t : Warm p x
    · rw [h.period x v t hv]
    · rw [trim_off (g.cold t .refl),zero_mul,zero_mul]
  · intro x _
    by_cases t : Warm p x
    · exact (g.wickTrim.draw x trivial).mul (h.draw x t)
    refine (DrawsAt.zero.congr_raw ?_).congr ?_
    · intro y ry
      exact (g.trim_out (g.cold t .refl) ry).mono fun he => mul_eq_zero_of_left he _
    · filter_upwards [g.near x] with y hy
      exact mul_eq_zero_of_left (trim_off (g.cold t hy)) _

end Good

abbrev feeTrim : ℝ := -(s 271:ℝ)
def trimCheck : Hy Prop := checkOne trimR 1 false feeTrim

omit [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem pockets : 0 ≤ trim p x ∧ trim p x ≤ 1 := by
  unfold trim
  apply And.intro (mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _))
  exact (mul_le_of_le_one_left (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans
    (K.smoothTransition.le_one _)

section
variable [GenericTheory] [TransferTheory] [ElemTheory]
include g

theorem Good.buyTrim [ArcTheory] (early : p.dw = 1) : Ev (p.atWorld trimCheck) := by
  apply g.wickTrim.certify g (fun _ _ => trivial)
  intro x hx v hv
  have hp : Price 0 v := price_size.mp ((Price.ofNat 4).of_le (size_nonneg _) hv)
  have h : Hol (trim p) (disc (p.dw * s 270) x) :=
    (g.trim_hol x).mono (fun _ h => High.apply h 2)
  have d := h.price_iterZ_disc' (fun _ _ => Price.one.of_le pockets.1 pockets.2)
    mem_disc_self 1 hp
  exact g.lt' _ d (by price [early])

theorem Good.trim_bound (c : Ev (p.atWorld trimCheck)) (hx : Window x)
    {v : X} (hv : size v ≤ 3) :
    |difZ (trim p) x v| ≤ p.pow feeTrim := by
  have h := g.wickTrim.cash g (fun _ _ => trivial) c x hx (fun _ => v)
    (stack.mpr ⟨by skies g [],fun _ => hv⟩)
  rw [iterZ_one] at h
  exact h
end

/-! ## The correction functions -/

def gapCore (p : Port) (x : X) :=
  (Crystal.apex p - 0.24) + dipAt p true (flat x)
def gap (p : Port) (x : X) := trim p x * gapCore p x
def tiltYaw (p : Port) (x : X) := trim p x * yawCore p x

section
variable [UIdx]
def coreR (x : V 4) := (Crystal.peak - 0.24) + dipAtR true (flat x)
def gapR (x : V 4) := trimR x * coreR x
def yawR (x : V 4) := trimR x * yawCoreR x
end

abbrev yawFee : ℝ := 1.6 * s 800
def yawCheck : Hy Prop := checkFew yawR yawFee

namespace Good
include g

theorem cold_germ (h : ¬Warm p x) :
    ∀ᶠ z in nhdsZ x, gap p z = 0 ∧ tiltYaw p z = 0 := by
  filter_upwards [g.near x] with z hz
  simp [gap,tiltYaw,trim_off (g.cold h hz)]

theorem cold_eq (h : ¬Warm p x) : gap p x = 0 ∧ tiltYaw p x = 0 := by
  simp [gap,tiltYaw,trim_off (g.cold h .refl)]

theorem warm (h : Warm p x) : Mid p x := by skies g [h]

theorem flat_window (h : Warm p x) : Window (flat x) := by skies g [h] unfolding flat
theorem flat_room (h : Warm p x) : Cabin 0.0005 (flat x) := by skies g [h] unfolding flat

variable [ArcTheory] [GenericTheory] [TransferTheory] [ElemTheory] [IntegrationTheory]

theorem core : Glint p (Warm p) (gapCore p) coreR := by
  apply Glint.add (.const ((Crystal.apex_reads p).sub readDec))
  constructor
  · intro x hx y a b
    exact (g.freshAt true).wage _ (g.flat_room hx)
      (av4 (a.apply 0) (a.apply 1) (a.apply 2) (.const 0))
      (fun _ ht => ⟨(b ht).time,(b ht).angle,(b ht).radius,high_same _⟩)
  · intro x v hx hv
    rw [show flat (x+v) = flat x + v from ext4 rfl rfl rfl (by
      rw [Pi.add_apply,hv.2.2.2,add_zero]; rfl)]
    exact (g.freshAt true).period _ _ (g.flat_room hx) hv
  · intro x hx
    have i := DrawsAt.id (a := x)
    have f : DrawsAt flat (fun [UIdx] => flat) x :=
      .pi (all_four ⟨i.apply 0,i.apply 1,i.apply 2,.zero⟩)
    exact ((g.freshAt true).draw _ (g.flat_room hx)).comp f

theorem wickGap : Wick p (gap p) gapR := g.lightWick g.core

theorem cost_core (h : Warm p x) : |gapCore p x| ≤ 2*nib p := by
  skies g [Crystal.apex_near p,(g.freshAt true).tiny _ (g.flat_room h)] unfolding gapCore

theorem gap_small (x : X) : |gap p x| ≤ 2*nib p := by
  by_cases h : Warm p x
  · skies g [g.cost_core h,pockets (p := p) (x := x)] unfolding gap
  rw [(g.cold_eq h).1]
  skies g []

theorem d_gap (h : Warm p x) (v : X) :
    difZ (gap p) x v = difZ (trim p) x v * gapCore p x +
      trim p x * difZ (dipAt p true) (flat x) (flat v) := by
  have i := HasDifZ.id (x := x) (v := v)
  have f : HasDifZ flat x v (flat v) := dVec (i.apply _) (i.apply _) (i.apply _) (.const _)
  have c : HasDifZ (gapCore p) x v (difZ (dipAt p true) (flat x) (flat v)) := by
    have h := (HasDifZ.const (Crystal.apex p-0.24)).add
      (f.comp ((g.freshAt true).atZ g (g.flat_room h)))
    rw [zero_add] at h; exact h
  exact (((g.wickTrim.atZ g trivial).hasDifZ v).mul c).difZ

end Good

section
variable [ArcTheory] [GenericTheory] [TransferTheory] [ElemTheory] [IntegrationTheory]

namespace Steady
variable (h : Steady p)
include h

theorem gap_slope (check : Ev (p.atWorld trimCheck)) (hz : x 3 = 0)
    (v : X) (hv : size v ≤ 3) :
    |difZ (gap p) x v| ≤ p.pow (s 257) := by
  let g := h.toGood
  by_cases w : Warm p x
  swap
  · have e : gap p =ᶠ[nhdsZ x] fun _ => 0 := (g.cold_germ w).mono (fun _ t => t.1)
    rw [difZ_congr e,difZ_const]
    skies g []
  rw [g.d_gap w]
  have step := g.trim_bound check (x := x) (by skies g [w,hz]) hv
  let t := shade true v
  have it : size t ≤ 3 := by
    change size (vec4 (v 0) (v 1) 0 0) ≤ 3
    apply four.mpr
    skies g [four.mp hv]
  have ix : size (flat v - t) ≤ 3 := by
    change size (flat v - vec4 (v 0) (v 1) 0 0) ≤ 3
    apply four.mpr
    skies g [four.mp hv] unfolding flat
  have l := h.shineAt true _ (g.flat_window w) t it rfl rfl
  have c := g.freshAt true
  have d := c.slope _ (flat v - t) (g.flat_room w) (sub_self _)
  rw [(c.atZ g (g.flat_room w)).difZ_dir_sub] at d
  skies g [step,g.cost_core w,d,ix,l,pockets (p := p) (x := x)]

theorem gap_light (v : X) (hv : size v ≤ 3) (hc : v 2 = 0) :
    |difZ (gap p) x v| ≤ p.pow glossy := by
  let g := h.toGood
  by_cases w : Warm p x
  swap
  · have e : gap p =ᶠ[nhdsZ x] fun _ => 0 := (g.cold_germ w).mono (fun _ t => t.1)
    rw [difZ_congr e,difZ_const]
    skies g []
  have ev : HasDifZ (trim p) x v 0 := by
    have e : (fun t : K => trim p (x + t • v)) = fun _ => trim p x := by
      simp only [trim,hem,Pi.add_apply,Pi.smul_apply,hc,smul_zero,add_zero]
    intro q
    refine ⟨0,fun t _ _ => ?_⟩
    have a : trim p (x + t • v) = trim p x := congrFun e t
    rw [a,sub_self,smul_zero,sub_zero]
    exact .zero
  rw [g.d_gap w, ev.difZ, zero_mul,zero_add]
  skies g [pockets (p := p) (x := x),
    (h.shineAt true _ (g.flat_window w) (flat v)
      (four.mpr (by skies g [four.mp hv] unfolding flat)) hc rfl)]

variable [AxK.Theory]

theorem wickYaw : Wick p (tiltYaw p) yawR := h.lightWick h.core_glint

theorem buyYaw (early : p.dw = 1) : Ev (p.atWorld yawCheck) := by
  let g := h.toGood
  apply h.wickYaw.certifyFew g (fun _ _ => trivial) early (q := p.dw * (1.76*s 800))
  · price [early]
  intro x _
  apply g.price
  by_cases w : Warm p x
  · skies g [pockets (p := p) (x := x),h.core_tiny (g.warm w)] unfolding tiltYaw
  rw [(g.cold_eq w).2]
  skies g []

theorem yaw_low (check : Ev (p.atWorld yawCheck)) (hz : x 3 = 0)
    (n : ℕ) (hn : n ≤ 3) {v} (hv : size v ≤ 3) :
    |iterZ n (tiltYaw p) x v| ≤ p.pow yawFee := by
  let g := h.toGood
  by_cases w : Warm p x
  · exact h.wickYaw.cashFew g (fun _ _ => trivial) check n hn x (by skies g [w,hz]) v hv
  have e : tiltYaw p =ᶠ[nhdsZ x] fun _ => 0 := (g.cold_germ w).mono (fun _ t => t.2)
  rw [iterZ_congr e,iterZ_const_zero]
  skies g []

end Steady
end

/-! ## The offset -/

abbrev flame (p : Port) (x : X) :=
  2 - K.cos (x 0 - p.patch.1) - K.cos (x 1 - p.patch.2)

def see (p : Port) (x : X) := flame p x / p.pow (s 352) - 1

def bias (p : Port) (x : X) := 10*p.cutgap*K.smoothTransition (see p x)

section
variable [UIdx]

def seeR (x : V 4) :=
  (2 - Real.cos (x 0 - Legacy.patch.1) - Real.cos (x 1 - Legacy.patch.2)) /
    (d ^ (s 352:ℝ)) - 1

def biasR (x : V 4) := 10*AlmanacTables.gap*Real.smoothTransition (seeR x)

end

abbrev feeBias : ℝ := 1.5*s 800
def biasCheck : Hy Prop := checkFew biasR feeBias

namespace Good
include g

theorem bias_size (x : X) : 0 ≤ bias p x ∧ bias p x ≤ 10*p.cutgap := by
  skies g [K.smoothTransition.nonneg (see p x),K.smoothTransition.le_one (see p x)] unfolding bias

theorem bias_off (hx : flame p x ≤ p.pow (s 352)) : bias p x = 0 := by
  rw [bias,K.smoothTransition.zero_of_nonpos,mul_zero]
  skies g [hx] unfolding see

theorem bias_flame (hx : bias p x < 10*p.cutgap) :
    flame p x ≤ 2*p.pow (s 352) := by
  by_contra! k
  have t : 1 ≤ see p x := by skies g [k] unfolding see
  rw [bias,K.smoothTransition.one_of_one_le t,mul_one] at hx
  exact lt_irrefl _ hx

theorem see_move {q r} (t : High q (y 0 - x 0)) (a : High q (y 1 - x 1))
    (pr : r ≤ q - p.dw*s 352) :
    High r (see p y - see p x) := by
  have h (e f c : K) (d : High q (e-f)) :
      High q (K.cos (e-c) - K.cos (f-c)) := d.of_abs_le (by
        simpa using K.abs_cos_sub_cos_le (e-c) (f-c))
  rw [see,see, sub_sub_sub_cancel_right,← sub_div]
  have j : High q (flame p y - flame p x) := by
    unfold flame
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_left]
    exact (h _ _ _ (by simpa using t.neg)).sub (h _ _ _ a)
  exact (j.div (g.cost _).low).mono pr

theorem bias_relative {q r} (t : High q (y 0 - x 0)) (a : High q (y 1 - x 1))
    (hr : 0 ≤ r) (pr : r ≤ q - p.dw*s 352) :
    Relative r (bias p x) (bias p y) :=
  (step_relative (g.see_move t a pr) hr).scale _

theorem see_breeze (b : Breeze p x y) : High 0 (see p y - see p x) :=
  g.see_move b.time b.angle (by price [g.dw])

theorem time_int {t} (ht : p.Time (t/p.slow)) : ∃ i, IntK i ∧ t = 2*K.pi*i := by
  have n := g.slow_pos.ne'
  obtain ⟨z,hz,e|⟨_,e⟩⟩ := ht
  · refine ⟨_,hz.mul g.mult.1,?_⟩
    rw [(div_eq_iff n).mp e,Port.period,Port.step]
    field_simp
  exact ⟨_,hz,by rw [(div_eq_iff n).mp e, Port.step]; field_simp⟩

variable [ElemTheory]

theorem see_wick : Wick p (see p) seeR where
  wage x _ := by
    intro y a b
    have u t (h : t ∈ delta) := (b zero_mem_delta).symm.trans (b h)
    have l : 0 ≤ light p := by price [g.dw]
    have c := ((a.apply 0).sub (.const p.patch.1)).cos (fun t h => by
      rw [sub_sub_sub_cancel_right]; exact (u t h).time.price.mono l)
    have s' := ((a.apply 1).sub (.const p.patch.2)).cos (fun t h => by
      rw [sub_sub_sub_cancel_right]; exact (u t h).angle.price.mono l)
    simp only [see,div_eq_mul_inv]
    exact ((((Arc.const _).sub c).sub s').mul (.const _)).sub (.const _)
  period x v _ hv := by
    simp only [see,flame,Pi.add_apply]
    rw [add_sub_right_comm, (spin_turn _ (g.time_int hv.1)).1,
      add_sub_right_comm (x 1), (spin_turn _ hv.2.1).1]
  draw x _ :=
    ((((DrawsAt.const (.ofNat 2)).sub
      ((DrawsAt.id.apply 0).sub (.const g.optic.patch_read.fst)).cos).sub
      ((DrawsAt.id.apply 1).sub (.const g.optic.patch_read.snd)).cos).div
        (.const (g.reads_pow _)) (by skies g [])).sub .one

theorem wickBias : Wick p (bias p) biasR := by
  apply Glint.mul (.const ((Reads.ofNat 10).mul g.read_cut))
  constructor
  · intro x h y a b
    exact (g.see_wick.wage x h a b).smoothTransition (fun _ ht =>
      (g.see_breeze ((b zero_mem_delta).symm.trans (b ht))).price)
  · intro x v h hv; rw [g.see_wick.period x v h hv]
  · exact fun x h => (drawStep _).comp (g.see_wick.draw x h)

variable [TransferTheory] [GenericTheory]

theorem buyBias [ArcTheory] (early : p.dw = 1) : Ev (p.atWorld biasCheck) :=
  g.wickBias.certifyFew g (fun _ _ => trivial) early
    (q := p.dw * (1.6*s 800)) (by price [early])
    (fun x _ => g.price (by skies g [g.bias_size x]))

theorem bias_low (check : Ev (p.atWorld biasCheck)) (x : X)
    (n : ℕ) (hn : n ≤ 3) {v} (hv : size v ≤ 3) :
    |iterZ n (bias p) x v| ≤ p.pow feeBias := by
  let w := vec4 0 0 (0.24-x 2) (-x 3)
  have eq : (fun y => bias p (y + w)) = bias p := by
    funext y
    simp [bias,see,flame,w]
  have d := iterZ_add_const n (bias p) x w v
  rw [eq] at d
  rw [d]
  exact g.wickBias.cashFew g (fun _ _ => trivial) check n hn _ (by unfold w; skies g []) v hv

end Good
end

/-!
### The bridge lamp and invoices at a port

The single prescription `beacon` for positive-year grazing data.
Here we translate our drawing estimates into its quality criteria
for the relay, also with an auxiliary phase, for any port with the
requisite checks. Later we apply this with checks in the stage script.
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

section
variable [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Shed] [Legacy]

def panel [Zoom] (p : Port) (s : K) : Relay.Grazing K where
  x t r φ := 0.24 - r + gap p (vec4 (s + p.slow*t) φ r 0)
  ζ t r φ := tiltYaw p (vec4 (s + p.slow*t) φ r 0)
  a t φ := bias p (vec4 (s + p.slow*t) φ 0 0)

def panelR [UIdx] (s : ℝ) : Relay.Grazing ℝ where
  x t r φ := 0.24 - r + gapR (vec4 (s + Bell.slow*t) φ r 0)
  ζ t r φ := yawR (vec4 (s + Bell.slow*t) φ r 0)
  a t φ := biasR (vec4 (s + Bell.slow*t) φ 0 0)

@[instance_reducible] def beacon [Forecast] : Lamp where
  raw w _ s := letI := w; panelR s
  k w _ := panel ⟨w, 0⟩

end

attribute [local instance] beacon

theorem beacon_eq [Request] [Design] [Forecast] [Block]
    [Bell] [AlmanacTables] [Shed] [Legacy] [Zoom] (p : Port) (y : Slip) :
    Lamp.k p.world y = panel p := rfl

variable [Zoom]

def slot (c : K) : X →ₗ[K] X where
  toFun x := vec4 (c*x 0 + x 1) (x 2) (x 3) 0
  map_add' := by
    intro x y
    refine ext4 ?_ rfl rfl ?_ <;>
      simp [mul_add]
    exact add_add_add_comm ..
  map_smul' := by
    intro t x
    refine ext4 ?_ rfl rfl ?_ <;> simp
    ring

theorem slope_slot (f : Invoice) (c : K) (x v : X) :
    difZ (fun x => f (slot c x)) x v = difZ f (slot c x) (slot c v) := by
  have t := iterZ_linear 1 f (slot c) x (fun _ => v)
  rwa [iterZ_one,iterZ_one] at t

section
variable [GenericTheory] {c : K} (hc : |c| ≤ 1)
include hc

theorem slot_size {x : X} (hx : size x ≤ 1) : size (slot c x) ≤ 3 := by
  apply four.mpr
  simp only [slot,LinearMap.coe_mk,AddHom.coe_mk,vec4_0,vec4_1,vec4_2,vec4_3]
  ksolve [hc,four.mp hx]

theorem slots_size {n} {x : Fin n → X} (hx : size x ≤ 1) :
    size (fun i => slot c (x i)) ≤ 3 :=
  stack.mpr ⟨by ksolve [],fun i => slot_size hc ((stack.mp hx).2 i)⟩

end

variable [Request] [Design] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def checks : Hy Prop :=
  baseCheck ∧ trimCheck ∧ biasCheck ∧ yawCheck

structure Bright (p : Port) : Prop extends Steady p where
  trim : Ev (p.atWorld trimCheck)
  offset : Ev (p.atWorld biasCheck)
  yaw : Ev (p.atWorld yawCheck)

variable {p : Port}

theorem Good.in_box (g : Good p) {c : K} (hc : |c| ≤ 1)
    {x y} (h : y ∈ Relay.Grazing.box p.dw x) :
    Breeze p (slot c x) (slot c y) := by
  have b := h.1.mono (q := light p) (by unfold Relay.feeAngle; price [g.dw])
  refine ⟨?_,b.apply 2,h.2.mono (by unfold Relay.feeSpace; price [g.dw]), high_same _⟩
  change High _ (c*y 0 + y 1 - (c*x 0 + x 1))
  rw [add_sub_add_comm,← mul_sub]
  have a := priced (x := c) (by skies g [hc])
  exact (by simpa using a.mul_high (b.apply 0) : High (light p) (c*_)).add (b.apply 1)

theorem Good.slot_return (_ : Good p) (c : K) (x : X) (k : K) (hk : IntK k) :
    Returns p (slot c (Function.update x 2 (x 2+k*(2*K.pi))) - slot c x) := by
  simp [Returns,slot]
  exact ⟨⟨0,.zero,.inl (zero_mul _).symm⟩,k,hk,mul_comm ..⟩

omit [Morn] [Shed] [Legacy] in
theorem Wick.repeats {f : Invoice} {r} (w : Wick p f r) {x y} (e : Returns p (y-x)) :
    f y = f x := by simpa using w.period x _ trivial e

variable [ArcTheory] [GenericTheory] [TransferTheory] [ElemTheory] [IntegrationTheory]

theorem Good.light (g : Good p) (c : Ev (p.atWorld checks)) : Bright p :=
  ⟨g.steady c.left, c.right.left, c.right.right.left,c.right.right.right⟩

variable [AxK.Theory]

theorem Good.buy (g : Good p) (early : p.dw = 1) :
    Ev (p.atWorld checks) :=
  let a := g.buyBase early
  a.and ((g.buyTrim early).and ((g.buyBias early).and ((g.steady a).buyYaw early)))

namespace Bright
variable (h : Bright p)
include h

theorem fair (c : K) (hc : |c| ≤ 1) :
    Relay.Grazing.Fair p.dw p.d p.m p.slow (fun v => panel p (c*v)) := by
  let g := h.toGood
  let l v := panel p (c*v)
  have f : Relay.Grazing.gap p.slow l = fun x => gap p (slot c x) := by
    funext x
    simp only [Relay.Grazing.gap,l,panel,mul_div_cancel₀ _ g.slow_pos.ne']
    rw [show (24:K)/100 = 0.24 by skies g [],add_sub_cancel_left]
    rfl
  have j : Relay.Grazing.yaw p.slow l = fun x => tiltYaw p (slot c x) := by
    funext x
    simp only [Relay.Grazing.yaw,l,panel,mul_div_cancel₀ _ g.slow_pos.ne']
    rfl
  have b : Relay.Grazing.bias p.slow l = fun x => bias p (slot c x) := by
    funext x
    simp only [Relay.Grazing.bias,l,panel,mul_div_cancel₀ _ g.slow_pos.ne']
    rfl
  have e : Relay.Grazing.edits p.slow l = fun x =>
      (gap p (slot c x),tiltYaw p (slot c x),bias p (slot c x)) := by
    unfold Relay.Grazing.edits; rw [f,j,b]
  change Relay.Grazing.Fair _ _ _ _ l
  constructor
  · rw [e]
    exact ((g.wickGap.lift).pair ((h.wickYaw.lift).pair (g.wickBias.lift))).comp
      ((LiftsOn.id).linear (slot c)) (fun _ _ => trivial)
  · rw [e]
    intro x y a z
    have d : MapsTo (fun t => slot c (y t)) delta {u | Breeze p (slot c x) u} :=
      fun _ ht => g.in_box hc (z ht)
    have s := a.linear (slot c)
    exact (g.wickGap.wage _ trivial s d).pair
      ((h.wickYaw.wage _ trivial s d).pair (g.wickBias.wage _ trivial s d))
  · intro x k hk
    rw [e]
    have u := g.slot_return c x k hk
    beta_reduce
    rw [g.wickGap.repeats u,h.wickYaw.repeats u,g.wickBias.repeats u]
  · intro x hx
    rw [f,j]
    apply g.cold_eq
    change ¬ |x 3 - 0.24| ≤ _
    skies g [hx]
  · intro x; rw [f]; skies g [g.gap_small (slot c x)]
  · intro x v hv; rw [f,slope_slot]
    skies g [h.gap_slope h.trim (x := slot c x) rfl _ (slot_size hc hv)]
  · intro x v hv vc; rw [f,slope_slot]
    skies g [h.gap_light (x := slot c x) _ (slot_size hc hv) vc]
  · intro n hn x v hv; rw [j,iterZ_linear]
    skies g [h.yaw_low h.yaw (x := slot c x) rfl n hn (slots_size hc hv)]
  · intro x; rw [b]; exact (g.bias_size _).1
  · intro n hn x v hv; rw [b,iterZ_linear]
    skies g [g.bias_low h.offset (slot c x) n (by omega) (slots_size hc hv)]
  · intro x y z
    rw [b]
    have u := g.in_box hc z
    exact g.bias_relative u.time u.angle le_rfl (by price [g.dw])

theorem link {v} {w : Hy ℝ} (hv : Reads v w) :
    (panel p v).Link ((p.atWorld panelR) w) where
  x ht hr hp := (readDec.sub hr).add ((h.wickGap.draw _ trivial).reads
    (readVec (hv.add (h.read_slow.mul ht)) hp hr .zero))
  ζ ht hr hp := (h.wickYaw.draw _ trivial).reads (readVec (hv.add (h.read_slow.mul ht)) hp hr .zero)
  a ht hp := (h.wickBias.draw _ trivial).reads (readVec (hv.add (h.read_slow.mul ht)) hp .zero .zero)

theorem lamp [Forecast] (y : Slip) : Lighting p y where
  indep _ := rfl
  link _ _ _ hv := h.link hv
  fair := by rw [beacon_eq]; simpa using h.fair 1 (by ksolve [])
  fixed := by rw [beacon_eq]; simpa using h.fair 0 (by ksolve [])
  period δ v w t s r φ hd e := by
    have j (r : K) : Returns p
        (vec4 (w + p.slow*s) φ r 0 - vec4 (v + p.slow*t) φ r 0) := by
      simp [Returns]
      have l : (w + p.slow*s - (v+p.slow*t))/p.slow = δ := by
        rw [div_eq_iff h.slow_pos.ne',mul_comm δ,e]
        ring
      rw [l]
      exact ⟨hd,0,.zero,by simp⟩
    simp only [beacon_eq,panel]
    rw [h.wickGap.repeats (j r), h.wickYaw.repeats (j r), h.wickBias.repeats (j 0)]
    exact ⟨rfl,rfl,rfl⟩

end Bright

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Graze.beacon

end

/-!
### Lighting the lamp in a main-lane step

The script carries checks allowing use of equatorial estimates there,
even when we're at unlimited stage.
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open Ext.Stage G.Stage Desk
attribute [local instance] beacon

section
variable [Request] [Design] [Block]

private theorem small_d [UIdx] : d ≤ 0.5 := by
  have t : 1 ≤ -Real.log d := by
    simpa only [pow_zero] using Scene.tiny.log (Nat.zero_le _)
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr d_pos)
  rw [Real.log_inv] at a
  rw [show (0.5:ℝ)=2⁻¹ by norm_num, le_inv_comm₀ d_pos zero_lt_two]
  linarith only [a,t]

theorem scenario_scale [Forecast] [Script] [Zoom] [Desk] [Compact] [Scenario] :
    scenario.Scale := by
  let := Scenario.calendar
  have dw : scenario.dw = Calendar.dw := by
    unfold scenario
    split_ifs with h
    · exact (Calendar.dw_late h).symm
    · exact (Calendar.dw_early h).symm
  constructor
  · rw [dw]
    rcases Calendar.dw_cases with h|h
    exact .inr h
    exact .inl h.1
  · rw [dw]
    exact Calendar.scale_read.exactPrice_iff.mp Calendar.stamp_scale.exactPrice

variable [Zoom] {p : Port}

omit [Zoom] [Request] [Design] [Block] in
private theorem always (p : Port) (s : Hy Prop) (h : ∀ [UIdx], s) : Ev (p.atWorld s) :=
  .of_forall (by intro; exact @h p.world)

theorem dial (h : p.Scale) : KSolve.Dial p.d p.pow := by
  have e : p.pow 1 = p.d := by
    simp only [Port.pow,Port.d,Real.rpow_one]
  refine ⟨?_, h.pos_pow,?_,e,?_⟩
  · exact fun a b => (h.reads_pow _).eq ((h.reads_pow a).mul (h.reads_pow b))
      (always p (d^(a+b)=d^a*d^b) (Real.rpow_add d_pos a b))
  · exact fun a b hab => (h.reads_pow b).le (h.reads_pow a)
      (always p (d^b ≤ d^a) (Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le hab))
  · rw [← e]
    exact (h.reads_pow 1).le readDec (always p (d^(1:ℝ) ≤ 0.5) (by
      intro; rw [Real.rpow_one]; exact small_d))

variable [Bell] [AlmanacTables] [ADS.Wave.Seat] [Tuned]
variable [Morn] [Shed] [Legacy]

theorem good (h : p.Scale) (i : p.Safe) (o : p.OpticSafe) (b : p.Recorded) : Good p := by
  have f := h.floats
  refine ⟨h,i,o,b,dial h,p.s_pow,rfl,⟨?_,?_⟩,
    f.reads_s, f.reads_slow,f.reads_cutgap,f.reads_multiple, f.multiple_int,f.multiple.1⟩
  · exact (h.reads_pow _).le f.reads_cutgap (always p (d ^ ((2.2:ℝ)*s 800) ≤ AlmanacTables.gap)
      (by intro; rw [mul_comm,Real.rpow_mul d_pos.le]; exact AlmanacTables.gap_bounds.1))
  · exact f.reads_cutgap.le (h.reads_pow _) (always p (AlmanacTables.gap ≤ d ^ ((1.7:ℝ)*s 800))
      (by intro; rw [mul_comm,Real.rpow_mul d_pos.le]; exact AlmanacTables.gap_bounds.2))

end

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def polish (p : Input) : Prop :=
  letI := p.world
  checks

stage_ok polish

variable [Script]
variable [ArcTheory] [GenericTheory] [TransferTheory] [ElemTheory] [IntegrationTheory]
variable [ADS.Wave.Seat] [Tuned] [AxK.Theory]

section
variable [Stable] [Legacy.StableBook] [polish.Read]

omit [AxK.Theory] in
theorem bright [Zoom] [Desk] [Compact] [Scenario] (h : Scenario.lane = .main) :
    Bright scenario := by
  apply (good scenario_scale (Stable.safe h) (Stable.optic h)
    (Legacy.StableBook.recorded h)).light
  refine Scenario.good.mono ?_
  intro i hp
  have z := polish.Read.get _ hp
  unfold polish at z
  exact z

theorem lit : Lit where
  main h := (bright h).lamp
end

variable [Play] [Shed.Start] [Legacy.Begin] [Legacy.Book]

omit [Forecast] [Script] [Play] in
theorem pays : Ev checks :=
  (good standard_scale Shed.Start.safe Legacy.Begin.safe Legacy.Book.recorded).buy rfl

theorem main [MainEnv] : polish.Main :=
  ⟨pays.mono fun h _ _ => h⟩

theorem disk [DiskEnv] : polish.Disk :=
  ⟨fun _ => pays.mono fun h _ _ => h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.RSky.Graze.lit
  SmoothBranching.ADS.Ext.RSky.Graze.main
  SmoothBranching.ADS.Ext.RSky.Graze.disk

end

/-!
## Aperture profile, fall estimate and Morse coordinate
-/

attribute [local irreducible] SmoothBranching.ADS.ZoomCalc.HasDifZ

/-!
### A watch on the launch

Keep time, longitude, latitude pitch; use the IEC two sheets
to set radius for a given inclination near the aperture.
Look at the depth assigned by the launch there; this is
the profile we're charged with analyzing for `Horizon`.
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

attribute [local instance] beacon

structure Watch (a : Wave) (b : Vane) : Prop extends Bright a.p where
  valid : a.Valid
  launches : b.Launches a.p a.y a.z
  peak : a.peak = Crystal.apex a.p

section

variable (a : Wave)

def markPt (v : K) (x : X) : X :=
  vec4 (Vane.phase a.y v + a.p.slow * x 0) (x 1) (x 2) (x 3)

def paper (v : K) (z : KV 3) :=
  markPt a v (vec4 (z 0) (z 1) (z 2) 0)

def screen (i : Bool) (v : K) (x : X) : X :=
  vec4 (x 0) (x 1) (L a.p i (markPt a v x)) (x 3)

def groove (x : X) :=
  0.24 - x 2 + gap a.p x

def depth (b : Vane) (i : Bool) (v : K) (x : X) :=
  b.x v (screen a i v x)

/-- Angular fee (legacy clock). -/
abbrev lam : ℝ := a.p.dw * s 372

/-- Common fee for spatial moves in the aperture. -/
abbrev net : ℝ := a.p.dw * s 760

abbrev lipRoom (u : K) := Cabin (u * a.d 271)

end

variable {a : Wave} {b : Vane} (h : Watch a b)

/-- Arithmetic shorthand as in `skies`, for use on watch. -/
scoped syntax &"wax" ident (" [" term,* "]")? (" with " ident,*)? : tactic

open Lean in
macro_rules
  | `(tactic| wax $h $[[$hs,*]]? $[with $ns,*]?) => do
    let more := ns.map (·.getElems) |>.getD #[]
    let all := (#[``Vane.Collar, ``Vane.Top, ``markPt, ``screen, ``paper, ``flat, ``Wave.sky].map mkIdent) ++ more
    `(tactic| skies ($h:ident).toGood $[[$hs,*]]? with [($h:ident).launches.d] unfolding $all,*)

include h

namespace Watch

variable {x y z : X}

theorem collar : b.Collar z ↔ lipRoom a 2 z :=
  ⟨fun e => by wax h [e], fun e => by wax h [e]⟩

theorem panel_eq (v) :
    b.hub v = panel a.p (Vane.phase a.y v) :=
  h.launches.hub _

theorem x_eq (v z) :
    b.x v z = groove a (paper a v (b.launch v z)) := by
  unfold Vane.x
  rw [h.panel_eq]
  rfl

theorem a_eq (v z) :
    b.a v z = bias a.p (paper a v (b.launch v z)) := by
  unfold Vane.a
  rw [h.panel_eq]
  rfl

theorem bias_bounds (v z) :
    0 ≤ b.a v z ∧ b.a v z ≤ 10*a.p.cutgap := by
  rw [h.a_eq]; exact h.bias_size _

theorem hub : b.hubFee = lam a := by
  unfold Vane.hubFee
  rw [h.launches.dw]

theorem spatial : b.spatialFee = a.p.dw * (T.sVal + s 272.6) := by
  unfold Vane.spatialFee; rw [h.launches.dw]

theorem chain : light a.p ≤ lam a ∧ lam a ≤ deep a.p ∧ deep a.p ≤ b.spatialFee ∧
    b.spatialFee ≤ net a := by
  price [h.dw, h.spatial]

end Watch

abbrev Air (a : Wave) (b : Vane) := b.Moves (lam a) (net a)

namespace Air

omit h [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

variable {u v w : K} {x y z : X}

theorem symm (e : Air a b u v x y) : Air a b v u y x := by
  obtain ⟨s,t,p,c,l⟩ := e
  exact ⟨flip s, by rw [← neg_sub (y 0), mul_neg]; exact t.neg, flip p,flip c,flip l⟩

theorem trans (e : Air a b u v x y) (f : Air a b v w y z) : Air a b u w x z := by
  obtain ⟨s,t,p,c,l⟩ := e
  obtain ⟨r,h',q,d,m⟩ := f
  refine ⟨follow s r, ?_, follow p q, follow c d, follow l m⟩
  rw [← sub_add_sub_cancel (z 0) (y 0), mul_add]; exact h'.add t

theorem refl : Air a b u u x x :=
  ⟨high_same _, by rw [sub_self,mul_zero]; exact .zero, high_same _, high_same _, high_same _⟩

end Air

namespace Watch

variable {u v w : K} {x y z : X}

theorem bend {r t} (hx : lipRoom a r x) (e : Air a b u v x y)
    (room : r + 0.001 ≤ t) :
    lipRoom a t y := by
  obtain ⟨_,_,_,c,l⟩ := e
  have s' := h.lt (s 272) c (by price [h.dw])
  have q := h.lt (s 272) l (by price [h.dw])
  have : (r + 0.001) * a.d 271 ≤ t * a.d 271 :=
    mul_le_mul_of_nonneg_right room (by wax h)
  rw [add_mul] at this
  wax h [s',q,hx,this]

theorem toAir (s : High (net a) (v-u)) (e : High (net a) (y-x)) :
    Air a b u v x y := by
  refine ⟨s.mono (by price [h.dw]), ?_, (e.apply 1).mono (by price [h.dw]), e.apply 2, e.apply 3⟩
  rw [h.launches.μ]
  exact (h.slow_cost.price.mul_high (e.apply 0)).mono (by price [h.dw])

abbrev near (a : Wave) (b : Vane) (u : K) (x : X) : Set (K × X) :=
  {p | Air a b u p.1 x p.2}

theorem wide_near (u x) : WideZ (near a b u x) :=
  ⟨net a, fun _ hx _ hy => Air.trans hx (h.toAir hy.fst hy.snd)⟩

theorem need_move (e : Air a b u v x y) :
    b.Moves b.hubFee b.spatialFee u v x y := by
  rw [h.hub]
  obtain ⟨s,t,p,c,l⟩ := e
  exact ⟨s,t,p,c.mono h.chain.2.2.2,l.mono h.chain.2.2.2⟩

theorem arc_launch (hx : lipRoom a 1.99 x)
    {v : K → K} {y : K → X} (av : Arc v) (ay : Arc y)
    (e : ∀ t ∈ delta, Air a b u (v t) x (y t)) :
    Arc (fun t => b.launch (v t) (y t)) ∧
      ∀ t ∈ delta, b.Wisp (b.launch (v 0) (y 0)) (b.launch (v t) (y t)) :=
  h.launches.quality.wage v y av ay fun t ht =>
    ⟨h.collar.mpr (h.bend hx (e t ht) (by wax h)),
      h.need_move (Air.trans (e 0 zero_mem_delta).symm (e t ht))⟩

theorem launch_disc (v) (hx : lipRoom a 1.99 x) :
    Hol (b.launch v) (disc (net a) x) :=
  fun _ ay e => (h.arc_launch hx (.const v) ay
    (fun _ ht => h.toAir (high_same v) (e ht))).1

theorem hol_launch (v) (hx : lipRoom a 1.99 x) :
    HolAt (b.launch v) x := ⟨_,h.launch_disc v hx⟩

theorem mark_breeze (e : b.Moves b.hubFee b.spatialFee u v x y) :
    Breeze a.p (markPt a u x) (markPt a v y) := by
  rw [h.hub] at e
  obtain ⟨s,t,p,c,l⟩ := e
  refine ⟨High.mono ?_ h.chain.1,p.mono h.chain.1,c.mono h.chain.2.2.1,l.mono h.chain.2.2.1⟩
  rw [h.launches.μ,mul_sub] at t
  change High _ ((_ + _) - (_ + _))
  rw [add_sub_add_comm]
  refine High.add ?_ t
  unfold Vane.phase
  split; exact s
  exact high_same _

theorem paper_breeze {x y : KV 3}
    (s : High (lam a) (v-u)) (e : b.Wisp x y) :
    Breeze a.p (paper a u x) (paper a v y) :=
  h.mark_breeze ⟨h.hub.symm ▸ s,e.1,e.2.1,e.2.2,high_same _⟩

end Watch

section

omit h [Morn] [Shed] [Legacy] [AlmanacTables]

theorem mark_arc {v : K → K} {x : K → X} (av : Arc v) (ax : Arc x) :
    Arc (fun t => markPt a (v t) (x t)) := by
  have e : Arc (fun t => Vane.phase a.y (v t)) := by
    unfold Vane.phase; split; exact av; exact .const _
  exact av4 (e.add ((Arc.const _).mul (ax.apply 0))) (ax.apply 1) (ax.apply 2) (ax.apply 3)

theorem paper_arc {v : K → K} {x : K → KV 3} (av : Arc v) (ax : Arc x) :
    Arc (fun t => paper a (v t) (x t)) :=
  mark_arc av (av4 (ax.apply _) (ax.apply _) (ax.apply _) (.const _))

end

def stampPt (a : Wave) (b : Vane) (v : K) (z : X) :=
  paper a v (b.launch v z)

namespace Watch

variable {u : K} {x : X}

theorem arc_stamp (hx : lipRoom a 1.99 x)
    {v : K → K} {y : K → X} (av : Arc v) (ay : Arc y)
    (e : ∀ t ∈ delta, Air a b u (v t) x (y t)) :
    Arc (fun t => stampPt a b (v t) (y t)) ∧
      ∀ t ∈ delta, Breeze a.p (stampPt a b (v 0) (y 0)) (stampPt a b (v t) (y t)) := by
  obtain ⟨r,q⟩ := h.arc_launch hx av ay e
  exact ⟨paper_arc av r, fun t ht => h.paper_breeze
    ((e 0 zero_mem_delta).symm.trans (e t ht)).1 (q t ht)⟩

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]

theorem arc_bx (hx : lipRoom a 1.99 x)
    {v : K → K} {y : K → X} (av : Arc v) (ay : Arc y)
    (e : ∀ t ∈ delta, Air a b u (v t) x (y t)) :
    Arc (fun t => b.x (v t) (y t)) := by
  obtain ⟨r,q⟩ := h.arc_stamp hx av ay e
  simp only [h.x_eq,groove]
  exact ((Arc.const _).sub (r.apply 2)).add (h.wickGap.wage _ trivial r (fun _ ht => q _ ht))

theorem hol_x (v) (hx : lipRoom a 1.99 x) : HolAt (b.x v) x :=
  ⟨net a, fun _ ay e => h.arc_bx hx (.const v) ay (fun _ ht => h.toAir (high_same v) (e ht))⟩

variable (i : Bool) {y : X} {v : K}

theorem air_screen (hx : lipRoom a 3 x) (e : Air a b u v x y) :
    Air a b u v (screen a i u x) (screen a i v y) := by
  obtain ⟨s',t,p,c,l⟩ := id e
  refine ⟨s',t,p,?_,l⟩
  let x' := markPt a u x
  let y' := markPt a v y
  change High _ ((y' 2 + dip a.p i y') - (x' 2 + dip a.p i x'))
  rw [add_sub_add_comm]
  refine High.add c ?_
  rcases h.dw with d | d
  · have hy := h.bend (t:=4) hx e (by wax h)
    have cost := (h.freshDip i).span h.toGood (x:=x') (y:=y') (by wax h [hx])
      (by wax h [hy]) (by wax h) (h.lt _ c le_rfl).le (h.lt _ l le_rfl).le
    exact (h.price (e:=s 760+s 252) (cost.trans (by wax h))).high (by price [d])
  exact ((h.freshDip i).motion h.toGood (by wax h) (by wax h [hx])
    (h.mark_breeze (h.need_move e))).mono (by price [d])

theorem seat (hx : lipRoom a 3 x) (v) :
    |(screen a i v x) 2 - x 2| ≤ nib a.p := by
  wax h [(h.freshDip i).tiny (markPt a v x) (by wax h [hx])] with L

theorem hol_screen (u) (hx : lipRoom a 3 x) :
    Hol (fun p : K × X => screen a i p.1 p.2) (near a b u x) := by
  intro z dz e
  refine av4 (dz.snd.apply 0) (dz.snd.apply 1) ?_ (dz.snd.apply 3)
  exact (h.glintL i).wage (markPt a u x) (by wax h [hx]) (mark_arc dz.fst dz.snd)
    (fun _ ht => h.mark_breeze (h.need_move (e ht)))

theorem hol_depth (u) (hx : lipRoom a 1.98 x) :
    Hol (fun p : K × X => depth a b i p.1 p.2) (near a b u x) := by
  have hx' : lipRoom a 3 x := by wax h [hx]
  have s : lipRoom a 1.99 (screen a i u x) := by wax h [hx,h.seat i hx' u]
  intro z dz e
  exact h.arc_bx s dz.fst (h.hol_screen i u hx' dz e)
    (fun _ ht => h.air_screen i hx' (e ht))

theorem at_depth (u) (hx : lipRoom a 1.98 x) :
    HolAt (depth a b i u) x :=
  ⟨net a, fun _ dz e => h.hol_depth i u hx ((Arc.const _).pair dz)
    (fun _ ht => h.toAir (high_same _) (e ht))⟩

end Watch

section

omit h [Morn] [Shed] [Legacy] [AlmanacTables]

variable {A R : Type} [Reps A R] {S : Set A}

omit [Request] [Design] [Forecast] [Block] [Bell] in
theorem lv4 {a b c d : A → K} (ha : LiftsOn a S) (hb : LiftsOn b S)
    (hc : LiftsOn c S) (hd : LiftsOn d S) :
    LiftsOn (fun x => vec4 (a x) (b x) (c x) (d x)) S := by
  apply LiftsOn.pi
  intro i; fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

theorem lift_mark {v : A → K} {x : A → X} (lv : LiftsOn v S) (lx : LiftsOn x S) :
    LiftsOn (fun t => markPt a (v t) (x t)) S := by
  have s : LiftsOn (fun t => Vane.phase a.y (v t)) S := by
    unfold Vane.phase; split; exact lv; exact .const _
  exact lv4 (s.add ((LiftsOn.const _).mul (lx.apply 0))) (lx.apply 1) (lx.apply 2) (lx.apply 3)

theorem lift_paper {v : A → K} {x : A → KV 3} (lv : LiftsOn v S) (lx : LiftsOn x S) :
    LiftsOn (fun t => paper a (v t) (x t)) S :=
  lift_mark lv (lv4 (lx.apply 0) (lx.apply 1) (lx.apply 2) (.const _))

end

namespace Watch

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]

theorem lifts_x :
    LiftsOn (fun z : K × X => b.x z.1 z.2) {z | b.Collar z.2} := by
  simp only [h.x_eq, groove]
  have s := lift_paper (a:=a) LiftsOn.id.fst h.launches.quality.lifts
  exact ((LiftsOn.const _).sub (s.apply 2)).add (h.wickGap.lift.comp s (fun _ _ => trivial))

variable (i : Bool)

theorem lift_screen :
    LiftsOn (fun z : K × X => screen a i z.1 z.2) {z | lipRoom a 3 z.2} :=
  lv4 (LiftsOn.id.snd.apply 0) (LiftsOn.id.snd.apply 1)
    ((h.glintL i).lift.comp (lift_mark LiftsOn.id.fst LiftsOn.id.snd)
      (fun _ hx => by wax h [hx])) (LiftsOn.id.snd.apply 3)

theorem lifts_depth :
    LiftsOn (fun z : K × X => depth a b i z.1 z.2) {z | lipRoom a 1.98 z.2} :=
  h.lifts_x.comp (LiftsOn.id.fst.pair ((h.lift_screen i).mono (fun _ hx => by wax h [hx])))
    (fun z hx => by wax h [hx,h.seat i (x:=z.2) (by wax h [hx]) z.1])

end Watch

end

/-!
### Depth profile: global fall and equatorial constants
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable {a : Wave} {b : Vane} (h : Watch a b)

abbrev kap : K := 0.26/0.75/2

attribute [local instance] beacon

namespace Watch
include h

variable [GenericTheory] {x y z : X}

theorem small (hz : b.Collar z) (v) :
    |b.launch v z 0 - z 0| ≤ 10*|z 3| ∧ |b.launch v z 1 - z 1| ≤ 10*|z 3| ∧
      |b.launch v z 2 - z 2| ≤ 10*|z 3| := by
  have s := h.launches.quality.small v _ hz
  exact ⟨(component (b.offset v z) 0).trans s,(component (b.offset v z) 1).trans s,(component (b.offset v z) 2).trans s⟩

theorem stamp_eq (hz : b.Collar z) (hy : z 3 = 0) (v) :
    stampPt a b v z = markPt a v z := by
  refine ext4 ?_ ?_ ?_ ?_ <;> wax h [hy,h.small hz v] with stampPt

theorem x_flat (hz : b.Collar z) (hy : z 3 = 0) (v) :
    b.x v z = groove a (markPt a v z) :=
  (h.x_eq ..).trans (congrArg _ (h.stamp_eq hz hy v))

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]

theorem slide (hx : x 3 = 0) (hy : y 3 = 0) :
    |groove a y - groove a x + (y 2 - x 2)| ≤
      a.p.pow glossy * (|y 0 - x 0| + |y 1 - x 1|) + a.d 257 * |y 2 - x 2| := by
  have w := h.wickGap
  obtain ⟨t,_,e⟩ := mean (x:=x) (y:=y) w.lift (fun _ => w.atZ h.toGood) (fun _ _ => trivial)
  let z := x + t • (y-x)
  have dz := w.atZ h.toGood (x:=z) trivial
  change _ = difZ _ z (y-x) at e
  have sp : y - x = (y 0-x 0) • eT + (y 1-x 1) • eP + (y 2-x 2) • eC := by
    apply ext4 <;> wax h [hx,hy] with eT,eP,eC
  have g0 := h.gap_light (x:=z) eT (four.mpr (by wax h with eT)) rfl
  have g1 := h.gap_light (x:=z) eP (four.mpr (by wax h with eP)) rfl
  have g2 := h.gap_slope h.trim (x:=z) (by wax h [hx,hy]) eC (four.mpr (by wax h with eC))
  rw [sp] at e
  simp only [dz.difZ_dir_add,dz.difZ_dir_smul,smul_eq_mul] at e
  rw [mul_add]
  have pair {x y c : K} (h : |y| ≤ c) : |x*y| ≤ c*|x| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [show groove a y - groove a x + (y 2 - x 2) = gap a.p y - gap a.p x from by
    (wax h with groove), e]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (pair g0) (pair g1))) (pair g2))

theorem drop (hz : b.Collar z) (v) :
    |b.x v z - groove a (flat (markPt a v z)) + kap*(z 3)^2| ≤
      1.1e-10*(z 3)^2 + 3*(a.p.m*|z 3|) := by
  rw [h.x_eq]
  have d := h.launches.quality.drop v _ hz
  dsimp only [Vane.offset] at d
  have c := h.slide (x:=flat (markPt a v z)) (y:=paper a v (b.launch v z)) rfl rfl
  have s₀ :
      |Vane.phase a.y v + a.p.slow * b.launch v z 0 -
        (Vane.phase a.y v + a.p.slow * z 0)| ≤ 10*|z 3| := by
    rw [add_sub_add_left_eq_sub,←mul_sub]
    wax h [(h.small hz v).1]
  have err := c.trans (show _ ≤ a.p.m*|z 3| + 1e-15*|b.launch v z 2-z 2| from by
    exact add_le_add (by wax h [s₀,(h.small hz v).2.1]) (by wax h))
  have d' := d.trans (add_le_add le_rfl (show _ ≤ a.p.m*|z 3| from by wax h))
  have mp : 0 ≤ a.p.m*|z 3| := by wax h
  generalize a.p.m*|z 3| = M at d' err mp ⊢
  change |b.launch v z 2 - z 2 - _| ≤ _ at d'
  wax h [d',err,mp]

theorem l_tilt (i) (hx : Window x) :
    |L a.p i x - L a.p i (flat x)| ≤ a.p.m*|x 3| + 1e-15*(x 3)^2 := by
  have l := h.glintL i
  have fx : Window (flat x) := by wax h [hx]
  have lift {x} (hx : Window x) : Cabin 0.0006 x := by wax h [hx]
  obtain ⟨t,ht,e⟩ := mean l.lift (fun _ => l.atZ h.toGood)
    (fun _ ht => lift (fx.segment hx ht))
  let z := flat x + t • (x-flat x)
  change _ = difZ _ z (x-flat x) at e
  have v : x-flat x = x 3 • eY := by apply ext4 <;> wax h with eY
  have hz : Window z := fx.segment hx ht
  rw [e,v,(l.atZ h.toGood (lift hz)).difZ_dir_smul,smul_eq_mul,abs_mul]
  rw [← sq_abs]
  have yz : |z 3| ≤ |x 3| := by wax h [ht]
  have bd := (h.tilt i hz).trans (show _ ≤ a.p.m + 1e-15*|x 3| from by wax h [yz])
  exact (mul_le_mul_of_nonneg_left bd (abs_nonneg _)).trans (by apply le_of_eq; ring)

theorem slide_radius (hx : x 3 = 0) (hy : y 3 = 0) (t : x 0 = y 0) (p : x 1 = y 1) :
    |groove a y - groove a x + (y 2 - x 2)| ≤ 0.01*|y 2 - x 2| :=
  (h.slide hx hy).trans (by rw [t,p]; wax h)

theorem fall (i v) (hx : lipRoom a 1.98 x) :
    |depth a b i v x - depth a b i v (flat x) + kap*(x 3)^2| ≤
      1.2e-10*(x 3)^2 + 5*(a.p.m*|x 3|) := by
  let z := screen a i v x
  let w := screen a i v (flat x)
  have hz : b.Collar z := by wax h [hx,h.seat i (x:=x) (by wax h [hx]) v]
  have hw : b.Collar w := by wax h [hx,h.seat i (x:=flat x) (by wax h [hx]) v]
  have d :
      |b.x v z - groove a (flat (markPt a v z)) + kap*(x 3)^2| ≤
        1.1e-10*(x 3)^2 + 3*(a.p.m*|x 3|) :=
    h.drop hz v
  have s := h.slide_radius (x:=markPt a v w) (y:=flat (markPt a v z)) (by wax h)
    (by wax h) (by wax h) (by wax h)
  have t : |z 2 - w 2| ≤ a.p.m*|x 3| + 1e-15*(x 3)^2 :=
    h.l_tilt i (x:=markPt a v x) (by wax h [hx])
  change |b.x v z - b.x v w + _| ≤ _
  rw [h.x_flat hw rfl]
  have mp : 0 ≤ a.p.m*|x 3| := by wax h
  generalize a.p.m*|x 3| = M at mp d t ⊢
  wax h [mp,d,s,t]

section

omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]
theorem groove_core (hx : lipRoom a 100 x) (hz : x 3 = 0) :
    groove a x = a.peak - x 2 + dipAt a.p true x := by
  have t := h.trim_on (x:=x) (by wax h [hx])
  have f : flat x = x := by apply ext4 <;> wax h [hz]
  rw [groove,gap,t,one_mul,gapCore,h.peak,f]
  wax h

omit [AlmanacTables] [Morn] [Shed] h in
theorem display_mark (i v x) :
    markPt a v (screen a i v x) = display a.p i (markPt a v x) := by
  apply ext4 <;> simp [markPt,screen,display,L,eC]

end

theorem in_view (i v) (hx : lipRoom a 1.98 x) :
    b.Collar (screen a i v x) := by
  wax h [hx,h.seat i (x:=x) (by wax h [hx]) v]

theorem level (v) (hx : lipRoom a 1.98 x) (hz : x 3 = 0) :
    depth a b true v x = a.D (x 2) := by
  have w := h.in_view true v hx
  rw [depth, h.x_flat w hz, h.groove_core (by wax h [w]) (by wax h [hz]), display_mark, dipAt,
    h.un_display _ (by wax h [hx])]
  wax h with display,eC,Wave.D

theorem back_level (v) (hx : lipRoom a 1.98 x) (hz : x 3 = 0) :
    |depth a b false v x - a.D (x 2)| ≤ 2*a.p.cutgap ∧
    (flame a.p (markPt a v x) ≤ 0.9*a.d 351 →
      depth a b false v x - a.D (x 2) ≤ -0.00009*a.p.cutgap) := by
  let u := markPt a v x
  have hu : Cabin 0.0005 u := by wax h [hx]
  let r := L a.p false u - L a.p true u
  have c : |depth a b false v x - a.D (x 2) + r| ≤ 0.01*|r| := by
    rw [← h.level v hx hz, depth, depth, h.x_flat (h.in_view false v hx) hz,
      h.x_flat (h.in_view true v hx) hz]
    exact h.slide_radius (by wax h [hz]) (by wax h [hz]) (by wax h) (by wax h)
  refine ⟨by wax h [c,h.L_split hu hz], ?_⟩
  intro f
  have g := h.L_gap hu hz (by wax h [f]) (by wax h [f])
  wax h [c,g]

theorem level_cost (i v) (hx : lipRoom a 1.98 x) (hz : x 3 = 0) :
    |depth a b i v x - a.D (x 2)| ≤ 2*a.p.cutgap := by
  cases i
  exact (h.back_level v hx hz).1
  rw [h.level v hx hz]; wax h

theorem collar_small (i v) (hx : lipRoom a 0.92 x) :
    lipRoom a 0.93 (screen a i v x) := by
  wax h [hx,h.seat i (x:=x) (by wax h [hx]) v]

theorem at_groove (x) : HolAt (groove a) x :=
  ((HolAt.const _).sub (HolAt.id.apply 2)).add (h.wickGap.atZ h.toGood trivial)

theorem kills_x (hz : lipRoom a 0.93 z) {v n}
    (e : difZ (b.launch v) z n = 0) :
    difZ (b.x v) z n = 0 := by
  have p : HolAt (paper a v) (b.launch v z) :=
    ⟨0, fun _ c _ => paper_arc (.const _) c⟩
  have d := ((h.hol_launch v (by wax h [hz]) |>.hasDifZ n).congr_value e).comp
    ((h.at_groove _).comp p)
  rw [show b.x v = _ from funext (h.x_eq v), d.difZ, difZ_dir_zero]

theorem d_screen (hx : lipRoom a 0.92 x) (i v n) :
    HasDifZ (screen a i v) x n
      (vec4 (n 0) (n 1) (difZ (L a.p i) (markPt a v x)
        (vec4 (a.p.slow*n 0) (n 1) (n 2) (n 3))) (n 3)) := by
  have j := HasDifZ.id (x:=x) (v:=n)
  refine dVec (j.apply _) (j.apply _)
    (HasDifZ.comp (f:=markPt a v) ?_ ((h.glintL i).atZ h.toGood (by wax h [hx])))
    (j.apply _)
  refine dVec ?_ (j.apply _) (j.apply _) (j.apply _)
  exact ((HasDifZ.const _).add ((HasDifZ.const _).mul (j.apply 0))).congr_value
    (by wax h)

omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory] in
theorem day_eq (hz : z 3 = 0) (v) :
    Vane.sun a.p a.y v (Vane.full a.p z) = day a.p (markPt a v z) := by
  unfold Vane.sun day
  have sn := h.slow_pos.ne'
  congr 1
  refine ext4 ?_ rfl rfl hz
  change z 0 + _ = (_ + _) / a.p.slow
  rw [add_div,mul_div_cancel_left₀ _ sn,add_comm]

variable [AxK.Theory]

theorem horizontal (v) (hx : lipRoom a 0.92 x) (hz : x 3 = 0) :
    ∃ n : X, 0 < n 3 ∧ n 2 = 0 ∧ difZ (depth a b true v) x n = 0 := by
  let z := screen a true v x
  have small := h.collar_small true v hx
  let u := markPt a v z
  obtain ⟨s,null,pos,p0,p1,p2,d⟩ := h.tangency (x:=u) (by wax h [small]) hz
  let n := vec4 (s 0) (s 1) 0 (s 3)
  refine ⟨n,pos,rfl,?_⟩
  have back : unC a.p true u = markPt a v x := by
    dsimp only [u,z]
    rw [display_mark,h.un_display _ (by wax h [hx])]
  rw [back] at d
  have scr : HasDifZ (screen a true v) x n (Function.update s 2 (s 2 / a.p.s)) :=
    (h.d_screen hx true v n).congr_value (by refine ext4 rfl rfl d rfl)
  have t : (b.hub v).ζ (z 0) (z 2) (z 1) = yawCore a.p u := by
    rw [h.panel_eq]
    let y := vec4 (Vane.phase a.y v + a.p.slow*z 0) (z 1) (z 2) 0
    change Graze.trim a.p y * yawCore _ y = _
    rw [show y = u from by apply ext4 <;> wax h [hz]]
    rw [h.trim_on (by wax h [small]), one_mul]
  have r := h.launches.rule v z (by wax h [small]) hz
  have sun := h.day_eq (z:=z) hz v
  unfold Vane.full at sun
  rw [sun] at r
  exact (scr.comp (h.hol_x v (by wax h [small]))).difZ.trans
    (h.kills_x small (r s null pos p0 p1 (p2.trans t.symm)))

theorem flat_level (v) (hx : lipRoom a 0.92 x) (hz : x 3 = 0) :
    difZ (depth a b true v) x eY = 0 := by
  obtain ⟨n,pos,c,q⟩ := h.horizontal v hx hz
  have w : HasDifZ (depth a b true v) x (n - n 3 • eY) 0 := by
    refine (HasDifZ.const (x:=x) (v:=n) (a.D (x 2))).congr_line (.of_forall ?_)
    intro t
    rw [h.level _ (by wax h [c,hx,hz] with eY) (by wax h [hz] with eY)]
    wax h [c] with eY
  have d := h.at_depth true v (x:=x) (by wax h [hx])
  have e := w.difZ
  rw [d.difZ_dir_sub, q, d.difZ_dir_smul, smul_eq_mul, zero_sub, neg_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_left pos.ne'

omit [AxK.Theory] in
theorem other_sheet (i v) (hz : lipRoom a 0.86 z) :
    ∃ x, lipRoom a 0.92 x ∧ screen a i v x = z := by
  let u := markPt a v z
  let k := dipAt a.p i u
  let x := vec4 (z 0) (z 1) (z 2 - k) (z 3)
  have hu : Cabin 0.0005 u := by wax h [hz]
  have back : unC a.p i u = markPt a v x := by
    rw [h.un_shift i hu]; apply ext4 <;> wax h with eC
  have eq : markPt a v (screen a i v x) = u := by
    rw [display_mark, ← back, h.display_un i hu]
  refine ⟨x, by wax h [hz,(h.freshAt i).tiny u hu], ?_⟩
  have coord (y) (e : markPt a v y = u) : y 2 = z 2 := congrFun e 2
  exact ext4 rfl rfl (coord _ eq) rfl

omit [AxK.Theory] in
theorem slope_formula (i v) (hx : lipRoom a 0.92 x) (hz : x 3 = 0) :
    ∃ k : K, |k| ≤ a.p.pow (1.80*s 800) ∧
      difZ (depth a b i v) x eY =
        difZ (b.x v) (screen a i v x) eY + k*difZ (b.x v) (screen a i v x) eC := by
  let u := markPt a v x
  let k := difZ (L a.p i) u eY
  have s := h.collar_small i v hx
  refine ⟨k,(h.tilt i (by wax h [hx])).trans (by wax h [hz]),?_⟩
  have d : HasDifZ (screen a i v) x eY (eY + k • eC) := by
    refine (h.d_screen hx i v eY).congr_value ?_
    rw [show a.p.slow*eY 0 = 0 from mul_zero _]
    change vec4 _ _ k _ = _
    apply ext4 <;> wax h with eC,eY
  have t := h.hol_x v (x:=screen a i v x) (by wax h [s])
  exact (d.comp t).difZ.trans (by rw [t.difZ_dir_add,t.difZ_dir_smul]; rfl)

theorem slope_error (i v) (hx : lipRoom a 0.85 x) (hz : x 3 = 0) :
    ∃ k : K, |k| ≤ 2*a.p.pow (1.8*s 800) ∧
      difZ (depth a b i v) x eY =
        k*difZ (b.x v) (screen a i v x) eC := by
  have hs : lipRoom a 0.86 (screen a i v x) := by
    wax h [hx,h.seat i (x:=x) (by wax h [hx]) v]
  obtain ⟨y,hy,e⟩ := h.other_sheet true v hs
  have yz : y 3 = 0 := (congrFun e 3).trans hz
  obtain ⟨k,u,d⟩ := h.slope_formula i v (by wax h [hx]) hz
  obtain ⟨l,w,q⟩ := h.slope_formula true v hy yz
  rw [h.flat_level _ hy yz,e] at q
  refine ⟨k-l,by wax h [u,w],?_⟩
  rw [sub_mul,d,← neg_eq_iff_add_eq_zero.mpr ((add_comm ..).trans q.symm)]
  exact neg_add_eq_sub ..

end Watch

end

/-!
### Low derivatives of the profile
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

section
variable [Zoom] [GenericTheory]

theorem read_coord {n j : ℕ} (x : KV j) {d : Fin n → KV j}
    (hn : n ≠ 0) (hd : size d ≤ 1) (i : Fin j) :
    |iterZ n (fun y => y i) x d| ≤ 1 := by
  have e (x v : KV j) : difZ (fun y => y i) x v = v i :=
    (HasDifZ.id.apply i).difZ
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    rw [iterZ_succ']
    simp only [e]
    cases n with
    | zero =>
      rw [iterZ_zero]
      exact (component _ _).trans ((cart_size_apply _ _).trans hd)
    | succ _ => rw [iterZ_const_succ,abs_zero]; exact zero_le_one
end

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable {a : Wave} {b : Vane} (h : Watch a b)
attribute [local instance] beacon

namespace Watch
include h

variable {x z : X}

theorem at_screen (i v) (hx : lipRoom a 3 x) : HolAt (screen a i v) x :=
  ⟨net a, fun _ az e => h.hol_screen i v hx ((Arc.const _).pair az)
    (fun _ ht => h.toAir (high_same _) (e ht))⟩

theorem low_screen (i v) (hx : lipRoom a 3 x) :
    Bounded3 (a.d 723)⁻¹ (screen a i v) x := by
  intro n hn d hd
  rw [four]
  simp only [← (h.at_screen i v hx).iterZ_apply]
  have ok : n ≠ 0 := Nat.ne_zero_of_lt hn.1
  have c := fun j => (read_coord x ok hd j).trans (show _ ≤ (a.d 723)⁻¹ from by wax h)
  refine ⟨c 0,c 1,?_,c 3⟩
  let w (i : Fin n) := vec4 (a.p.slow*d i 0) (d i 1) (d i 2) (d i 3)
  change |iterZ _ (fun x => L _ _ (markPt _ _ x)) _ _| ≤ _
  rw [iterZ_change (w:=w)]
  · refine (h.lowL i n hn.2 (markPt a v x) (by wax h [hx]) w ?_).trans (by wax h)
    exact stack.mpr ⟨by wax h, fun i =>
      four.mpr (by wax h [four.mp ((stack.mp hd).2 i)])⟩
  · intro i x t
    apply ext4 <;> simp [markPt,w]
    ring

theorem low_paper (v) {x : KV 3} (hx : |x 2 - 0.24| ≤ 50 * a.d 271) :
    Bounded3 (a.d 721)⁻¹ (fun y => groove a (paper a v y)) x := by
  have e : (fun y => groove a (paper a v y)) =ᶠ[nhdsZ x]
      (fun y => a.peak - y 2 + dipAt a.p true (paper a v y)) := by
    apply mem_nhdsZ.mpr
    refine ⟨net a, fun y hy => ?_⟩
    have t : |y 2 - x 2| < a.d 272 := h.lt _ (hy.apply 2) (by price [h.dw])
    exact h.groove_core (by wax h [t,hx]) rfl
  have i : HolAt (paper a v) x := ⟨0,fun _ dz _ => paper_arc (.const _) dz⟩
  have j := ((h.freshAt true).atZ h.toGood (by wax h [hx])).comp i
  intro n hn d hd
  have k := HolAt.id (x:=x) |>.apply 2
  rw [iterZ_congr e, ((HolAt.const _).sub k).iterZ_add j, (HolAt.const _).iterZ_sub k, size_k]
  let w (i : Fin n) := vec4 (a.p.slow*d i 0) (d i 1) (d i 2) 0
  rw [iterZ_change (P:=paper a v) (w:=w)]
  · have ok := Nat.ne_zero_of_lt hn.1
    have sw : size w ≤ 3 := by
      refine stack.mpr ⟨by wax h, fun i => four.mpr ?_⟩
      have b (j) := (component (d i) j).trans ((cart_size_apply _ _).trans hd)
      wax h [b 0,b 1,b 2]
    have z : iterZ n (fun _ => a.peak) x d = 0 := by
      cases n
      exact (ok rfl).elim
      exact iterZ_const_succ ..
    rw [z]
    wax h [read_coord x ok hd 2,
      h.lowAt true n hn.2 (paper a v x) (by wax h [hx]) w sw]
  · intro i x t
    apply ext4 <;> simp [paper,markPt,w]
    ring

theorem low_x (v) (hz : lipRoom a 0.97 z) :
    Bounded3 (a.d 723)⁻¹ (b.x v) z := by
  rw [show b.x v = (fun y => groove a (paper a v y)) ∘ _ from funext (h.x_eq v)]
  have i : HolAt (paper a v) (b.launch v z) := ⟨0,fun _ dz _ => paper_arc (.const _) dz⟩
  have j : Bounded3 (a.d 721)⁻¹ (b.launch v) z :=
    fun _ hn _ hd => (h.launches.quality.low v z (by wax h [hz]) (by wax h [hz]) _ hn _ hd).trans
      (by wax h)
  have m := (h.small (z:=z) (by wax h [hz]) v).2.2
  have c := j.comp (h.hol_launch v (by wax h [hz])) ((h.at_groove _).comp i)
    (h.low_paper v (by wax h [m,hz])) (by wax h)
  exact fun _ hn _ hd => (c _ hn _ hd).trans (by wax h)

theorem low_depth (i v) (hx : lipRoom a 0.92 x) :
    Bounded3 (a.d 725)⁻¹ (depth a b i v) x := by
  have k := h.collar_small i v hx
  have m : lipRoom a 3 x := by wax h [hx]
  have c := (h.low_screen i v m).comp (h.at_screen i v m)
    (h.hol_x v (by wax h [k])) (h.low_x v (by wax h [k])) (by wax h)
  exact fun _ hn _ hd => (c _ hn _ hd).trans (by wax h)

theorem level_slope [AxK.Theory] (i v) (hx : lipRoom a 0.85 x) (hz : x 3 = 0) :
    |difZ (depth a b i v) x eY| ≤ a.p.pow (1.78*s 800) := by
  obtain ⟨k,u,e⟩ := h.slope_error i v hx hz
  have s := h.collar_small i v (x:=x) (by wax h [hx])
  have l := (h.low_x v (z:=screen a i v x) (by wax h [s])).one
    (v:=eC) (four.mpr (by wax h with eC))
  rw [size_k] at l
  rw [e,abs_mul]
  exact (mul_le_mul u l (abs_nonneg _) (by wax h)).trans (by wax h)

end Watch

end

/-!
### Morse coordinate of the depth profile

Exact quadratic latitude by Taylor's integral formula, retaining
also the constant and linear coefficients (critical for the
secondary crossing). Close through first derivatives including in
slots other than latitude.
-/

open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def roll (t : K) (x : X) :=
  vec4 (x 0) (x 1) (x 2) (t*x 3)

section
variable (a : Wave) (b : Vane) (i : Bool)

def row (n : ℕ) (v : K) (x : X) := iterZ n (depth a b i v) x (fun _ => eY)

def kern (v : K) (x : X) (t : K) :=
  (t-1) * row a b i 2 v (roll t x)

def pocket (v : K) (x : X) := integralZ (boxZ 0 1) (kern a b i v x)

end

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable {a : Wave} {b : Vane} (h : Watch a b)
attribute [local instance] beacon
namespace Watch
include h

variable (i : Bool) {x : X}

theorem hol_row (n) (v) (hx : lipRoom a 1.98 x) :
    Hol (fun z : K × X => row a b i n z.1 z.2) (near a b v x) := by
  refine ((h.hol_depth i v hx).hol_iterZ_const (h.wide_near ..) n (fun _ => (0,eY))).congr ?_
  intro z _
  exact (iterZ_change (v:=fun _ => eY) (P:=fun y => (z.1,y))
    (fun _ _ _ => Prod.ext (by simp) rfl) _ _).symm

theorem at_row (n) (v) (hx : lipRoom a 1.98 x) :
    HolAt (row a b i n v) x :=
  ⟨net a, fun _ dz e => h.hol_row i n v hx ((Arc.const _).pair dz)
    (fun _ ht => h.toAir (high_same _) (e ht))⟩

theorem lifts_row [FilterTheory] (n) :
    LiftsOn (fun z : K × X => row a b i n z.1 z.2) {z | lipRoom a 1.9 z.2} := by
  refine LiftsOn.iterZ_family (f:=fun z : K × X => depth a b i z.1)
    (r:=net a) ?_ ?_ LiftsOn.id.snd (.const _)
  · exact (h.lifts_depth i).comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun z e => h.bend e.1 (h.toAir (high_same z.1.1) e.2) (by wax h))
  · exact fun z hz _ dz e => h.hol_depth i z.1 (x:=z.2) (by wax h [hz])
      ((Arc.const _).pair dz) (fun _ ht => h.toAir (high_same _) (e ht))

omit [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory] in
theorem roll_room {t : K} {r} (hx : lipRoom a r x) (ht : t ∈ Icc (0:K) 1) :
    lipRoom a r (roll t x) := by wax h [hx,ht] with roll

attribute [local irreducible] row
theorem hol_kern (v) (hx : lipRoom a 1.98 x) (t : K) (ht : t ∈ Icc (0:K) 1) :
    Hol (fun z : K × X => kern a b i z.1 z.2 t) (near a b v x) := by
  intro z dz e
  have dy : Arc (fun u => ((z u).1, roll t (z u).2)) :=
    dz.fst.pair (av4 (dz.snd.apply 0) (dz.snd.apply 1) (dz.snd.apply 2)
      ((Arc.const t).mul (dz.snd.apply 3)))
  unfold kern
  refine (Arc.const (t-1)).mul (h.hol_row i 2 v (h.roll_room hx ht) dy ?_)
  intro u hu
  obtain ⟨v,w,p,c,y⟩ := e hu
  refine ⟨v,w,p,c,?_⟩
  change High _ (t*_ - t*_)
  rw [← mul_sub]
  exact ((priced (x:=t) (by wax h [ht])).mul_high y).mono (zero_add _).symm.le

variable [FilterTheory]

theorem lifts_kern :
    LiftsOn (fun z : (K × X) × K => kern a b i z.1.1 z.1.2 z.2)
      {z | lipRoom a 1.9 z.1.2 ∧ z.2 ∈ (boxZ 0 1).set} := by
  rw [boxZ_set_k,uIcc_of_le zero_le_one]
  exact (LiftsOn.id.snd.sub (.const _)).mul ((h.lifts_row i 2).comp
    (show LiftsOn (fun z : (K × X) × K => (z.1.1, roll z.2 z.1.2)) _ from
      LiftsOn.id.fst.fst.pair (lv4 (LiftsOn.id.fst.snd.apply 0) (LiftsOn.id.fst.snd.apply 1)
        (LiftsOn.id.fst.snd.apply 2) (LiftsOn.id.snd.mul (LiftsOn.id.fst.snd.apply 3))))
    (fun _ e => h.roll_room e.1 e.2))

theorem kern_lifts (v) (hx : lipRoom a 1.9 x) :
    LiftsOn (kern a b i v x) (boxZ 0 1).set :=
  (h.lifts_kern i).comp ((LiftsOn.const (v,x)).pair .id) (fun _ ht => ⟨hx,ht⟩)

theorem lifts_pocket :
    LiftsOn (fun z : K × X => pocket a b i z.1 z.2) {z | lipRoom a 1.9 z.2} :=
  liftsOn_boxZ (.const _) (.const _) (h.lifts_kern i)

theorem hol_pocket (v) (hx : lipRoom a 1.8 x) :
    Hol (fun z : K × X => pocket a b i z.1 z.2) (near a b v x) := by
  intro z dz e
  apply arc_integralZ_finite
  · rw [boxZ_set_k,uIcc_of_le zero_le_one]
    exact fun t ht => h.hol_kern i v (by wax h [hx]) t ht dz e
  exact fun _ ht => h.kern_lifts i _ (h.bend hx (e ht) (by wax h))

attribute [local irreducible] pocket

theorem at_pocket (v) (hx : lipRoom a 1.8 x) :
    HolAt (pocket a b i v) x :=
  ⟨net a, fun _ dz e => h.hol_pocket i v hx ((Arc.const _).pair dz)
    (fun _ ht => h.toAir (high_same _) (e ht))⟩

omit [FilterTheory] in
theorem d_kern (v) (hx : lipRoom a 0.9 x) {n : X} (hn : size n ≤ 8)
    {t : K} (ht : t ∈ Icc (0:K) 1) :
    |difZ (fun x => kern a b i v x t) x n| ≤ (a.d 732)⁻¹ := by
  have m := h.roll_room hx ht
  have d : HasDifZ (roll t) x n (roll t n) := by
    have e := HasDifZ.id (x:=x) (v:=n)
    refine dVec (e.apply _) (e.apply _) (e.apply _) ?_
    exact ((HasDifZ.const t).mul (e.apply 3)).congr_value (by wax h)
  have r := d.comp (h.at_row i 2 v (by wax h [m]))
  have e : difZ (fun x => kern a b i v x t) x n =
      (t-1)*difZ (row a b i 2 v) (roll t x) (roll t n) :=
    ((HasDifZ.const (t-1)).mul r).difZ.trans (by wax h)
  have cost : size (roll t n) ≤ (a.d 725)⁻¹ :=
    four.mpr (by wax h [four.mp hn,ht] with roll)
  have costY : size (eY : X) ≤ (a.d 725)⁻¹ :=
    four.mpr (by wax h with eY)
  have p := (h.low_depth i v (x:=roll t x) (by wax h [m])).scaled
    (h.at_depth i v (by wax h [m])) (by wax h)
    (n:=3) (by decide) (v:=Fin.cons (roll t n) (fun _ => eY))
    (fun j => by cases j using Fin.cases <;> simpa)
  rw [size_k,iterZ_succ] at p
  simp only [Fin.cons_zero, Fin.cons_succ] at p
  rw [e, abs_mul]
  unfold row
  exact (mul_le_mul_of_nonneg_left p (abs_nonneg _)).trans (by wax h [ht])

attribute [local irreducible] kern
theorem d_pocket (v) (hx : lipRoom a 0.9 x) {n : X} (hn : size n ≤ 8) :
    |difZ (pocket a b i v) x n| ≤ (a.d 732)⁻¹ := by
  have k : ∀ t ∈ (boxZ 0 1).set, Hol (fun x => kern a b i v x t) (disc (net a) x) := by
    rw [boxZ_set_k,uIcc_of_le zero_le_one]
    exact fun t ht _ dz e => h.hol_kern i v (x:=x) (by wax h [hx]) t ht ((Arc.const v).pair dz)
      (fun _ hu => h.toAir (high_same _) (e hu))
  have l (y) (hy : y ∈ disc (net a) x) : IntegrableZ (kern a b i v y) (boxZ 0 1) :=
    (h.kern_lifts i v (h.bend hx (h.toAir (high_same v) hy) (by wax h))).integrableZ
  unfold pocket
  rw [(hasDifZ_integralZ_hol k l (.disc ..) n).difZ]
  refine (abs_integralZ_le (c:=(a.d 732)⁻¹)
    (integrableZ_difZ_hol k l (.disc ..) n).lifts ?_).trans ?_
  · rw [boxZ_set_k,uIcc_of_le zero_le_one]; exact fun _ => h.d_kern i v hx hn
  · rw [boxZ_mass_k,sub_zero,abs_one,one_mul]

theorem unwrap (v) (hx : lipRoom a 0.9 x) :
    depth a b i v x = depth a b i v (flat x) +
      x 3 * difZ (depth a b i v) (flat x) eY - (x 3)^2*pocket a b i v x := by
  let s := Set.uIcc (0 : K) 1
  have m {t} (ht : t ∈ s) : lipRoom a 1.9 (roll t x) := by
    have := h.roll_room hx (show t ∈ Icc (0:K) 1 from (uIcc_of_le (show (0:K) ≤ _ from zero_le_one)) ▸ ht)
    wax h [this]
  let f (t : K) := depth a b i v (roll t x) +
    (1-t)*(x 3 * row a b i 1 v (roll t x))
  let g (t : K) := -((x 3)^2)*kern a b i v x t
  have lr : LiftsOn (fun t => (v,roll t x)) s :=
    (LiftsOn.const _).pair (lv4 (.const _) (.const _) (.const _) (LiftsOn.id.mul (.const _)))
  have lf : LiftsOn f s :=
    ((h.lifts_depth i).comp lr (fun _ ht => by wax h [m ht])).add
      (((LiftsOn.const _).sub .id).mul
        ((LiftsOn.const _).mul ((h.lifts_row i 1).comp lr (fun _ ht => m ht))))
  have lg : LiftsOn g s := by
    have k := h.kern_lifts i v (x:=x) (by wax h [hx])
    rw [boxZ_set_k] at k
    exact (LiftsOn.const _).mul k
  have r (z) : difZ (depth a b i v) z eY = row a b i 1 v z := by
    rw [row,iterZ_succ]; simp only [iterZ_zero]
  have r' (z) : difZ (row a b i 1 v) z eY = row a b i 2 v z := by
    conv_rhs => rw [row,iterZ_succ]
    unfold row
    rfl
  have d (t) (ht : t ∈ uIoo (0:K) 1) : HasDifZ f t 1 (g t) := by
    have dr : HasDifZ (fun t => roll t x) t 1 (x 3 • eY) :=
      (dVec (.const (x 0)) (.const (x 1)) (.const (x 2))
        (HasDifZ.id.mul (.const (x 3)))).congr_value
        (by apply ext4 <;> wax h with eY)
    have j := m (t:=t) ⟨ht.1.le,ht.2.le⟩
    have l := h.at_depth i v (x:=roll t x) (by wax h [j])
    have l' := h.at_row i 1 v (x:=roll t x) (by wax h [j])
    refine ((dr.comp l).add (((HasDifZ.const 1).sub .id).mul
      ((HasDifZ.const (x 3)).mul (dr.comp l')))).congr_value ?_
    rw [l.difZ_dir_smul,l'.difZ_dir_smul,r,r',smul_eq_mul,smul_eq_mul]
    unfold g kern
    ring
  have t := integralZ_eq_sub lf lg d
  dsimp only [g,f] at t
  rw [integralZ_const_mul,show roll 1 x = x from by apply ext4 <;> (wax h with roll),
    show roll 0 x = flat x from by apply ext4 <;> wax h with roll] at t
  rw [pocket,r]
  wax h [t]

end Watch

/-- Width for the low derivative interpolation. -/
abbrev pitch (a : Wave) := a.p.pow (0.1*s 800)

abbrev Neck (a : Wave) (x : X) :=
  |x 2 - 0.24| ≤ 0.8*a.d 271 ∧ |x 3| ≤ pitch a

namespace Watch
include h
attribute [local irreducible] pocket
variable [FilterTheory] [AxK.Theory] (i : Bool) {x : X}

theorem judge (v) (hx : Neck a x) (hz : x 3 = pitch a) :
    |pocket a b i v x - kap| ≤ 1.3e-10 := by
  have f := h.fall i v (x:=x) (by wax h [hx])
  rw [h.unwrap i v (by wax h [hx]), hz] at f
  have s := (h.level_slope i v (x:=flat x) (by wax h [hx]) rfl).trans
    (show _ ≤ a.p.m from by wax h)
  wax h [f,s]

theorem near_kap (v) (hx : Neck a x) :
    |pocket a b i v x - kap| ≤ 1.4e-10 := by
  let y := vec4 (x 0) (x 1) (x 2) (pitch a)
  have c := h.judge i v (x:=y) (by wax h [hx]) rfl
  have s₀ : lipRoom a 0.9 x := by wax h [hx]
  have s₁ : lipRoom a 0.9 y := by wax h [hx]
  have l : LiftsOn (pocket a b i v) {z | lipRoom a 0.9 z} :=
    (h.lifts_pocket i).comp ((LiftsOn.const v).pair .id) (fun _ hz => by wax h [hz])
  have p : ∀ z, lipRoom a 0.9 z → HolAt (pocket a b i v) z :=
    fun _ hz => h.at_pocket i v (by wax h [hz])
  obtain ⟨t,ht,e⟩ := mean l p (fun _ => s₀.segment s₁)
  let z := x + t • (y-x)
  change _ = difZ _ z (y-x) at e
  have g := s₀.segment s₁ ht
  rw [show y-x = (pitch a - x 3) • eY from by apply ext4 <;> (wax h with eY),
    (p _ g).difZ_dir_smul, smul_eq_mul] at e
  have d := h.d_pocket i v g (n:=eY) (four.mpr (by wax h with eY))
  change |difZ _ z eY| ≤ _ at d
  wax h [e,d,c,hx.2]

end Watch

abbrev kInv : K := 0.75*2/0.26

def factor (a : Wave) (b : Vane) (i : Bool) (v : K) (x : X) :=
  K.sqrt (kInv*pocket a b i v x)

namespace Watch
include h
attribute [local irreducible] pocket
variable [FilterTheory] [AxK.Theory] (i : Bool) {x : X}

theorem factor_close (v) (hx : Neck a x) :
    |factor a b i v x - 1| ≤ 1e-8 := by
  wax h [h.near_kap i v hx] with factor

theorem shape (v) (hx : Neck a x) :
    depth a b i v x = depth a b i v (flat x) +
      x 3 * difZ (depth a b i v) (flat x) eY - kap*(x 3*factor a b i v x)^2 := by
  have e : kap * factor a b i v x ^ 2 = pocket a b i v x := by
    wax h [h.near_kap i v hx] with factor
  rw [h.unwrap i v (by wax h [hx]), mul_pow, mul_left_comm kap, e]

theorem arc_factor {v : K → K} {x : K → X} (av : Arc v) (ax : Arc x)
    (e : ∀ t ∈ delta, Air a b (v 0) (v t) (x 0) (x t))
    (n : ∀ t ∈ delta, Neck a (x t)) :
    Arc (fun t => factor a b i (v t) (x t)) := by
  have z := n 0 zero_mem_delta
  have p := h.hol_pocket i (v 0) (x:=x 0) (by wax h [z]) (av.pair ax) (fun _ ht => e _ ht)
  have c := h.near_kap i (v 0) z
  refine ((Arc.const _).mul p).sqrt (unitPrice (by wax h [c])).low ?_
  exact fun t ht => priced (by wax h [c,h.near_kap i (v t) (n _ ht)])

omit [AxK.Theory] in
theorem lifts_factor :
    LiftsOn (fun z : K × X => factor a b i z.1 z.2) {z | lipRoom a 1.9 z.2} :=
  ((LiftsOn.const _).mul (h.lifts_pocket i)).sqrt

theorem factor_slope {A : Type} [Add A] [SMul K A]
    {f : A → X} {x r : A} {n : X}
    (df : HasDifZ f x r n)
    (v) (hx : Neck a (f x)) (hn : size n ≤ 8) :
    ∃ z, HasDifZ (fun x => factor a b i v (f x)) x r z ∧ |z| ≤ (a.d 733)⁻¹ := by
  have c := h.near_kap i v hx
  have d := df.comp (h.at_pocket i v (by wax h [hx]))
  have p := h.d_pocket i v (x:=f x) (by wax h [hx]) hn
  refine ⟨_,((HasDifZ.const kInv).mul d).sqrt (by wax h [c]),?_⟩
  change |(_ + _)/(2*factor a b i v (f x))| ≤ _
  wax h [p,h.factor_close i v hx]

end Watch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze
