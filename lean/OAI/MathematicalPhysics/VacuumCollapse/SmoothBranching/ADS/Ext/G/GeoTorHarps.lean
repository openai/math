module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Vitric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Geometry persisting in an iteration stage

Here we gather data `Harps` when the vitric tests succeed. On a wide
window the mixed map makes only a small deflection and is close to
identity on differentials. From the band, its image is in the target
window used for transport. The inverse needed for
optical control is obtained on a literal position box (absolute
contraction), and also respects the positive valuation discs
needed for regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

namespace Tor

/-- Stage and a few auxiliary parameters, including speaker time. -/
structure Harps where
  stage : Stage
  good : stage.Good
  vitreous : Vitric.Tests false stage.seed.pact
  ρ : ℝ
  rate : ρ ∈ Icc σG (3*σG)
  t₀ : K

namespace Harps

variable (a : Harps)

abbrev b := a.stage.seed.pact
abbrev s := a.b.scale
abbrev w := Vitric.width a.s

abbrev Deep := a.b.Deep 7
abbrev Flat := a.b.Flat 2

abbrev deep : Pad (TS K) := (Mesh.disc a.ρ {z | a.Deep z}).pad

abbrev ξ := TS.castTo a.b.A

theorem sp : 0 < a.s := a.good.ticks.scale_pos
theorem small : a.s ≤ 0.001 := a.good.ticks.scale_le
theorem wp : 0 < a.w := pow_pos a.sp _
theorem ws : a.w ≤ a.s := (Vitric.width_bounds a.sp.le (by karith [a.small])).2

open Vitric TS

private theorem ticks {y : K} (h : |y| ≤ 2) :
    a.s ≤ a.b.slack^9 ∧ |a.b.boost y| ≤ 0.5*a.s := by
  let v : TS K := (y,0,0)
  have u : angle v = y := by
    rw [angle,max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]
  have k : scope true (curve 0 0 0 0 0) v := by
    have n : |(0:K)| < 4 := by rw [abs_zero]; karith
    have m : |(0:K)| < 200 := n.trans (by karith)
    refine ⟨n.trans (by karith),show |(0:K)| < _ by rw [abs_zero]; karith,
      show (-1:K) < _ by karith,?_,h.trans_lt (by karith),fun _ => n,fun _ => n⟩
    intro i
    fin_cases i
    · exact show |(-1:K)| < _ by rw [abs_neg,abs_one]; karith
    · exact m
    · exact m
  obtain ⟨s,b,_⟩ := a.vitreous _ _ k
  exact ⟨s,by rw [← u]; exact b⟩

theorem boost {y : K} (h : |y| ≤ 2) : |a.b.boost y| ≤ 0.5*a.s :=
  (a.ticks h).2

theorem scale : a.s ≤ a.b.slack^9 :=
  (a.ticks (by rw [abs_one]; karith)).1

theorem minuscule : a.s ≤ 1e-27 :=
  a.scale.trans ((pow_le_pow_left₀ a.good.ticks.slack_pos.le a.good.ticks.slack_le 9).trans (by karith))

theorem plain : a.b.Plain :=
  ⟨a.good.ticks,a.good.frugal,a.good.ready.boost,a.good.low.boost,
    fun _ hy => (a.boost hy).trans (by karith [a.small])⟩

theorem life : ExactPrice 0 a.s :=
  ⟨a.plain.price_scale,a.plain.scale_low⟩

theorem longevity : ExactPrice 0 a.w := by
  have h := a.life.pow 20
  rw [mul_zero] at h
  exact h

theorem base : σG/1000 ≤ a.ρ := by rarith [a.rate.1]
theorem live : 0 < a.ρ := by rarith [a.rate.1]

variable [ArcTheory]

theorem look {r : ℝ} {e : K} (he : |e| ≤ 8) (hr : σG/1000 ≤ r) :
    a.b.Look e 0 r :=
  let f : Melody univ r 999 a.b.boost :=
    .stored a.good.ready.boost a.good.low.boost hr (by decide)
  ⟨a.sp,a.small,a.life,le_rfl,by rarith [hr],he,
    fun _ hy => (a.boost hy).trans (by karith [a.sp]),(f.mono (subset_univ _)).toLight⟩

theorem look₂ : a.b.Look 2 0 a.ρ :=
  a.look (abs_le.mpr ⟨by karith,by karith⟩) a.base

theorem look₇ : a.b.Look 7 0 a.ρ :=
  a.look (abs_le.mpr ⟨by karith,by karith⟩) a.base

def desk : Desk :=
  ⟨_,_,_,_,_,_,a.look₇,.same a.live.le⟩

variable {z v : TS K}

private theorem scope (hz : a.Flat z) (hv : bounds true 4 v) : Vitric.scope true z v := by
  have h := hz.box a.look₂
  refine ⟨abs_lt.mpr ⟨by karith [h.r.1],by karith [h.r.2]⟩,
    h.belt.y.trans_lt (by karith),show z.2.2 0 < _ by karith [hz.lo.rough],?_,hv⟩
  intro i
  fin_cases i
  · exact h.belt.west_abs.trans_lt (by karith)
  · exact h.pr.trans_lt (by karith)
  · exact h.belt.py.trans_lt (by karith)

omit [ArcTheory] in
private theorem picky (hz : a.Flat z) : wide true a.s z z.c z.I := by
  have y := (hz.belt (by rw [abs_le]; exact ⟨by karith,by karith⟩)).y
  have rr := hz.r.rough
  rw [Booth.Span.rad] at rr
  have r := (Booth.rSlot_le a.sp _ _ _).mp rr
  rw [Bool.cond_false] at r
  have p := (Booth.pSlot_le a.sp hz.crown.I_pos _).mp hz.p.rough
  simp only [Vitric.wide,under,Bool.cond_true]
  refine ⟨by karith [hz.lo.rough],by karith [hz.hi.rough],?_,by karith [hz.c.rough],
    r.trans_lt (by karith [a.sp]),p.trans_lt (by karith [a.sp * hz.crown.I_pos])⟩
  exact y.trans_lt (by karith)

theorem decent (hz : a.Flat z) (hv : bounds true 4 v) :
    Decent false a.s (survey a.b z v) :=
  (a.vitreous z v (a.scope hz hv)).2.2.1 (a.picky hz)

omit [ArcTheory] in
private theorem null : bounds true 4 (0 : TS K) :=
  have n : |(0:K)| < 4 := by rw [abs_zero]; karith
  ⟨n,fun _ => n,fun _ => n⟩

theorem accurate (hz : a.Flat z) : Decent false a.s (survey a.b z 0) :=
  a.decent hz null

theorem error (hz : a.Flat z) :
    bounds false (1e-8*a.s) (gradTS a.b.A z - a.b.offset z • vertical) :=
  (a.accurate hz).1

theorem roll (hz : a.Flat z) :
    |(gradTS a.b.A z).2.2 1 - a.b.offset z| ≤ 1e-8*a.s := by
  have h := (a.error hz).2.2 1
  change |(gradTS a.b.A z).2.2 1 - a.b.offset z * (Pi.single 1 1 : KV 3) 1| ≤ _ at h
  rwa [Pi.single_eq_same,mul_one] at h

omit [ArcTheory] in
theorem offset (hz : a.Flat z) : |a.b.offset z| ≤ 1.5*a.s := by
  obtain ⟨l,r⟩ := abs_le.mp (a.boost (strip_two hz.strip))
  rw [Booth.offset,abs_le]
  exact ⟨by karith [l,a.sp*hz.crown.c_le],by karith [r,a.sp*hz.crown.c_pos,a.sp]⟩

theorem gradient (hz : a.Flat z) : bounds false (1.51*a.s) (gradTS a.b.A z) := by
  let g := gradTS a.b.A z
  have h : bounds false (1e-8*a.s) (g - a.b.offset z • vertical) := a.error hz

  have k {x y : K} (e : |x-y| ≤ 1e-8*a.s) (b : |y| ≤ 1.5*a.s) : |x| ≤ 1.51*a.s :=
    by karith [abs_sub_abs_le_abs_sub x y,e,b,a.sp]
  have n : |a.b.offset z * 0| ≤ 1.5*a.s := by rw [mul_zero,abs_zero]; karith [a.sp]
  refine ⟨k h.1 n,fun i => k (h.2.1 i) n,fun i => k (h.2.2 i) ?_⟩
  change |a.b.offset z * ((Pi.single 1 1 : KV 3) i)| ≤ _
  by_cases h : i = 1
  · rw [h,Pi.single_eq_same,mul_one]; exact a.offset hz
  · rwa [Pi.single_eq_of_ne h]

theorem hessian (hz : a.Flat z) (hv : bounds true 4 v) :
    bounds false 1e-8 (difZ (gradTS a.b.A) z v) :=
  (a.decent hz hv).2.1

theorem deep_flat (hz : a.Deep z) : a.Flat z :=
  (hz.flat a.look₇).mono (by karith)

theorem band_flat {e} (he : -1 ≤ e) (hz : z ∈ a.b.Band e) : a.Flat z :=
  (Booth.of_shore a.sp a.look₂.aperture
    (Booth.band_shore a.sp (by karith [he]) (by karith) hz)).flat a.look₂

omit [ArcTheory] in
private theorem pay : 1.51*a.s ≤ a.b.slack^6 := by
  have n : 0 < a.b.slack := a.good.ticks.slack_pos
  have d : a.b.slack ≤ 0.001 := a.good.ticks.slack_le
  have u := pow_le_pow_left₀ n.le d 3
  karith [a.scale,u * pow_pos n 6,pow_pos n 6]

theorem prism {e} (he : -1 ≤ e) :
    Prism a.b.toBooth a.b.A e (a.b.slack^6) :=
  ⟨fun _ hy => (a.boost hy).trans (by karith [a.pay,a.sp]),
    fun _ hz => le_trans (a.gradient (a.band_flat he hz)).1 a.pay,
    fun _ hz i => le_trans ((a.gradient (a.band_flat he hz)).2.1 i) a.pay,
    fun _ hz i => le_trans ((a.gradient (a.band_flat he hz)).2.2 i) a.pay⟩

theorem hues : a.stage.Hues := a.prism (by karith)

omit [ArcTheory] in
theorem curve_flat (t φ : K) {r y q : K} (k : Vitric.strip false a.s r y q) :
    a.Flat (curve t φ r y q) :=
  Booth.of_wide a.sp (abs_le.mpr ⟨by karith,by karith⟩) (curve_wide _ a.sp.le a.small t φ k)

theorem fair (t φ : K) {r y q : K} (k : Vitric.strip true a.s r y q) :
    Vitric.Fair false a.s y q (scan a.b t φ r y q) :=
  (a.vitreous _ _ (a.scope (a.curve_flat t φ
    (show Vitric.strip false a.s r y q from
      ⟨le_of_lt k.1,le_of_lt k.2.1,le_of_lt k.2.2⟩)) null)).2.2.2 k

end Harps
end Tor

/-! ## Small deflection in latitude -/

namespace TS
variable {z z' : TS K}

structure AngleChange (z z' : TS K) : Prop where
  crown : z'.Crown
  lat : |z'.2.1 2| ≤ 1.522
  c : |z'.c - z.c| ≤ 1e-10
  I : z.I ≤ (1+1e-10) * z'.I

private theorem small_I (g : z'.2.2 = z.2.2)
    (u : z.Crown) (v : z'.Crown)
    (h : 0.04 ≤ K.cos (z.2.1 2)) (k : |z'.2.1 2 - z.2.1 2| ≤ 1e-20) :
    z.I ≤ (1+1e-10) * z'.I ∧ z'.c - z.c ≤ 1e-10 := by
  let l : K := 1+1e-10
  have n : 0 < l := by dsimp [l]; karith
  have p : -z.2.2 0 / K.cos (z.2.1 2) ≤ l * (-z'.2.2 0 / K.cos (z'.2.1 2)) := by
    rw [g,← mul_div_assoc, div_le_div_iff₀ u.cos_pos v.cos_pos]
    have b := (abs_le.mp ((K.abs_cos_sub_cos_le ..).trans k)).2
    have a : K.cos (z'.2.1 2) ≤ l * K.cos (z.2.1 2) := by dsimp [l]; karith [b,h]
    karith [a * (neg_pos.mpr u.west)]
  have d := pow_le_pow_left₀ (div_nonneg (neg_pos.mpr u.west).le u.cos_pos.le) p 2
  rw [mul_pow,neg_div,neg_div,neg_sq,neg_sq] at d

  have i : z.I ≤ l * z'.I := by
    rw [← sq_le_sq₀ z.I_nonneg (mul_nonneg n.le z'.I_nonneg),mul_pow,I_sq,I_sq,mul_add]
    refine add_le_add d ?_
    rw [g]
    exact le_mul_of_one_le_left (sq_nonneg _) (by dsimp [l]; karith)
  refine ⟨i,?_⟩
  have c : z'.c ≤ l*z.c := by
    rw [← mul_le_mul_iff_left₀ v.I_pos,v.c_mul,g,← u.c_mul]
    karith [u.c_pos * i]
  dsimp [l] at c
  karith [c,u.c_le]

theorem Belt.close (h : z.Belt) (g : z'.2.2 = z.2.2) (k : |z'.2.1 2 - z.2.1 2| ≤ 1e-20) :
    AngleChange z z' := by
  have a : |z'.2.1 2| ≤ 1.522 := by
    karith [h.y,k,abs_sub_abs_le_abs_sub (z'.2.1 2) (z.2.1 2)]
  have b : 0.04 ≤ K.cos (z'.2.1 2) := by
    karith [h.cos_lo,(abs_le.mp ((K.abs_cos_sub_cos_le ..).trans k)).1]
  have u := h.crown
  have v : z'.Crown := crown_of_cos (by karith [a,pi_bounds.1]) (g ▸ u.west)
    (g ▸ u.unit) (Tor.low_coin (by karith [b])) (g ▸ u.py_price)
  have m := small_I g u v (by karith [h.cos_lo]) k
  have n := small_I g.symm v u b (by rwa [abs_sub_comm])
  exact ⟨v,a,abs_le.mpr ⟨by karith [n.2],m.2⟩,m.1⟩

end TS

namespace Tor.Harps
open Vitric TS

variable [ArcTheory] (a : Harps) {z z' : TS K}

theorem deflect (hz : a.Flat z) : AngleChange z (a.ξ z) := by
  refine (hz.belt a.look₂.aperture).close rfl ?_
  change |z.2.1 2 + (gradTS a.b.A z).2.2 2 - _| ≤ _
  rw [add_sub_cancel_left]
  exact le_trans ((a.gradient hz).2.2 2) (by karith [a.minuscule])

omit [ArcTheory] in
theorem radius (hz : a.Deep z) : |z.2.1 1 - 3| ≤ 0.01*a.s :=
  (Booth.rSlot_le a.sp false _ _).mp (by
    have r := hz.r.rough
    rw [Booth.Span.rad] at r
    karith [r])

theorem cube_flat (hz : a.Deep z) (g : z'.2.2 = z.2.2)
    (y : |z'.2.1 2 - z.2.1 2| ≤ 2*a.s)
    (r : |z'.2.1 1 - z.2.1 1| ≤ 2*a.s) : a.Flat z' := by
  have h := (hz.belt a.look₇.aperture).close g (y.trans (by karith [a.minuscule]))
  refine Booth.of_wide a.sp a.look₂.aperture
    ⟨?_,h.lat.trans (by karith),by karith [hz.c.rough,(abs_le.mp h.c).1],?_,?_⟩
  · rw [g]
    exact ⟨by karith [hz.lo.rough],by karith [hz.hi.rough]⟩
  · karith [r,abs_sub_le (z'.2.1 1) (z.2.1 1) 3,a.radius hz,a.sp]
  · rw [g]
    have p := (Booth.pSlot_le a.sp hz.crown.I_pos _).mp hz.p.rough
    karith [p,a.sp*h.I,a.sp*z'.I_nonneg]

/-- From the band the deflection lands well inside the target window. -/
theorem deflect_band (hz : z ∈ a.b.Band (-1)) :
    0.0608 ≤ (a.ξ z).c ∧ a.b.Deep 8 (a.ξ z) := by
  have k := a.band_flat le_rfl hz
  have h := a.deflect k
  have c : 0.0608 ≤ (a.ξ z).c := by karith [hz.2.2.1,(abs_le.mp h.c).1]
  refine ⟨c,Booth.of_far a.sp (abs_le.mpr ⟨by karith,le_rfl⟩)
    ⟨?_,h.lat.trans (by karith),le_trans (by karith) c,?_,?_⟩⟩
  · exact ⟨le_trans (by karith) hz.1.1,hz.1.2.trans (by karith)⟩
  · obtain ⟨e,f⟩ := abs_le.mp (a.roll k)
    rw [Booth.offset] at e f
    obtain ⟨l,r⟩ := abs_le.mp hz.2.2.2.1
    change |z.2.1 1 + (gradTS a.b.A z).2.2 1 - 3| ≤ _
    exact abs_le.mpr ⟨by karith [e,l,a.sp],by karith [f,r,a.sp]⟩
  · exact hz.2.2.2.2.trans (by karith [a.sp*h.I,a.sp*(a.ξ z).I_nonneg])

theorem deep_band (hz : z ∈ a.b.Band (-1)) : a.Deep (a.ξ z) :=
  (a.deflect_band hz).2.mono (by karith)

end Tor.Harps

/-! ## Inverse -/

namespace Tor.Harps
open TS

variable (a : Harps)

def move (z : TS K) (d : KV 3) : TS K :=
  (z.1,z.2.1+d,z.2.2)

def cube : Set (KV 3) := {d | ∀ i, |d i| ≤ 2*a.s}

def task (z : TS K) (d : KV 3) : KV 3 :=
  -(gradTS a.b.A (move z d)).2.2

def delta (z : TS K) := fixedZ (a.task z) a.cube

/-- Inverse of ξ through the working window. -/
def back (z : TS K) := move z (a.delta z)

variable {z : TS K} {d : KV 3}

theorem zero_cube : (0 : KV 3) ∈ a.cube :=
  fun _ => show |(0:K)| ≤ _ by rw [abs_zero]; karith [a.sp]

variable [ArcTheory]

theorem move_flat (hz : a.Deep z) (hd : d ∈ a.cube) : a.Flat (move z d) :=
  a.cube_flat hz rfl (by
    change |z.2.1 2 + _ - _| ≤ _
    rw [add_sub_cancel_left]
    exact hd 2) (by
    change |z.2.1 1 + _ - _| ≤ _
    rw [add_sub_cancel_left]
    exact hd 1)

theorem bound (hz : a.Deep z) (hd : d ∈ a.cube) (i) :
    |a.task z d i| ≤ 1.51*a.s := by
  rw [task,Pi.neg_apply,abs_neg]
  exact (a.gradient (a.move_flat hz hd)).2.2 i

theorem well (hz : a.Flat z) : z.Well := (hz.box a.look₂).well

theorem grad {r} (hr : σG/1000 ≤ r) : Melody water r 998 (gradTS a.b.A) :=
  (a.good.melody_a hr).grad (cozy_water (by rarith [hr]))

theorem lift_task : LiftsOn (Function.uncurry a.task) ({z | a.Deep z} ×ˢ a.cube) :=
  (((a.grad a.base).lift.comp
    (LiftsOn.id.fst.fst.pair ((LiftsOn.id.fst.snd.fst.add LiftsOn.id.snd).pair
      LiftsOn.id.fst.snd.snd))
    (fun _ h => a.well (a.move_flat h.1 h.2))).snd.snd).neg

theorem hol_task (hz : a.Deep z) (hd : d ∈ a.cube) : HolAt (a.task z) d :=
  let h := a.move_flat hz hd
  ((((a.grad a.base).quiet (a.well h)).hol.comp
    ((HolAt.const _).pair (((HolAt.const _).add .id).pair (.const _)))).snd.snd).neg

theorem tight (hz : a.Deep z) (hd : d ∈ a.cube) (u : KV 3)
    (hu : ∀ i, |u i| ≤ 1) (i) :
    |difZ (a.task z) d u i| ≤ 1e-8 := by
  let h := a.move_flat hz hd
  have g := (((a.grad a.base).quiet (a.well h)).hol.hasDifZ_comp
    (f := move z) ((HasDifZ.const _).pair
      ((((HasDifZ.const _).add (HasDifZ.id (x:=d) (v:=u))).pair (.const _))))).snd.snd.neg
  rw [zero_add] at g
  rw [show difZ (a.task z) d u = _ from g.difZ,Pi.neg_apply,abs_neg]
  have n : |(0:K)| < 4 := by rw [abs_zero]; karith
  exact (a.hessian h (v := (0,u,0)) ⟨n,fun j => (hu j).trans_lt (by karith),fun _ => n⟩).2.2 i

section
open ZoomCalc.Cart
variable [GenericTheory]

omit [ArcTheory] in
private theorem abs_size (x : KV 3) (i) : |x i| ≤ size x :=
  Cart.abs_coord_le_size x (show Index (KV 3) from ⟨i,()⟩)

omit [ArcTheory] in
private theorem size_le (x : KV 3) {r} (h : ∀ i, |x i| ≤ r) : size x ≤ r :=
  Cart.size_le_iff.mpr ⟨(abs_nonneg _).trans (h 0),fun i => h i.1⟩

theorem guarded (hz : a.Deep z) : GuardZ ((a.task z) '' a.cube) a.cube := by
  refine ((GuardZ.ball (0 : KV 3) (2*a.s)).mono_left ?_).mono_right ?_
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_ofPred,sub_zero]
    exact (size_le _ (a.bound hz hx)).trans_lt (by karith [a.sp])
  · intro d hd i
    rw [mem_ofPred,sub_zero] at hd
    exact (abs_size d i).trans hd

variable [IntegrationTheory]

theorem task_lip (hz : a.Deep z) : SizeLip 1e-8 (a.task z) a.cube := by
  intro x hx y hy
  by_cases h : x = y
  · rw [h,sub_self,sub_self,size_zero,mul_zero]
  let c := size (x-y)
  have cp : 0 < c := (size_nonneg _).lt_of_ne (Ne.symm
    (mt size_eq_zero.mp (sub_ne_zero.mpr h)))
  let u := c⁻¹ • (x-y)
  have hu (i) : |u i| ≤ 1 := by
    change |c⁻¹ * _| ≤ _
    rw [abs_mul,abs_inv,abs_of_pos cp,inv_mul_le_iff₀ cp,mul_one]
    exact abs_size _ _

  let p (t : K) := t • u + y
  have e : p c = x := by
    dsimp [p,u]
    rw [smul_inv_smul₀ cp.ne',sub_add_cancel]
  have path : MapsTo p (Icc 0 c) a.cube := by
    intro t ht i
    obtain ⟨l,r⟩ := abs_le.mp (hy i)
    have k := hx i
    rw [← e] at k
    obtain ⟨l',r'⟩ := abs_le.mp (show |c * u i + y i| ≤ _ from k)
    change |t * u i + y i| ≤ _
    rcases le_total 0 (u i) with s | s
    · exact abs_le.mpr ⟨by karith [l,ht.1*s],by karith [r',ht.2*s]⟩
    · have w := neg_nonneg.mpr s
      exact abs_le.mpr ⟨by karith [l',ht.2*w],by karith [r,ht.1*w]⟩
  refine size_le _ fun i => ?_
  obtain ⟨t,ht,ht'⟩ := mean_valueZ (f := fun t => a.task z (p t) i)
    (f' := fun t => difZ (a.task z) (p t) u i) cp
    ((a.lift_task.comp ((LiftsOn.const z).pair
      ((LiftsOn.id.smul (.const u)).add (.const y)))
      (fun _ ht => ⟨hz,path ht⟩)).apply i)
    (fun t ht => ((a.hol_task hz (path ⟨ht.1.le,ht.2.le⟩)).hasDifZ_comp (f := p) (by
      simpa using ((HasDifZ.id (x:=t) (v:=1)).smul (.const u)).add (.const y))).apply i)

  rw [e,show p 0 = y by simp [p],sub_zero] at ht'
  rw [Pi.sub_apply,ht',abs_mul,abs_of_pos cp]
  exact mul_le_mul_of_nonneg_right (a.tight hz (path ⟨ht.1.le,ht.2.le⟩) u hu i) cp.le

theorem shrinks (hz : a.Deep z) : ShrinksZ (a.task z) a.cube :=
  (a.task_lip hz).shrinks (by karith)

omit [ArcTheory] [IntegrationTheory] in
private theorem out {A R : Type} [Reps A R] {S : Set A}
    {D : Set (KV 3)} {f : A → KV 3 → KV 3}
    (shr : ∀ x ∈ S, ShrinksZ (f x) D)
    (guarded : ∀ x ∈ S, GuardZ ((f x) '' D) D)
    (zero : 0 ∈ D)
    (lifts : LiftsOn (Function.uncurry f) (S ×ˢ D)) :
    (∀ x ∈ S, fixedZ (f x) D ∈ D ∧ f x (fixedZ (f x) D) = fixedZ (f x) D) ∧
    LiftsOn (fun x => fixedZ (f x) D) S := by
  constructor
  · exact fun z hz => (shr z hz).spec_guard ⟨0,zero⟩ (guarded z hz)
      (lifts.comp ((LiftsOn.const z).pair .id) (fun _ h => ⟨hz,h⟩))
  obtain ⟨g,h⟩ := lifts
  refine ⟨fun y => Render.fixed (fun d => g (y,d)) 0, ?_⟩
  intro z hz y hy
  exact (shr z hz).render (g := fun d => g (y,d)) (guarded z hz)
    (fun _ hd _ hg => h ⟨hz,hd⟩ (hy.pair hg)) zero .zero

theorem solved (hz : a.Deep z) :
    a.delta z ∈ a.cube ∧ a.task z (a.delta z) = a.delta z :=
  (out (fun _ => a.shrinks) (fun _ => a.guarded) a.zero_cube a.lift_task).1 z hz

theorem delta_lift : LiftsOn a.delta {z | a.Deep z} :=
  (out (fun _ => a.shrinks) (fun _ => a.guarded) a.zero_cube a.lift_task).2

theorem back_flat (hz : a.Deep z) : a.Flat (a.back z) :=
  a.move_flat hz (a.solved hz).1

theorem right (hz : a.Deep z) : a.ξ (a.back z) = z := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have h : -(gradTS a.b.A (a.back z)).2.2 = a.delta z := (a.solved hz).2
  change z.2.1 + a.delta z + (gradTS _ _).2.2 = _
  rw [← h,add_assoc,neg_add_cancel,add_zero]

theorem left (hz : a.Flat z) (k : a.Deep (a.ξ z)) : a.back (a.ξ z) = z := by
  let d := -(gradTS a.b.A z).2.2
  have e : move (a.ξ z) d = z := Prod.ext rfl (Prod.ext (add_neg_cancel_right ..) rfl)

  have p : d ∈ a.cube := by
    intro i
    rw [show d = -(gradTS a.b.A z).2.2 from rfl,Pi.neg_apply,abs_neg]
    exact le_trans ((a.gradient hz).2.2 i) (by karith [a.sp])
  have h : a.task (a.ξ z) d = d := by rw [task,e]
  rw [back,delta,(a.shrinks k).eq p h,e]

variable {r : ℝ} (hr : σG/1000 ≤ r)
include hr

omit [ArcTheory] [IntegrationTheory] [GenericTheory] hr in
private theorem move_high {y : TS K} {d d' : KV 3}
    (h : High r (y-z)) (g : High r (d'-d)) :
    High r (move y d' - move z d) := by
  refine High.pair h.fst (High.pair ?_ h.snd.snd)
  dsimp only [move]
  rw [add_sub_add_comm]
  exact h.snd.fst.add g

private theorem residual (hz : a.Deep z) {y : TS K}
    (h : High r (y-z)) (g : High r (d-a.delta z)) : High r (a.task y d - d) := by
  have q := (a.grad hr).high (cozy_water (by rarith [hr]))
    (a.well (a.move_flat hz (a.solved hz).1)) (move_high h g)
  have w : High r (a.task y d - a.task z (a.delta z)) := by
    rw [task,task,neg_sub_neg]
    exact q.snd.snd.sub_symm
  rw [(a.solved hz).2] at w
  exact w.sub_trans g.sub_symm

omit hr in
private theorem delta_error (hz : a.Deep z) (g : Price r (a.task z d - d)) (hd : d ∈ a.cube) :
    Price r (a.delta z - d) := by
  refine ((a.task_lip hz).price_iff (by karith) (low_coin (by karith)) (a.solved hz).1 hd).mpr ?_
  rw [(a.solved hz).2,sub_self]
  exact (Price.zero.sub g)

private theorem inset (hz : a.Deep z) (h : High r (d-a.delta z)) : d ∈ a.cube := by
  intro i
  have l : Low 0 (0.1*a.s) := by
    simpa only [zero_add] using ((low_coin (x:=0.1) (by karith)).mul a.life.low)
  have k := ((h.apply i).mono (by rarith [hr])).abs_lt l
  rw [Pi.sub_apply,abs_of_pos (show 0 < 0.1*a.s by karith [a.sp])] at k
  have p := a.bound hz (a.solved hz).1 i
  rw [(a.solved hz).2] at p
  karith [abs_sub_abs_le_abs_sub (d i) (a.delta z i),k,p,a.sp]

theorem delta_light : Light (Mesh.disc r {z | a.Deep z}).pad r a.delta := by
  refine ⟨a.delta_lift, ?_, ?_⟩
  · intro g h
    refine arc_implicit r r (fun t d => a.task (g t) d - d)
      (Arc.const (a.delta (g 0))) mem_disc_self
      (fun _ ht => sub_eq_zero.mpr (a.solved (h.maps ht)).2)
      ?_ (fun _ ht _ hd => (a.residual hr h.zero (h.plot.2 ht) hd).price)
      (fun _ ht _ hd _ _ e => a.delta_error (h.maps ht) e (a.inset hr h.zero hd))
    intro d hd gd
    have u : Arc (fun t => move (g t) (d t)) :=
      let v := h.plot.1
      v.fst.pair ((v.snd.fst.add hd).pair v.snd.snd)
    exact (((a.grad hr).hol (cozy_water (by rarith [hr]))
      (a.well (a.move_flat h.zero (a.solved h.zero).1)) u
      (fun _ ht => move_high (h.plot.2 ht) (gd _ ht))).snd.snd.neg).sub hd
  · intro g h t ht
    obtain ⟨p,hp,e⟩ := a.residual hr h.zero (h.plot.2 ht)
      (d := a.delta (g 0)) (by rw [sub_self]; exact .zero)
    exact ⟨p,hp,a.delta_error (h.maps ht) e (a.solved h.zero).1⟩

theorem back_light : Light (Mesh.disc r {z | a.Deep z}).pad r a.back :=
  Light.id.fst.pair ((Light.id.snd.fst.plus (a.delta_light hr)).pair Light.id.snd.snd)

end

end Tor.Harps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
