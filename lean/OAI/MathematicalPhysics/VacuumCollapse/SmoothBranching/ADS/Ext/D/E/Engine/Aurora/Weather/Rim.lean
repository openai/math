module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# At the aperture

Price ladder, shutter stability and the rim (the frame `axes`),
including lifting its columns as functions downstairs. For ADS dann.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc T.Glide Place
open scoped Matrix

open Geo

variable [Request] [Design] [Forecast] [Zoom]

variable {b : Book} {a : Atlas b}

/-! ### Prices -/

abbrev room (b : Book) : ℝ := b.f * Dial.room b.page

namespace Dawn

variable (d : Dawn a)
include d

theorem roll :
    0 < b.w ∧
    10^8*b.w < hush b ∧
    10^8*hush b < room b ∧
    10^8*room b < tint b ∧
    10^8*tint b < dust b ∧
    10^8*dust b < b.blank ∧
    10^8*b.blank < b.band ∧
    10^8*b.band < b.clock ∧
    10^8*b.clock < tilt b ∧
    10^8*tilt b < b.tz ∧
    10^8*b.tz < b.d ∧
    10^8*b.d < flash b := by
  rw [d.width, Book.fare]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ < Depth.pitch b.yr.x ∧ _ * Depth.pitch b.yr.x < _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    eprice [b.yr.pos]

theorem wp : 0 < b.w := d.roll.1

theorem dp : 0 < b.d := by karith [d.roll]

omit d in
theorem pi (b : Book) : ExactPrice (tilt b) b.dial.pi := ExactPrice.mon _

omit d in
theorem diameter (b : Book) : ExactPrice (2*b.d) b.dial.Ldiam := by
  have h : ExactPrice b.d b.dial.δ := ExactPrice.mon _
  have s : ExactPrice 0 (1e-14 : K) := by
    convert (ExactPrice.real (by norm_num : (1/10^14 : ℝ) ≠ 0)) using 1
    rw [map_div₀, map_pow, map_ofNat, map_one]
    norm_num
  simpa using s.mul (h.pow 2)

theorem h : ExactPrice (0.4*b.d) a.lamp.h := by
  unfold Lamp.h
  convert d.field.clear.price.pow 2 using 1; push_cast; ring

theorem dpriceLamp : ExactPrice b.d a.lamp.D := by
  unfold Lamp.D
  convert d.field.clear.price.pow 5 using 1; push_cast; ring

theorem M : ExactPrice (-2.4*b.d - b.clock) a.lamp.M := by
  have h := d.field.clock.div (d.field.clear.price.pow 12)
  rw [Lamp.L, mul_div_cancel_right₀ _ (pow_ne_zero _ d.field.clear.pos.ne')] at h
  convert h using 1; push_cast; ring

theorem hsq : ExactPrice (0.8*b.d) (a.lamp.h^2) := by
  convert d.h.pow 2 using 1; push_cast; ring

private theorem hs : High 0 (a.lamp.h^2) := d.hsq.price.high (by karith [d.dp])

private theorem hc : 0 ≤ 1 - a.lamp.h^2 :=
  sub_nonneg.mpr (abs_lt.mp (by simpa using d.hs.abs_lt ExactPrice.one.low)).2.le

theorem k : ExactPrice 0 a.lamp.k := by
  simpa only [zero_div] using! (ExactPrice.one.sub d.hs).sqrt d.hc

theorem gap : ExactPrice (0.8*b.d) (1 - a.lamp.k) := by
  have e : ExactPrice 0 (1 + a.lamp.k) := ⟨Price.one.add d.k.price,
    ExactPrice.one.low.of_abs_le (by
      rw [abs_one]; exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _))⟩
  rw [show 1 - a.lamp.k = a.lamp.h^2/(1 + a.lamp.k) by
    rw [eq_div_iff e.ne_zero]
    unfold Lamp.k
    linear_combination - K.sq_sqrt d.hc]
  simpa using d.hsq.div e

end Dawn

/-! ### Shutter and eyes -/

namespace Dawn

variable (d : Dawn a)
include d

theorem band {p} (hp : b.Shutter p) : p ∈ b.ann.pocketBand :=
  Cove.band d.regular (hp.depth.high (by karith [d.roll]))

theorem peer {p q} (hp : b.Shutter p) (h : Peer b.ann q p) : b.Shutter q where
  depth := h.depth ▸ hp.depth
  floor := h.depth ▸ hp.floor
  ap := by
    simpa [mul_div_cancel₀ _ d.regular.a.pos.ne'] using hp.ap.turn h.turn

omit d in
theorem keep {p q} (hp : b.Shutter p)
    (h : High (2*b.d) (q 2 - p 2)) (y : High (room b) (q 3 - p 3)) : b.Shutter q where
  depth := by simpa using h.price.add hp.depth
  ap := hp.ap.perturb (mon_pos _).le (ExactPrice.mon _).low y
  floor := by
    have e : q 2 - p 2 ≺ₖ₀ b.dial.Ldiam :=
      klittle_base_iff.mpr (by
        simpa [LapEq] using lap_zero h (diameter b).low)
    refine KBound.trans_little (.of_le (le_max_right ..) ?_) (hp.floor.add e.abs)
    refine max_le ?_ (add_nonneg (le_max_right ..) (abs_nonneg _))
    karith [le_max_left (1e-20*b.dial.Ldiam - p 2) 0, neg_le_abs (q 2 - p 2)]

theorem frost_lit {p q} (hp : b.Shutter p) (h : q ∈ box (frost b (dust b)) p) :
    b.Shutter q :=
  keep hp ((h 2).mono (by simp [frost]; karith [d.roll]))
    ((h 3).mono (by simp [frost]; karith [d.roll]))

theorem eyes {X} (hx : lit b X) :
    ∃ y ∈ Glass.eyes b.ann, ∃ q ∈ Glass.patch,
      b.Shutter ((a.lens y).port q) ∧ b.ann.pocketChart ((a.lens y).port q) = X := by
  obtain ⟨p,hp,rfl⟩ := hx
  let z := p 3 / b.ann.a
  let v := -(z / (2*K.pi)).floor * (2*K.pi)
  have pos : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos
  let t := b.ann.a * v
  have ht : Turn (t / b.ann.a) := by
    rw [show t/b.ann.a = v by simp [t,d.regular.a.pos.ne'], Turn]
    unfold v
    rw [mul_div_cancel_right₀ _ pos.ne']
    exact (IntK.floor _).neg
  let u := p + ![0,0,0,t]
  have k : Peer b.ann u p := .shift 0 0 ht
  have hu := d.peer hp k
  have y : u 3 ∈ Glass.eyes b.ann := by
    refine ⟨hu.ap.pocket_of_one_le d.regular (mon_pos _).le (by norm_num), ?_⟩
    change |(p 3 + b.ann.a*v)/b.ann.a| ≤ 100
    rw [add_div, mul_div_cancel_left₀ _ d.regular.a.pos.ne']
    change |z + v| ≤ 100
    have four : K.pi ≤ 4 := by simpa [map_ofNat] using! K.real_strictMono.monotone Real.pi_le_four
    rw [abs_le]
    unfold v
    constructor
    · karith [(le_div_iff₀ pos).mp (K.floor_le (z / (2*K.pi)))]
    · karith [(div_lt_iff₀ pos).mp (K.lt_floor_add_one (z / (2*K.pi))),four]
  obtain ⟨atEye,g,_⟩ := d.eye _ y

  have m : u ∈ Glass.window b.d (a.lens (u 3)).y :=
    ⟨hu.depth, by rw [atEye, sub_self]; exact .zero⟩
  refine ⟨_,y,_,g.into_back m,?_⟩
  rw [g.right m]
  exact ⟨hu,k.chart d.regular (d.band hp) (add_zero _) (add_zero _)⟩

/-- Lighting pulls back to any representation of the Cartesian point. -/
theorem shutter {q} (hq : q ∈ b.ann.pocketBand) (h : lit b (b.ann.pocketChart q)) :
    b.Shutter q := by
  obtain ⟨p,hp,e⟩ := h
  exact d.peer hp (.of_chart d.regular hq (d.band hp) e.symm)

theorem dust_wide (p : KV 4) :
    box (frost b (dust b)) p ⊆ disc (1000*b.w) p :=
  fun _ h => high_pi_iff.mpr fun i => (h i).mono (by fin_cases i <;> simp [frost] <;> karith [d.roll])

theorem blank_dust (p : KV 4) :
    box (frost b b.blank) p ⊆ box (frost b (dust b)) p :=
  fun q h i => (h i).mono (by fin_cases i <;> simp [frost] <;> karith [d.roll])

end Dawn

/-! ### The rim -/

abbrev JC (b : Book) := T.Glide.jac b.ann.pocketChart

def mark (b : Book) : KV 4 := ![1,b.dial.pi^2,b.dial.pi,b.dial.pi]

def gauge (b : Book) : KMat 4 4 := Matrix.diagonal (mark b)

namespace Dawn

variable (d : Dawn a)
include d

theorem axes_eq (p) :
    axes b p = b.ann.pocketUnit • mer b.ann p false * gauge b := by
  rw [mer, ← smul_mul_assoc, smul_smul, mul_inv_cancel₀ d.regular.pocketUnit_pos.ne', one_smul]
  rfl

theorem jc_eq (p) :
    JC b p = b.ann.pocketUnit • Mer.N b.ann p := by
  rw [Mer.N, smul_smul, mul_inv_cancel₀ d.regular.pocketUnit_pos.ne', one_smul]

omit d in
theorem gauge_det (b : Book) : (gauge b).det ≠ 0 := by
  rw [gauge, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  fin_cases i <;> simp [mark, (pi b).ne_zero]

theorem gauge_price : Price 0 (gauge b) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [gauge, Matrix.diagonal_apply]
  split
  · fin_cases i
    · exact .one
    · exact ((pi b).pow 2).price.mono (by push_cast; karith [d.roll])
    all_goals exact (pi b).price.mono (by karith [d.roll])
  · exact .zero

theorem gauge_inverse : Price (-(2*tilt b)) (gauge b)⁻¹ := by
  have e : Matrix.diagonal (fun i => (mark b i)⁻¹) = (gauge b)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [gauge, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext i
    exact mul_inv_cancel₀ (by fin_cases i <;> simp [mark,(pi b).ne_zero])
  rw [← e]
  refine price_matrix_iff.mpr fun i j => ?_
  rw [Matrix.diagonal_apply]
  split
  · fin_cases i
    · change Price _ (1:K)⁻¹
      rw [inv_one]
      exact Price.one.mono (by karith [d.roll])
    · exact ((pi b).pow 2).inv.price.mono (by simp)
    all_goals exact (pi b).inv.price.mono (by karith [d.roll])
  · exact .zero

variable [StaffTheory] {p} (hp : p ∈ b.ann.pocketBand)
include hp

theorem jc_price : Price (-(2*b.w)) (JC b p) := by
  rw [d.jc_eq]
  simpa using (Spring.unit d.regular).val.smul ((StaffTheory.line d.regular).bars hp).price

variable [MeridianTheory]

theorem jac_good :
    (JC b p).det ≠ 0 ∧ Price (-(3*b.w)) (JC b p)⁻¹ := by
  let C := (b.ann.gPocket p)⁻¹ * (Mer.N b.ann p)ᵀ * b.ann.gCart (b.ann.pocketChart p)
  have h := (StaffTheory.line d.regular).bars hp
  have g := MeridianTheory.isFrame (Cove.close d.regular hp) false
  have m : b.ann.pocketUnit⁻¹ • C * JC b p = 1 := by

    rw [smul_mul_assoc, ← mul_smul_comm]
    change C * Mer.N b.ann p = 1
    rw [show C = _ from mul_assoc _ _ _, mul_assoc,h.basis]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g.g_det)
  constructor
  · intro z
    have k := congrArg Matrix.det m
    rw [Matrix.det_mul, z, mul_zero, Matrix.det_one] at k
    exact zero_ne_one k
  have gm := d.regular.cart_reg.val (b.ann.pocketChart p)
    (d.regular.toCharted.into (q := b.ann.pocket p) hp) _ mem_disc_self
  rw [Matrix.inv_eq_left_inv m]
  exact ((Spring.unit d.regular).inv.smul
    (((Spring.price_metric_inv d.regular hp).matMul h.price.transposeZ).matMul gm)).mono (by karith)

theorem axesOK :
    (axes b p).det ≠ 0 ∧ Price (-0.001*b.d) (axes b p) ∧ Price (-0.001*b.d) (axes b p)⁻¹ := by
  have f := MeridianTheory.isFrame (Cove.close d.regular hp) false
  obtain ⟨k,v⟩ := d.jac_good hp
  refine ⟨?_, (((d.jc_price hp).matMul f.price).matMul d.gauge_price).mono
    (by karith [d.roll]),?_⟩
  · rw [axes, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero k f.det) (gauge_det b)
  rw [axes, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  exact (d.gauge_inverse.matMul (f.price_inv.matMul v)).mono (by karith [d.roll])

end Dawn

namespace Dawn

variable [StaffTheory] (d : Dawn a)
include d

theorem axes_az {p} (hp : b.Shutter p) (t z) :
    let f := Rotate.Iso.az t z
    ∃ q, b.Shutter q ∧ b.ann.pocketChart q = f.pos (b.ann.pocketChart p) ∧
      axes b q = f.m * axes b p := by
  obtain ⟨u,v,e⟩ := Spring.exists_wheel d.regular t z
  rw [e]; dsimp only
  refine ⟨_, d.peer hp (.of_slide ..), Spring.slide_chart d.regular (d.band hp) u v, ?_⟩
  rw [d.axes_eq, d.axes_eq, ((StaffTheory.line d.regular).staff (d.band hp) false).slide,
    Spring.wheel_m, ← mul_smul_comm, ← mul_assoc]

theorem axes_deck {p q} (hp : p ∈ b.ann.pocketBand) (hq : q ∈ b.ann.pocketBand)
    (e : b.ann.pocketChart p = b.ann.pocketChart q) : axes b p = axes b q := by
  rw [d.axes_eq, d.axes_eq, ((StaffTheory.line d.regular).staff hp false).deck hq e]

theorem jc_deck {p q} (hp : p ∈ b.ann.pocketBand) (hq : q ∈ b.ann.pocketBand)
    (e : b.ann.pocketChart p = b.ann.pocketChart q) : JC b p = JC b q := by
  rw [d.jc_eq, d.jc_eq, ((StaffTheory.line d.regular).bars hp).deck hq e]

theorem axes_dust {p} (hp : b.Shutter p) :
    Hol (axes b) (box (frost b (dust b)) p) := by
  rw [show axes b = _ from funext d.axes_eq]
  have g := ((StaffTheory.line d.regular).hol (d.band hp) false).mono
    (Set.subset_inter (d.dust_wide p) (fun _ h => d.band (d.frost_lit hp h)))
  exact ((Hol.const _).smul g).matMulZ (Hol.const _)

end Dawn

/-! ### Lifting downstairs

Extend the ambient metric and the axes with a cutoff in depth.
-/

namespace Dawn

open Ultra

variable (d : Dawn a)
include d

/-- Descent with cutoff. Used on axes, metric; can lift anything
transforming consistently through a shallow region. -/
theorem down [Locate] [ArcTheory] (F : KV 4 → KMat 4 4)
    (lift : LiftsOn F {p | High b.w (p 2)})
    (deck : ∀ p q, High b.w (p 2) → High b.w (q 2) →
      b.ann.pocketChart p = b.ann.pocketChart q → F p = F q) :
    ∃ f : KV 4 → KMat 4 4, Lifts f ∧
      ∀ p, b.Shutter p → f (b.ann.pocketChart p) = F p := by
  classical
  let z (x : KV 4) := |b.ann.level x * mon (-b.d)|
  have lz : Lifts z :=
    (((LiftsOn.const _).mul (d.regular.pitch_lifts.sub (.const _))).mul (.const _)).abs
  let U := {x | z x < 3}
  have shallow (x) (h : x ∈ U) : High b.w (b.ann.level x) := by
    have g := (Price.ofNat 3).of_abs_le (h.le.trans (le_abs_self _))
    simpa [mul_div_cancel_right₀ _ (mon_pos (-b.d)).ne'] using
      (g.div (ExactPrice.mon (-b.d)).low).high (by karith [d.roll] : b.w < _)
  let p (x : KV 4) := Classical.epsilon (fun p => High b.w (p 2) ∧ b.ann.pocketChart p = x)
  have val {x q} (e : b.ann.pocketChart q = x) (hq : High b.w (q 2)) :
      F (p x) = F q := by
    have k : High b.w (p x 2) ∧ b.ann.pocketChart (p x) = x :=
      Classical.epsilon_spec (show ∃ q, High b.w (q 2) ∧ b.ann.pocketChart q = x from ⟨q,hq,e⟩)
    exact deck _ _ k.1 hq (k.2.trans e.symm)

  have fp : LiftsOn (F ∘ p) U := by
    obtain ⟨m,hm⟩ := lift
    obtain ⟨n,hn⟩ := d.regular.toRegular.exists_reader
    obtain ⟨k,hk⟩ := (Spring.unpocket d.regular).lifts
    refine ⟨m ∘ k ∘ n,?_⟩
    intro x hx xr hr
    obtain ⟨q,hq,e,rd⟩ := hn x (Cove.tube d.regular (shallow _ hx)) hr
    have h : High b.w (b.ann.unpocket q 2) := by
      have g := shallow x hx
      rw [Ann.level, ← e, d.regular.pitch_chart hq] at g
      exact g
    have f : b.ann.pocketChart (b.ann.unpocket q) = x := by
      simp [Ann.pocketChart,d.regular.pocket_unpocket,e]
    rw [Function.comp_apply, val f h]
    exact hm h (hk trivial rd)
  refine ⟨fun x => (2-z x).smoothTransition • F (p x), ?_, ?_⟩
  · refine LiftsOn.glue₂ (.lt lz (.const 3)) (.lt (.const 2) lz)
      (fun x _ => by by_cases h : 2 < z x; exact Or.inr h; left; linarith) ?_ ?_
    · exact ((((LiftsOn.const _).sub lz).smoothTransition).mono (Set.subset_univ _)).smul
        (fp.mono (fun _ h => h.2))

    · refine (LiftsOn.const 0).congr fun x h => ?_
      rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.2.le),zero_smul]
  · intro q hq
    have h := ((hq.depth.mul (Price.mon (-b.d))).high (by karith [d.dp] : (0:ℝ) < _)).abs_lt
      ExactPrice.one.low
    rw [abs_one] at h
    dsimp only [z]
    rw [Cove.level d.regular (d.band hq),
      K.smoothTransition.one_of_one_le (by linarith only [h]), one_smul]
    exact val rfl (hq.depth.high (by karith [d.roll]))

variable [Locate] [ArcTheory]

theorem lift_axes [StaffTheory] :
    ∃ f : KV 4 → KMat 4 4, Lifts f ∧
      ∀ p, b.Shutter p → f (b.ann.pocketChart p) = axes b p := by
  have sub : {p | High b.w (p 2)} ⊆ b.ann.pocketBand := fun _ => Cove.band d.regular
  have wide : WideZ {p : KV 4 | High b.w (p 2)} := by
    refine ⟨b.w, ?_⟩
    intro x hx y hy
    show High _ _
    simpa using ((mem_disc.mp hy).apply 2).add hx
  refine d.down _ ?_ (fun _ _ hp hq => d.axes_deck (sub hp) (sub hq))
  rw [show axes b = _ from funext d.axes_eq]
  have g := (StaffTheory.line d.regular).lifts wide sub false
  exact ((LiftsOn.const _).smul g).matMul (.const _)

theorem lift_cart {g : KV 4 → KMat 4 4} (hg : LiftsOn g b.ann.tube) :
    ∃ f : KV 4 → KMat 4 4, Lifts f ∧ ∀ x, lit b x → f x = g x := by
  have sub : {p | High b.w (p 2)} ⊆ b.ann.pocketBand := fun _ => Cove.band d.regular
  obtain ⟨f,l,h⟩ := d.down (g ∘ b.ann.pocketChart)
    (hg.comp ((Spring.chart d.regular).lifts.mono sub)
      (fun p hp => d.regular.toCharted.into (q := b.ann.pocket p) (sub hp)))
    (fun _ _ _ _ => congrArg g)
  refine ⟨f,l,?_⟩
  rintro x ⟨p,hp,rfl⟩
  exact h p hp

end Dawn

/-! ### Triangular frame and rim columns -/

open Geo.Meridian
abbrev Bulb (b : Book) (p) := ortho (b.ann.gPocket p)
abbrev rate (b : Book) (p) := Bulb b p 0 0

section

omit [Request] [Design] [Forecast] in
theorem two : ExactPrice 0 (2:K) := by
  simpa [map_ofNat] using (ExactPrice.real (by norm_num : (2:ℝ) ≠ 0))

omit [Request] [Design] [Forecast] in
theorem worth {x : K} (h : |x-1| ≤ 0.01) : ExactPrice 0 x ∧ 0 < x := by
  rw [abs_le] at h
  have hh : ExactPrice 0 (2:K)⁻¹ := by simpa using two.inv
  refine ⟨⟨two.price.of_le (by karith [h]) (by karith [h]), hh.low.of_abs_le ?_⟩, by karith [h]⟩
  apply le_trans _ (le_abs_self _)
  rw [abs_of_pos (by norm_num)]
  karith [h]

omit [Request] [Design] [Forecast] in
theorem near {J : KMat 4 4} (h : ∀ i j, |(J - 1) i j| ≤ 0.01) :
    Price 0 J ∧ ∀ i, ExactPrice 0 (J i i) ∧ 0 < J i i := by
  refine ⟨?_, fun i => worth (by simpa using h i i)⟩
  rw [← sub_add_cancel J 1]
  refine Price.add (price_matrix_iff.mpr fun i j => ?_) Price.one
  exact Price.one.of_abs_le ((h i j).trans (by norm_num))

end

namespace Dawn

variable [OrthoTheory] (d : Dawn a) {p} (hp : p ∈ b.ann.pocketBand)
include d hp

theorem ortho_ok : IsOrtho (b.ann.gPocket p) :=
  OrthoTheory.isOrtho (Cove.close d.regular hp)

theorem bulb_price : Price 0 (Bulb b p) := (near (d.ortho_ok hp).bound).1

theorem bulb_diag i : ExactPrice 0 (Bulb b p i i) ∧ 0 < Bulb b p i i :=
  (near (d.ortho_ok hp).bound).2 i

theorem triad : Lamp.Triad (b.ann.gPocket p) (Bulb b p) := by
  have f := d.ortho_ok hp
  exact ⟨Cove.mink_eq ▸ f.basis, f.ez 0 (by decide), ⟨f.et_x, f.et_y⟩,
    ⟨f.ez _ (by decide), f.ez _ (by decide)⟩, f.ey, fun i => (d.bulb_diag hp i).2⟩

omit [Request] [Design] [Forecast] [OrthoTheory] d hp in
private theorem time_eq (g : KMat 4 4) :
    ortho g 0 0 = (normT g)⁻¹ := by
  change et g 0 = _
  simp [et,stripZ,ez]

theorem rate_price : ExactPrice 0 (rate b p) := (d.bulb_diag hp 0).1

theorem clear_ray (neg) :
    forward (b.ann.gPocket p) neg 0 = rate b p •
      (Bulb b p *ᵥ ![1,0,0,sign neg]) := by

  have t : Meridian.time (b.ann.gPocket p) 0 = rate b p := by
    rw [rate, Bulb,time_eq]
    simp [Meridian.time]
  rw [forward,yaw,t,zero_smul,sub_zero, zero_pow (by decide), sub_zero,
    show root (rate b p ^ 2) = _ from K.sqrt_sq (d.bulb_diag hp 0).2.le]
  funext i
  simp [Bulb,ortho]
  ring

end Dawn

/-- The shots peel off a scalar from each rim column and give the
remaining direction in the ortho frame. -/
def shot : Fin 4 → KV 4 := ![![1,0,0,1], ![1,0,0,-1], Pi.single 1 1, Pi.single 2 1]

def shine (b : Book) (p : KV 4) : KV 4 :=
  ![rate b p, b.dial.pi^2 / (2*rate b p), b.dial.pi, b.dial.pi]

def pin (b : Book) (p e : KV 4) := JC b p *ᵥ (Bulb b p *ᵥ e)

omit [Request] [Design] [Forecast] in
theorem shot_price (i) : Price 0 (shot i) := by
  intro j
  fin_cases i <;> fin_cases j <;>
    first | exact Price.one | exact Price.zero | exact Price.one.neg

namespace Dawn

variable [OrthoTheory] (d : Dawn a) {p} (hp : p ∈ b.ann.pocketBand)
include d hp

theorem shot_col (i) : (axes b p).col i = shine b p i • pin b p (shot i) := by
  have c (A B : KMat 4 4) : (A * B).col i = A *ᵥ B.col i := rfl
  have t (A : KMat 4 4) (m : KV 4) : (A * Matrix.diagonal m).col i = m i • A.col i := by
    funext j; simp [mul_comm]
  rw [axes,mul_assoc,c,t,pin,← Matrix.mulVec_smul]
  apply congrArg
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by fin_cases i <;> decide with rfl|rfl|rfl|rfl
  · rw [Geo.frame_plus,d.clear_ray hp]
    exact one_smul _ _
  · change b.dial.pi^2 • counter _ _ = (b.dial.pi^2 / (2 * rate b p)) • _
    have n := (d.rate_price hp).ne_zero
    rw [counter,d.clear_ray hp, show normT (b.ann.gPocket p) = (rate b p)⁻¹ by
        rw [rate,Bulb,time_eq,inv_inv],
      smul_smul,smul_smul]
    have e : b.dial.pi^2 * (((rate b p)⁻¹)^2/2 * rate b p) =
        b.dial.pi^2 / (2 * rate b p) := by field_simp
    rw [mul_assoc,e]
    rfl
  · rw [show shot 2 = Pi.single 1 1 from rfl, Matrix.mulVec_single_one]
    rfl
  · rw [show shot 3 = Pi.single 2 1 from rfl, Matrix.mulVec_single_one]
    rfl

theorem shot_cast (r : KV 4) i :
    ((axes b p)ᵀ *ᵥ r) i = shine b p i * (r ⬝ᵥ pin b p (shot i)) := by
  change (axes b p).col i ⬝ᵥ r = _
  rw [d.shot_col hp,smul_dotProduct,smul_eq_mul,dotProduct_comm]

theorem shine_price (i) :
    ExactPrice (![0,2*tilt b,tilt b,tilt b] i) (shine b p i) := by
  fin_cases i
  · exact d.rate_price hp
  · change ExactPrice (2*tilt b) (_ / _)
    simpa using ((pi b).pow 2).div (two.mul (d.rate_price hp))
  · exact pi b
  · exact pi b

end Dawn

/-! ### The west calibration -/

omit [Request] [Design] [Forecast] in
theorem patch_disc {q} (hq : q ∈ Glass.patch) : disc 0 q ⊆ Glass.patch :=
  fun _ h =>
    ⟨by simpa using ((mem_disc.mp h).price.apply 2).add hq.1,
     by simpa using ((mem_disc.mp h).price.apply 3).add hq.2⟩

abbrev Lit (a : Atlas b) (g : Glass) := g.Lit b.ann b.w b.d a.lamp
abbrev JP (g : Glass) := T.Glide.jac g.port

def west (a : Atlas b) (g : Glass) : K := a.lamp.D * g.tc.ratio ^ 2 / g.A

namespace Lit

variable {g : Glass} (h : Lit a g)
include h

theorem ratio : ExactPrice 0 g.tc.ratio := (worth (h.fair.ratio.trans (by norm_num))).1

theorem tc : Price 0 g.tc.frame := (near fun i j => (h.fair.frame i j).trans (by norm_num)).1

theorem unitA : ExactPrice 0 g.A := ((near fun i j => (h.fair.frame i j).trans (by norm_num)).2 0).1

theorem holAt {q} (hq : q ∈ Glass.patch) : HolAt g.port q := ⟨_, h.hol.mono (patch_disc hq)⟩

theorem inside {q} (hq : q ∈ Glass.patch) : g.port q ∈ b.ann.pocketBand := h.band (h.into hq)

end Lit

namespace Dawn

variable (d : Dawn a) {g : Glass} (h : Lit a g) {q} (hq : q ∈ Glass.patch)
include d h

theorem west_price : ExactPrice b.d (west a g) := by
  simpa [west] using (d.dpriceLamp.mul (h.ratio.pow 2)).div h.unitA

include hq

theorem jcomp [ArcTheory] :
    T.Glide.jac (b.ann.pocketChart ∘ g.port) q = JC b (g.port q) * JP g q :=
  jac_comp ⟨_,(Spring.chart d.regular).hol _ (h.inside hq)⟩ (h.holAt hq)

theorem jp_side (j : Fin 4) (hj : j ≠ 3) : Price (2*b.d) ((JP g q).col j) := by
  have col (i) : Price 0 (g.tc.frame.col i) := fun k => h.tc k i
  rcases show j = 0 ∨ j = 1 ∨ j = 2 from by fin_cases j <;> simp_all with rfl|rfl|rfl
  · rw [h.column₀ hq]
    exact ((d.dpriceLamp.pow 3).price.smul (col _)).mono (by push_cast; karith [d.dp])
  · rw [h.column₁ hq]
    have k : Price 0 (![-a.lamp.h,1,0,0] : KV 4) := by
      intro i; fin_cases i
      · exact d.h.price.neg.mono (by karith [d.dp])
      · exact Price.one
      · exact Price.zero
      · exact Price.zero
    exact ((d.dpriceLamp.pow 2).price.smul (h.tc.mulVec k)).mono (by simp)
  · have u := ((h.column₂ hq).mono (by karith [d.dp] : 0 ≤ 0.9*b.d)).add (col 2)
    rw [sub_add_cancel] at u
    simpa [smul_smul, d.dpriceLamp.ne_zero] using! ((d.dpriceLamp.pow 2).price.smul u)

theorem jp_ray :
    Price (0.4*b.d) (a.lamp.D⁻¹ • (JP g q).col 3 - g.tc.frame *ᵥ shot 0) := by

  let v : KV 4 := ![1,-a.lamp.h,0,a.lamp.k]
  have e : Price (0.4*b.d) (shot 0 - v) := by
    intro i
    fin_cases i
    · change Price _ (1 - 1 : K); rw [sub_self]; exact .zero
    · change Price _ (0 - -a.lamp.h); simpa using d.h.price
    · change Price _ (0 - 0 : K); rw [sub_self]; exact .zero
    · exact d.gap.price.mono (by karith [d.dp])
  rw [← sub_add_sub_cancel _ (g.tc.frame *ᵥ v)]
  refine Price.add ((h.column₃ hq).mono (by karith [d.dp])) ?_
  simpa [Matrix.mulVec_sub] using (h.tc.mulVec e).neg

theorem jp_price : Price b.d (JP g q) := by
  intro i j
  by_cases n : j = 3
  · subst j
    have v : Price 0 (g.tc.frame *ᵥ shot 0) := by simpa using h.tc.mulVec (shot_price 0)
    have u := ((d.jp_ray h hq).mono (by karith [d.dp] : 0 ≤ 0.4*b.d)).add v
    rw [sub_add_cancel] at u
    have k := d.dpriceLamp.price.smul u
    rw [add_zero,smul_smul,mul_inv_cancel₀ d.dpriceLamp.ne_zero, one_smul] at k
    exact k i
  exact (d.jp_side h hq j n).mono (by karith [d.dp]) i

theorem jp_incoming {v : KV 4} (pv : Price (-0.5*b.d) v) (e : v 3 = 1) :
    Price (0.4*b.d) (a.lamp.D⁻¹ • (JP g q *ᵥ v) - g.tc.frame *ᵥ shot 0) := by
  have k : Price (2*b.d + -0.5*b.d) (JP g q *ᵥ v - (JP g q).col 3) := by
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_sub]
    intro i
    unfold Matrix.mulVec dotProduct
    refine Price.sum fun j _ => ?_
    by_cases n : j = 3
    · subst j
      rw [Pi.sub_apply,e,Pi.single_eq_same,sub_self,mul_zero]
      exact .zero
    · rw [Pi.sub_apply,Pi.single_eq_of_ne n,sub_zero]
      exact ((d.jp_side h hq j n) i).mul (pv _)
  rw [← sub_add_sub_cancel _ (a.lamp.D⁻¹ • (JP g q).col 3), ← smul_sub]
  exact ((d.dpriceLamp.inv.price.smul k).mono (by karith [d.dp])).add (d.jp_ray h hq)

variable [OrthoTheory]

theorem jp_west {v : KV 4} (pv : Price (-0.5*b.d) v) (e : v 3 = 1) :
    Price (0.4*b.d) ((west a g)⁻¹ • (JP g q *ᵥ v) -
      rate b (g.port q) • (Bulb b (g.port q) *ᵥ shot 0)) := by
  have hp := h.inside hq
  let k := Bulb b (g.port q) *ᵥ shot 0
  let f := g.A / g.tc.ratio^2
  have across := h.across hq (d.triad hp)
  have tc : Price (0.9*b.d) (g.tc.frame *ᵥ shot 0 - g.tc.ratio • k) := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, k] using across.mulVec (shot_price 0)
  have ing := (d.jp_incoming h hq pv e).add (tc.mono (by karith [d.dp]))
  rw [sub_add_sub_cancel] at ing
  have pf : Price 0 f := by simpa using (h.unitA.div (h.ratio.pow 2)).price
  have m := pf.smul ing
  rw [zero_add, smul_sub,smul_smul,smul_smul, show f*a.lamp.D⁻¹ = (west a g)⁻¹ by
    simp [f, west,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]] at m
  rw [← sub_add_sub_cancel _ ((f*g.tc.ratio) • k)]
  refine m.add ?_
  change Price _ (_ • k - _ • k)
  rw [← sub_smul, show f*g.tc.ratio - rate b (g.port q) =
    (g.A - g.tc.ratio * rate b (g.port q))/g.tc.ratio by
      have := h.ratio.ne_zero
      unfold f
      field_simp]
  have y : Price (0.9*b.d) (g.A - g.tc.ratio * rate b (g.port q)) := across 0 0
  exact ((y.div h.ratio.low).smul ((d.bulb_price hp).mulVec (shot_price 0))).mono
    (by karith [d.dp])

theorem west_fix [ArcTheory] [StaffTheory] [MeridianTheory] :
    ExactPrice b.d (west a g) ∧ ∀ v : KV 4, Price (-0.5*b.d) v → v 3 = 1 →
      ∃ z, Price (0.3*b.d) (z - Pi.single 0 1) ∧
        (west a g)⁻¹ • (T.Glide.jac (b.ann.pocketChart ∘ g.port) q *ᵥ v) =
          axes b (g.port q) *ᵥ z := by
  refine ⟨d.west_price h, fun v pv e => ?_⟩
  have hp := h.inside hq
  let A := axes b (g.port q)
  rw [d.jcomp h hq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  set y := JC b _ *ᵥ _
  have t := (d.jc_price hp).mulVec (d.jp_west h hq pv e)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul _ (rate b _)] at t
  have r : Price (-(2*b.w)+0.4*b.d) (y - A *ᵥ Pi.single 0 1) := by
    rw [Matrix.mulVec_single_one, d.shot_col hp]
    exact t
  have k := d.axesOK hp
  have u : IsUnit A.det := isUnit_iff_ne_zero.mpr k.1
  clear_value y
  have s := k.2.2.mulVec r
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ u,
    Matrix.one_mulVec] at s
  refine ⟨_, s.mono (by karith [d.roll]),?_⟩
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec]

end Dawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather
