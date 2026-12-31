module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.YokeAzure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Compass and tempo

Strong calibration at the counter-ray column, and bounds at the
other rim columns. This suffices for angular Probe recalibration:
in the hard case it pays to calibrate using the **actual** counter-ray
component. It's stable even through the tilt tests.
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

/-! ### Pure calibration -/

omit [Request] [Design] [Forecast] in
theorem lap : ExactPrice 0 (2*K.pi) := by simpa using two.mul ExactPrice.pi_const

namespace Dawn

variable (d : Dawn a)
include d

theorem chi_hol (p) : Hol a.lamp.χ (disc (100*b.w) p) :=
  (Hol.const _).mul (d.field.clear.hol p)

theorem chiAt (p) : HolAt a.lamp.χ p := ⟨_,d.chi_hol _⟩

theorem chartAt [ArcTheory] {p} (hp : b.Shutter p) : HolAt b.ann.pocketChart p :=
  ⟨_,(Spring.chart d.regular).hol p (d.band hp)⟩

variable [ArcTheory]

theorem chi_dif (p v) :
    difZ a.lamp.χ p v = a.lamp.M * difZ a.lamp.C p v := by
  have h : HolAt a.lamp.C p := ⟨_, d.field.clear.hol p⟩
  simpa using! (HolAt.const a.lamp.M).difZ_mul h v

variable {p} (hp : b.Shutter p) {u : Azure} (hu : u.Valid a)
include hp hu

theorem pure_grad (v) :
    difZ a.lamp.χ p v = u.r (b.ann.pocketChart p) ⬝ᵥ (JC b p *ᵥ v) := by
  rw [hu.grad p hp, jac_mulVec (d.chartAt hp)]

section
variable [OrthoTheory]

theorem pure_slope {e} (pe : Price 0 e) :
    Price (1.9*b.d)
      ((u.r (b.ann.pocketChart p) ⬝ᵥ pin b p e) / a.lamp.M -
        rate b p * (e 0 - e 3 / a.lamp.k)) := by
  rw [pin, ← d.pure_grad hp hu, d.chi_dif,
    mul_div_cancel_left₀ _ d.M.ne_zero]
  exact (d.field.clear.slope (hp.depth.high (by karith [d.roll])) hp.depth
    (d.triad (d.band hp)) pe).mono (le_min (by karith [d.roll]) (by karith [d.dp]))

theorem pure_standard {e} (pe : Price 0 e) :
    Price (0.8*b.d)
      ((u.r (b.ann.pocketChart p) ⬝ᵥ pin b p e) / a.lamp.M -
        rate b p * (e 0 - e 3)) := by
  rw [← sub_add_sub_cancel _ (rate b p * (e 0 - e 3/a.lamp.k))]
  refine ((d.pure_slope hp hu pe).mono (by karith [d.dp])).add ?_
  rw [← mul_sub, show e 0 - e 3/a.lamp.k - (e 0 - e 3) =
    -((e 3)*(1-a.lamp.k)/a.lamp.k) by
      have := d.k.ne_zero; field_simp; ring]
  simpa using (d.rate_price (d.band hp)).price.mul
    (((pe 3).mul d.gap.price).div d.k.low).neg

theorem pure_rim {η} (hne : η ≠ 0) :
    let v := (η*north a)⁻¹ •
      ((axes b p)ᵀ *ᵥ ((2*K.pi*η) • u.r (b.ann.pocketChart p)))
    Price 0 v ∧ Price (0.2*b.d) (v 1 - 1) := by
  intro v
  have pgap (i) : Price (0.2*b.d)
      (v i - (shine b p i *
        (rate b p * ((shot i) 0 - (shot i) 3)) / b.dial.pi^2)) := by
    have sh : Price 0 (shine b p i) := by
      refine (d.shine_price (d.band hp) i).price.mono ?_
      have : 0 < tilt b := by karith [d.roll]
      fin_cases i <;> simp <;> positivity
    unfold v
    rw [Matrix.mulVec_smul,smul_smul,Pi.smul_apply,smul_eq_mul,
      d.shot_cast (d.band hp),north]
    have k := (sh.mul (d.pure_standard hp hu (shot_price i))).div ((pi b).pow 2).low
    convert k.mono (by push_cast; karith [d.roll] : 0.2*b.d ≤ _) using 1
    have := K.pi_pos.ne'
    field_simp

  have modl (i) : shine b p i * (rate b p * (shot i 0 - shot i 3)) / b.dial.pi ^ 2 =
      if i = 1 then 1 else 0 := by
    fin_cases i <;> simp [shot,shine]
    have := (pi b).ne_zero
    have := (d.rate_price (d.band hp)).ne_zero
    field_simp
    norm_num
  simp_rw [modl] at pgap
  refine ⟨fun i => ?_, by simpa using pgap 1⟩
  rw [← sub_add_cancel (v i) (if i = 1 then 1 else 0)]
  refine ((pgap i).mono (by karith [d.dp])).add ?_
  split
  · exact .one
  · exact .zero

end

theorem pure_freeze [ElemTheory] {η} (hη : Snow b η) {Y} (hy : Fresh a η Y) :
    let X := b.ann.pocketChart p
    let r := (2*K.pi*η) • u.r X
    Hol (fun z => KC.phase (-(r ⬝ᵥ (z - X))) * Y z) (disc (2.15*b.d) X) := by
  intro X r
  let s := disc (400*b.w) X
  let t := disc (2.15*b.d) X
  obtain ⟨i,ih,path,left,right⟩ := Spring.branch d.regular
    (hp.depth.high (by karith [d.roll]))
  have center : i X = p := left mem_disc_self
  have sub : t ⊆ s := disc_anti (by karith [d.roll])
  let C := fun z => a.lamp.χ (i z) - a.lamp.χ p
  have hh : Hol C s := ((d.chi_hol p).comp ih path).sub (.const _)
  have pp (z) (hz : z ∈ s) : Price (-2.4*b.d - b.clock) (C z) := by
    rw [show C z = _ from (mul_sub _ _ _).symm]
    simpa using d.M.price.mul (d.field.clear.shift
      (hp.depth.high (by karith [d.roll])) _ (path hz)).price
  have vel (v) : difZ C X v = u.r X ⬝ᵥ v := by
    have k := (show HolAt i X from ⟨_,ih⟩).hasDifZ v
    have branch := k.comp (show HolAt b.ann.pocketChart (i X) by
      rw [center]; exact d.chartAt hp)

    rw [center] at branch
    have ex : difZ b.ann.pocketChart p (difZ i X v) = v :=
      (branch.congr (g := fun z => z)
        (Filter.eventually_of_mem (disc_mem_nhdsZ _) right)).difZ.symm.trans HasDifZ.id.difZ
    unfold C
    rw [((k.comp (d.chiAt _)).sub (.const (a.lamp.χ p))).difZ,
      sub_zero, center, hu.grad p hp, ex]
  have osc : Hol (fun z => KC.wave (η * (a.lamp.χ (i z) - u.r X ⬝ᵥ (z-X)))) t := by
    refine (hol_wave (η * a.lamp.χ p)).comp ((Hol.const η).mul
      ((((d.chi_hol p).comp ih path).mono sub).sub
        ((Hol.const (u.r X)).dotZ (Hol.id.sub (.const _))))) ?_
    intro z hz
    rw [mem_disc, ← mul_sub, sub_right_comm]
    have y := hh.price_sub_difZ_disc pp (sub hz) (mem_disc.mp hz).price
    rw [vel, show C X = 0 by simp [C, center], sub_zero] at y
    exact (hη.2.2.mul y).high (by karith [d.roll])
  have pocket : Set.MapsTo i t (box (pane b) p) := by
    intro z hz k
    have y := (ih.sub (.const p)).high_sub_disc
      (fun _ hx => (mem_disc.mp (path hx)).price) (sub hz) mem_disc_self (mem_disc.mp hz)
    rw [center, sub_self, sub_zero] at y
    exact (y.apply k).mono (by fin_cases k <;> simp [pane] <;> karith [d.roll])
  refine (osc.mul ((hy.box p hp).comp (ih.mono sub) pocket)).congr ?_
  intro z hz
  dsimp only [r]
  rw [right (sub hz), ← mul_assoc, ← KC.wave_add, KC.wave, smul_dotProduct, smul_eq_mul]
  congr 2
  karith

omit hp in
theorem compass [ElemTheory] [OrthoTheory] : Compass a where
  low := ((lap.mul d.M).mul ((pi b).pow 2)).low.mono (by push_cast; karith [d.roll])
  patch h n :=
    ⟨_,(d.pure_rim h hu n.2.1).1,(d.pure_rim h hu n.2.1).2,fun _ => d.pure_freeze h hu n⟩

end Dawn

/-! ### Hard calibration

Test on a shot or early velocity. If the transverse components
are sufficiently quiet for cost `c`, we can use only the head,
paired with the longitudinal component projected at the Penrose pitch.
The extra tint in the hypothesis on axial frequencies pays a
strict gain in the Doppler application; the stronger door hypothesis
is used for earlier chords of zero axial pitch.
-/

def beam (a : Atlas b) (e : KV 4) : K := e 0 - a.lamp.k * e 3

structure Shade (b : Book) (X e : KV 4) (c : ℝ) : Prop where
  full : Price 0 e
  axial : Price (c - tilt b - tint b) (e 1)
  next : Price (c - tilt b) (e 2)
  cost : c ≤ 0.9*b.d
  door : 0.4*b.d < c → b.ann.level X ≤ 3*b.dial.Ldiam

def shellPrice (b : Book) (u : ℝ) := -u - 3*b.d + 2*tilt b

namespace Dawn

variable (d : Dawn a)
include d

section

variable [PocketTheory] [ArcTheory] [StaffTheory] {p} (hp : p ∈ b.ann.pocketBand)
    {g : Glass} (h : Lit a g) {q} (hq : q ∈ Glass.patch)
    (loc : b.ann.pocketChart (g.port q) = b.ann.pocketChart p)
include hp h hq loc

def pulled (b : Book) (g : Glass) (q e : KV 4) :=
  (JP g q)⁻¹ *ᵥ (Bulb b (g.port q) *ᵥ e)

theorem pin_eval (r e) :
    r ⬝ᵥ pin b p e = test b g q r ⬝ᵥ pulled b g q e := by
  have inq := h.inside hq
  have peer := Peer.of_chart d.regular inq hp loc
  have k := Matrix.mul_nonsing_inv (JP g q) (isUnit_iff_ne_zero.mpr (h.det hq))
  have G : Bulb b (g.port q) = Bulb b p :=
    congrArg Meridian.ortho (peer.metric d.regular hp)
  rw [test, d.jcomp h hq, pulled, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,mul_assoc,k,mul_one,d.jc_deck inq hp loc,G,pin]

def bulbScale (a : Atlas b) (g : Glass) := g.tc.ratio * a.lamp.D^3

omit [PocketTheory] [ArcTheory] [StaffTheory] hp hq loc in
theorem bulbScale_price : ExactPrice (3*b.d) (bulbScale a g) := by
  simpa [bulbScale] using h.ratio.mul (d.dpriceLamp.pow 3)

variable [OrthoTheory] {r u} (k : Sharp b (b.ann.pocketChart p) (test b g q r) u)
include k

theorem pin_err {e c} (shade : Shade b (b.ann.pocketChart p) e c) :
    Price (-u+c) (bulbScale a g * (r ⬝ᵥ pin b p e) - test b g q r 0 * beam a e) := by
  let D := a.lamp.D
  let z := pulled b g q e
  let Z := g.tc.ratio • ![D^3*z 0, D^2*z 1, D^2*z 2, D*z 3]
  let K' := test b g q r
  rw [d.pin_eval hp h hq loc, show bulbScale a g * (K' ⬝ᵥ z) - K' 0 * beam a e =
    K' 0 * (Z 0 - beam a e) + D*K' 1*Z 1 + D*K' 2*Z 2 + D^2*K' 3*Z 3 by
    simp [bulbScale,D,Z,dotProduct,Fin.sum_univ_four]; ring]

  have pd : Price b.d D := d.dpriceLamp.price
  have vel : Price (0.9*b.d)
      (Z - ![e 0 + a.lamp.h * e 1 - a.lamp.k * e 3,
              e 1 + a.lamp.h * e 3 / a.lamp.k, e 2, e 3 / a.lamp.k]) :=
    h.velocity hq (d.triad (h.inside hq)) shade.full
  have roll : 0 < tint b ∧ 0 < tilt b ∧ 2*(tilt b+tint b) < 0.4*b.d := by
    refine ⟨?_,?_,?_⟩ <;> karith [d.roll]
  have cap := shade.cost
  refine Price.add (.add (.add (k.head.mul ?_) ?_) ?_) ?_
  · rw [show Z 0 - beam a e = Z 0 - (e 0 + a.lamp.h * e 1 - a.lamp.k * e 3)
        + a.lamp.h * e 1 by unfold beam; ring]
    exact ((vel 0).mono cap).add ((d.h.price.mul shade.axial).mono (by karith [roll]))
  · by_cases cost : c ≤ 0.4*b.d
    · have v : Price (c - tilt b - tint b) (Z 1) := by
        rw [← sub_add_cancel (Z 1) (e 1 + a.lamp.h * e 3 / a.lamp.k)]
        exact ((vel 1).mono (by karith [roll,cap])).add (shade.axial.add
          (((d.h.price.mul (shade.full 3)).div d.k.low).mono (by karith [roll,cost])))
      exact ((pd.mul k.axial).mul v).mono (by karith)
    · have v : Price 0 (Z 1) := by
        rw [← sub_add_cancel (Z 1) (e 1 + a.lamp.h * e 3 / a.lamp.k)]
        exact ((vel 1).mono (by karith [roll])).add ((shade.full 1).add
          (((d.h.price.mul (shade.full 3)).div d.k.low).mono (by karith [roll])))
      exact ((pd.mul (k.door (shade.door (not_le.mp cost)))).mul v).mono (by karith [cap])
  · have v : Price (c - tilt b) (Z 2) := by
      rw [← sub_add_cancel (Z 2) (e 2)]
      exact ((vel 2).mono (by karith [roll,cap])).add shade.next
    exact ((pd.mul (k.body 2)).mul v).mono (by karith)
  · have v : Price 0 (Z 3) := by
      rw [← sub_add_cancel (Z 3) (e 3 / a.lamp.k)]
      exact ((vel 3).mono (by karith [roll])).add
        (((shade.full 3).div d.k.low).mono (by karith))
    exact (((pd.pow 2).mul (k.body 3)).mul v).mono (by push_cast; karith [roll,cap])

theorem pin_price {e c t} (shade : Shade b (b.ann.pocketChart p) e c) (le : t ≤ c)
    (be : Price t (beam a e)) : Price (-u+t - 3*b.d) (r ⬝ᵥ pin b p e) := by
  have z := (d.pin_err hp h hq loc k shade).mono (add_le_add_right le (-u))
  have y := z.add (k.head.mul be)
  rw [sub_add_cancel] at y
  simpa [mul_div_cancel_left₀ _ (d.bulbScale_price h).ne_zero] using
    y.div (d.bulbScale_price h).low

theorem pin_exact (low : Low (-u) (test b g q r 0))
    {e c t} (shade : Shade b (b.ann.pocketChart p) e c) (lt : t < c)
    (be : ExactPrice t (beam a e)) : ExactPrice (-u+t - 3*b.d) (r ⬝ᵥ pin b p e) := by
  have z := (d.pin_err hp h hq loc k shade).high (by karith [lt] : -u+t < _)
  have head : ExactPrice (-u) (test b g q r 0) := ⟨k.head,low⟩
  have y := (head.mul be).add z
  rw [add_comm _ (_ - _), sub_add_cancel] at y
  simpa [mul_div_cancel_left₀ _ (d.bulbScale_price h).ne_zero] using
    y.div (d.bulbScale_price h)

end

theorem shot_shade (X i) : Shade b X (shot i) (![2*tilt b,tilt b,tilt b,tilt b] i) := by
  have m : 0 < tilt b ∧ 2*tilt b < 0.4*b.d ∧ 0 < tint b := by
    refine ⟨?_,?_,?_⟩ <;> karith [d.roll]
  have L : ![2*tilt b,tilt b,tilt b,tilt b] i ≤ 2*tilt b := by
    fin_cases i <;> simp <;> karith [m]
  refine ⟨shot_price i, ?_, ?_, by karith [m,L], fun v => False.elim (by karith [m,L,v])⟩
  · fin_cases i
    · exact Price.zero
    all_goals exact (shot_price _ _).mono (by simp; karith [m])
  · fin_cases i
    · exact Price.zero
    all_goals exact (shot_price _ _).mono (by simp)

theorem beam_one : ExactPrice 0 (beam a (shot 1)) := by
  have y := two.sub (d.gap.price.high (by karith [d.dp]))
  rwa [show 2-(1-a.lamp.k) = beam a (shot 1) by simp [beam,shot]; ring] at y

theorem beam_price (i) :
    Price (![2*tilt b,0,tilt b,tilt b] i) (beam a (shot i)) := by
  fin_cases i
  · change Price (2*tilt b) (1 - a.lamp.k * 1)
    rw [mul_one]
    exact d.gap.price.mono (by karith [d.roll])
  · exact d.beam_one.price
  all_goals
    change Price _ (0 - a.lamp.k * 0)
    rw [mul_zero,sub_self]
    exact .zero

variable [PocketTheory] [ArcTheory] [StaffTheory] [OrthoTheory]

theorem tilt_price {p} (hp : b.Shutter p) {g : Glass} (h : Lit a g)
    {q} (hq : q ∈ Glass.patch) (loc : b.ann.pocketChart (g.port q) = b.ann.pocketChart p)
    {r u} (k : Sharp b (b.ann.pocketChart p) (test b g q r) u) :
    Price (shellPrice b u) ((axes b p)ᵀ *ᵥ r) := by
  intro i
  rw [d.shot_cast (d.band hp)]
  have pos : 0 < tilt b := by karith [d.roll]
  have y := d.pin_price (d.band hp) h hq loc k (d.shot_shade _ i)
    (by fin_cases i <;> simp [pos.le]) (d.beam_price i)
  exact ((d.shine_price (d.band hp) i).price.mul y).mono (by
    unfold shellPrice
    fin_cases i <;> simp <;> karith)

theorem focused_rim {p} (hp : b.Shutter p) {r u}
    (k : Focused a (b.ann.pocketChart p) r u) :
    Price (shellPrice b u) ((axes b p)ᵀ *ᵥ r) ∧
    ExactPrice (shellPrice b u) (((axes b p)ᵀ *ᵥ r) 1) := by
  obtain ⟨g,q,h,hq,loc,m,v⟩ := k
  refine ⟨d.tilt_price hp h hq loc m, ?_⟩
  rw [d.shot_cast (d.band hp)]
  convert (d.shine_price (d.band hp) 1).mul
    (d.pin_exact (d.band hp) h hq loc m v (d.shot_shade _ 1) (by simp; karith [d.roll])
      d.beam_one) using 1
  simp [shellPrice,add_comm]

end Dawn

/-! ### Tempo -/

def clipped (s : ℝ) (x : K) : K := x / max (x^2) (mon (2*s))

omit [Request] [Design] [Forecast] in
theorem lifts_clipped (s : ℝ) : Lifts (clipped s) :=
  LiftsOn.id.div ((LiftsOn.id.pow _).max (.const _))
    (fun _ _ => ((mon_pos _).trans_le (le_max_right ..)).ne')

omit [Request] [Design] [Forecast] in
theorem clipped_eq {t s : ℝ} {x : K} (v : ExactPrice t x) (h : t < s) :
    clipped s x = x⁻¹ := by
  have g := ((Price.mon (2*s)).high (by push_cast; karith [h])).abs_lt (v.pow 2).low
  rw [abs_of_pos (mon_pos _), abs_of_nonneg (sq_nonneg _)] at g
  rw [clipped,max_eq_left g.le]
  have := v.ne_zero
  field_simp

variable {I R : Type} [Reps I R] {m : Lightbox b I}

omit [Reps I R] in
def dialHz (f : KV 4 → KMat 4 4) (x : KV 4) (i : I)
    (m : Lightbox b I) := 2*K.pi * (((f x)ᵀ *ᵥ m.grad x i) 1)

def reading (f : KV 4 → KMat 4 4) (m : Lightbox b I) (x : KV 4) (i : I) :=
  clipped 0 (dialHz f x i m)

theorem single_focus (w : Exposure a m)
    {p} (hp : b.Shutter p) {i} (hi : m.vue (b.ann.pocketChart p) i) :
    ∃ u ∈ Set.Icc (0.98*flash b) (1.02*flash b),
      Focused a (b.ann.pocketChart p) (m.grad (b.ann.pocketChart p) i) u := by
  obtain ⟨_,u,x,y⟩ := w.box _ _ hp hi
  exact ⟨u,x,(y _ mem_box_self).2⟩

theorem reading_lift {f} (l : Lifts f) (w : Exposure a m) :
    LiftsOn (Function.uncurry (reading f m)) (Set.univ ×ˢ m.grid) := by
  have g : LiftsOn (fun z : KV 4 × I => f z.1) (Set.univ ×ˢ m.grid) :=
    l.comp LiftsOn.id.fst (fun _ _ => trivial)
  have g' : LiftsOn (fun z : KV 4 × I => (f z.1)ᵀ) (Set.univ ×ˢ m.grid) :=
    LiftsOn.matrix fun i j => g.entry j i
  exact (lifts_clipped 0).comp ((LiftsOn.const _).mul
    ((g'.mulVec w.lifts).apply 1)) (fun _ _ => trivial)

namespace Dawn

variable (d : Dawn a)
include d

theorem shell_gap {u} (hu : 0.98*flash b ≤ u) :
    shellPrice b u < 0 ∧ 0.62*flash b ≤ -shellPrice b u := by
  have k : 2*tilt b < b.d ∧ 0 < flash b := by constructor <;> karith [d.roll]
  unfold shellPrice
  constructor <;> karith [k, d.dp, hu]

variable [PocketTheory] [ArcTheory] [StaffTheory] [OrthoTheory]
    {f : KV 4 → KMat 4 4} (reads : ∀ p, b.Shutter p → f (b.ann.pocketChart p) = axes b p)

section
include reads

omit [Reps I R] in
theorem freq {p} (hp : b.Shutter p) {i u}
    (k : Focused a (b.ann.pocketChart p) (m.grad (b.ann.pocketChart p) i) u) :
    ExactPrice (shellPrice b u) (dialHz f (b.ann.pocketChart p) i m) := by
  rw [dialHz,reads p hp]
  simpa only [zero_add] using lap.mul (d.focused_rim hp k).2

variable (w : Exposure a m)
include w

theorem read_eq {p} (hp : b.Shutter p) {i} (hi : m.vue (b.ann.pocketChart p) i) :
    reading f m (b.ann.pocketChart p) i = (dialHz f (b.ann.pocketChart p) i m)⁻¹ := by
  obtain ⟨_,u,k⟩ := single_focus w hp hi
  exact clipped_eq (d.freq reads hp k) (d.shell_gap u.1).1

theorem reading_hol {p} (hp : b.Shutter p) {i} (hi : m.vue (b.ann.pocketChart p) i) :
    Hol (fun q => reading f m (b.ann.pocketChart q) i) (box (frost b b.blank) p) := by
  obtain ⟨g,u,_,y⟩ := w.box p i hp hi
  have ax : Hol (fun q => f (b.ann.pocketChart q)) (box (frost b (dust b)) p) :=
    (d.axes_dust hp).congr (fun _ h => (reads _ (d.frost_lit hp h)).symm)
  have h : Hol (fun q => dialHz f (b.ann.pocketChart q) i m) (box (frost b (dust b)) p) :=
    (Hol.const _).mul ((ax.transposeZ.mulVecZ g).apply 1)
  refine Hol.mono ?_ (d.blank_dust p)
  exact (h.inv (fun _ l => d.freq reads (d.frost_lit hp l) (y _ l).2)).congr
    (fun _ l => (d.read_eq reads w (d.frost_lit hp l) (y _ l).1).symm)

theorem reading_hush (l : Lifts f) : Hush a m (fun _ X i => reading f m X i) where
  lifts :=
    ((reading_lift l w).comp LiftsOn.id.snd (fun _ h => ⟨trivial,h⟩)).ofK
  clear _ _ hp hi := ⟨fun _ => rfl,fun _ _ x y => (d.reading_hol reads w hp hi x y).ofK⟩
  hush _ X i r u reserve s view tilt c := by
    obtain ⟨p,hp,rfl⟩ := w.view _ _ view
    obtain ⟨g,q,h,hq,loc,k,k0,k'⟩ := tilt
    set X := b.ann.pocketChart p
    have a0 := d.freq reads hp (show Focused a X (m.grad X i) u from
      ⟨g,q,h,hq,loc,k,k0⟩)
    let y := 2*K.pi * (((f X)ᵀ *ᵥ r) 1)
    have a1 : Price (shellPrice b (u-reserve)) y := by
      unfold y X; rw [reads _ hp]
      simpa using lap.price.mul ((d.tilt_price hp h hq loc k').apply 1)
    refine ⟨fun t => ((dialHz f X i m + t*y)⁻¹ : K),
      (fun _ l r => ((((Hol.const _).add (Hol.id.mul (.const y))).inv (p := shellPrice b u) ?_) l r).ofK),?_⟩
    · intro t ht
      rw [mem_disc,sub_zero] at ht
      exact a0.add ((ht.price.mul a1).high (by unfold shellPrice; karith [c,d.roll]))
    intro t _ i' view' e
    rw [d.read_eq reads w hp view',dialHz,e, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
    unfold y dialHz
    congr 2
    ring

end

theorem tempo [Locate] (w : Exposure a m) : ∃ per, Tempo a m per := by
  obtain ⟨f,l,r⟩ := d.lift_axes
  refine ⟨_, reading_lift l w, d.reading_hush r w l, ?_⟩
  intro p i hp hi
  obtain ⟨u,x,k⟩ := single_focus w hp hi
  have y := d.freq r hp k
  dsimp only
  rw [d.read_eq r w hp hi, Matrix.mulVec_smul]
  refine ⟨?_, ?_, y.inv.price.mono (d.shell_gap x.1).2⟩
  · rw [← r p hp]
    exact inv_mul_cancel₀ y.ne_zero
  · simpa using y.inv.price.smul (lap.price.smul (d.focused_rim hp k).1)

end Dawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather
