module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle.AFWarpPulley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Leading mixer value

For `Mem.WarpCore`. We explain the approximation of the exact
bobbin, including the individual suppression factors, the odd
response to a helicity change, and the disruption formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

@[expose] public section
noncomputable section
open scoped RealLinear

/-!
## Lead comparison of the bobbin

Price and leading value, then helicity response. At first order,
switching the matched helicities amounts to multiplying the leading
integrand by an infinitesimal phase *depending only on the drift*.
This fine cancellation gives a parity gain at persistent crossings.
-/

section

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

/-! ## Pair calculus -/

def whirl (d : K) (x : KC) := d • (KC.I * x)

theorem whirl_price {d : K} {x : KC} {p q} (hd : Price p d) (hx : Price q x) :
    Price (p+q) (whirl d x) :=
  hd.smul ((Price.I.mul hx).mono (by rlinear []))

/-- `x` is approximated by `a`; switching to `y` changes it by
`i d a` up to a higher-order remainder. -/
structure Flap (p r : ℝ) (x y a : KC) (d : K) : Prop where
  nn : 0 ≤ r
  main : Price p a
  phase : Price r d
  gap : Price (p+r) (x - a)
  edge : Price (p+2*r) (y - x - whirl d a)

namespace Flap
variable {p q r : ℝ} {x y a x' y' a' : KC} {d d' : K}
variable (f : Flap p r x y a d)
include f

theorem price : Price p x := by
  rw [← sub_add_cancel x a]
  exact (f.gap.mono (by rlinear [f.nn])).add f.main

theorem change : Price (p+r) (y-x) := by
  rw [← sub_add_cancel (y-x) (whirl d a)]
  exact (f.edge.mono (by rlinear [f.nn])).add
    ((whirl_price f.phase f.main).mono (by rlinear []))

theorem mono (h : q ≤ p) : Flap q r x y a d :=
  ⟨f.nn,f.main.mono h,f.phase,f.gap.mono (by gcongr),f.edge.mono (by gcongr)⟩

theorem mul (g : Flap q r x' y' a' d') :
    Flap (p+q) r (x*x') (y*y') (a*a') (d+d') where
  nn := f.nn
  main := f.main.mul g.main
  phase := f.phase.add g.phase
  gap := by
    rw [show x*x'-a*a' = (x-a)*x' + a*(x'-a') by ring]
    exact ((f.gap.mul g.price).mono (by rlinear [])).add
      ((f.main.mul g.gap).mono (by rlinear []))
  edge := by
    rw [show y*y' - x*x' - whirl (d+d') (a*a') =
        (y-x-whirl d a)*a' + a*(y'-x'-whirl d' a') +
        (y-x)*(x'-a') + (x-a)*(y'-x') + (y-x)*(y'-x') by
      simp only [whirl, KC.smul_def, KC.ofK_add]
      ring]
    exact .add (.add (.add (.add
      ((f.edge.mul g.main).mono (by rlinear []))
      ((f.main.mul g.edge).mono (by rlinear [])))
      ((f.change.mul g.gap).mono (by rlinear [])))
      ((f.gap.mul g.change).mono (by rlinear [])))
      ((f.change.mul g.change).mono (by rlinear []))

theorem star : Flap p r (conj x) (conj y) (conj a) (-d) where
  nn := f.nn
  main := f.main.conj
  phase := f.phase.neg
  gap := by rw [← map_sub]; exact f.gap.conj
  edge := by simpa [whirl, KC.smul_def] using f.edge.conj

theorem adjust (da : Price (p+r) (a - a')) (dd : Price (2*r) (d-d')) :
    Flap p r x y a' d' where
  nn := f.nn
  main := by
    simpa using f.main.sub (da.mono (by rlinear [f.nn]))
  phase := by simpa using f.phase.sub (dd.mono (by rlinear [f.nn]))
  gap := by simpa using f.gap.add da
  edge := by
    rw [show y - x - whirl d' a' =
          y - x - whirl d a + whirl (d-d') a + whirl d' (a-a') by
      simp only [whirl, KC.smul_def, KC.ofK_sub]; ring]
    have ph : Price r d' := by simpa using f.phase.sub (dd.mono (by rlinear [f.nn]))
    exact (f.edge.add ((whirl_price dd f.main).mono (by rlinear []))).add
      ((whirl_price ph da).mono (by rlinear []))

omit f in
theorem same (hr : 0 ≤ r) (ha : Price p a) (h : Price (p+r) (x-a)) :
    Flap p r x x a 0 :=
  ⟨hr,ha,.zero,h,by simp [whirl]⟩

end Flap

/-! ## The phase -/

def weylTone (u v x : Duo) :=
  KC.phase (-pairZ v (x + (1/2:K) • u))

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

variable {r m n : ℝ} {ℓ s : K} {c : Chord}

local notation "fee" => (-(10^12*n))
local notation "target" => (r-10^13*n)

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem gain : 0 ≤ target := by rlinear [g.facts]

variable {v : Y} (hv : Price (-2*n) v)
include hv

theorem latch_err : Price (2*r-16*n) (1-latch ℓ c v) := by
  rw [← pull]
  zprice [(g.stay hv).bendB.center,g.pitch.price]

theorem bend_err : Price (2*r-32*n) (N c v/2 - bend ℓ c v) := by
  let d := stepD ℓ c v
  have p : 0 < d := lt_of_lt_of_le one_pos (stepD_low ..)
  have e : N c v/2 - bend ℓ c v =
      (1 - latch ℓ c v) * bend ℓ c v * d * (2+d)/2 := by
    unfold bend latch
    change N c v/2 - N c v * d⁻¹/(1+d) =
      (1 - d⁻¹) * (N c v * d⁻¹/(1+d)) * d * (2+d)/2
    field_simp
    ring
  rw [e]
  have q : Price 0 d := (g.stay hv).stepB.center
  zprice [q,g.latch_err hv,(g.stay hv).bendB.center]

theorem loop_err {x : Duo} (hx : Price (-10000*n) x) :
    Price (r-11000*n)
      (loop ℓ c v x - T c v (x + (1/2:K) • drift c v)) := by
  have t := g.stay hv
  have tx : Price (-8*n + -10000*n) (T c v x) := (skB t.coaxB (.const hx)).center
  have d : T c v (drift c v) = (-N c v) • base c := sk2 ..
  rw [map_add,map_smul,d,loop,bed]
  convert Price.sub (p:=r-11000*n) (Price.add
    (((g.latch_err hv).smul tx).neg.mono (by rlinear [g.facts]))
    (((g.bend_err hv).smul t.baseB.center).mono (by rlinear [g.facts])))
    ((t.bendB.center.smul (t.len.center.smul (t.crossB hx).center)).mono
      (by rlinear [g.facts])) using 1
  module

theorem color_flap {x : Duo} (hx : Price (-10000*n) x) :
    Flap fee target (twine ℓ c v x) (twine ℓ c v x)
      (weylTone (drift c v) (kick c v) x) 0 := by
  refine Flap.same g.gain ((Price.phase _).mono (by rlinear [g.facts])) ?_
  apply Price.phase_sub
  have e (y) : -pairZ (kick c v) y = pairZ (mom c) (T c v y) := (skew ..).symm
  rw [e, ← pairZ_sub_right]
  exact ((g.stay hv).momB.center.pairZ (g.loop_err hv hx)).mono (by rlinear [g.facts])

omit hv

/-! ## Determinant -/

omit g in
theorem weight_of_det {x : Duo} {p} (h : Price p (spdet x.1 x.2)) :
    Price (p+p) (weight x) := by
  unfold weight detSq
  zprice [h.normSq]

theorem base_price : Price (-2*m) (base c) :=
  (g.stay (v:=0) .zero).baseB.center

theorem det_base :
    Price (-4*m) (spdet (base c).1 (base c).2) :=
  (free_spdet.price g.base_price.1 g.base_price.2).mono (by rlinear [])

theorem wt_price : Price (-8*m) c.wt := by
  rw [← g.weight_eq]
  exact (weight_of_det g.det_base).mono (by rlinear [])

variable {x : Duo} (hx : Price (-10000*n) x)
include hx

theorem det_bed :
    Price (-4*m) (spdet (bed ℓ c x).1 (bed ℓ c x).2) :=
  let p := ((g.stay (v:=0) .zero).bedB (.const hx)).center
  (free_spdet.price p.1 p.2).mono (by rlinear [])

theorem det_change :
    Price (r-11000*n) (spdet (bed ℓ c x).1 (bed ℓ c x).2 - spdet (base c).1 (base c).2) :=
  have p := ((g.stay (v:=0) .zero).bedB (.const hx)).center
  have e : Price (r + -10000*n) (bed ℓ c x - base c) := by
    rw [bed,add_sub_cancel_left]
    exact g.pitch.price.price.smul hx
  free_spdet.price_sub g.base_price.1 p.2 e.1 e.2
    (by rlinear [g.facts]) (by rlinear [g.facts])

theorem weight_flap :
    Flap fee target (weight (bed ℓ c x) : KC) (weight (bed ℓ c x) : KC) (c.wt : KC) 0 := by
  apply Flap.same g.gain (g.wt_price.ofK.mono (by rlinear [g.facts]))
  rw [← g.weight_eq, ← KC.ofK_sub]
  apply Price.ofK
  unfold weight detSq
  have e (a b : KC) : a.normSq - b.normSq = pairZ (a-b) a + pairZ b (a-b) := by
    rw [norm_eq,norm_eq,pairZ_sub_left,pairZ_sub_right]; ring
  rw [← sub_div, ← sub_div, e]
  zprice [(g.det_change hx).pairZ (g.det_bed hx),g.det_base.pairZ (g.det_change hx),g.facts]

theorem weight_parallel (hp : Price (r-n) (sn c)) :
    Price (fee+2*r) (weight (bed ℓ c x)) := by
  have b : Price (r-11000*n) (spdet (base c).1 (base c).2) := by
    simp only [base,g.det]
    apply Price.ofK
    zprice [C_price g.x.mild,C_price g.y.mild,hp,g.facts]
  have h := (g.det_change hx).add b
  rw [sub_add_cancel] at h
  exact (weight_of_det h).mono (by rlinear [g.facts])

end Dock

/-! ## Helicity weight -/

theorem match_switch (c : Chord) (i j : Fin 2) : (c.switch i j).Matched := ⟨rfl,rfl⟩

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

variable {v : Y} (hv : Price (-2*n) v)
include hv

theorem spin_close (h : c.Matched) :
    Price (2*r-16*n) (spinWt ℓ c v - 1) := by
  unfold spinWt ferm fermAt
  unfold Chord.Matched at h
  rw [ite_eq_left h]
  split
  · simp
  · rw [← KC.ofK_one, ← KC.ofK_sub, ← mul_geom_sum]
    have q := (g.stay hv).latchB.center
    exact (((g.latch_err hv).sub_symm.mul
      (Price.sum (p:=0) (fun i _ => by simpa using q.pow i))).ofK).mono (by rlinear [])

theorem spin_mismatch (h : ¬ c.Matched) :
    Price (fee+8*r) (spinWt ℓ c v) := by
  have q := ((g.stay hv).springB.center.pow 8).mono
    (show fee+8*r ≤ _ by norm_num; rlinear [g.facts])
  unfold spinWt ferm fermAt
  unfold Chord.Matched at h
  rw [ite_eq_right h]
  split_ifs
  · exact q
  · exact q.conj
  · exact .zero

theorem spin_flap (h : c.Matched) (i j : Fin 2) :
    Flap fee target (spinWt ℓ c v) (spinWt ℓ (c.switch i j) v) 1 0 where
  nn := g.gain
  main := Price.one.mono (by rlinear [g.facts])
  phase := .zero
  gap := (g.spin_close hv h).mono (by rlinear [g.facts])
  edge := by
    simp only [whirl,zero_smul,sub_zero]
    exact (((g.switch i j).spin_close hv (match_switch ..)).sub_trans
      (g.spin_close hv h).sub_symm).mono (by rlinear [g.facts])

theorem spin_price : Price fee (spinWt ℓ c v) := by
  by_cases h : c.Matched
  · exact (g.spin_flap hv h 0 0).price
  · exact (g.spin_mismatch hv h).mono (by rlinear [g.facts])

end Dock

/-! ## The shots -/

def tug (ℓ : K) (p : Post) (j i : Fin 2) : Sp →ₗ[K] K where
  toFun x := ℓ * (winding i - winding j) * p.roll x
  map_add' x y := by rw [roll,roll,roll,pairZ_add_left]; ring
  map_smul' a x := by
    rw [roll,roll,pairZ_smul_left]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem tug_price {p : Post} (hp : p.Mild m) (j i : Fin 2) {x : Sp} {b}
    (hx : Price b x) : Price (r+b-m/2) (tug ℓ p j i x) := by
  change Price _ (_ * p.roll x)
  rw [s_eq]
  zprice [g.pitch.price,(price_w i).sub (price_w j),C_low hp,
    ((orth p).price_iff.mpr hx) 2]

section

variable {p : Post} (hp : p.Mild m) {v : Taper} {u : Tile}
    (bv : Band (extra n) v) (pv : Price 0 v) (bu : Band n u) (pu : Price (-n) u)
include hp bv pv bu pu

theorem shot_flap (j i : Fin 2) {x y : Sp} (hx : Price (-10000*n) x)
    (e : Price (r-11000*n) (x-y)) :
    Flap fee target (p.blowup ℓ j v u x) (p.blowup ℓ i v u x)
      (p.emit v u y) (tug ℓ p j i y) := by
  have b := shotLaw g.warp' (hp.mono g.me) i bv (bu.mono g.ne' g.ne')
  have initial : Flap fee target (p.blowup ℓ j v u x) (p.blowup ℓ i v u x)
      (p.emit v u x) (tug ℓ p j i x) := by
    have bj := shotLaw g.warp' (hp.mono g.me) j bv (bu.mono g.ne' g.ne')
    refine ⟨g.gain, ((b.price_emit pv pu).apply x).mono ?_,
      (g.tug_price hp j i hx).mono ?_, ((bj.approx pv pu).apply x).mono ?_, ?_⟩
    · unfold extra; rlinear [g.facts]
    · rlinear [g.facts]
    · unfold extra; rlinear [g.facts]
    · have o := (b.odd pv pu j).apply x
      simp only [Pi.sub_apply, Pi.smul_apply, Post.oddEmit, smul_eq_mul,
        mul_smul_comm, smul_smul] at o
      exact o.mono (by unfold extra; rlinear [g.facts])
  apply initial.adjust
  · exact (b.band_emit.price_sub (fun z => (b.price_emit pv pu).apply z) e).mono
      (by unfold extra; rlinear [g.facts])
  · rw [← map_sub]
    exact (g.tug_price hp j i e).mono (by rlinear [g.facts])

end

end Dock

def reed (d : Dyad) := d.p.emit tickle d.v

def warpEnd (n : ℝ) (d : Dyad) := d.p.emit (skirt n) d.u

def headFn (n : ℝ) (c : Chord) (v : Y) (x : Duo) :=
  let y := cross c v x
  KC.ofK c.wt * weylTone (drift c v) (kick c v) x *
    (warpEnd n c.x y.1 * warpEnd n c.y y.2) * conj (reed c.x x.1 * reed c.y x.2)

/-- Helicity response phase. -/
def tugSum (ℓ : K) (c : Chord) (i j : Fin 2) (v : Y) :=
  tug ℓ c.x.p c.x.i i (drift c v).1 + tug ℓ c.y.p c.y.i j (drift c v).2

local notation "chargeFn" => (-(10^13*n))

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

def turn (d : Dyad) (i : Fin 2) : Dyad := {d with i := i, j := i}

theorem back_flap {d : Dyad} (hd : d.Good m n) (i : Fin 2) {x : Sp} (hx : Price (-10000*n) x) :
    Flap fee target (back ℓ d x) (back ℓ (turn d i) x) (reed d x) (tug ℓ d.p d.j i x) :=
  g.shot_flap hd.mild (tickle_band (g.nn.trans g.ne')) tickle_price
    hd.band_v hd.price_v _ i hx (by simp)

variable {v : Y} (hv : Price (-2*n) v) {x : Duo} (hx : Price (-10000*n) x)
include hv

theorem tugSum_price (i j : Fin 2) : Price target (tugSum ℓ c i j v) :=
  let p := (g.stay hv).u.center
  ((g.tug_price g.x.mild _ i p.1).add (g.tug_price g.y.mild _ j p.2)).mono
    (by rlinear [g.facts])

include hx

theorem front_flap (i j : Fin 2) :
    let z := throughPos ℓ c v x
    let y := cross c v x
    Flap (fee + fee) target
      (front n ℓ c.x z.1 * front n ℓ c.y z.2)
      (front n ℓ (c.switch i j).x z.1 * front n ℓ (c.switch i j).y z.2)
      (warpEnd n c.x y.1 * warpEnd n c.y y.2)
      (tug ℓ c.x.p c.x.i i y.1 + tug ℓ c.y.p c.y.i j y.2) := by
  have p := ((g.stay hv).posB hx).center
  have e : Price (r-11000*n) (throughPos ℓ c v x - cross c v x) := by
    rw [throughPos,add_sub_cancel_left]
    exact (g.pitch.price.price.smul ((g.stay hv).loopB hx).center).mono (by rlinear [])
  exact (g.shot_flap g.x.mild g.skirt_band (selvage_price _) g.x.band_u g.x.price_u _ i p.1 e.1).mul
    (g.shot_flap g.y.mild g.skirt_band (selvage_price _) g.y.band_u g.y.price_u _ j p.2 e.2)

theorem fiber_flap (h : c.Matched) (i j : Fin 2) :
    Flap chargeFn target (fiber n ℓ c v x) (fiber n ℓ (c.switch i j) v x)
      (headFn n c v x) (tugSum ℓ c i j v) := by
  have w := ((g.spin_flap hv h i j).mul (g.weight_flap hx)).mul (g.color_flap hv hx)
  have b := ((g.back_flap g.x i hx.1).mul (g.back_flap g.y j hx.2)).star
  have a := (w.mul (g.front_flap hv hx i j)).mul b
  have t : tug ℓ c.x.p c.x.i i (cross c v x).1 + tug ℓ c.y.p c.y.i j (cross c v x).2 +
      -(tug ℓ c.x.p c.x.j i x.1 + tug ℓ c.y.p c.y.j j x.2) = tugSum ℓ c i j v := by
    simp only [tugSum,cross,Prod.fst_add,Prod.snd_add,map_add,h.1,h.2]
    ring
  rw [one_mul,zero_add,zero_add,zero_add,t] at a
  exact a.mono (by rlinear [g.facts])

theorem fiber_price {a b}
    (ws : Price (fee+a) (spinWt ℓ c v))
    (wd : Price (fee+b) (weight (bed ℓ c x))) :
    Price (chargeFn+a+b) (fiber n ℓ c v x) :=
  have p := (ws.mul wd.ofK).mul (g.color_flap hv hx).price
  have q := ((g.back_flap g.x 0 hx.1).mul (g.back_flap g.y 0 hx.2)).star
  ((p.mul (g.front_flap hv hx 0 0).price).mul q.price).mono (by rlinear [g.facts])

end Dock

/-! ## Integration price -/

theorem duo_dim : Nat.card (Cart.Index Duo) = 8 := by
  change Nat.card (Cart.Index Sp ⊕ Cart.Index Sp) = _
  rw [Nat.card_sum,card_index_pi_k,Nat.card_fin]

theorem total {p q : ℝ} {f : Duo → KC} {v}
    (lf : Lifts f)
    (none : ∀ x, ¬ Price (-10000*n) x → f x = 0)
    (h : ∀ x, Price (-10000*n) x → Price p (f x))
    (b : q ≤ p-80000*n) :
    Price q (χ ℓ s c v • integralZ volumeZ f) := by
  have h' (x) : Price p (f x) := by
    by_cases hx : Price (-10000*n) x
    · exact h x hx
    · rw [none x hx]; exact .zero
  have t := price_volumeZ lf h' (fun x ne => by_contra fun no => ne (none x no))
  rw [duo_dim] at t
  exact ((χ_price v).smul t).mono (by push_cast; rlinear [b])

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem tail (v : Y) (x : Duo) (h : ¬ Price (-10000*n) x) : fiber n ℓ c v x = 0 :=
  by_contra fun ne => h (g.fiber_support v x ne)

theorem raw_price {a b q : ℝ}
    (ws : ∀ v, Price (-2*n) v → Price (fee+a) (spinWt ℓ c v))
    (wd : ∀ x, Price (-10000*n) x → Price (fee+b) (weight (bed ℓ c x)))
    (h : q ≤ chargeFn+a+b-80000*n) : Price q (M n ℓ s c) := by
  intro v
  by_cases e : M n ℓ s c v = 0
  · rw [e]; exact .zero
  have hv := g.M_support e
  exact total (g.fiber_lifts v) (g.tail v)
    (fun x hx => g.fiber_price hv hx (ws v hv) (wd x hx)) h

theorem w_free (x) (hx : Price (-10000*n) x) : Price (fee+0) (weight (bed ℓ c x)) :=
  (weight_of_det (g.det_bed hx)).mono (by rlinear [g.facts])

theorem s_free (v) (hv : Price (-2*n) v) : Price (fee+0) (spinWt ℓ c v) :=
  (g.spin_price hv).mono (by rlinear [])

theorem price : Price (-(10^16*n)) (M n ℓ s c) :=
  g.raw_price g.s_free g.w_free (by rlinear [g.facts])

theorem parallel (h : Price (r-n) (sn c)) : Price (2*r-10^16*n) (M n ℓ s c) :=
  g.raw_price g.s_free (fun _ hx => g.weight_parallel hx h) (by rlinear [g.facts])

theorem mismatch (h : ¬ c.Matched) : Price (8*r-10^16*n) (M n ℓ s c) :=
  g.raw_price (fun _ hv => g.spin_mismatch hv h) g.w_free (by rlinear [g.facts])

theorem head_lifts (v) : Lifts (headFn n c v) := by
  have a := (g.frontLaw g.x 0).band_emit.lifts
  have b := (g.frontLaw g.y 0).band_emit.lifts
  have d := (g.backLaw g.x 0).band_emit.lifts
  have e := (g.backLaw g.y 0).band_emit.lifts
  have t : Lifts (weylTone (drift c v) (kick c v)) :=
    ((LiftsOn.const _).pairZ (.add .id (.const _))).neg.phase
  have u : Lifts (cross c v) := .add .id (.const _)
  exact (((LiftsOn.const _).mul t).mul ((u.fst.post a).mul (u.snd.post b))).mul
    (((LiftsOn.id.fst.post d).mul (LiftsOn.id.snd.post e)).conj)

theorem head_support (v) (x) (ne : headFn n c v x ≠ 0) : Price (-10000*n) x := by
  have nx : reed c.x x.1 ≠ 0 := fun e => ne (by simp [headFn,e])
  have ny : reed c.y x.2 ≠ 0 := fun e => ne (by simp [headFn,e])
  rw [neg_mul]
  exact ⟨(g.backLaw g.x 0).band_emit.support _ nx,
    (g.backLaw g.y 0).band_emit.support _ ny⟩

theorem head_tail (v) (x) (h : ¬ Price (-10000*n) x) : headFn n c v x = 0 :=
  by_contra fun ne => h (g.head_support v x ne)

end Dock

def tip (n : ℝ) (c : Chord) (v : Y) := integralZ volumeZ (headFn n c v)

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

variable (h : c.Matched)
include h

theorem error (v) :
    Price (r-10^16*n) (M n ℓ s c v - χ ℓ s c v • tip n c v) := by
  rw [M, ← smul_sub, tip, ← integralZ_sub]
  by_cases e : χ ℓ s c v = 0
  · rw [e,zero_smul]; exact .zero
  exact total ((g.fiber_lifts v).sub (g.head_lifts v))
    (fun x hx => by simp [g.tail v x hx, g.head_tail v x hx])
    (fun _ hx => (g.fiber_flap (g.cutoff e) hx h 0 0).gap)
    (by rlinear [g.facts])

theorem change (i j : Fin 2) : Price (r-10^16*n) (M n ℓ s (c.switch i j) - M n ℓ s c) :=
  fun v =>
    have d : Price (r-10^16*n)
        (M n ℓ s (c.switch i j) v - χ ℓ s c v • tip n c v) :=
      (g.switch i j).error (match_switch ..) v
    d.sub_trans (g.error h v).sub_symm

theorem response (i j : Fin 2) (v) :
    Price (2*r-10^16*n) (M n ℓ s (c.switch i j) v - M n ℓ s c v -
      χ ℓ s c v • whirl (tugSum ℓ c i j v) (tip n c v)) := by
  have eq : χ ℓ s (c.switch i j) v = χ ℓ s c v := rfl
  rw [M,M, eq, ← smul_sub, ← smul_sub, tip, whirl, ← integralZ_const_mul_c,
    ← integralZ_smul, ← integralZ_sub, ← integralZ_sub]
  by_cases e : χ ℓ s c v = 0
  · rw [e,zero_smul]; exact .zero
  have k := g.switch i j
  exact total (((k.fiber_lifts v).sub (g.fiber_lifts v)).sub
    ((LiftsOn.const _).smul ((LiftsOn.const _).mul (g.head_lifts v))))
    (fun x hx => by simp [k.tail v x hx, g.tail v x hx, g.head_tail v x hx])
    (fun _ hx => (g.fiber_flap (g.cutoff e) hx h i j).edge)
    (by rlinear [g.facts])

end Dock
end

/-!
## The leading value

Compute the tip as an ambiguity function on each leg. In particular
it is a disruption characteristic function at a separation root.
-/

open Pack ZoomCalc Post Post.Warp
open scoped ComplexConjugate

variable [Zoom]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

/-! ## Ambiguity -/

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

def tap (f g : A → KC) (v : A × A) (x : A) :=
  KC.phase (-pairZ v.2 (x + (1/2:K) • v.1)) * g (x + v.1) * conj (f x)

variable {f g : A → KC}

theorem tap_eq (v : A × A) (x : A) : tap f g v x = kip (f x) (weylShift (-v) g x) := by
  simp [tap,weylShift,pairZ_neg_left, kip_kc, mul_comm]

theorem kwin_eq (hf : SoftZ f) (hg : SoftZ g) (v : A × A) :
    kwin f g v = integralZ volumeZ (tap f g v) := by
  rw [kwin,hf.kip2_weylShift_left hg v]
  exact integralZ_congr (fun x _ => (tap_eq v x).symm)

theorem tap_int (hf : SoftZ f) (hg : SoftZ g) (v : A × A) :
    IntegrableZ (tap f g v) volumeZ := by
  rw [show tap f g v = fun x => conj (f x) * weylShift (-v) g x from
    funext fun x => by rw [tap_eq,kip_kc]]
  exact (hf.conj.mul (hg.weylShift _)).integrableZ

theorem ps_int (hf : SoftZ f) (hg : SoftZ g) (v : A × A) :
    IntegrableZ (fun w => KC.phase (psPair v w) * kwig f g w) volumeZ :=
  (hf.kwig hg).integrableZ.mul_left
    (((LiftsOn.const _).pairZ (.snd .id)).sub ((LiftsOn.const _).pairZ (.fst .id))).phase

end

/-! ## Factorization on launch shifts -/

theorem kwin_cloth {v w : Taper} {u t : Tile}
    (hv : SoftZ v) (hw : SoftZ w) (hu : SoftZ u) (ht : SoftZ t) (x : PatchPS) :
    kwin (cloth w t) (cloth v u) x =
      kwin w v (x.1.1,x.2.1) * kwin t u (x.1.2,x.2.2) := by
  have h := cloth_soft hw ht
  have k := cloth_soft hv hu
  rw [kwin_eq h k,volumeZ_prod (tap_int h k _),
    kwin_eq hw hv,kwin_eq ht hu,← integralZ_mul_const_c]
  apply integralZ_congr
  intro a _
  dsimp only
  rw [← integralZ_const_mul_c]
  apply integralZ_congr
  intro b _
  simp only [tap,cloth,pairZ_prod,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,neg_add,KC.phase_add,map_mul]
  ring

def strike (n : ℝ) (d : Dyad) : Zond → KC :=
  kwin (reed d) (warpEnd n d)

def lead (n : ℝ) (c : Chord) (v : Y) : KC :=
  strike n c.x ((drift c v).1, (kick c v).1)

variable {r m n : ℝ} {ℓ s : K} {c : Chord}
namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem tick : Band n tickle := tickle_band g.nn

variable {d : Dyad} (hd : d.Good m n)
include hd

theorem reed_band : Band (10^11*n) (reed d) :=
  let q : 10000*n ≤ 10^11*n := by rlinear [g.nn]
  (g.backLaw hd 0).band_emit.mono q q

theorem warpEnd_band : Band (10^11*n) (warpEnd n d) :=
  let q : 10000*extra n ≤ 10^11*n := by unfold extra; rlinear []
  (g.frontLaw hd 0).band_emit.mono q q

theorem launch_strike (x : PatchPS) :
    strike n d (d.p.launch x) =
      kwin tickle (skirt n) (x.1.1,x.2.1) * kwin d.v d.u (x.1.2,x.2.2) := by
  have h := (g.reed_band hd).softZ
  have k := (g.warpEnd_band hd).softZ
  have a := hd.band_u.softZ
  have b := hd.band_v.softZ
  have i := g.skirt_band.softZ
  have j := g.tick.softZ
  have L := la hd.mild g.nm
  rw [strike, h.kwin_eq_integralZ_kwig k,
    ← kwin_cloth i j a b,(cloth_soft j b).kwin_eq_integralZ_kwig (cloth_soft i a),
    ← L.integral (ps_int k h _)]
  apply integralZ_congr
  intro y _
  dsimp only
  rw [L.psPair_launch,warpEnd,reed,kwig_emit hd.mild i j a b]

theorem strike_band : Band (10^11*n) (strike n d) :=
  (g.reed_band hd).kwin (g.warpEnd_band hd)

theorem strike_price (x) : Price (-(10^12*n)) (strike n d x) := by
  have h := g.reed_band hd
  have k := (g.warpEnd_band hd).softZ
  rw [strike,kwin_eq h.softZ k]
  have l : Lifts (tap (reed d) (warpEnd n d) x) := by
    simpa [volumeZ_set] using (tap_int h.softZ k x).lifts
  have u := (g.frontLaw hd 0).price_emit (selvage_price _) hd.price_u
  have w := (g.backLaw hd 0).price_emit tickle_price hd.price_v
  exact (price_volumeZ l
    (fun y => ((Price.phase _).mul (u.apply _)).mul (w.apply _).conj)
    (fun y ne => h.support y (fun e => ne (by simp [tap,e])))).mono (by
      rw [card_index_pi_k,Nat.card_fin]
      unfold extra; push_cast; rlinear [g.nn])

omit hd

theorem fuse (v) :
    tip n c v = c.wt • (lead n c v * lead n (flip c) (rev v)) := by
  rw [lead,lead,flip_drift,flip_kick,strike,strike]
  have hint := (g.head_lifts v).integrable_volumeZ ⟨_,g.head_support v⟩
  rw [tip,volumeZ_prod hint,kwin_eq (g.reed_band g.x).softZ (g.warpEnd_band g.x).softZ]
  simp only [flip]
  rw [kwin_eq (g.reed_band g.y).softZ (g.warpEnd_band g.y).softZ,
    ← integralZ_mul_const_c, ← integralZ_smul]
  apply integralZ_congr
  intro x _
  dsimp only
  rw [← integralZ_const_mul_c, ← integralZ_smul]
  apply integralZ_congr
  intro y _
  simp only [KC.smul_def,headFn,cross,tap,weylTone,pairZ_prod,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,neg_add,KC.phase_add,map_mul]
  ring

theorem tickle_tap {f : K} (hf : Price (-100*n) f) : kwin tickle (skirt n) (f,0) = 1 := by
  rw [kwin_eq g.tick.softZ g.skirt_band.softZ,← tickle_int]
  apply integralZ_congr
  intro x _
  simp only [tap,pairZ_zero_left,neg_zero,KC.phase_zero,one_mul]
  by_cases e : tickle x = 0
  · simp [e]
  have p := g.tick.support x e
  have q : skirt n (x+f) = 1 :=
    selvage_eq (((p.mono (by rlinear [g.nn])).add hf).high
      (by unfold extra; rlinear [g.nm,g.pitch.apart]))
  rw [q,one_mul]
  simp [tickle,mul_comm]

include hd in
theorem strike_zero : strike n d 0 = d.mass := by
  have L := la hd.mild g.nm
  rw [← L.linear.map_zero,g.launch_strike hd]
  change kwin _ _ (0,0) * kwin _ _ 0 = _
  rw [g.tickle_tap .zero]
  simp [kwin,Dyad.mass]

omit g in
theorem sk_price {a b} {t : KC} {x : Duo} (ht : Price a t) (hx : Price b x) :
    Price (a+b) (sk t x) :=
  ⟨free_spC.price ht.conj.neg hx.2, free_spC.price ht hx.1⟩

theorem lead_small (hx : Price (r-n) c.x.mass) {v} (hv : Price (r/2) v) :
    Price (r/2-10^13*n) (lead n c v) := by
  have a := g.coax_price hv
  have q : Price (-m+r/2 + -2*m) ((drift c v).1,(kick c v).1) :=
    ⟨(sk_price a g.base_price).1,
     (sk_price a (g.stay (v:=0) .zero).momB.center).1⟩
  have t := (g.strike_band g.x).price_sub (g.strike_price g.x)
    (show Price _ (((drift c v).1,(kick c v).1) - 0) from q.sub .zero)
  rw [g.strike_zero g.x] at t
  rw [lead, ← sub_add_cancel (strike ..) c.x.mass]
  exact (t.mono (by rlinear [g.facts])).add (hx.mono (by rlinear [g.facts]))

omit g in
theorem rev_price {p} {v} (hv : Price p v) : Price p (rev v) := by
  intro i
  fin_cases i
  · exact (hv 0).neg
  · exact hv 1

theorem two_small (he : c.Matched) (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
    {v} (hv : Price (r/2) v) : Price (r-10^16*n) (M n ℓ s c v) := by
  rw [← sub_add_cancel (M ..) (χ ℓ s c v • tip n c v)]
  apply (g.error he v).add
  rw [g.fuse v]
  exact ((χ_price v).smul (g.wt_price.smul
    ((g.lead_small hx hv).mul (g.other.lead_small hy (rev_price hv))))).mono (by rlinear [g.facts])

end Dock

/-! ## Disruption -/

def offset2 (w : Y) (a b : K) := (b • w, (-a) • w)

def inc (a b h : K) (w : Y) : PatchDom × PatchDom :=
  ((0,b • w),(-h,(-a) • w))

def kernel (d : Dyad) (a b : K) (w : Y) (t : K) :=
  kwin (fun y => d.v (t,y)) (fun y => d.u (t,y)) (offset2 w a b)

section
variable {d : Dyad} (hd : d.Good m n) (a b h : K)
include hd

theorem kernel_moment (w : Y) :
    d.moment a b h w = ∫ᶻ t, KC.phase (h*t) * kernel d a b w t := by
  apply integralZ_congr
  intro t _
  dsimp only
  rw [kernel,(hd.band_v.fix_fst t).softZ.kwin_eq_integralZ_kwig
    (hd.band_u.fix_fst t).softZ]
  congr 1
  apply integralZ_congr
  intro z _
  simp only [psPair,offset2,pairZ_add_right,pairZ_smul_left,pairZ_smul_right]
  ring_nf

theorem kernel_tile (w : Y) :
    kwin d.v d.u (inc a b h w) = d.moment a b h w := by
  have f := hd.band_v.softZ
  have k := hd.band_u.softZ
  rw [kwin_eq f k,volumeZ_prod (tap_int f k _),kernel_moment hd]
  apply integralZ_congr
  intro t _
  dsimp only
  rw [kernel,kwin_eq (hd.band_v.fix_fst t).softZ (hd.band_u.fix_fst t).softZ,
    ← integralZ_const_mul_c]
  apply integralZ_congr
  intro y _
  simp [tap,inc,offset2,pairZ_prod,KC.phase_add,mul_assoc]
  ring

theorem even_moment (he : d.Centered) (w : Y) :
    d.moment a b h (-w) = d.moment a b h w := by
  rw [kernel_moment hd,kernel_moment hd]
  apply integralZ_congr
  intro t _
  dsimp only
  congr 1
  have f := (hd.band_v.fix_fst t).softZ
  have k := (hd.band_u.fix_fst t).softZ
  rw [kernel,kernel,kwin_eq f k,kwin_eq f k,←volumeZ_neg (tap_int f k _)]
  apply integralZ_congr
  intro y _
  simp only [tap,offset2,smul_neg,← neg_add,pairZ_neg_left,pairZ_neg_right,
    neg_neg,mul_assoc,he t]

end

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

theorem carrier (h : c.sep = 0) {v} (hv : Price (-2*n) v) :
    lead n c v = c.x.moment c.posX c.freqX (v 0 * c.slope/2) (twirl c.x.p v) := by
  have p : Price (-100*n) (v 1*cs c/(2*c.x.p.f)) := by
    unfold cs
    zprice [hv 1,g.x.mild.freq.low,g.facts]
  rw [lead,← g.launch_offset v h,g.launch_strike g.x]
  change kwin _ _ (v 1 * cs c / (2*c.x.p.f),0) *
    kwin _ _ (inc c.posX c.freqX (v 0 * c.slope/2) (twirl c.x.p v)) = _
  rw [g.tickle_tap p,one_mul,kernel_tile g.x]

theorem tipCF (h : c.sep = 0) {v} (hv : Price (-2*n) v) :
    tip n c v = c.disruptCF v := by
  have pc : (flip c).posX = c.posY := by
    rw [Chord.posX,flip_slope,flip_θ,neg_div,K.cos_neg]; rfl
  have fc : (flip c).freqX = c.freqY := by
    rw [Chord.freqX,flip_θ,neg_div,K.sin_neg,neg_div,neg_neg]; rfl
  rw [g.fuse,g.carrier h hv,g.other.carrier (by rw [flip_sep,h,neg_zero]) (rev_price hv),
    pc,fc,flip_slope]
  simp [Chord.disruptCF, flip,rev,twirl]
  rw [neg_div]

theorem root (he : c.Matched) (h : c.sep = 0) (v : Y) :
    ∃ e : K, (Price (-(10^7*m)) v → e = 1) ∧
      Price (r-10^16*n) (M n ℓ s c v - e • c.disruptCF v) := by
  refine ⟨χ ℓ s c v,g.hit,?_⟩
  by_cases e : χ ℓ s c v = 0
  · simpa only [e,zero_smul] using g.error he v
  rw [← g.tipCF h (g.cutoff e)]
  exact g.error he v

end Dock

/-! ## Odd cancellation at persistence -/

theorem coax_neg (c : Chord) (v : Y) : coax c (-v) = -coax c v := by
  ext <;> simp [coax]

theorem χ_neg (v : Y) : χ ℓ s c (-v) = χ ℓ s c v := by
  simp [χ,N,coax_neg]

theorem drift_neg (c : Chord) (v : Y) : drift c (-v) = -drift c v := by
  rw [drift,T,coax_neg, ← neg_one_smul K,sk_mul,neg_one_smul]
  rfl

theorem tugSum_neg (i j : Fin 2) (v : Y) :
    tugSum ℓ c i j (-v) = -tugSum ℓ c i j v := by
  rw [tugSum,drift_neg,Prod.fst_neg,Prod.snd_neg,map_neg,map_neg,← neg_add]
  rfl

theorem wave_neg (v : Y) (a : K) :
    arr2 (a * (-v) 0) ((-v) 1) = -arr2 (a * v 0) (v 1) := by
  ext i
  fin_cases i <;> simp

namespace Dock
variable (g : Dock r m n ℓ s c)
include g

variable (ho : c.Opp) (hx : c.x.Centered) (hy : c.y.Centered)
include ho hx hy

theorem tip_even {v} (hv : Price (-2*n) v) : tip n c (-v) = tip n c v := by
  have t : c.x.p.L.τ = c.y.p.L.τ := ho.1
  have b : c.x.p.L.β = -c.y.p.L.β := ho.2
  have h : c.sep = 0 := by simp [sep,t,b]
  have s₀ : c.slope = 0 := by simp [slope,t,b]
  rw [g.tipCF h hv.neg, g.tipCF h hv, Chord.disruptCF, Chord.disruptCF,
    s₀,mul_zero,mul_zero,wave_neg,wave_neg,even_moment g.x _ _ _ hx,even_moment g.y _ _ _ hy]

theorem centered (he : c.Matched) (i j : Fin 2) (v : Y) :
    Price (2*r-10^16*n) (M n ℓ s (c.switch i j) v - M n ℓ s c v +
      (M n ℓ s (c.switch i j) (-v) - M n ℓ s c (-v))) := by
  have p := (g.response he i j v).add (g.response he i j (-v))
  rw [sub_add_sub_comm,χ_neg] at p
  by_cases e : χ ℓ s c v = 0
  · simpa only [e,zero_smul,add_zero,sub_zero] using p
  rw [g.tip_even ho hx hy (g.cutoff e), tugSum_neg,
    whirl, whirl, neg_smul, smul_neg, add_neg_cancel, sub_zero] at p
  exact p

end Dock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Spindle
