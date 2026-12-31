module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Sustain

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Sharp simple-edge tail

For the high modes of the sideband estimate we need an inverse
frequency bound with only haze losses through first differences.
This file gives the estimate on the explicit leading mode `rasp`
from the simple edge, in the ideal case (no mismatch of transverse
dilations). Also analyticity and pricing estimates for dealing
with the remainder.

* `monitor`: integrate any bounded multiplier ("filter") against
  a pair of densities.
* `Mic` quadratures at the simple edge. Even through changes of
  axial frequency (at fixed profile), the ideal density has a sharp
  L¹ bound, by `abs_qDens_sub` from `QuadTheory`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Sideband

/-! ## Testing a bounded multiplier -/

def levels (u : State) := ∫ᶻ z, (u z).abs

theorem monitor_sub_left (F : Y → Y → KC) (u u' v : State) :
    monitor F (u-u') v = monitor F u v - monitor F u' v := by
  simp only [monitor,Pi.sub_apply,sub_mul,mul_sub,integralZ_sub]

theorem monitor_sub_right (F : Y → Y → KC) (u v v' : State) :
    monitor F u (v-v') = monitor F u v - monitor F u v' := by
  simp only [monitor,Pi.sub_apply,mul_sub,integralZ_sub]

structure Filtered (F : Y → Y → KC) : Prop where
  lifts : Lifts (Function.uncurry F)
  bound : ∀ z w, (F z w).abs ≤ 1

namespace Filtered

variable [Rack] {F : Y → Y → KC} (h : Filtered F) {u v : State}

def output (F : Y → Y → KC) (u v : State) (x : Y × Y) :=
  F x.1 x.2 * (u x.1 * v x.2)

private theorem tensor (hu : Band 0 u) (hv : Band 0 v) :
    IntegrableZ (fun x : Y × Y => u x.1 * v x.2) volumeZ :=
  (hu.tensor hv (LinearMap.mul K KC)).softZ.integrableZ

include h

theorem integrable (hu : Band 0 u) (hv : Band 0 v) :
    IntegrableZ (output F u v) volumeZ :=
  (tensor hu hv).mul_left h.lifts

theorem integral (hu : Band 0 u) (hv : Band 0 v) :
    integralZ volumeZ (output F u v) = monitor F u v :=
  volumeZ_prod (h.integrable hu hv)

theorem abs_le (hu : Band 0 u) (hv : Band 0 v) :
    (monitor F u v).abs ≤ levels u * levels v := by
  have t := (tensor hu hv).comp (g := KC.abs) LiftsOn.id.norm KC.abs_zero
  have s := h.integrable hu hv
  rw [← h.integral hu hv]
  refine (norm_integralZ_le_integralZ_norm s).trans ?_
  refine (integralZ_mono (s.comp (g := KC.abs) LiftsOn.id.norm KC.abs_zero) t ?_).trans_eq ?_
  · intro x _; rw [output,KC.abs_mul]
    exact mul_le_of_le_one_left (KC.abs_nonneg _) (h.bound ..)
  · rw [volumeZ_prod t]
    simp only [KC.abs_mul,levels,integralZ_const_mul,integralZ_mul_const]

theorem arc {x y : K → State} (dx : Arc x) (dy : Arc y)
    (hx : ∀ t ∈ delta, Band 0 (x t)) (hy : ∀ t ∈ delta, Band 0 (y t)) :
    Arc (fun t => monitor F (x t) (y t)) :=
  (arc_integralZ (fun z _ => (Arc.const _).mul ((dx z.1).mul (dy z.2)))
    (fun t ht => h.integrable (hx t ht) (hy t ht))).congr
    (fun t ht => h.integral (hx t ht) (hy t ht))

end Filtered

theorem levels_nonneg [Rack] {u : State} (hu : Band 0 u) : 0 ≤ levels u :=
  integralZ_nonneg (hu.softZ.integrableZ.comp LiftsOn.id.norm KC.abs_zero)
    (fun _ _ => KC.abs_nonneg _)

variable {p q : Pair} {X : Desk} {k b : K}

theorem gate_filter (he : 0 < ℓ) (k : K) (p q : Pair) :
    Filtered (onChord p q (gate ℓ k (spanK p q))) := by
  let d := 2 * ℓ / spanK p q
  have hd : 0 ≤ d := div_nonneg (by positivity) (K.sqrt_nonneg _)
  have hh (z w : Y) : -(|k| * d * |z 1 + w 1|) ≤ 0 := neg_nonpos.mpr (by positivity)
  have a : Lifts (Function.uncurry (horizontal p q)) :=
    ((LiftsOn.const _).mul (LiftsOn.id.fst.apply _)).sub
      ((LiftsOn.const _).mul (LiftsOn.id.snd.apply _))
  have b : Lifts (fun x : Y × Y => |x.1 1 + x.2 1|) :=
    ((LiftsOn.id.fst.apply _).add (LiftsOn.id.snd.apply _)).abs
  refine ⟨(((LiftsOn.const _).mul b).neg.exp (fun x _ => .of_nonpos (hh ..))).smul
    (((LiftsOn.const _).mul a).phase),?_⟩
  intro z w
  simp only [onChord,gate,KC.smul_def,KC.abs_mul,KC.abs_phase,mul_one,KC.abs_ofK]
  rw [abs_of_nonneg (K.exp_nonneg (.of_nonpos (hh z w))),← K.exp_zero]
  exact K.exp_le_exp .zero (hh ..)

/-! ## Quadrature data -/

variable {v : Mic} {x y z : K}

structure Tuned (v : Mic) : Prop where
  span : v.span ≲ₖ[haze] 1
  angle : K.sin v.angle ≐ₖ[haze] 1

theorem span_bound (hx : X ∈ zone p q) : spanK p q ≲ₖ[haze] 1 := by
  change K.sqrt ((p.a.L.β + q.a.L.β)^2 + (p.a.L.τ - q.a.L.τ)^2) ≲ₖ[haze] 1
  kgrow [hx.1.radius.1,hx.2.radius.1,hx.1.time,hx.2.time]

theorem Separate.tuned [CLogTheory] (h : Separate p q) (hx : X ∈ zone p q) :
    Tuned (Mic.left p q) ∧ Tuned (Mic.right p q) := by
  have s := span_bound hx
  have e : K.sin (meet p q / 2) * spanK p q = p.a.L.τ - q.a.L.τ :=
    (CLogTheory.root_spec ..).2.2
  have t : K.sin (meet p q / 2) ≐ₖ[haze] 1 := by
    have g : 1 ≲ₖ[haze] K.sin (meet p q / 2) * spanK p q := e.symm ▸ h
    kgrow [g,s]
  refine ⟨⟨s,t⟩,⟨s,show K.sin (-(meet p q / 2)) ≐ₖ[haze] 1 from ?_⟩⟩
  rw [K.sin_neg]; kgrow [t]

namespace Tuned

variable (h : Tuned v)
include h

theorem pos (hx : Clear p.a x) : v.pos p ≲ₖ[haze] 1 := by
  unfold Mic.pos
  kgrow [hx.radius.1,h.span]

theorem freq (hx : Clear p.a x) : v.freq p x ≐ₖ[haze] 1 := by
  unfold Mic.freq
  kgrow [hx.freq,h.angle]

theorem exact (hx : Clear p.a x) : ExactPrice 0 (v.pos p, v.freq p x) := by
  zprice [haze_price (h.pos hx),haze_exact (h.freq hx)]

theorem freq_unit [ArcTheory] {u : K → K} (d : LineArc p.a u) :
    UnitArc (fun t => v.freq p (u t)) := by
  refine ⟨?_, fun t ht => haze_exact (h.freq (d.clear t ht))⟩
  simp only [Mic.freq,div_eq_mul_inv]
  exact (Arc.const _).mul d.freq.inv.arc

end Tuned

def Mic.ideal (v : Mic) (p : Pair) (x : K) := v.dens p x x x

structure Channel (v : Mic) (p : Pair) : Prop where
  tuned : Tuned v
  first : Sideband.Fit p.u
  last : Sideband.Fit p.v

namespace Channel

variable [Rack] [QuadTheory] (h : Channel v p)
include h

theorem paid (hx : Clear p.a x) (hy : Clear p.a y) (hz : Clear p.a z) :
    Band 0 (v.dens p x y z) ∧ Price 0 (levels (v.dens p x y z)) := by
  have a := hy.env h.first
  have b := hz.env h.last
  have e := h.tuned.exact hx
  have c : Band 0 (v.dens p x y z) := by
    simpa only [add_zero] using!
      band_qDens a.band b.band le_rfl (by rw [neg_zero]; exact e.price) e.low
  have d : levels (v.dens p x y z) ≤ _ :=
    abs_qDens a.band.softZ b.band.softZ e.ne_zero
  exact ⟨c,by kgrow [levels_nonneg c,d,fit_norm_price a,fit_norm_price b]⟩

theorem band (hx : Clear p.a x) : Band 0 (v.ideal p x) := (h.paid hx hx hx).1

theorem arc {u : K → K} (d : LineArc p.a u) : Arc (fun t => v.ideal p (u t)) := by
  have f := h.tuned.freq_unit d
  refine arc_qDens (.const _) f.arc (d.env h.first) (d.env h.last)
    (fun _ ht => ((d.clear _ ht).env h.first).band)
    (fun _ ht => ((d.clear _ ht).env h.last).band) le_rfl
    (h.tuned.exact (d.clear _ zero_mem_delta)).low ?_
  intro t ht; rw [sub_self]
  zprice [f.arc.high_sub (fun t ht => (f.point t ht).price) ht zero_mem_delta]

end Channel

/-! ## Rasp: record pricing and analyticity -/

abbrev console (ℓ k : K) (p q : Pair) :=
  onChord p q (gate ℓ k (spanK p q))

def listen (F : Y → Y → KC) (p q : Pair) : Paper :=
  fun X => monitor F ((Mic.left p q).ideal p X.1) ((Mic.right p q).ideal q X.2)

/-- Factor multiplying `ff` and `meter` in `rasp`. -/
def overtone (k : K) (p q : Pair) :=
  ((2*|k|)⁻¹ * (1-K.cos (meet p q))) • KC.phase (k*meet p q)

theorem overtone_bound (k : K) (p q : Pair) :
    (overtone k p q).abs ≲ₖ[haze] k⁻¹ := by
  unfold overtone; kgrow []

theorem rasp_eq (ℓ k : K) (p q : Pair) (b : K) (X : Desk) :
    rasp ℓ k p q b X = overtone k p q *
      (ff p q X • monitor (console ℓ k p q) (leftD p q b X.1) (rightD p q b X.2)) := by
  rw [rasp, readout, mul_comm (ff p q X), mul_smul, mul_smul_comm,
    smul_smul, ← smul_mul_assoc]; rfl

theorem rasp_zero (ℓ k : K) (p q : Pair) (X : Desk) :
    rasp ℓ k p q 0 X = overtone k p q * (ff p q X • listen (console ℓ k p q) p q X) := by
  simp only [rasp_eq,leftD,rightD,add_zero]
  rfl

theorem Filtered.price [Rack] {F : Y → Y → KC} (h : Filtered F) {u v : State}
    (hu : Band 0 u ∧ Price 0 (levels u)) (hv : Band 0 v ∧ Price 0 (levels v)) :
    Price 0 (monitor F u v) := by
  kgrow [h.abs_le hu.1 hv.1,hu.2,hv.2]

namespace Duet

variable [CLogTheory] (h : Duet p q) (s : Separate p q)
include h s

theorem channels (hx : X ∈ zone p q) :
    Channel (Mic.left p q) p ∧ Channel (Mic.right p q) q :=
  ⟨⟨(s.tuned hx).1,h.pu,h.pv⟩,⟨(s.tuned hx).2,h.qu,h.qv⟩⟩

variable [Rack] [QuadTheory] (he : 0 < ℓ)
include he

theorem rasp_price {ζ : ℝ} (hk : ExactPrice (-ζ) k) (hb : High 0 b) (hx : X ∈ zone p q) :
    Price ζ (rasp ℓ k p q b X) := by
  have a : Price ζ (overtone k p q) := by unfold overtone; zprice [hk]
  obtain ⟨cx,cy⟩ := h.channels s hx
  have d : Price 0 (monitor (console ℓ k p q) (leftD p q b X.1) (rightD p q b X.2)) :=
    (gate_filter he k p q).price (cx.paid hx.1 (hx.1.add hb) hx.1) (cy.paid hx.2 hx.2 (hx.2.add hb))
  rw [rasp_eq]
  zprice [a,d,ff_price hx]

theorem rasp_smooth (k : K) {d : ℝ} (hd : 0 ≤ d) :
    Smooth (zone p q) d (rasp ℓ k p q 0) := by
  intro A X hx
  obtain ⟨cx,cy⟩ := h.channels s hx
  obtain ⟨dx,dy⟩ := Dither.axes d A X
  have m t ht := factor_mem A spread_zone hd hx (t := t) ht
  have ax : LineArc p.a _ := ⟨fun _ ht => (m _ ht).1,dx.arc⟩
  have ay : LineArc q.a _ := ⟨fun _ ht => (m _ ht).2,dy.arc⟩
  simp only [rasp_zero]
  exact (Arc.const _).mul ((ax.freq.arc.mul ay.freq.arc).smul
    ((gate_filter he k p q).arc (cx.arc ax) (cy.arc ay)
      (fun _ ht => cx.band (ax.clear _ ht)) (fun _ ht => cy.band (ay.clear _ ht))))

end Duet

/-! ## Sharp bounds -/

namespace Clear

variable {a : Key} (hx : Clear a x)
include hx

theorem delta_f (y : K) : a.f x - a.f y ≲ₖ[haze] x - y := by
  rw [Key.f,Key.f,← sub_div]
  kgrow [hx.radius.2]

theorem scala_sq : scala a x ^ 2 = |a.L.β| * a.f x :=
  K.sq_sqrt (mul_nonneg (abs_nonneg _) hx.pos.le)

theorem scala_lower : 1 ≲ₖ[haze] scala a x := by
  have d : 1 ≲ₖ[haze] scala a x ^ 2 := by
    rw [hx.scala_sq]; kgrow [hx.radius.2,hx.freq.2]
  kgrow [d]

theorem scala_sub (hy : Clear a y) : scala a x - scala a y ≲ₖ[haze] x - y := by
  have d : (scala a x + scala a y)*(scala a x - scala a y) ≲ₖ[haze] x-y := by
    rw [← sq_sub_sq,hx.scala_sq,hy.scala_sq,← mul_sub]
    kgrow [hx.radius.1,hx.delta_f y]
  kgrow [hx.scala_lower,hx.d_pos,hy.d_pos,d]

theorem ratio (hy : Clear a y) : 1 - scala a x / scala a y ≲ₖ[haze] x-y := by
  rw [← neg_sub,div_sub_one hy.d_pos.ne']
  kgrow [hx.scala_sub hy,hy.scala_lower]

end Clear

namespace Mic

def arg (v : Mic) (p : Pair) (x : K) : K × K :=
  (v.pos p * (scala p.a x)⁻¹, v.freq p x / (scala p.a x)⁻¹)

theorem arg_ne (h : Tuned v) (hx : Clear p.a x) : v.arg p x ≠ 0 :=
  fun e => div_ne_zero (haze_exact (h.freq hx)).ne_zero hx.d_inv.ne_zero (congrArg Prod.snd e)

theorem arg_form (v : Mic) (hx : Clear p.a x) :
    v.arg p x = (scala p.a x)⁻¹ • (v.pos p, - K.sin v.angle * |p.a.L.β|) := by
  refine Prod.ext (mul_comm ..) ?_
  have a := hx.pos.ne'
  have b := hx.d_pos.ne'
  change - K.sin v.angle / p.a.f x / (scala p.a x)⁻¹ =
    (scala p.a x)⁻¹ * (- K.sin v.angle * |p.a.L.β|)
  field_simp
  rw [hx.scala_sq]; ring

theorem arg_rel (v : Mic) (hx : Clear p.a x) (hy : Clear p.a y) :
    v.arg p x - v.arg p y = (1 - scala p.a x / scala p.a y) • v.arg p x := by
  rw [arg_form v hx,arg_form v hy,sub_smul,one_smul,smul_smul,
    div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hx.d_pos.ne',one_mul]

theorem arg_move (h : Tuned v) (hx : Clear p.a x) (hy : Clear p.a y) :
    knorm (v.arg p x - v.arg p y) / knorm (v.arg p x) ≲ₖ[haze] x - y := by
  rw [arg_rel v hx hy,knorm_smulK,mul_div_cancel_right₀ _ (mt knorm_eq_zero.mp (arg_ne h hx))]
  kgrow [hx.ratio hy]

end Mic

theorem tame_norm [SobTheory] {u : State} (g : LowTame u) :
    knorm2 u ≲ₖ[haze] 1 := by
  obtain ⟨s,t⟩ := lowTame_iff_sob.mp g
  rw [← sob_zero s]; exact t 0

theorem tame_both [SobTheory] (g : p.Tame) :
    sob 2 p.u * knorm2 p.v + knorm2 p.u * sob 2 p.v ≲ₖ[haze] 1 := by
  kgrow [(lowTame_iff_sob.mp g.1).2 2,(lowTame_iff_sob.mp g.2).2 2,tame_norm g.1,tame_norm g.2]

namespace Channel

variable [Rack] [QuadTheory] (h : Channel v p)
include h

omit [Rack] in
theorem ideal_arg (hx : Clear p.a x) :
    v.ideal p x = qDens (v.arg p x).1 (v.arg p x).2 p.u p.v :=
  qDens_qDil h.first.band.softZ h.last.band.softZ (h.tuned.exact hx).ne_zero hx.d_inv.ne_zero

variable [SobTheory] (g : p.Tame)
include g

theorem sharp (hx : Clear p.a x) : levels (v.ideal p x) ≲ₖ[haze] 1 := by
  have e : levels (v.ideal p x) ≤ knorm2 p.u * knorm2 p.v := by
    rw [h.ideal_arg hx]
    exact abs_qDens h.first.band.softZ h.last.band.softZ (Mic.arg_ne h.tuned hx)
  kgrow [e,levels_nonneg (h.band hx),tame_norm g.1,tame_norm g.2]

omit [Rack] in
theorem sharp_sub (hx : Clear p.a x) (hy : Clear p.a y) :
    levels (v.ideal p x - v.ideal p y) ≲ₖ[haze] x-y := by
  have e : levels (v.ideal p x - v.ideal p y) ≲ₖ
      knorm (v.arg p x - v.arg p y) / knorm (v.arg p x) *
        (sob 2 p.u * knorm2 p.v + knorm2 p.u * sob 2 p.v) := by
    rw [h.ideal_arg hx,h.ideal_arg hy]
    exact abs_qDens_sub h.first.band.softZ h.last.band.softZ
      (Mic.arg_ne h.tuned hx) (Mic.arg_ne h.tuned hy)
  kgrow [e,Mic.arg_move h.tuned hx hy,tame_both g]

end Channel

theorem ff_bound (hx : X ∈ zone p q) : ff p q X ≲ₖ[haze] 1 := by
  unfold ff; kgrow [hx.1.freq.1,hx.2.freq.1]

variable {t : K} {X' : Desk}

def Vibrate (t : K) (X X' : Desk) : Prop :=
  X.1-X'.1 ≲ₖ[haze] t ∧ X.2-X'.2 ≲ₖ[haze] t

theorem Vibrate.move (A : Axis) (t : K) (X : Desk) : Vibrate t X (A.move t X) := by
  cases A <;> simp only [Vibrate,Axis.move,sub_sub_cancel,sub_self]
    <;> constructor <;> kgrow []

theorem ff_sub (hx : X ∈ zone p q) (hy : X' ∈ zone p q) (d : Vibrate t X X') :
    ff p q X - ff p q X' ≲ₖ[haze] t := by
  rw [ff,ff,← sub_add_sub_cancel _ (p.a.f X'.1 * q.a.f X.2),← sub_mul,← mul_sub]
  kgrow [(hx.1.delta_f _).trans d.1,(hx.2.delta_f _).trans d.2,hx.2.freq.1,hy.1.freq.1]

theorem Filtered.sub [Rack] {F : Y → Y → KC} (h : Filtered F) {u v u' v' : State}
    (hu : Band 0 u) (hv : Band 0 v) (hu' : Band 0 u') (hv' : Band 0 v')
    (eu : levels u' ≲ₖ[haze] 1) (ev : levels v ≲ₖ[haze] 1)
    (du : levels (u-u') ≲ₖ[haze] t) (dv : levels (v-v') ≲ₖ[haze] t) :
    (monitor F u v - monitor F u' v').abs ≲ₖ[haze] t := by
  rw [← sub_add_sub_cancel _ (monitor F u' v),← monitor_sub_left,← monitor_sub_right]
  kgrow [h.abs_le (hu.sub hu') hv,h.abs_le hu' (hv.sub hv'),eu,ev,du,dv]

/-! ## First-order stencil -/

structure Audible (D : Set Desk) (g : K) (F : Paper) : Prop where
  level : ∀ X ∈ D, (F X).abs ≲ₖ[haze] g
  sub : ∀ ⦃X⦄, X ∈ D → ∀ ⦃X'⦄, X' ∈ D → ∀ ⦃t⦄, Vibrate t X X' →
    (F X - F X').abs ≲ₖ[haze] t*g

namespace Audible

variable {D : Set Desk} {F : Paper} {g : K} (h : Audible D g F)
include h

theorem rise (d : Stable D t) (A : Axis) (hx : X ∈ D) :
    (tickMark t A .rise F X).abs ≲ₖ[haze] g := by
  rw [tickMark]
  kgrow [h.sub hx (d A hx) (Vibrate.move ..)]

theorem tick (d : Stable D t) (A : Axis) (i : Mark) (hx : X ∈ D) :
    (tickMark t A i F X).abs ≲ₖ[haze] g := by
  cases i
  exacts [h.level _ hx,h.level _ (d A hx),h.rise d A hx]

theorem marked (d : Stable D t) (A B : Axis) (i j : Mark) (hx : X ∈ D)
    (hi : i ≠ .rise ∨ j ≠ .rise) :
    (printMark t A B i j F X).abs ≲ₖ[haze] g := by
  cases i
  · exact h.tick d B j hx
  · exact h.tick d B j (d A hx)
  · cases j
    · exact h.rise d A hx
    · change (t⁻¹ • (F (B.move t X) - F (B.move t (A.move t X)))).abs ≲ₖ[haze] g
      rw [A.comm]
      exact h.rise d A (d B hx)
    · exact False.elim ((hi.resolve_left (· rfl)) rfl)

end Audible

namespace Duet

variable [Rack] [QuadTheory] [SobTheory] [CLogTheory] (h : Duet p q)
  (s : Separate p q) (hp : p.Tame) (hq : q.Tame)
include h s hp hq

theorem listen_bound {F : Y → Y → KC} (f : Filtered F) (hx : X ∈ zone p q) :
    (listen F p q X).abs ≲ₖ[haze] 1 := by
  obtain ⟨cx,cy⟩ := h.channels s hx
  unfold listen
  kgrow [f.abs_le (cx.band hx.1) (cy.band hx.2),cx.sharp hp hx.1,cy.sharp hq hx.2]

theorem listen_sub {F : Y → Y → KC} (f : Filtered F) (hx : X ∈ zone p q)
    (hy : X' ∈ zone p q) (d : Vibrate t X X') :
    (listen F p q X - listen F p q X').abs ≲ₖ[haze] t := by
  obtain ⟨cx,cy⟩ := h.channels s hx
  exact f.sub (cx.band hx.1) (cy.band hx.2) (cx.band hy.1) (cy.band hy.2)
    (cx.sharp hp hy.1) (cy.sharp hq hx.2)
    ((cx.sharp_sub hp hx.1 hy.1).trans d.1)
    ((cy.sharp_sub hq hx.2 hy.2).trans d.2)

theorem rasp_audible (he : 0 < ℓ) (k : K) : Audible (zone p q) k⁻¹ (rasp ℓ k p q 0) := by
  have f : Filtered (console ℓ k p q) := gate_filter he k p q
  have e := overtone_bound k p q
  constructor
  · intro X hx; rw [rasp_zero]
    kgrow [e,ff_bound hx,h.listen_bound s hp hq f hx]
  · intro X hx X' hy t d
    rw [rasp_zero,rasp_zero,← mul_sub,
      ← sub_add_sub_cancel _ (ff p q X' • listen (console ℓ k p q) p q X),
      ← sub_smul, ← smul_sub]
    kgrow [e,ff_sub hx hy d,ff_bound hy,h.listen_bound s hp hq f hx,
      h.listen_sub s hp hq f hx hy d]

theorem rasp_sharp (he : 0 < ℓ) (k : K) {u : Stencil} (w : SetMark ℓ p q u)
    (hi : u.i ≠ .rise ∨ u.j ≠ .rise) :
    (u.atMark (rasp ℓ k p q 0)).abs ≲ₖ[haze] k⁻¹ :=
  (h.rasp_audible s hp hq he k).marked (spread_zone w.step.high) _ _ _ _
    (actual_zone w.point) hi

end Duet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
