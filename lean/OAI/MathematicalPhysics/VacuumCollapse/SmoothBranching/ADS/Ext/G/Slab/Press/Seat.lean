module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Calibrate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Evolve

/-!
# Seat geometry and compact metric prices

This carries out the power-zoom estimates for the geometry (including wall
uniformity) and shows how to use the low calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith Ultra.Auction

open ZoomCalc
open Bill Ax Cal Ultra Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Shutter

structure Faculty (a : Hy Rim) : Prop where
  frame : Ev a.Frame
  low : 1 ≲[thin] a.m

structure Reader (a : Hy Rim) (y : Hy X4) : Prop extends Faculty a where
  desk : Ev (a.Desk y)
  time : y 0 ≲[thin] 1

variable {a : Hy Rim} {y : Hy X4}

theorem Faculty.pos (h : Faculty a) : Ev (0 < a.m) :=
  h.frame.mono fun g => g.pos

theorem Faculty.high (h : Faculty a) : a.m ≲[thin] 1 := by
  have he : Ev (a.m ≤ 1/100) := h.frame.mono fun g => g.small
  aprice [he, h.pos]

theorem Faculty.inv (h : Faculty a) : a.m⁻¹ ≲[thin] 1 := by aprice [h.low]

namespace Reader

variable (h : Reader a y)
include h

theorem zone : Ev (srad y ∈ a.zone) :=
  (h.frame.and h.desk).mono fun t => t.1.zone t.2

theorem node : Ev (a.Node (srad y)) :=
  (h.frame.and h.zone).mono fun t => t.1.node _ t.2

def probe (h : Reader a y) (n : ℕ) : Probe :=
  ⟨a, y, n, h.frame.mono fun s => s.toSetup, h.zone⟩

theorem radius : srad y ≐[thin] 1 := by
  have hl : Ev (1 ≤ srad y) := (h.probe 0).radius_lower
  have hu : Ev (srad y ≤ 2/a.m) := h.zone.mono fun t => t.2
  aprice [hl, hu, h.low]

theorem size : ‖y‖ ≲[thin] 1 := norm_from_radius h.time h.radius.1

theorem input : Lens ⊤ 1 (fun v => v) y := .id h.size

theorem reg : R (sp y) ≐[thin] 1 := by
  have hr : R (sp y) ≐ srad y := (h.probe 0).regular_size
  aprice [hr, h.radius]

theorem field : Lens ⊤ 1 (field a.m y) 0 := by
  have k := Lens.id (k := ⊤) (x := (0 : Hy X4)) (by simp; aprice [])
  unfold Press.field; simp only [div_eq_mul_inv]
  exact (Lens.const h.size).add ((k.time.mul₁ (.constR h.inv)).tx
    ((Lens.constR h.reg.1).smul₁ k.space))

theorem from_probe {f : Hy (X4 → ℝ)} (hs : Ev (SmoothNear f y))
    (hf : ∀ n, (h.probe n).Test 1 f) :
    Lens ⊤ 1 f y := by
  let r : Hy (X4 → X4) := fun v =>
    tx ((v-y) 0 * a.m) ((R (sp y))⁻¹ • sp (v-y))
  have hr : Lens ⊤ 1 r y :=
    ((Lens.shift y).time.mul₁ (.constR h.high)).tx
      ((Lens.constR (by aprice [h.reg])).smul₁ (Lens.shift y).space)
  have hne : Ev (R (sp y) ≠ 0) := by aprice [h.reg]
  refine ⟨hs, fun n hn => ?_⟩
  have j : JetAt thin n 1 (f ∘ Press.field a.m y) 0 :=
    (hf n).jet.mono_budget (Budget.base_le _)
  refine ((hr.jet n hn).comp_left (j.congr_point (.of_forall (by simp [r])))
    (.const _)).congr ?_
  filter_upwards [h.pos, hne] with _ hp he
  refine .of_forall fun v => ?_
  simp [-Pi.sub_apply, Press.field, r, smul_inv_smul₀ he, mul_div_cancel_right₀ _ hp.ne']

theorem radius_jet : Lens ⊤ 1 srad y := h.input.space.radial h.radius.2

theorem main : Lens ⊤ 1 (fun v => a.main.H (srad v)) y :=
  h.from_probe (by
    filter_upwards [h.desk, h.pos, h.radius_jet.smooth] with _ d p s
    exact SmoothNear.comp (a.main_smooth d.pos.ne' p.ne').cd s)
    (fun n => (h.probe n).main_H)

theorem place : Lens ⊤ 1 a.place y :=
  (Lens.constR h.high).smul₁ (h.input.time.tx (h.main.smul₁ h.input.space))

theorem safe : Safe (a.place y) where
  size := h.place.val
  lower := by
    have hl : Ev (a.m * 3 ≤ srad (a.place y)) :=
      (h.frame.and h.desk).mono fun ⟨f,d⟩ => by
        rw [f.radius d]
        exact mul_le_mul_of_nonneg_left (f.reach (f.zone d)).1 f.pos.le
    aprice [hl, h.low, h.pos]
  wall := (h.frame.and h.desk).mono fun t => t.1.depth_place t.2

theorem angle : Lens ⊤ 1 (fun v => a.angle (srad v)) y :=
  (Lens.constR h.high).mul₁ (h.radius_jet.mul₁ h.main)

theorem cosine : Lens ⊤ 1 (fun v => Real.cos (a.angle (srad v))) y := by
  refine h.angle.evalOn (g := Real.cos) (K := Set.Icc 0 (Real.pi/2)) isCompact_Icc
    (fun _ _ => .of_contDiff (by fun_prop)) ?_
  filter_upwards [h.frame, h.desk] with _ f d
  exact ⟨by rw [← f.radius d]; exact (f.positive d).le, (f.angles (f.zone d)).2⟩

theorem ratio : Lens ⊤ 1 (fun v => a.ratio (srad v)) y := by
  have g : Lens ⊤ 1 (fun v => (a.d (srad v) / 2)^2) y := by
    have t : Lens ⊤ 1 (fun v => a.d (srad v) * 2⁻¹) y :=
      ((Lens.constR h.high).mul₁ h.radius_jet).mul₁ (.fixed _)
    simp only [sq, div_eq_mul_inv]
    exact t.mul₁ t
  rcases ev_or.mp (h.node.mono fun s => s.cut) with hi|lo
  · refine ((Lens.fixed 1).add g).congr ?_
    filter_upwards [hi] with _ t
    exact ((a.splice_cd.continuous.comp continuous_srad).continuousAt.eventually
      (lt_mem_nhds t)).mono fun _ tv => a.ratio_hi tv
  · refine (((Lens.fixed 1).sub g).mul₁ (h.cosine.inv_unit (by aprice [lo]))).congr ?_
    filter_upwards [lo, h.cosine.cd] with _ t c
    filter_upwards [c.continuousAt.eventually_ne (show Real.cos (a.angle (srad y)) ≠ 0
      by rarith [t])] with v hv
    rw [Rim.ratio, ite_eq_right hv, div_eq_mul_inv]

theorem ratio_low : 1 ≲[thin] a.ratio (srad y) := by
  have hl := h.node.mono fun s => s.low
  aprice [hl]

end Reader

structure Seated (a : Hy Rim) (q y : Hy X4) : Prop extends Reader a y where
  tiny : ‖q‖ ≺[thin] 1

namespace Seated

variable {q : Hy X4} (s : Seated a q y)
include s

theorem smaller {r : Hy X4} (hr : ‖r‖ ≲[thin] ‖q‖) : Seated a r y :=
  ⟨s.toReader, by aprice [hr, s.tiny]⟩

theorem pair : Pairing (a.place y) q := ⟨s.safe, s.tiny⟩

theorem sits : Ev (a.Sits q y) := s.pair.sat

theorem safeAt : Safe (a.seat q y) := s.pair.backward

theorem args : Lens ⊤ 1 (fun p => p) (q,y) :=
  .id (pair_norm s.tiny.bound s.size)

theorem bundle :
    Lens ⊤ 1 (fun p : Pair => (p.1, a.place p.2)) (q,y) :=
  s.args.fst.pair (s.args.snd.thenDo s.place)

theorem seat : Lens ⊤ 1 (Function.uncurry a.seat) (q,y) :=
  s.bundle.thenDo s.pair.backs

theorem J : Lens ⊤ 1 (Function.uncurry a.J) (q,y) :=
  s.seat.jac_right le_top

theorem det_base : 1 ≲[thin] (a.J 0 y).det := by
  have he : Ev (a.m^4 * (1/4)^3 ≤ (a.J 0 y).det) := by
    filter_upwards [s.frame, s.desk, s.node] with _ f d n
    rw [(f.J_germ d).self_of_nhds.trans (f.jac_place d.pos.ne').symm, f.det_place d.pos.ne',
      pow_succ' _ 2]
    gcongr
    · rarith [n.radial]
    · exact n.radial
    · exact n.angular
  aprice [he, s.low]

theorem det_near : (a.J q y).det - (a.J 0 y).det ≺[thin] 1 := by
  have hd : (a.J q y).det - (a.J 0 y).det ≲[thin] ‖q‖ :=
    (shake (k := ⊤) (f := fun p => (a.J p.1 p.2).det)
      (fun _ hr => (s.smaller hr).J.det)).real
  aprice [hd, s.tiny]

theorem det_low : 1 ≲[thin] (a.J q y).det := by
  aprice [s.det_base, s.det_near]

theorem det_price : (a.J q y).det ≐[thin] 1 :=
  ⟨s.J.det.real, s.det_low⟩

theorem det_pos : Ev (0 < (a.J q y).det) := by
  have he : Ev (0 < (a.J 0 y).det) := by
    filter_upwards [s.frame, s.desk] with _ f d
    rw [(f.J_germ d).self_of_nhds.trans (f.jac_place d.pos.ne').symm]
    exact f.det_pos d
  aprice [he, s.det_base, s.det_near]

theorem inverse :
    Lens ⊤ 1 (fun p : Pair => (a.J p.1 p.2)⁻¹) (q,y) :=
  s.J.inv_matrix s.det_low

theorem veil :
    Lens ⊤ 1 (Function.uncurry a.veil) (q,y) := by
  unfold Function.uncurry Rim.veil
  simp only [div_eq_mul_inv]
  exact (((s.args.snd.thenDo s.ratio).mul₁ (s.bundle.snd.thenDo s.safe.glaze_jet)).mul₁
    (s.bundle.thenDo s.pair.catches)).mul₁
    ((s.seat.thenDo s.safeAt.glaze_jet).inv_unit s.safeAt.glaze_price.2)

theorem veil_low : 1 ≲[thin] a.veil q y := by
  unfold Rim.veil
  aprice [s.ratio_low, s.safe.glaze_price, s.pair.catches_low, s.safeAt.glaze_price]

theorem z_price : z a.m (sp y) ≐[thin] depth (a.seat q y) := by
  have he : Ev (a.veil q y * omegaR (a.seat q y) = z a.m (sp y)) := by
    filter_upwards [s.frame, s.desk, s.sits] with _ f d g
    exact f.veil_omega d g
  have hv : a.veil q y ≐[thin] 1 := ⟨s.veil.real, s.veil_low⟩
  aprice [he, hv, s.safeAt.omega_price]

end Seated

/-! ## Data for a single centered cell -/

structure Cell where
  a : Rim
  δ : ℝ
  /-- Compact body metric. -/
  g : X4 → M4
  /-- Physical density forcing in body coordinates. -/
  F : X4 → M4

namespace Cell

variable (c : Cell)

abbrev m := c.a.m

def hole := c.a.compact c.g

def force (q y : X4) :=
  let A := c.a.J q y
  A.det • (A⁻¹ * c.F (c.a.seat q y) * A⁻¹ᵀ)

def param (p : Params) := c.δ • p.2

def both (p : Params) (x : X3) : Pair := (c.param p, tx (c.δ * p.1) x)

def pack (f : X4 → X4 → M4) : TensorField :=
  fun p x => Function.uncurry f (c.both p x)

def data : Bill.Data := ⟨c.m, c.δ, c.pack c.hole, c.pack c.force⟩

def box (x : X4) : Shutter.Box := ⟨x,c.δ⟩

omit [Zoom] in
theorem atAngle_pack (hd : 0 < c.δ) (f : X4 → X4 → M4) (θ : X4) :
    c.data.atAngle (c.pack f) θ = f (c.δ • θ) := by
  funext y
  change f (c.δ • θ) (tx (c.δ * (y 0 / c.δ)) (sp y)) = _
  rw [mul_div_cancel₀ _ hd.ne', tx_sp]

def book (p : Pair) :=
  (Function.uncurry c.hole p, rightD c.hole p)

omit [Zoom] in
theorem first (hd : 0 < c.δ) (x : X3) (p : Params) :
    c.data.first x p = c.book (c.both p x) := by
  have e : c.data.gBar = c.pack c.hole := rfl
  rw [Data.first, e, c.atAngle_pack hd]
  rfl

def Within (c : Cell) (y : X4) :=
  c.a.Desk y ∧ |c.m * y 0| ≤ 99.9

end Cell

variable {c : Hy Cell}

/-- Basic geometric and price settings. -/
structure Foundation (c : Hy Cell) (r : ℝ) : Prop extends Faculty c.a where
  scale : Ev (0 < c.δ)
  rate : c.δ ≐[thin] stepR r
  tiny : c.δ ≺[thin] 1

/-- Sample of body fields at a moving seat. -/
structure Snapshot (c : Hy Cell) (q y : Hy X4) (F : Hy ℝ) : Prop where
  metric : Lens 3 1 c.g (c.a.seat q y)
  fast : Rapid c.δ 1 c.g (c.a.seat q y)
  load : Rapid c.δ F c.F (c.a.seat q y)

/-- Body bounds needed to establish the offer. -/
structure Ledger (c : Hy Cell) (r : ℝ) (F : Hy ℝ) :
    Prop extends Foundation c r where
  sym : Ev (∀ x, (c.g x).IsSymm ∧ (c.F x).IsSymm)
  atSeat (y q : Hy X4) (hy : Ev (c.Within y)) (hq : ‖q‖ ≺[thin] 1) :
    Snapshot c q y F
  start (y q : Hy X4) (hy : Ev (c.Within y)) (hq : ‖q‖ ≺[thin] 1)
    (ht : Ev (c.m * y 0 < -92)) : Ev (c.F (c.a.seat q y) = 0)

structure Agreement (c : Hy Cell) (C η : ℝ) (s : Hy (Seed ℝ)) (e : Hy ℝ) : Prop where
  nominal : Ev (Nominal C η s e)
  radial : Ev (c.a = rim s.toTicks e)
  matchAt (y : Hy X4) (hy : Ev (c.Within y)) :
    ∃ A : Hy ℝ, A ≺[thin] 1 ∧ Lens 2 A (fun x => c.g x - s.g x) (c.a.place y)

namespace Foundation

variable {r : ℝ} (h : Foundation c r)
include h

theorem ne : Ev (c.δ ≠ 0) := h.scale.mono fun p => p.ne'

theorem reader (hy : Ev (c.Within y)) : Reader c.a y := by
  refine ⟨h.toFaculty, hy.mono fun t => t.1, ?_⟩
  have he : Ev (|c.a.m * y 0| ≤ 99.9) := hy.mono fun t => t.2
  aprice [he, h.low]

theorem seated {q : Hy X4} (hy : Ev (c.Within y)) (hq : ‖q‖ ≺[thin] 1) :
    Seated c.a q y :=
  ⟨h.reader hy, hq⟩

end Foundation

theorem Seated.factor {q : Hy X4} (s : Seated a q y) :
    Lens ⊤ 1 (fun p : Pair => (a.veil p.1 p.2)^2 / a.m^2) (q,y) := by
  simp only [sq, div_eq_mul_inv]
  exact (s.veil.mul₁ s.veil).mul₁ (Lens.constR (by aprice [s.low]))

theorem Seated.compact {q : Hy X4} (s : Seated a q y) {k : ℕ∞}
    {A : Hy ℝ} {g : Hy (X4 → M4)}
    (hg : Lens k A g (a.seat q y)) :
    Lens k A (Function.uncurry (a.compact g)) (q,y) :=
  let j := s.J.low (le_top (a := k))
  (s.factor.low le_top).smul₁
    ((j.transpose.mm₁ ((s.seat.low le_top).thenDo hg)).mm₂ j)

namespace Ledger

variable {r : ℝ} {F : Hy ℝ} (h : Ledger c r F)
include h

section
variable {q : Hy X4} (hy : Ev (c.Within y)) (hq : ‖q‖ ≺[thin] 1)
include hy hq

theorem metric :
    Lens 3 1 (Function.uncurry c.hole) (q,y) :=
  (h.seated hy hq).compact (h.atSeat y q hy hq).metric

theorem fast :
    Rapid c.δ 1 (Function.uncurry c.hole) (q,y) :=
  let s := h.seated hy hq
  let d := h.tiny.bound
  let j := s.J.magnify d
  let k := (h.atSeat y q hy hq).fast.follow (x := (q,y)) (f := Function.uncurry c.a.seat) s.seat h.ne d
  (s.factor.magnify d).smul₁ ((j.transpose.mm₁ k).mm₁ j)

theorem force :
    Rapid c.δ F (Function.uncurry c.force) (q,y) :=
  let s := h.seated hy hq
  let d := h.tiny.bound
  let i := s.inverse.magnify d
  let k := (h.atSeat y q hy hq).load.follow (x := (q,y)) (f := Function.uncurry c.a.seat) s.seat h.ne d
  (s.J.det.magnify d).smul₁ ((i.mm₁ k).mm₂ i.transpose)

theorem book :
    Lens 2 1 c.book (q,y) :=
  ((h.metric hy hq).low (by decide)).pair ((h.metric hy hq).deriv_right (by decide))

theorem book_fast :
    Rapid c.δ (stepR (-r)) c.book (q,y) :=
  ((h.fast hy hq).mono (by eprice [h.tiny, h.rate])).pair
    (((h.fast hy hq).deriv_right h.ne).mono (by eprice [h.rate]))

theorem tolerance {s : Hy (Seed ℝ)} {C η : ℝ} {e : Hy ℝ} (g : Agreement c C η s e) :
    Ev (
      let f := c.hole q - template s e
      ContDiffAt ℝ ∞ f y ∧ ann c.m 2 f y ≤ c.m^4) := by
  have hi : Lens 2 ‖q‖ (fun v => c.hole q v - c.hole 0 v) y :=
    shake (f := Function.uncurry c.hole)
      (fun t ht => h.metric hy (by aprice [ht,hq]))
  let z := h.seated (q := 0) hy (by simp; aprice [])
  obtain ⟨A, hA, hm⟩ := g.matchAt y hy
  have hp : Lens 2 A (fun v => c.hole 0 v - template s e v) y := by
    have he : Ev (c.a.place y = c.a.seat 0 y) :=
      (z.sits).mono fun u => (slide_zero u.right).backs.symm
    refine ((z.compact (hm.point he)).fix_first).congr ?_
    filter_upwards [g.radial, z.frame, z.desk] with _ r f d
    filter_upwards [f.compact_germ s.g d] with v hv
    dsimp only [template, Function.uncurry]
    rw [← r, ← hv, Rim.compact, Cell.hole, Rim.compact, Rim.compact,
      mul_sub, sub_mul, smul_sub]
  have hv : Lens 2 (‖q‖ + |A|) (c.hole q - template s e) y :=
    ((hi.mono (by aprice [])).add (hp.mono (by aprice []))).eq
      (.of_forall fun _ => (sub_add_sub_cancel ..).symm)
  have hj : ann c.m 2 (c.hole q - template s e) y ≲[thin] ‖q‖ + |A| :=
    (((z.field.low le_top).thenDo
      (hv.point (.of_forall (field_zero ..).symm))).jet 2 le_rfl).bound
  have lm : 1 ≲[thin] c.m := h.low
  exact hv.cd.and (by aprice [hj, lm, hA, hq])

end

end Ledger

structure Strike (c : Hy Cell) (p : Hy Params) (x : Hy X3) : Prop where
  hood : Ev (c.Within (c.both p x).2)
  tiny : ‖(c.both p x).1‖ ≺[thin] 1

section

variable {r : ℝ} {p : Hy Params} {x : Hy X3}

namespace Foundation

variable (h : Foundation c r) (hp : Ev (p ∈ zone (span c.data)))
  (hx : Ev (x ∈ shell c.m))
include h hp hx

theorem halo {v : Hy Params} (hv : ‖v-p‖ ≲[thin] 1) :
    Strike c v x := by
  have ht : (v.1 - p.1) ≲[thin] 1 := by
    have t := (Lens.const hv (x := (0 : Hy ℝ)) (k := ⊤)).fst.real
    exact t
  have hw : ‖v.2 - p.2‖ ≲[thin] 1 :=
    (Lens.const hv (x := (0 : Hy ℝ)) (k := ⊤)).snd.val
  have hu : Ev (‖p.2‖ < 10) := hp.mono fun e => e.2
  have herr : Ev (|c.a.m * c.δ * (v.1 - p.1)| < 0.1) := by
    aprice [ht, h.high, h.tiny]
  constructor
  · filter_upwards [hp,hx,herr] with _ t w e
    have tl : |c.a.m * c.δ * p.1| < 99.8 := t.1
    change c.a.Desk (tx _ x) ∧ |c.a.m * (c.δ * v.1)| ≤ _
    refine ⟨by rwa [Rim.Desk, sp_tx], ?_⟩
    rw [abs_le]
    rw [abs_lt] at tl e
    constructor <;> linarith only [tl,e]
  · change ‖c.δ • v.2‖ ≺[thin] 1
    have he : Ev (‖v.2‖ ≤ ‖v.2 - p.2‖ + ‖p.2‖) :=
      .of_forall (norm_le_norm_sub_add _ _)
    simp only [norm_smul]
    aprice [hw,hu,he,h.tiny]

theorem strike : Strike c p x :=
  h.halo hp hx (by simp; aprice [])

end Foundation

theorem both_moves (c : Hy Cell) (p : Hy Params) (x : Hy X3) :
    Lens ⊤ c.δ (fun v => c.both v x - c.both p x) p := by
  have d := Lens.shift p (k := ⊤)
  have s : Lens ⊤ c.δ (fun _ => c.δ) p := Lens.constR (.refl _)
  refine ((s.smul₂ d.snd).pair ((s.mul₂ d.fst).tx .zero)).eq ?_
  exact .of_forall fun _ => by simp [Cell.both, Cell.param, ← tx_sub, mul_sub, smul_sub]

namespace Ledger
open SmoothBranching.Extensions

variable {F : Hy ℝ} (h : Ledger c r F)
include h

theorem first_fast (s : Strike c p x) :
    Lens ⊤ (stepR (-r)) (c.data.first x) p := by
  refine (Rapid.eval (f := fun v => c.both v x)
    (h.book_fast s.hood s.tiny) h.ne (both_moves c p x)).eq ?_
  exact h.scale.mono fun d => c.first d x

theorem first_moves (s : Strike c p x) :
    ‖fderiv ℝ (c.data.first x) p‖ ≲[thin] c.δ := by
  have t : Lens 2 c.δ (fun v => c.data.first x v - c.data.first x p) p :=
    ((h.book s.hood s.tiny).response (f := fun v => c.both v x) h.ne h.tiny.bound
      ((both_moves c p x).low le_top)).eq (h.scale.mono fun d v => by rw [c.first d, c.first d])
  simpa only [fderiv_sub_const] using (t.deriv (j := 0) (by decide)).val

theorem force_cost (s : Strike c p x) :
    Lens ⊤ F (fun v => c.data.f v x) p :=
  Rapid.eval (g := Function.uncurry c.force)
    (h.force s.hood s.tiny) h.ne (both_moves c p x)

theorem first_cost (hp : Ev (p ∈ zone (span c.data))) (hx : Ev (x ∈ shell c.m)) :
    Lens ⊤ c.δ (fderiv ℝ (c.data.first x)) p :=
  (Lens.restore (fun _ he => (h.first_fast (h.halo hp hx he.bound)).derivAll)
    (fun _ he => (h.first_moves (h.halo hp hx he.bound)).trans h.rate.1)).mono h.rate.2

variable (hp : Ev (p ∈ zone (span c.data)))
include hp

private theorem packs {g : Hy (X4 → X4 → M4)}
    (hs : Ev (∀ q y, (g q y).IsSymm))
    (hc : ∀ x : Hy X3, Strike c p x →
      Ev (SmoothNear (Function.uncurry g) (c.both p x))) :
    Ev (Regular (c.pack g) p (shell c.m)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [hs, hc x (h.strike hp hx)] with _ s t
  refine ⟨t.comp (g := Function.uncurry c.both) (.of_contDiff ?_), .of_forall fun _ => s _ _⟩
  unfold Function.uncurry Cell.both Cell.param
  exact (by fun_prop : ContDiff ℝ ∞ (fun v : Params × X3 => c.δ • v.1.2)).prodMk
    ((by fun_prop : ContDiff ℝ ∞ (fun v : Params × X3 => c.δ * v.1.1)).tx contDiff_snd)

theorem regular_g : Ev (Regular c.data.gBar p (shell c.m)) := by
  refine h.packs hp (g := c.hole) ?_ fun x s => (h.metric s.hood s.tiny).smooth
  filter_upwards [h.sym] with _ t q y
  rw [Cell.hole, Rim.compact, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, (t _).1, Matrix.transpose_transpose, mul_assoc]

theorem regular_f : Ev (Regular c.data.f p (shell c.m)) := by
  refine h.packs hp (g := c.force) ?_ fun x s => (h.force s.hood s.tiny).smoothNear h.ne
  filter_upwards [h.sym] with _ t q y
  simp only [Cell.force, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  rw [(t _).2, mul_assoc]

theorem zero (he : Ev (early (span c.data) p)) :
    Ev (∀ x ∈ exterior c.data.m, c.data.f p x = 0) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have s := h.strike hp (x := x) (hx.mono fun e => ⟨(lt_of_not_ge e.2).le, le_of_lt e.1⟩)
  have ht : Ev (c.m * (c.both p x).2 0 < -92) :=
    he.mono fun t => by
      change c.m * (c.δ * p.1) < _
      rwa [← mul_assoc]
  filter_upwards [h.start _ _ s.hood s.tiny ht] with _ e
  change c.force (c.both p x).1 (c.both p x).2 = _
  simp [Cell.force, e]

variable {C η penalty K : ℝ} {s : Hy (Seed ℝ)} {e : Hy ℝ}
  (g : Agreement c C η s e)
include g

theorem close : Ev (Close s e c.data p) := by
  have hl : Ev (∀ x ∈ shell c.data.m,
      let f := c.data.atAngle c.data.gBar p.2 - template s e
      ContDiffAt ℝ ∞ f (c.data.pt p x) ∧ ann c.data.m 2 f (c.data.pt p x) ≤ c.data.m^4) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have k := h.strike hp hx
    filter_upwards [h.tolerance k.hood k.tiny g, h.scale] with _ t d
    rw [show c.data.gBar = c.pack c.hole from rfl]
    rw [c.atAngle_pack d]
    exact t
  filter_upwards [g.radial, h.scale, h.regular_g hp, hl] with _ u d t l
  exact ⟨congrArg Rim.m u,d,t,l⟩

theorem card {o : Ops} (hc : Calibrated o C η penalty K) :
    Offer o c.data p thin F ∧ Ev ((o.sample c.data p).stable penalty K) := by
  have he := (g.nominal.and (h.close hp g)).mono fun z =>
    (hc _ _ z.1).2 _ _ z.2
  exact ⟨⟨h.inv,h.tiny.bound,he.mono fun z => z.1,h.regular_f hp,
    fun _ n hx => ((h.first_cost hp hx).all n).bound,
    fun _ n hx => ((h.force_cost (h.strike hp hx)).all n).bound⟩,
    he.mono fun z => z.2⟩

end Ledger

end

/-! ## Shutter route for reading off a weak solution -/

open MeasureTheory

def disc : Set X4 := Metric.closedBall 0 10

def pupil : Set X4 := Metric.closedBall 0 2

omit [Zoom] in
theorem mem_disc (x : X4) : x ∈ disc ↔ ‖x‖ ≤ 10 := by simp [disc]

omit [Zoom] in
theorem mem_pupil (x : X4) : x ∈ pupil ↔ ‖x‖ ≤ 2 := by simp [pupil]

omit [Zoom] in
theorem compact_disc : IsCompact disc := isCompact_closedBall ..

omit [Zoom] in
theorem compact_pupil : IsCompact pupil := isCompact_closedBall ..

omit [Zoom] in
theorem pupil_disc : pupil ⊆ disc := Metric.closedBall_subset_closedBall (by norm_num)

omit [Zoom] in
theorem zero_pupil : (0 : X4) ∈ pupil := by simp [pupil]

theorem disc_size {u : Hy X4} (hu : Ev (u ∈ disc)) : ‖u‖ ≲[thin] 1 := by
  have he : Ev (‖u‖ ≤ 10) := hu.mono fun h => (mem_disc _).mp h
  aprice [he]

theorem pupil_size {u : Hy X4} (hu : Ev (u ∈ pupil)) : ‖u‖ ≲[thin] 1 :=
  disc_size (hu.mono fun h => pupil_disc h)

namespace Cell

variable (c : Cell)

def shift (θ : X4) := c.δ • θ
def times := Set.Ioo (-99.6 / c.m) (99.6 / c.m)
abbrev floor := region c.m c.times
abbrev route (x θ : X4) := c.a.Route (c.box x) (c.shift θ) disc c.times
abbrev visit (x θ : X4) := c.a.visit (c.box x) (c.shift θ)
abbrev test (x θ : X4) := c.a.test (c.box x) (c.shift θ) c.times

omit [Zoom] in
theorem mem_times (hm : 0 < c.m) {t : ℝ} :
    t ∈ c.times ↔ |c.m * t| < 99.6 := by
  rw [times, Set.mem_Ioo, div_lt_iff₀ hm, lt_div_iff₀ hm, mul_comm, abs_lt]

omit [Zoom] in
theorem within_floor (hm : 0 < c.m) {y : X4} (hy : y ∈ c.floor) :
    c.Within y :=
  ⟨Rim.Inside.desk hy.2, ((c.mem_times hm).mp hy.1).le.trans (by norm_num)⟩

omit [Zoom] in
theorem span_par (hd : 0 < c.δ) (θ : X4) (t : ℝ) :
    span c.data * (c.data.par θ t).1 = c.m * t :=
  by change c.m * c.δ * (t / c.δ) = _; field_simp

omit [Zoom] in
theorem in_tray (hm : 0 < c.m) (hd : 0 < c.δ) {θ : X4} (hθ : θ ∈ pupil)
    {t : ℝ} (ht : t ∈ closure c.times) :
    c.data.par θ t ∈ tray c.data := by
  refine ⟨?_, ((mem_pupil _).mp hθ).trans (by norm_num)⟩
  rw [c.span_par hd]
  exact closure_minimal (t := {t | |c.m * t| ≤ 99.7})
    (fun _ h => ((c.mem_times hm).mp h).le.trans (by norm_num))
    (isClosed_le (by fun_prop) continuous_const) ht

structure Arena (x : X4) : Prop where
  pos : 0 < c.m
  scale : 0 < c.δ
  path (θ : X4) (hθ : θ ∈ pupil) : c.route x θ
  jac (θ : X4) (hθ : θ ∈ pupil) (y : X4) (hy : y ∈ c.floor) :
    SmoothNear (Function.uncurry c.a.J) (c.shift θ,y)
  width (u : X4) (hu : u ∈ disc) : |(c.box x).W u| ≤ 2

end Cell

/-- We can read our result at body point x. -/
structure Focus (c : Hy Cell) (r : ℝ) (x : Hy X4) : Prop extends Foundation c r where
  safe : Safe x
  deep : Ev (0 < depth x)
  gap : Ev (0 < srad x - c.a.angle edge)
  gap_size : 1 ≲[thin] srad x - c.a.angle edge
  time : Ev (|x 0| ≤ 99.1)

variable {r : ℝ} {x θ u : Hy X4}

namespace Foundation

variable (h : Foundation c r)
include h

theorem shift_tiny (hθ : Ev (θ ∈ pupil)) : ‖c.shift θ‖ ≺[thin] 1 := by
  simp only [Cell.shift, norm_smul]
  aprice [h.tiny, pupil_size hθ]

theorem within_floor (hy : Ev (y ∈ c.floor)) : Ev (c.Within y) :=
  (h.pos.and hy).mono fun t => c.within_floor t.1 t.2

theorem floor (hθ : Ev (θ ∈ pupil)) (hy : Ev (y ∈ c.floor)) :
    Seated c.a (c.shift θ) y :=
  h.seated (h.within_floor hy) (h.shift_tiny hθ)

theorem times_size : volume.real c.times ≲[thin] 1 := by
  have lo : 1 ≲[thin] c.m := h.low
  simp only [Cell.times, Real.volume_real_Ioo]
  aprice [lo]

end Foundation

namespace Focus

variable (h : Focus c r x)
include h

theorem screen : Screen (c.box x) :=
  ⟨h.safe, h.deep, h.scale, h.tiny⟩

local notation "b" => c.box x

section
variable (hθ : Ev (θ ∈ pupil)) (hu : Ev (u ∈ disc))
include hθ hu

theorem pass : Ev (c.a.Pass (c.shift θ) ((b).U u)) := by
  have op := h.screen.opens (disc_size hu)
  have t : Pairing ((b).U u) (c.shift θ) :=
    ⟨h.screen.atU (disc_size hu), h.shift_tiny hθ⟩
  have d₁ : srad ((b).U u) - srad x ≺[thin] 1 :=
    let g := h.screen.pair (disc_size hu)
    show srad (go (b).x ((b).δ • u)) - srad (b).x ≺[thin] 1 from
      by aprice [g.go_radius, g.tiny]
  have d₂ : srad (go ((b).U u) (c.shift θ)) - srad ((b).U u) ≺[thin] 1 :=
    by aprice [t.go_radius, t.tiny]
  have hg : Ev (0 < (srad x - c.a.angle edge) +
      (srad ((b).U u) - srad x) +
      (srad (go ((b).U u) (c.shift θ)) - srad ((b).U u))) := by
    aprice [h.gap, h.gap_size, d₁, d₂]
  filter_upwards [h.frame, op, t.slide, hg] with _ f k s g
  exact ⟨f,s,by rarith [g], sub_pos.mp (s.blue k.blue).2⟩

theorem clock :
    Ev (|c.m * c.visit x θ u 0 - x 0| < 0.2) := by
  have hi : Ev (|c.shift θ 0| < 0.1) := by
    have he : Ev (‖c.shift θ 0‖ ≤ ‖c.shift θ‖) := .of_forall (norm_le_pi_norm _ _)
    aprice [h.shift_tiny hθ, he]
  have hj : Ev (|(b).U u 0 - x 0| < 0.1) := by
    have he : Ev (‖(b).U u 0 - (b).x 0‖ ≤ ‖(b).U u - (b).x‖) :=
      .of_forall (norm_le_pi_norm ((b).U u - (b).x) 0)
    change Ev (|(b).U u 0 - (b).x 0| < 0.1)
    aprice [he, h.screen.moved (disc_size hu), h.screen.tiny]
  filter_upwards [h.pass hθ hu, hi, hj] with _ p i j
  have e : c.m * c.visit x θ u 0 - c.shift θ 0 = (b).U u 0 :=
    congrFun p.right 0
  rw [abs_lt] at i j ⊢
  constructor <;> linarith only [i,j,e]

theorem stamp : Ev (c.visit x θ u 0 ∈ c.times) := by
  filter_upwards [h.pos, h.time, h.clock hθ hu] with _ p t k
  rw [abs_le] at t
  rw [abs_lt] at k
  rw [c.mem_times p, abs_lt]
  constructor <;> linarith only [t,k]

theorem early_visit (he : Ev (x 0 ≤ -94)) :
    Ev (early (span c.data) (c.data.par θ (c.visit x θ u 0))) := by
  filter_upwards [h.scale, he, h.clock hθ hu] with _ p t k
  rw [early, c.span_par p]
  linarith only [t, (abs_lt.mp k).2]

end

theorem route (hθ : Ev (θ ∈ pupil)) : Ev (c.route x θ) := by
  have ho : Ev (∀ u ∈ disc, (b).Open u ∧ c.a.Pass (c.shift θ) ((b).U u) ∧
      c.visit x θ u 0 ∈ c.times) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hu =>
      (h.screen.opens (disc_size hu)).and ((h.pass hθ hu).and (h.stamp hθ hu))
  have hs : Ev (∀ y ∈ c.floor,
      c.a.Sits (c.shift θ) y ∧ ContDiffAt ℝ ∞ (c.a.seat (c.shift θ)) y ∧
      ContDiffAt ℝ ∞ (c.a.J (c.shift θ)) y ∧ 0 < (c.a.J (c.shift θ) y).det) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
      let t := h.floor hθ hy
      t.sits.and (t.seat.fix_first.cd.and (t.J.fix_first.cd.and t.det_pos))
  filter_upwards [h.frame, ho, hs] with _ f a d
  exact ⟨f,compact_disc,isOpen_Ioo,fun u hu => (a u hu).1,fun u hu => (a u hu).2.1,
    fun u hu => (a u hu).2.2,fun y hy => (d y hy).1,fun y hy => (d y hy).2.1,
    fun y hy => (d y hy).2.2.1,fun y hy => (d y hy).2.2.2⟩

theorem arena : Ev (c.Arena x) := by
  have hp : Ev (∀ θ ∈ pupil, c.route x θ) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.route
  have hj : Ev (∀ θ ∈ pupil, ∀ y ∈ c.floor,
      SmoothNear (Function.uncurry c.a.J) (c.shift θ,y)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hθ =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hy => (h.floor hθ hy).J.smooth
  have hw : Ev (∀ u ∈ disc, |(b).W u| ≤ 2) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have he : Ev (|(b).W u - 1| < 1) := by
      aprice [h.screen.width_near (disc_size hu), h.screen.tiny]
    exact he.mono fun e => abs_le.mpr (by rw [abs_lt] at e; constructor <;> linarith)
  filter_upwards [h.pos,h.scale,hp,hj,hw] with _ m d p j w using ⟨m,d,p,j,w⟩

theorem lands (hθ : Ev (θ ∈ pupil)) (hu : Ev (u ∈ disc)) :
    Ev (c.visit x θ u ∈ c.floor) :=
  ((h.route hθ).and hu).mono fun t => t.1.lands t.2

theorem z_visit (hθ : Ev (θ ∈ pupil)) (hu : Ev (u ∈ disc)) :
    z c.m (sp (c.visit x θ u)) ≐[thin] depth x := by
  have hs : z c.m (sp (c.visit x θ u)) ≐[thin]
      depth (c.a.seat (c.shift θ) (c.visit x θ u)) :=
    (h.floor hθ (h.lands hθ hu)).z_price
  have he : Ev (depth (c.a.seat (c.shift θ) (c.visit x θ u)) = depth ((b).U u)) :=
    ((h.route hθ).and hu).mono fun t => congrArg _ (t.1.seat t.2)
  change _ ≐[thin] depth (b).x
  aprice [hs, he, h.screen.depth_price (disc_size hu)]

end Focus

namespace Lens

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f g : Hy (X → Y)} {p : Hy X} {δ A : Hy ℝ} {k : ℕ∞}

theorem blow_val (h : Lens k A (blow δ p f) 0) : ‖f p‖ ≲[thin] A := by
  simpa [blow] using h.val

theorem blow_deriv (h : Lens 1 A (blow δ p f) 0) :
    δ * ‖fderiv ℝ f p‖ ≲[thin] A := by
  have t := (h.deriv (j := 0) (by decide)).val
  simp only [deriv_blow, norm_smul, blow, smul_zero, add_zero] at t
  aprice [t]

theorem blow_congr (h : Lens k A (blow δ p f) 0) (he : Ev (g =ᶠ[𝓝 p] f)) :
    Lens k A (blow δ p g) 0 := by
  refine h.congr (he.mono fun e => ?_)
  have hc : Tendsto (fun v => p + δ • v) (𝓝 0) (𝓝 p) := by
    simpa [ContinuousAt] using (show ContinuousAt (fun v => p + δ • v) 0 from by fun_prop)
  exact hc.eventually e

theorem zoom (h : Lens k A f p) (hd : δ ≲[thin] 1) (hs : δ * A ≲[thin] 1)
    (hv : ‖f p‖ ≲[thin] 1) :
    Lens k 1 (blow δ p f) 0 :=
  .of_deriv (h.magnify hd).smooth (by simpa [blow])
    fun _ hj => (((Lens.constR (.refl _)).smul ((h.deriv hj).magnify hd)).mono hs).eq
      (.of_forall (deriv_blow _ _ _))

end Lens

structure Trial (χ : Hy (X4 → M4)) (L : Hy ℝ) : Prop where
  smooth : Ev (ContDiff ℝ ∞ χ)
  support : Ev (Function.support χ ⊆ disc)
  cost (u : Hy X4) (hu : Ev (u ∈ disc)) : Lens 1 L χ u

namespace Focus

variable (h : Focus c r x) (hθ : Ev (θ ∈ pupil))
variable {χ : Hy (X4 → M4)} {L : Hy ℝ} (t : Trial χ L)
include h hθ t

local notation "loc" => c.a.locate (c.box x) (c.shift θ)
local notation "Z" => c.test x θ χ

theorem test_hit (hy : Ev (y ∈ c.floor)) (hu : Ev (loc y ∈ disc)) :
    Lens 1 L (blow (c.δ * depth x) y Z) 0 := by
  have hd : c.δ * depth x ≲[thin] 1 := by aprice [h.tiny,h.safe.deep.real]
  have s := h.floor hθ hy
  have hl : Lens 1 (c.δ⁻¹ * (depth x)⁻¹) loc y :=
    (s.seat.fix_first.thenDo (h.screen.read s.safeAt)).low le_top
  have k := hl.zoom hd (by aprice []) (disc_size hu)
  have j := ((s.J.fix_first.low (le_top (a := 1))).magnify hd)
  have n : Lens 1 L (blow (c.δ * depth x) y (fun v =>
      (c.a.J (c.shift θ) v)ᵀ * χ (loc v) * c.a.J (c.shift θ) v)) 0 :=
    (j.transpose.mm₁ (k.thenDo ((t.cost _ hu).point (.of_forall (by simp [blow]))))).mm₂ j
  exact n.blow_congr (((h.route hθ).and hy).mono fun e => e.1.test_germ χ e.2)

theorem test_cost (hy : Ev (y ∈ c.floor)) :
    ‖Z y‖ + z c.m (sp y) * ‖fderiv ℝ Z y‖ ≲[thin] L / c.δ := by
  by_cases hu : Ev (loc y ∈ disc)
  · have hw := h.test_hit hθ t hy hu
    have hz := h.z_visit hθ hu
    have he : Ev (z c.m (sp (c.visit x θ (loc y))) = z c.m (sp y)) :=
      (((h.route hθ).and hy).and hu).mono fun e =>
        congrArg (fun v => z c.m (sp v)) (e.1.1.right e.1.2 e.2)
    aprice [hz,he,hw.blow_deriv,hw.blow_val,h.tiny,h.scale]
  · refine Budget.Bound.trans (.of_ev_eq (y := 0) ?_) (by aprice [])
    filter_upwards [ultra.eventually_not.mpr hu,h.route hθ,t.support] with _ e p s
    have he : Z =ᶠ[𝓝 y] 0 := by
      refine notMem_tsupport_iff_eventuallyEq.mp fun i => ?_
      obtain ⟨v,d,g⟩ := p.closed_support s i
      exact e (g ▸ (p.locate d).symm ▸ d)
    rw [he.self_of_nhds,he.fderiv_eq]
    simp

theorem testing :
    Testing c.data (tray c.data) thin θ c.times Z (L / c.δ) where
  times := by
    filter_upwards [h.pos,h.scale,hθ] with _ p d e
    exact ⟨isOpen_Ioo, fun _ ht => c.in_tray p d e (subset_closure ht)⟩
  finite := .of_forall (by simp [Cell.times])
  length := h.times_size
  smooth := by
    filter_upwards [h.route hθ,t.support,t.smooth] with _ p s e using p.smooth s e
  compact := ((h.route hθ).and t.support).mono fun e => e.1.compact e.2
  sub := ((h.route hθ).and t.support).mono fun e => e.1.sub e.2
  bound _ := h.test_cost hθ t

end Focus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
