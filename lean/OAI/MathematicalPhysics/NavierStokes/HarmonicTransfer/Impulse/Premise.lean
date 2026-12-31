module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Counts
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.ExactPressureAndJumpEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Entering and leaving a solved impulse -/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField FiberEquations

/-!
## Slope estimate for the short layer

Recover height from the normalized area in the tracked algebra. This
gives both membership and horizontal slope control; it doesn't require
any micro rate estimate on the height itself.
-/

section

open Filter Topology

variable [Scale] {A : Space}

namespace Sheet

variable (s : Sheet A)

lemma area_form (sr : s.Right) (h) :
    s.area h = s.g 0 * h + s.c₂ * h ^ 2 + s.c₃ * h ^ 3 := by
  simp only [area, Wall.area_cubic, Wall.jac, Wall.r, zero_mul, add_zero, c₂, c₃,
    mul_add, ← mul_assoc, sr.radial, one_mul]
  rfl

end Sheet

namespace MetricOK

variable {s : Sheet A} {w : Watch A s.dt} (M : MetricOK s w)
include M

lemma area (sr : s.Right) {h} (H : Good w.m h thin) :
    Good w.m (fun p => s.area (h p)) thin := by
  simp only [s.area_form sr, pow_succ _ 2]
  exact (((M.gZero.mul H).add ((M.c₂ sr.radial).mul H.sq)).add
    (M.c₃.mul (H.sq.mul H))).mono (by tfast)

lemma area_norm (sr : s.Right) {h} (H : ‖h‖ ≤ thin) :
    ‖s.area h‖ ≤ thin := by
  rw [s.area_form sr, pow_succ h 2]
  have k : ‖h‖ ≤ 1 := H.trans (by tfast)
  have h₂ : ‖h ^ 2‖ ≤ thin := by rw [sq]; exact um_mul_right H k
  exact um_add (um_add (um_mul_left M.gZero.norm_const H)
    (um_mul_left (M.c₂ sr.radial).norm_const h₂))
    (um_mul_left M.c₃.norm_const (um_mul_right h₂ k))

end MetricOK

def Live (p : Probe) := ‖p.1‖ < 1

lemma Good.live {m : Mood A} {f c} (h : Good m f c) {p} (hp : Live p) :
    ‖f p‖ ≤ c := h.norm hp p.2

lemma Good.cost {m : Mood A} {f c d} (h : Good m f c)
    (k : ∀ p, Live p → ‖f p‖ ≤ d) : Good m f d :=
  { h with norm := fun hz _ => k _ hz }

/-- Small cubic solution. Preserve good bounds through approximation. -/
private lemma Jet.cubic {D : A →L[𝓒] A} {w : Watch A D} {h a b c : Probe → A}
    (ha : Jet w a thin mild) (hb : Jet w b 1 ‖K‖) (hc : Jet w c 1 ‖K‖)
    (hh : ∀ p, Live p → ‖h p‖ ≤ thin)
    (e : ∀ p, Live p → h p + b p * h p ^ 2 + c p * h p ^ 3 = a p) :
    Jet w h thin mild := by
  let u (n : ℕ) p := Cub.approx (a p) (-b p) (-c p) n
  have hu n : Jet w (u n) thin mild := by
    induction n with
    | zero => exact Jet.zero.mono (by tfast) (by tfast)
    | succ n ih =>
      simp only [u, Cub.approx, Cub.rhs, neg_mul, ← sub_eq_add_neg, pow_succ _ 2]
      exact ((ha.sub (hb.mul ih.sq)).sub (hc.mul (ih.sq.mul ih))).mono (by tfast) (by tfast)

  have ht (p) (hp : Live p) : Tendsto (fun n => u n p) atTop (𝓝 (h p)) := by
    have t : thin < 1 := by tfast
    have ta := (ha.val.live hp).trans_lt t
    have tb := hb.val.neg.live hp
    have tc := hc.val.neg.live hp
    have k : h p = Cub.root (a p) (-b p) (-c p) := by
      apply Cub.unique tb tc ((hh p hp).trans_lt t) ((Cub.norm_root ta tb tc).trans_lt ta)
      linear_combination e p hp - Cub.root_eq ta tb tc
    rw [k]
    exact Cub.tendsto ta tb tc
  exact ⟨Good.of_limit (fun n => (hu n).val) (fun hz _ => ht _ hz),
    Good.of_limit (fun n => (hu n).dt) (fun hz _ => (D.continuous.tendsto _).comp (ht _ hz))⟩

end

section

variable [Scale]
namespace Setup

variable (s : Setup) [s.Rail]

lemma lift_c₂ : s.p.lift s.base.c₂ = s.layer.c₂ := by
  simp only [Sheet.c₂, Page.lift_mul, Page.lift_q]

lemma lift_c₃ : s.p.lift s.base.c₃ = s.layer.c₃ := by
  simp only [Sheet.c₃, Page.lift_mul, Page.lift_c]

end Setup

namespace Box

variable {s : Setup} (X : Box s) [s.Rail] {hi : Probe → s.B} {h m : Probe → s.L}

private lemma slope {D : s.B →L[𝓒] s.B} {E : s.L →L[𝓒] s.L}
    (d : Moves X.b X.b D ‖K‖)
    (e : ∀ f g, E (f * g) = E f * g + f * E g)
    (l : ∀ f, E (s.p.lift f) = s.p.lift (D f))
    (eqn : ∀ p, Live p →
      s.layer.area (h p) = s.p.lift (s.base.area (hi p)) + s.p.mount (m p))
    (hh : ∀ p, Live p → ‖h p‖ ≤ thin)
    (i : Good X.b.m hi thin)
    (g : Mass X m 1)
    (ge : Good X.l.m (fun p => E (s.p.mount (m p))) (mild * 1)) :
    Good X.l.m h thin ∧ Good X.l.m (fun p => E (h p)) mild := by
  let w' : Watch s.L E := ⟨X.l.m, e⟩

  have lift {f c} (hf : Good X.b.m f c) :
      Jet w' (fun p => s.p.lift (f p)) c (‖K‖ * c) := by
    refine ⟨(X.lift.map hf).mono (by simp), ?_⟩
    simp only [l]
    exact (X.lift.map (d.map hf)).mono (by simp)
  have z : Jet w' (fun p => s.p.mount (m p)) (thin * 1) (mild * 1) := ⟨g.mount, ge⟩
  have inv : Jet w' (fun _ => s.layer.gi) 1 ‖K‖ := by
    simpa only [mul_one] using lift X.base.gi.val
  have q : Jet w' (fun _ => s.layer.c₂) 1 ‖K‖ := by
    simpa only [s.lift_c₂, mul_one] using lift (X.base.c₂ s.base_right.radial)
  have c : Jet w' (fun _ => s.layer.c₃) 1 ‖K‖ := by
    simpa only [s.lift_c₃, mul_one] using lift X.base.c₃
  have t : Jet w' h thin mild := by
    refine Jet.cubic
      ((inv.mul ((lift (X.base.area s.base_right i)).add z)).mono (by tfast) (by tfast))
      ((inv.mul q).mono (by simp) (by simp))
      ((inv.mul c).mono (by simp) (by simp))
      hh (fun p hp => ?_)
    rw [← eqn p hp, s.layer.area_form s.layer_right]
    simp only [mul_add, ← mul_assoc]
    rw [mul_comm _ (s.layer.g 0), X.layer.mul_gi, one_mul]
  exact ⟨t.val, t.dt⟩

lemma slopes
    (eqn : ∀ p, Live p →
      s.layer.area (h p) = s.p.lift (s.base.area (hi p)) + s.p.mount (m p))
    (hh : ∀ p, Live p → ‖h p‖ ≤ thin)
    (i : Good X.b.m hi thin)
    (mg : Good X.l.m m pocket)
    (mt : ∀ p, Live p → Thin s (m p)) :
    Good X.l.m h thin ∧ Good X.l.m (fun p => s.p.dxL (h p)) mild ∧
      Good X.l.m (fun p => s.p.daL (h p)) mild := by
  have g : Mass X m 1 := by simpa using Mass.of_thin mg mt Good.one
  have x := X.slope X.dx s.layer_right.dx_mul X.dx_lift eqn hh i g g.dx
  exact ⟨x.1, x.2, (X.slope X.da s.layer_right.da_mul X.da_lift eqn hh i g g.da).2⟩

end Box

end

/-!
## Consequences of the estimates for exact recovery

We record a few more estimates in order to read the full story:
the actual potential and pressure (large time derivatives allowed),
and what the anchor for the retarded changes guarantees.
-/

section

variable [Scale] {s : Setup}

namespace Safe

variable {X : Box s} {z : Probe → Scene s} (h : Safe X z)
include h

lemma small {p} (hp : Live p) : (z p).Small := by
  have t : thin < Column.reach := by tfast
  exact ⟨((h.rims .inner).size.val.live hp).trans_lt t,
    (h.h.size.val.live hp).trans_lt t,
    ((h.rims .outer).size.val.live hp).trans_lt t,
    approx_unit (((X.base.error (h.rims .inner).size).live hp).trans_lt (by tfast)),
    approx_unit (((X.layer.error h.h.size).live hp).trans_lt (by tfast)),
    approx_unit (((X.base.error (h.rims .outer).size).live hp).trans_lt (by tfast))⟩

end Safe

/-- Extra requirements for the exact equations, in particular the initial conditions. -/
structure Lapel (X : Box s) : Prop where
  fresh {f} : f ∈ X.b.m.alg → s.Fresh (f true - f false)
  freshL {f} : f ∈ X.l.m.alg → s.FreshL (f true - f false)
  ret : ‖s.retL‖ ≤ duration
  jump_zero (i) : s.jump 0 0 0 i = 0

namespace Lapel
variable {X : Box s} (L : Lapel X) [s.Rail]
include L

lemma initial {y} (h : Safe X y) {r : 𝓡} (hr : ‖r‖ < 1) :
    (y (r, false)).Initial (y (r, true)) := by
  have i := X.base.area s.base_right (h.rims .inner).size.val
  have o := X.base.area s.base_right (h.rims .outer).size.val
  have a := X.layer.area s.layer_right h.h.size.val
  have b := X.layer.perp h.b.val
  have k := (h.tangent.square.val.mul h.k.val.sq).sub Good.one
  exact ⟨L.fresh (h.lx.val.mem hr), L.fresh (h.la.val.mem hr),
    L.freshL ((a.sub ((X.lift.map i).add (X.mount.map h.m.val))).mem hr),
    L.fresh ((o.sub (i.add (X.total.map h.m.val))).mem hr),
    L.freshL ((b.sub h.aim.val).mem hr),
    L.freshL (k.mem hr)⟩

lemma play_exact {z} {i : Probe → Air s.C}
    (hz : Safe X z) (hi : Trio X.c.m (fun p => (i p).v) pocket)
    (r : 𝓡) (hr : ‖r‖ < 1)
    (he : z (r, false) = z (r, true)) (h₀ : i (r, false) = (z (r, false)).inc) :
    let p : Probe := (r, true)
    let y := play (z p) (i p)
    (z p).Rates → (z p).Constraints →
      (z p).Jumped y (solve (z p) (i p)) → y.Rates ∧ y.Constraints := by
  intro p y ha hb hj
  have hy := hz.scene hi
  have init := L.initial hy hr
  rw [h₀, play_idle _ L.jump_zero, he] at init

  have k : ‖s.retL‖ * ‖y.kCoeff‖ < 1 :=
    (mul_le_mul L.ret (hy.kCoeff.norm hr true) (norm_nonneg _) (show 0 ≤ duration by tfast)
      ).trans_lt (by tfast)
  have e := (hz.solve_within hi).2 p hr
  have b := Scene.rates_step ⟨X.dt_ret, X.dt_retL⟩ ha e hj
  exact ⟨b, Scene.constraints_step hb b init (hy.small (p := p) hr) _ e hj k⟩

end Lapel

def purse := scalePowerNorm 3

/-- Also control potential values (only needed on exit). -/
structure Seal (X : Box s) (z : Probe → Scene s) : Prop extends Safe X z where
  sky (i) : Good X.c.m (fun p => ((z p).air i).φ) purse
  incident : Good X.c.m (fun p => (z p).inc.φ) purse

lemma Seal.play {X : Box s} {z : Probe → Scene s} (h : Seal X z) {i : Probe → Air s.C}
    (hi : Trio X.c.m (fun p => (i p).v) pocket)
    (hp : Good X.c.m (fun p => (i p).φ) purse) :
    Seal X (fun p => Impulse.play (z p) (i p)) := by
  refine ⟨h.scene hi, fun s => ?_, hp⟩
  have a := (h.solve_within hi).1
  have b := X.jump (X.retMap (a .j)) (X.retMap (a .lx)) (X.retMap (a .la)) s
  exact ((h.sky s).add b.1.val).mono (by tfast)

variable [cfg : Params]

def ceiling := Real.exp (cfg.B 1500)
def roof := Real.exp (cfg.B 1600)

/-- For coarse costs including physical pressure. -/
structure Budget (X : Box s) : Prop where
  dt : Works X.b.m X.b.m s.p.dt ceiling
  dtL : Works X.l.m X.l.m s.p.dtL ceiling
  dtC : Works X.c.m X.c.m s.c.dt ceiling
  R : Good X.l.m (fun _ => s.layer.w.R) (scalePowerNorm 2)

namespace Seal
variable {X : Box s} {z : Probe → Scene s} (h : Seal X z) (b : Budget X)
include h b

lemma density : Good X.l.m (fun p => (z p).story.film.m) purse :=
  (b.R.mul h.m.val).mono (by tfast)

omit cfg b in
lemma inv_length : Good X.l.m (fun p => (z p).story.thread.k) pocket :=
  (X.layer.ri.val.mul h.k.val).mono (by tfast)

variable [FarApart]

lemma pressure : Good X.l.m (fun p => (z p).story.film.p) roof :=
  ((h.P.sub (X.lift.map (b.dt.map (X.tr.map (h.sky .inner))))).sub
    (X.evalL h.h.size.val (b.dtC.map h.incident))).mono (by tfast)

lemma rim_pressure (i) : Good X.b.m (fun p => ((z p).story.rim i).p) roof := by
  have t := (((h.slip i).sub (b.dt.map (X.tr.map (h.sky i)))).sub
    (X.eval (h.rims i).size.val (b.dtC.map h.incident))).mono
      (show _ ≤ roof by tfast)
  cases i <;> exact t

end Seal

end

/-!
## From a short history to the estimate interface

Feed in the genuine story with bounds and through-strip micro
membership for some primary fields. No horizontal rate costs
required here for layer fields (beyond field-algebra membership).
-/

section

variable [Scale]

def opening := scalePowerNorm 0.0001

/-- Data to initialize from the baseline layer. -/
structure Draft (s : Setup) where
  story : Story s.B s.L
  coeff : s.L
  air : Side → Air s.C

namespace Draft
variable {s : Setup} (d : Draft s)

abbrev raw := baseline (s := s) d.story d.coeff d.air

abbrev h := d.story.film.h
abbrev x := d.story.film.u
abbrev a := s.layer.w.R * d.story.film.v

structure Valid : Prop where
  laws : s.p.Laws s.p.dom s.w d.coeff d.story
  traces (i) : s.c.Traces s.p s.p.dom s.w (d.story.rim i) (d.air i)
  quiet : s.p.Quiet s.p.dom d.story.film.w
  h : ‖d.h‖ ≤ thin
  rim (i) : ‖d.raw.height i‖ ≤ thin

variable {d} [s.Rail]

lemma Valid.volume (v : d.Valid) : d.raw.Volume := by
  have c : thin < 1 := by tfast
  refine (d.raw.vol_of_short
    (Page.short_of_norm ((v.rim .inner).trans_lt c) (v.h.trans_lt c)
      ((v.rim .outer).trans_lt c))).mp ⟨v.laws.mech.height, ?_⟩

  rw [show d.raw.film.m = d.story.film.m from s.layer_right.R_ri _]
  exact v.laws.mech.vol

private lemma minus_cost {A : Space} {a b c : A} (e : a = b + c)
    (h : ‖a‖ ≤ thin) (k : ‖b‖ ≤ thin) : ‖c‖ ≤ thin := by
  simpa [e] using um_sub h k

lemma Valid.mount (v : d.Valid) (X : Box s)
    (l : ∀ f, ‖s.p.lift f‖ ≤ ‖f‖) :
    ‖s.p.mount d.raw.m‖ ≤ thin := by
  have h := X.layer.area_norm s.layer_right v.h
  have i := X.base.area_norm s.base_right (v.rim .inner)
  exact minus_cost v.volume.volume h ((l _).trans i)

end Draft

variable {s : Setup}

/-- Input estimates. -/
structure Ready (X : Box s) (d : Probe → Draft s) : Prop where
  valid : ∀ p, Live p → (d p).Valid
  narrow : ∀ p, Live p → Thin s (d p).raw.m
  dt : ∀ p, Live p → ‖s.layer.dt (d p).h‖ ≤ opening
  dtt : ∀ p, Live p → ‖s.layer.dt (s.layer.dt (d p).h)‖ ≤ low
  rim (i) : Jet X.b (fun p => (d p).raw.height i) thin low
  x : Jet X.l (fun p => (d p).x) opening low
  a : Jet X.l (fun p => (d p).a) opening low
  m : Jet X.l (fun p => (d p).raw.m) opening low
  drift : Jet X.l (fun p => (d p).raw.drift) opening low
  wx : Jet X.l (fun p => (d p).raw.wx) opening low
  wa : Jet X.l (fun p => (d p).raw.wa) opening low
  wq : Jet X.l (fun p => (d p).raw.wq) opening low
  k : Jet X.l (fun p => (d p).raw.k) opening low
  weight : Good X.l.m (fun p => (d p).coeff) (scalePowerNorm (-1))
  sky (i) : Good X.c.m (fun p => ((d p).air i).φ) purse
  wind (i) : TriJet X.c (fun p => ((d p).air i).v) pocket windCap

variable [s.Rail] [Params]
namespace Ready
variable {X : Box s} {d : Probe → Draft s} (h : Ready X d) (budget : Budget X)
include h budget

lemma height : LowGraph s.layer X.l (fun p => (d p).h) := by
  obtain ⟨a, b, c⟩ := X.slopes (fun p hp => (h.valid p hp).volume.volume)
    (fun p hp => (h.valid p hp).h) (h.rim .inner).val (h.m.val.mono (by tfast)) h.narrow
  have j : Jet X.l (fun p => (d p).h) thin low :=
    ⟨a, ((budget.dtL.map a).cost h.dt).mono (by tfast)⟩
  exact ⟨j, ⟨b, (j.map X.dxL).dt⟩, ⟨c, (j.map X.daL).dt⟩⟩

lemma bulk : TriJet X.l (fun p => (d p).raw.b) pocket high := by
  have y := h.height budget
  let speed (d : Draft s) := s.layer.dt d.h + d.story.film.w * s.p.dq d.h + d.x * s.layer.dx d.h +
      d.a * s.layer.da' d.h
  have c : Jet X.l (fun p => speed (d p)) pocket high := by
    have t : Jet X.l (fun p => s.layer.dt (d p).h) opening low :=
      ⟨y.size.dt.cost h.dt, (budget.dtL.map y.size.dt).cost h.dtt⟩
    exact (((t.add (h.drift.mul (y.size.map X.dq))).add (h.x.mul y.dx)).add
      (h.a.mul (X.layer.da y))).mono (by tfast) (by tfast)
  have e (d : Draft s) : d.raw.b =
      (speed d * s.layer.w.nr + d.x * s.layer.w.er s.layer.dx d.h,
       speed d * s.layer.w.nz + d.x * s.layer.w.ez s.layer.dx d.h,
       s.layer.c d.h * d.a) := by
    have aa : d.a * s.layer.da' d.h = d.story.film.v * s.layer.da d.h := by
      rw [Sheet.da', ← mul_assoc, mul_comm d.a, Draft.a, s.layer_right.ri_R]
    change s.p.velocity s.w d.story.film = _
    rw [s.velocity_motion, Sheet.motion, s.layer_right.dx_r, s.layer_right.da_r,
      s.layer_right.dx_z, s.layer_right.da_z, s.layer_right.r_eq]
    dsimp only [speed]
    rw [aa]

    congr 1
    · ring
    congr 1 <;> ring
  simp only [e]
  exact ⟨((c.mul X.layer.nr).add (h.x.mul (X.layer.er y.one))).mono (by tfast) (by tfast),
    ((c.mul X.layer.nz).add (h.x.mul (X.layer.ezAt y.one))).mono (by tfast) (by tfast),
    ((X.layer.c y.one).mul h.a).mono (by tfast) (by tfast)⟩

lemma sealed : Seal X (fun p => (d p).raw) where
  h := h.height budget
  rims i := X.low_base (h.rim i)
  m := h.m.mono (by tfast) le_rfl
  narrow := h.narrow
  b := h.bulk budget
  wx := h.wx.mono (by tfast) le_rfl
  wa := h.wa.mono (by tfast) le_rfl
  wq := h.wq.mono (by tfast) le_rfl
  k := h.k.mono (by tfast) (by tfast)
  weight := h.weight
  drift := h.drift.val.mono (by tfast)
  wind := h.wind
  inc := by
    have z : Good X.c.m (fun _ => 0) pocket := Good.zero.mono (by tfast)
    exact ⟨z, z, z⟩
  sky := h.sky
  incident := Good.zero.mono (by tfast)

end Ready

end

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
