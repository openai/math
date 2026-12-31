module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.EstimatesAndMoods
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Impulse solver's sandbox

Algebra and estimate interface for a family under consideration: macros,
micros, vacuum fields; all are tracked through a mood, typically expressing
the relevant nice classes, time rates, and agreement on an initial segment.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Impulse

open Analysis.AsymptoticField FiberEquations

variable [Scale]

section

variable {s : Setup}

/-- Small total variation through layer primitives, in operator form.
So we needn't assume density uniformly small throughout the layer. -/
structure Thin (s : Setup) (m : s.L) : Prop where
  mount : ∀ f, ‖s.p.mount (m * f)‖ ≤ thin * ‖f‖
  total : ∀ f, ‖s.p.total (m * f)‖ ≤ thin * ‖f‖

/-- Laws for estimates and analytic dependence. -/
structure Box (s : Setup) where
  b : Watch s.B s.p.dt
  l : Watch s.L s.p.dtL
  c : Watch s.C s.c.dt

  base : MetricOK s.base b
  layer : MetricOK s.layer l
  sky : MetricOK s.sky c

  dx : Moves b b s.p.dx ‖K‖
  da : Moves b b s.p.da ‖K‖
  dxL : Moves l l s.p.dxL raw
  daL : Moves l l s.p.daL raw
  dq : Moves l l s.p.dq raw
  dh : Works c.m c.m s.c.dh Column.reach⁻¹

  lift : Moves b l s.p.lift 1
  dx_lift f : s.p.dxL (s.p.lift f) = s.p.lift (s.p.dx f)
  da_lift f : s.p.daL (s.p.lift f) = s.p.lift (s.p.da f)

  mount : Moves l l s.p.mount 1
  total : Moves l b s.p.total 1
  norm_mount f : ‖s.p.mount f‖ ≤ ‖f‖
  norm_total f : ‖s.p.total f‖ ≤ ‖f‖

  -- The last incomplete strip may pay micro costs times the tiny pitch.
  tame (f) (hf : f ∈ l.m.alg) i (D : s.L → s.L)
    (hD : D = s.p.dxL ∨ D = s.p.daL) :
    ‖D (s.p.mount (f i))‖ ≤ max (‖K‖ * ‖s.p.mount (f i)‖) (scalePowerNorm (-1) * ‖f i‖)

  height : Jet c (fun _ => s.c.H) 1 low
  tr : Works c.m b.m s.c.tr 1
  eval {h f a} : Good b.m h thin → Good c.m f a →
    Good b.m (fun p => s.c.eval (h p) (f p)) a
  evalL {h f a} : Good l.m h thin → Good c.m f a →
    Good l.m (fun p => s.c.evalL s.p (h p) (f p)) a
  evalJet {h f} : Jet b h thin low → Jet c f pocket windCap →
    Jet b (fun p => s.c.eval (h p) (f p)) pocket windCap
  prim {h f a} : Good b.m h thin → Good c.m f a →
    Good b.m (fun p => s.c.prim (h p) (f p)) (thin * a)
  dtPrim {h f} : Jet b h thin low → Jet c f pocket high →
    Good b.m (fun p => s.p.dt (s.c.prim (h p) (f p))) (thin * high)

  ret : Works b.m b.m s.ret duration
  retL : Works l.m l.m s.retL duration
  dt_ret f : s.p.dt (s.ret f) = f
  dt_retL f : s.p.dtL (s.retL f) = f

  jump {j x a r t} : Jet b j r t → Jet b x r t → Jet b a r t → ∀ i,
    Jet c (fun p => (s.jump (j p) (x p) (a p) i).φ) r t ∧
    TriJet c (fun p => (s.jump (j p) (x p) (a p) i).v) (‖K‖ * r) (‖K‖ * t)

/-- Bounds for a trial. -/
structure Safe (X : Box s) (f : Probe → Scene s) : Prop where
  h : LowGraph s.layer X.l (fun p => (f p).h)
  rims i : LowGraph s.base X.b (fun p => (f p).height i)
  m : Jet X.l (fun p => (f p).m) pocket low
  narrow : ∀ p : Probe, ‖p.1‖ < 1 → Thin s (f p).m
  b : TriJet X.l (fun p => (f p).b) pocket high
  wx : Jet X.l (fun p => (f p).wx) pocket low
  wa : Jet X.l (fun p => (f p).wa) pocket low
  wq : Jet X.l (fun p => (f p).wq) pocket low
  k : Jet X.l (fun p => (f p).k) pocket large
  weight : Good X.l.m (fun p => (f p).weight) (scalePowerNorm (-1))
  drift : Good X.l.m (fun p => (f p).drift) pocket
  wind i : TriJet X.c (fun p => ((f p).air i).v) pocket windCap
  inc : Trio X.c.m (fun p => (f p).inc.v) pocket

variable (X : Box s)

abbrev Box.mood : (r : Reg) → Mood (r.algebra s)
  | .hi | .ho | .j | .lx | .la => X.b.m
  | .m | .h | .br | .bz | .ba | .wx | .wa | .wq | .k => X.l.m

/-- Paired trials obeying the register budgets. -/
def Box.Within (a : Probe → State s) := ∀ r, Good (X.mood r) (fun p => a p r) (cap r)

namespace Box

lemma retMap {f C} (h : Good X.b.m f C) : Jet X.b (fun p => s.ret (f p)) (duration * C) C :=
  ⟨X.ret.map h, by simp only [X.dt_ret]; exact h⟩

lemma retMapL {f C} (h : Good X.l.m f C) :
    Jet X.l (fun p => s.retL (f p)) (duration * C) C :=
  ⟨X.retL.map h, by simp only [X.dt_retL]; exact h⟩

lemma low_base {h} (hh : Jet X.b h thin low) : LowGraph s.base X.b h :=
  ⟨hh, (hh.map X.dx).mono (by tfast) (by tfast), (hh.map X.da).mono (by tfast) (by tfast)⟩

lemma low_add {h f} (hh : LowGraph s.layer X.l h) (hf : Good X.l.m f low) :
    LowGraph s.layer X.l (fun p => h p + s.retL (f p)) := by
  have g := X.retMapL hf
  exact ⟨(hh.size.add g).mono (by tfast) (by tfast), by
    simp only [map_add]
    exact (hh.dx.add (g.map X.dxL)).mono (by tfast) (by tfast), by
    simp only [map_add]
    exact (hh.da.add (g.map X.daL)).mono (by tfast) (by tfast)⟩

include X in
lemma thin_add {m d} (hm : Thin s m) (hd : ‖d‖ ≤ thin) : Thin s (m + d) := by
  have step f := (norm_mul_le d f).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg f))
  constructor
  · intro f; rw [add_mul, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hm.mount f) ((X.norm_mount _).trans (step f)))
  · intro f; rw [add_mul, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hm.total f) ((X.norm_total _).trans (step f)))

lemma ret_add {f g t} (ht : t ≤ large) (hf : Jet X.l f pocket t) (hg : Good X.l.m g t) :
    Jet X.l (fun p => f p + s.retL (g p)) pocket t :=
  (hf.add (X.retMapL hg)).mono
    (max_le le_rfl ((mul_le_mul_of_nonneg_left ht (show 0 ≤ duration by tfast)).trans
      (by tfast))) (max_le le_rfl le_rfl)

end Box

variable {X} {a : Probe → State s}

def liftJump (s : Setup) (a : State s) :=
  s.jump (s.ret (a .j)) (s.ret (a .lx)) (s.ret (a .la))

lemma Box.Within.jump (h : X.Within a) (i) :
    Jet X.c (fun p => (liftJump s (a p) i).φ) (duration * jumpCap) jumpCap ∧
    TriJet X.c (fun p => (liftJump s (a p) i).v) (‖K‖ * (duration * jumpCap)) windCap :=
  X.jump (X.retMap (h .j)) (X.retMap (h .lx)) (X.retMap (h .la)) i

variable {z : Probe → Scene s}

lemma Safe.adjust (h : Safe X z)
    {inc : Probe → Air s.C} (hi : Trio X.c.m (fun p => (inc p).v) pocket)
    (ha : X.Within a) : Safe X (fun p => (z p).adjust (inc p) (a p)) where
  h := X.low_add h.h (ha .h)
  rims i := by
    apply X.low_base
    have hr := (h.rims i).size
    cases i with
    | inner => exact (hr.add (X.retMap (ha .hi))).mono (by tfast) (by tfast)
    | outer => exact (hr.add (X.retMap (ha .ho))).mono (by tfast) (by tfast)
  m := X.ret_add (by tfast) h.m (ha .m)
  narrow p hp := X.thin_add (h.narrow p hp)
    (((X.retMapL (ha .m)).val.norm hp p.2).trans (by tfast))
  b := ⟨X.ret_add (by tfast) h.b.r (ha .br), X.ret_add (by tfast) h.b.z (ha .bz),
    X.ret_add (by tfast) h.b.a (ha .ba)⟩
  wx := X.ret_add (by tfast) h.wx (ha .wx)
  wa := X.ret_add (by tfast) h.wa (ha .wa)
  wq := X.ret_add (by tfast) h.wq (ha .wq)
  k := X.ret_add le_rfl h.k (ha .k)
  weight := h.weight
  drift := h.drift
  wind i := ((h.wind i).add (ha.jump i).2).mono (by tfast) (by tfast)
  inc := hi

/-- Integrands like density, with small primitive estimates in
addition to a coarse value estimate. -/
structure Mass (X : Box s) (f : Probe → s.L) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  size : Good X.l.m f (pocket * c)
  mount : Good X.l.m (fun p => s.p.mount (f p)) (thin * c)
  total : Good X.b.m (fun p => s.p.total (f p)) (thin * c)

namespace Mass

variable {f : Probe → s.L} {c : ℝ}

private lemma tame (hf : Mass X f c) (D : s.L → s.L)
    (hD : D = s.p.dxL ∨ D = s.p.daL) (wD : Moves X.l X.l D raw) :
    Good X.l.m (fun p => D (s.p.mount (f p))) (mild * c) := by
  refine { wD.map hf.mount with norm := fun hz i => ?_ }
  refine (X.tame _ (hf.size.mem hz) i D hD).trans (max_le ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left (hf.mount.norm hz i) (show 0 ≤ ‖K‖ by tfast)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) hf.nonneg
  · have hn : 0 ≤ scalePowerNorm (-1) := by tfast
    refine (mul_le_mul_of_nonneg_left (hf.size.norm hz i) hn).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) hf.nonneg

lemma dx (hf : Mass X f c) : Good X.l.m (fun p => s.p.dxL (s.p.mount (f p))) (mild * c) :=
  hf.tame _ (.inl rfl) X.dxL

lemma da (hf : Mass X f c) : Good X.l.m (fun p => s.p.daL (s.p.mount (f p))) (mild * c) :=
  hf.tame _ (.inr rfl) X.daL

lemma add {g} (hf : Mass X f c) (hg : Mass X g c) : Mass X (fun p => f p + g p) c where
  nonneg := hf.nonneg
  size := (hf.size.add hg.size).mono (max_le le_rfl le_rfl)
  mount := by simpa only [map_add, max_self] using hf.mount.add hg.mount
  total := by simpa only [map_add, max_self] using hf.total.add hg.total

lemma of_thin {g} (hf : Good X.l.m f pocket)
    (ht : ∀ p : Probe, ‖p.1‖ < 1 → Thin s (f p))
    (hg : Good X.l.m g c) : Mass X (fun p => f p * g p) c where
  nonneg := hg.nonneg
  size := hf.mul hg
  mount :=
    { X.mount.map (hf.mul hg) with
      norm := fun {a} hz i =>
        ((ht (a, i) hz).mount _).trans (mul_le_mul_of_nonneg_left (hg.norm hz i) (by tfast)) }
  total :=
    { X.total.map (hf.mul hg) with
      norm := fun {a} hz i =>
        ((ht (a, i) hz).total _).trans (mul_le_mul_of_nonneg_left (hg.norm hz i) (by tfast)) }

end Mass

lemma Safe.mass (h : Safe X z) {f c} (hf : Good X.l.m f c) :
    Mass X (fun p => (z p).m * f p) c :=
  Mass.of_thin h.m.val h.narrow hf

lemma Safe.mass_dt (h : Safe X z) {f} (hf : Jet X.l f pocket high) :
    Mass X (fun p => s.p.dtL ((z p).m * f p)) high := by
  simp only [X.l.dt_mul]
  refine Mass.add ?_ (h.mass hf.dt)
  have h₁ := h.m.dt.mul hf.val
  exact ⟨by tfast, h₁.mono (by tfast), (X.mount.map h₁).mono (by tfast),
    (X.total.map h₁).mono (by tfast)⟩

lemma Mass.div {x a : Probe → s.L}
    (hx : Mass X x pocket) (ha : Mass X a pocket)
    (hxt : Mass X (fun p => s.p.dtL (x p)) high)
    (hat : Mass X (fun p => s.p.dtL (a p)) high) :
    Jet X.l (fun p => s.layer.div (s.p.mount (x p)) (s.p.mount (a p)))
      pocket (mild * high) := by
  have x₁ : Jet X.l (fun p => s.p.mount (x p)) (thin * pocket) (thin * high) :=
    ⟨hx.mount, by simp only [X.mount.comm]; exact hxt.mount⟩
  have x₂ : Jet X.l (fun p => s.p.dxL (s.p.mount (x p))) (mild * pocket) (mild * high) :=
    ⟨hx.dx, by simp only [X.dxL.comm, X.mount.comm]; exact hxt.dx⟩
  have a₂ : Jet X.l (fun p => s.p.daL (s.p.mount (a p))) (mild * pocket) (mild * high) :=
    ⟨ha.da, by simp only [X.daL.comm, X.mount.comm]; exact hat.da⟩
  exact ((x₂.add ((X.layer.ri.mul X.layer.ex).mul x₁)).add
    (X.layer.ri.mul a₂)).mono (by tfast) (by tfast)

end

/-!
## Impulse iteration estimates

This is the power count at the heart of the solve. It only uses bounds
for trial fields themselves (`Safe`), not any proximity to an exact
background or equation satisfied by the data. All estimates are run
with good pairs, to inherit the same estimates on families and obtain
a contraction, as well as early-time agreement with the baseline.
-/

namespace Safe

variable {s : Setup} {X : Box s} {z : Probe → Scene s} (H : Safe X z)
include H

lemma inv : Jet X.l (fun p => s.layer.inv (z p).h) 1 low :=
  X.layer.inv H.h.size

lemma u : Trio X.l.m (fun p => (z p).u) pocket := by
  have hi := H.inc.via (fun p => s.c.evalL s.p (z p).h)
    (fun h => X.evalL H.h.size.val h)
  exact (H.b.val.add hi).mono (max_le le_rfl le_rfl)

lemma vx : Good X.l.m (fun p => (z p).vx) pocket :=
  (H.inv.val.mul (X.layer.fx H.h H.u)).mono (by tfast)
lemma va : Good X.l.m (fun p => (z p).va) pocket :=
  (H.inv.val.mul (X.layer.fa H.h H.u)).mono (by tfast)
lemma spin : Good X.l.m (fun p => (z p).spin) pocket :=
  (X.layer.ri.val.mul H.va).mono (by tfast)

lemma full (i) : Trio X.c.m (fun p => ((z p).full i).v) pocket :=
  ((H.wind i).val.add H.inc).mono (by tfast)

lemma edge (i) : Trio X.b.m (fun p => (z p).edge i) pocket :=
  (H.full i).via (fun p => s.c.eval ((z p).height i)) (fun h => X.eval (H.rims i).size.val h)

lemma induced (i) : TriJet X.b (fun p => (z p).induced i) pocket windCap :=
  (H.wind i).via (fun p => s.c.eval ((z p).height i))
    (fun h => X.evalJet (H.rims i).size h)

lemma source : Good X.b.m (fun p => (z p).source) pocket :=
  X.base.flux (H.rims .inner) (H.edge .inner)

/- Cheap rates: mass, heights, thread. -/

lemma rateM : Good X.l.m (fun p => (z p).rateM) (scalePowerNorm 0.01) := by
  have x := H.m.val.mul H.vx
  have a := H.m.val.mul H.va
  have d := ((X.dxL.map x).add ((X.layer.ri.val.mul X.layer.ex.val).mul x)).add
    (X.layer.ri.val.mul (X.daL.map a))
  exact (d.neg.sub (X.dq.map (H.m.val.mul H.drift))).mono (by tfast)

lemma rateH : Good X.l.m (fun p => (z p).rateH) (scalePowerNorm 0.01) :=
  (H.inv.val.mul ((X.lift.map H.source).add (X.mount.map H.rateM))).mono (by tfast)

lemma rateHi : Good X.b.m (fun p => (z p).rateHi) (scalePowerNorm 0.01) :=
  ((X.base.inv (H.rims .inner).size).val.mul H.source).mono (by tfast)

lemma rateHo : Good X.b.m (fun p => (z p).rateHo) (scalePowerNorm 0.01) :=
  ((X.base.inv (H.rims .outer).size).val.mul (H.source.add (X.total.map H.rateM))).mono (by tfast)

lemma adv {f} (hf : Good X.l.m f pocket) :
    Good X.l.m (fun p => (z p).adv (f p)) (scalePowerNorm 0.01) :=
  (((H.vx.mul (X.dxL.map hf)).add (H.spin.mul (X.daL.map hf))).add
    (H.drift.mul (X.dq.map hf))).mono (by tfast)

lemma along {f c} (hf : Good X.l.m f c) :
    Good X.l.m (fun p => (z p).along (f p)) (pocket * (raw * c)) :=
  (((H.wx.val.mul (X.dxL.map hf)).add (H.wa.val.mul (X.daL.map hf))).add
    (H.wq.val.mul (X.dq.map hf))).mono (by simp)

lemma rateWx : Good X.l.m (fun p => (z p).rateWx) (scalePowerNorm 0.01) :=
  ((H.along H.vx).sub (H.adv H.wx.val)).mono (by tfast)
lemma rateWa : Good X.l.m (fun p => (z p).rateWa) (scalePowerNorm 0.01) :=
  ((H.along H.spin).sub (H.adv H.wa.val)).mono (by tfast)
lemma rateWq : Good X.l.m (fun p => (z p).rateWq) (scalePowerNorm 0.01) :=
  ((H.along H.drift).sub (H.adv H.wq.val)).mono (by tfast)

lemma along_h :
    Jet X.l (fun p => (z p).along (z p).h) (scalePowerNorm 0.01) (scalePowerNorm 0.03) :=
  (((H.wx.mul H.h.dx).add (H.wa.mul H.h.da)).add
    (H.wq.mul (H.h.size.map X.dq))).mono (by tfast) (by tfast)

lemma tangent : TriJet X.l (fun p => (z p).tangent) (scalePowerNorm 0.01) (scalePowerNorm 0.03) :=
  ⟨(X.layer.ri.mul ((H.wx.mul (X.layer.er H.h.one)).add
      (X.layer.nr.mul H.along_h))).mono (by tfast) (by tfast),
   (X.layer.ri.mul ((H.wx.mul (X.layer.ezAt H.h.one)).add
      (X.layer.nz.mul H.along_h))).mono (by tfast) (by tfast),
   ((X.layer.c H.h.one).mul H.wa).mono (by tfast) (by tfast)⟩

lemma kCoeff : Good X.l.m (fun p => (z p).kCoeff) (scalePowerNorm 0.05) :=
  ((H.k.val.mul H.k.val).mul H.tangent.square.dt).mono (by tfast)

lemma rateK : Good X.l.m (fun p => (z p).rateK) (scalePowerNorm 0.06) := by
  simp only [Scene.rateK, neg_smul]
  exact (H.k.val.mul H.kCoeff).half.neg.mono (by tfast)

lemma direction : Trio X.l.m (fun p => (z p).direction) (scalePowerNorm 0.02) :=
  (H.tangent.val.via (fun p => ((z p).k * ·)) (fun h => H.k.val.mul h)).mono (by tfast)

lemma force : Trio X.l.m (fun p => (z p).force) 1 :=
  ⟨(H.weight.mul ((H.along H.direction.r).sub (H.direction.a.mul H.wa.val))).mono (by tfast),
    (H.weight.mul (H.along H.direction.z)).mono (by tfast),
    (H.weight.mul ((H.along H.direction.a).add (H.direction.r.mul H.wa.val))).mono (by tfast)⟩

/- Pressure depends on potentially large acceleration, gained through
mount (even under horizontal differentiation). The inner pressure term
`slip` similarly benefits from thin height in vacuum. -/

lemma change : Trio X.l.m (fun p => (z p).change) (scalePowerNorm 0.02) :=
  (H.inc.via (fun p f => s.p.dtL (z p).h * s.c.evalL s.p (z p).h (s.c.dh f))
    (fun h => H.h.size.dt.mul (X.evalL H.h.size.val (X.dh.map h)))).mono (by tfast)

lemma lower : Trio X.l.m (fun p => (z p).lower) (scalePowerNorm 0.02) := by
  have t : Trio X.l.m (fun p =>
      ((z p).adv (z p).u.r - (z p).u.a * (z p).spin,
        (z p).adv (z p).u.z, (z p).adv (z p).u.a + (z p).u.r * (z p).spin))
      (scalePowerNorm 0.01) :=
    ⟨((H.adv H.u.r).sub (H.u.a.mul H.spin)).mono (by tfast),
      H.adv H.u.z, ((H.adv H.u.a).add (H.u.r.mul H.spin)).mono (by tfast)⟩
  exact ((H.change.add t).sub H.force).mono (by tfast)

lemma acc : Trio X.l.m (fun p => (z p).acc) high :=
  (H.b.dt.add H.lower).mono (by tfast)

lemma pMass : Mass X (fun p => (z p).pMass) high := by
  simp only [Scene.pMass, mul_assoc]
  exact H.mass ((H.inv.val.mul (X.layer.normal H.acc)).mono (by tfast))

lemma slip (i) : Good X.b.m (fun p => (z p).slip i) (thin * high) :=
  ((X.prim (H.rims i).size.val (X.sky.normal (H.wind i).dt)).neg.sub
    (H.edge i).square.half).mono (by tfast)

lemma pOut : Good X.b.m (fun p => (z p).pOut) (thin * high) :=
  ((H.slip .inner).sub H.pMass.total).mono (by tfast)

lemma rateJ : Good X.b.m (fun p => (z p).rateJ) (thin * high) :=
  ((H.slip .outer).sub H.pOut).mono (by tfast)

lemma P : Good X.l.m (fun p => (z p).P) (thin * high) :=
  ((X.lift.map (H.slip .inner)).sub H.pMass.mount).mono (by tfast)

lemma dxP : Good X.l.m (fun p => s.p.dxL (z p).P) (mild * high) := by
  simp only [Scene.P, map_sub, X.dx_lift]
  exact ((X.lift.map (X.dx.map (H.slip .inner))).sub H.pMass.dx).mono (by tfast)

lemma daP : Good X.l.m (fun p => s.p.daL (z p).P) (mild * high) := by
  simp only [Scene.P, map_sub, X.da_lift]
  exact ((X.lift.map (X.da.map (H.slip .inner))).sub H.pMass.da).mono (by tfast)

lemma lead : Trio X.b.m (fun p => (z p).lead) windCap :=
  ((H.wind .inner).dt.via (fun _ => s.c.tr) (fun h => X.tr.map h)).mono (by tfast)

lemma rateTan : Good X.l.m (fun p => (z p).rateTan) windCap :=
  ((((X.lift.map (X.base.tan H.lead)).sub H.dxP).sub (X.layer.slopeX H.h H.acc)).sub
    (X.layer.tan H.lower)).mono (by tfast)

lemma rateAng : Good X.l.m (fun p => (z p).rateAng) windCap :=
  ((((X.lift.map H.lead.a).sub (X.layer.ri.val.mul H.daP)).sub
    (X.layer.slopeA H.h H.acc)).sub H.lower.a).mono (by tfast)

/- Differentiated flux computations also gain: the largest time derivatives
pay through thin mass or height, while a derivative landing on height or
density remains at the cheaper scale. -/

lemma vxJet :
    Jet X.l (fun p => s.layer.vx (z p).h (z p).b) pocket high :=
  (H.inv.mul (X.layer.fxJet H.h.one H.b)).mono (by tfast) (by tfast)

lemma vaJet :
    Jet X.l (fun p => s.layer.va (z p).h (z p).b) pocket high :=
  (H.inv.mul (X.layer.faJet H.h.one H.b)).mono (by tfast) (by tfast)

lemma dtMx : Mass X (fun p => s.p.dtL (z p).mx) high := H.mass_dt H.vxJet
lemma dtMa : Mass X (fun p => s.p.dtL (z p).ma) high := H.mass_dt H.vaJet

lemma aim : Jet X.l (fun p => (z p).aim) pocket windCap := by
  have gi := H.induced .inner
  have ghi := gi.mono le_rfl (show windCap ≤ high by tfast)
  have edge := (X.base.perpJet gi).add (X.base.defect (H.rims .inner) ghi)
  have cell := Mass.div (H.mass H.vxJet.val) (H.mass H.vaJet.val) H.dtMx H.dtMa
  exact (((edge.map X.lift).sub cell).sub (X.layer.defect H.h H.b)).mono (by tfast) (by tfast)

lemma rateB : Trio X.l.m (fun p => (z p).rateB) windCap :=
  X.layer.resolve H.rateTan H.rateAng H.aim.dt

lemma cx (i) : Jet X.b (fun p => (z p).cx i) (thin * pocket) (thin * high) := by
  have e := X.sky.fxJet X.height ((H.wind i).mono le_rfl (by tfast))
  exact ⟨X.prim (H.rims i).size.val e.val, X.dtPrim (H.rims i).size e⟩

lemma ca (i) : Jet X.b (fun p => (z p).ca i) (thin * pocket) (thin * high) := by
  have e := X.sky.faJet X.height ((H.wind i).mono le_rfl (by tfast))
  exact ⟨X.prim (H.rims i).size.val e.val, X.dtPrim (H.rims i).size e⟩

lemma lx : Jet X.b (fun p => (z p).lx) (thin * pocket) (thin * high) := by
  have cell : Jet X.b (fun p => s.p.total (z p).mx) (thin * pocket) (thin * high) :=
    ⟨(H.mass H.vxJet.val).total, by simp only [X.total.comm]; exact H.dtMx.total⟩
  exact (((H.cx .outer).sub (H.cx .inner)).sub cell).mono (by tfast) (by tfast)

lemma la : Jet X.b (fun p => (z p).la) (thin * pocket) (thin * high) := by
  have cell : Jet X.b (fun p => s.p.total (z p).ma) (thin * pocket) (thin * high) :=
    ⟨(H.mass H.vaJet.val).total, by simp only [X.total.comm]; exact H.dtMa.total⟩
  exact (((H.ca .outer).sub (H.ca .inner)).sub cell).mono (by tfast) (by tfast)

/-- Simultaneous strict improvement. -/
theorem gains (r : Reg) :
    Good (X.mood r) (fun p => (z p).rates r) (‖gain‖ * cap r) := by
  cases r with
  | m => exact H.rateM.mono (by tfast)
  | h => exact H.rateH.mono (by tfast)
  | hi => exact H.rateHi.mono (by tfast)
  | ho => exact H.rateHo.mono (by tfast)
  | br => exact H.rateB.r.mono (by tfast)
  | bz => exact H.rateB.z.mono (by tfast)
  | ba => exact H.rateB.a.mono (by tfast)
  | wx => exact H.rateWx.mono (by tfast)
  | wa => exact H.rateWa.mono (by tfast)
  | wq => exact H.rateWq.mono (by tfast)
  | k => exact H.rateK.mono (by tfast)
  | j => exact H.rateJ.mono (by tfast)
  | lx => exact H.lx.dt.mono (by tfast)
  | la => exact H.la.dt.mono (by tfast)

end Safe

variable {A : Space} {t : A →L[𝓒] A} {w : Watch A t} {c d : ℝ}

lemma Jet.reparam {f} (h : Jet w f c d) {z} (hz : DiscEnd z) :
    Jet w (fun p => f (z p.1, p.2)) c d := ⟨h.val.reparam hz, h.dt.reparam hz⟩

lemma TriJet.reparam {f} (h : TriJet w f c d) {z} (hz : DiscEnd z) :
    TriJet w (fun p => f (z p.1, p.2)) c d := ⟨h.r.reparam hz, h.z.reparam hz, h.a.reparam hz⟩

lemma Trio.reparam {m : Mood A} {f} (h : Trio m f c) {z} (hz : DiscEnd z) :
    Trio m (fun p => f (z p.1, p.2)) c := ⟨h.r.reparam hz, h.z.reparam hz, h.a.reparam hz⟩

lemma LowGraph.reparam {s : Sheet A} {w f} (h : LowGraph s w f) {z} (hz : DiscEnd z) :
    LowGraph s w (fun p => f (z p.1, p.2)) := ⟨h.size.reparam hz, h.dx.reparam hz, h.da.reparam hz⟩

variable {s : Setup} {X : Box s}

lemma Safe.reparam {f} (h : Safe X f) {z} (hz : DiscEnd z) :
    Safe X (fun p => f (z p.1, p.2)) :=
  ⟨h.h.reparam hz, fun i => (h.rims i).reparam hz, h.m.reparam hz,
    fun p hp => h.narrow (z p.1, p.2) (hz.2 _ hp), h.b.reparam hz, h.wx.reparam hz, h.wa.reparam hz,

    h.wq.reparam hz, h.k.reparam hz, h.weight.reparam hz, h.drift.reparam hz,
    fun i => (h.wind i).reparam hz, h.inc.reparam hz⟩

/-- Canonical solution of the implicit increment equations. -/
def solve (z : Scene s) (inc : Air s.C) : State s :=
  boxLimit (update z inc)

/-- The resulting impulse scene. -/
def play (z : Scene s) (inc : Air s.C) :=
  z.adjust inc (solve z inc)

theorem Safe.solve_within {z : Probe → Scene s} {inc : Probe → Air s.C}
    (h : Safe X z) (hi : Trio X.c.m (fun p => (inc p).v) pocket) :
    X.Within (fun p => solve (z p) (inc p)) ∧
      ∀ p : Probe, ‖p.1‖ < 1 →
        update (z p) (inc p) (solve (z p) (inc p)) = solve (z p) (inc p) := by
  refine PairSolve.solve X.mood cap (fun i => by cases i <;> tfast)
    (show gain ≠ 0 by tfast) (by tfast) (fun p => update (z p) (inc p)) ?_
  intro w hw a ha r
  have g := h.reparam hw
  exact (((g.adjust (hi.reparam hw) ha).gains r).sub (g.gains r)).mono (max_le le_rfl le_rfl)

theorem Safe.scene {z : Probe → Scene s} {inc : Probe → Air s.C}
    (h : Safe X z) (hi : Trio X.c.m (fun p => (inc p).v) pocket) :
    Safe X (fun p => play (z p) (inc p)) :=
  h.adjust hi (h.solve_within hi).1

lemma solve_idle (z : Scene s) (h : ∀ i, s.jump 0 0 0 i = 0) : solve z z.inc = 0 :=
  boxLimit_zero (by unfold update; rw [z.adjust_zero h, sub_self])

lemma play_idle (z : Scene s) (h : ∀ i, s.jump 0 0 0 i = 0) : play z z.inc = z := by
  rw [play, solve_idle _ h, z.adjust_zero h]

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
