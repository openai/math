module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.GaugeGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrismAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds

/-!
# Metric rigidity

Rigidity for the almost-conformal Lie derivative equation with
low forcing in canonical gauge: Sense.4. Use vacuum dots up to
small error, then scalar witness readings. See `Forced.rigidity`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer

set_option autoImplicit false

open scoped Est VDom
open Fifth
open scoped EstAuto
open scoped Accelerate FastAdditive

/-! ## Prism tools -/

section Prism

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Epoch]

/-- Interpolation on the prism. -/
lemma sharpen [PrismWindow] {f : ℋ (X 4 → F)} {b r : ℝ}
    (hf : ∀ x : ℋ (X 4), Prism x → K.Sym j r f x)
    (hv : ∀ x : ℋ (X 4), Prism x → K.Bd b (f x))
    {x : ℋ (X 4)} (hx : Prism x) :
    K.Sym j b f x := by
  refine K.renew_ball (a := r) fun y hy => ?_
  have hp : Prism y := ((Prism.of_bd hy).add hx).congr (Ev.all (sub_add_cancel ..))
  exact ⟨hf y hp, hv y hp⟩

/-- Prism bound for a primitive. -/
lemma steady [PrismWindow] {f : ℋ (X 4 → F)} {b : ℝ}
    (hf : ∀ x : ℋ (X 4), Prism x → Ev (DifferentiableAt ℝ f x))
    (hv : ∀ x : ℋ (X 4), Prism x → ∀ i, K.Bd b (pd i f x))
    {x : ℋ (X 4)} (hx : Prism x) :
    K.Bd b (f x - f 0) := by
  have h : K.g.Dom (f x - f 0) (K.val ^ b * ‖x - 0‖) := by
    apply Gauge.dom_segment
    intro y hy
    have hp : Prism y := by
      intro i
      apply (hx i).mono_left
      evt [hy]
      have hi : y i ∈ segment ℝ 0 (x i) := Pi.segment_subset 0 x hy i (Set.mem_univ _)
      simpa only [sub_zero] using norm_sub_le_of_mem_segment hi
    exact ⟨hf y hp, fun i => (hv y hp i).dom⟩
  have hl : 0 < l := Epoch.tiny_pos _
  vdom [h, hx.bd, hl]

end Prism

/-! ## Rough symbol bounds for geometry -/

section Symbols
variable {u v d : ℝ} {x : ℋ (X 4)} {g h : ℋ (X 4 → Mat 4)}

lemma lie_sym {V : ℋ (X 4 → X 4)} (hv : K.Sym d u V x) (hg : K.Sym d v g x) :
    K.Sym d (u+v+d) (lie V g) x := by
  unfold lie
  est

private lemma christ_sym (hg : K.Sym d 0 g x) (hi : K.Sym d 0 (fun y => (g y).inv) x) :
    K.Sym d d (christ g) x := by
  unfold christ
  est

private lemma ric_sym (hg : K.Sym d 0 g x) (hi : K.Sym d 0 (fun y => (g y).inv) x) :
    K.Sym d (2*d) (ric g) x := by
  have hc := christ_sym hg hi
  unfold ric curvature
  est

attribute [local est] Gauge.Sym.mm Gauge.Sym.mv

private lemma dRic_sym (hg : K.Sym d 0 g x) (hi : K.Sym d 0 (fun y => (g y).inv) x)
    (hh : K.Sym d u h x) :
    K.Sym d (u+2*d) (dRic g h) x := by
  have hc := christ_sym hg hi
  have hd : K.Sym d (u+d) (dChrist g h) x := by
    unfold dChrist Mat.dInv
    est
  unfold dRic dCurvature
  est

private lemma grad_sym {f : ℋ (X 4 → ℝ)}
    (hi : K.Sym d 0 (fun y => (g y).inv) x) (hf : K.Sym d u f x) :
    K.Sym d (u+d) (gradVec g f) x := by
  unfold gradVec gradCov
  est

end Symbols

/-! ## Exact identities at a point -/

private def residual (g h : X 4 → Mat 4) (a : ℝ) (V : X 4 → X 4) (f : X 4 → ℝ) :=
  lie V g - a • witCanonical g h 0 - (fun y => f y • g y)

section Exact

variable {g h k : X 4 → Mat 4} {x : X 4} {V : X 4 → X 4}
variable (hg : MetricAt 11 g x) (hw : (witMat g x).det ≠ 0)

include hg

private lemma gAdd (hh : CAt 10 h x) (hk : CAt 10 k x) :
    witGauge g (h+k) x = witGauge g h x + witGauge g k x := by
  unfold witGauge
  rw [linWit_add _ (hg.reg.lower (by decide)) hg.det hh hk, Mat.mv_add, neg_add]

private lemma gSmul (c : ℝ) (hh : CAt 10 h x) :
    witGauge g (c • h) x = c • witGauge g h x := by
  unfold witGauge
  rw [linWit_smul _ (hg.reg.lower (by decide)) hg.det hh, Mat.mv_smul, smul_neg]

include hw

private lemma gLie (hv : CAt 12 V x) :
    witGauge g (lie V g) x = -X.cons 0 (V x) := by
  have h := witMat_mv_cons g x 0 (V x)
  rw [zero_smul, zero_add] at h
  rw [witGauge, linWit_lie _ hg hv, ← h, ← Mat.mm_mv, Mat.inv_mm_self hw, Mat.one_mv]

omit hg in
private lemma gSelf : witGauge g g x = -X.cons 1 0 := by
  have h := witMat_mv_cons g x 1 0
  rw [one_smul, Mat.mv_zero, add_zero] at h
  rw [witGauge, linWit_self, ← h, ← Mat.mm_mv, Mat.inv_mm_self hw, Mat.one_mv]

variable (hh : CAt 10 h x) (hz : CAt 12 (witChart g h) x)
include hh hz

omit hw in
/-- Read the residual by an operator linear on sufficiently regular variations. -/
private lemma apply_residual {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : (X 4 → Mat 4) → E)
    (add : ∀ {h k}, CAt 10 h x → CAt 10 k x → L (h+k) = L h + L k)
    (smul : ∀ {h} (c : ℝ), CAt 10 h x → L (c • h) = c • L h)
    (a : ℝ) {f : X 4 → ℝ} (hv : CAt 12 V x) (hf : CAt 10 f x) :
    L (residual g h a V f) = L (lie V g)
      - a • (L h + L (lie (witChart g h) g) + witScale g h 0 • L g)
      - L (fun y => f y • g y) := by
  have sub {h k} (hh : CAt 10 h x) (hk : CAt 10 k x) : L (h-k) = L h - L k := by
    have hz : CAt 10 (h-k) x := hh.sub hk
    rw [eq_sub_iff_add_eq, ← add hz hk, sub_add_cancel]
  have g₁₀ : CAt 10 g x := hg.reg.lower (by decide)
  have l : CAt 10 (lie (witChart g h) g) x :=
    lie_reg (hz.lower (by decide)) hg.reg
  have s (r : ℝ) : CAt 10 (r • g) x := g₁₀.const_smul r
  have t : CAt 10 (h + lie (witChart g h) g) x := hh.add l
  have p : CAt 10 (witCanonical g h 0) x := t.add (s _)
  have u : CAt 10 (a • witCanonical g h 0) x := p.const_smul a
  have v : CAt 10 (lie V g) x := lie_reg (hv.lower (by decide)) hg.reg
  have q : CAt 10 (lie V g - a • witCanonical g h 0) x := v.sub u
  have r : CAt 10 (fun y => f y • g y) x := hf.smul g₁₀
  rw [residual, sub q r, sub v u, smul a p, witCanonical,
    add t (s _), add hh l, smul _ g₁₀]

/-- For a constant conformal factor, gauge applied to the residual reads
off both the vector and (at the center) the constant. -/
private lemma readError (hv : CAt 12 V x) (a c : ℝ) :
    let k := residual g h a V (fun _ => c)
    witChart g k x = -V x ∧ (x = 0 → witScale g k x = c) := by
  have s : witGauge g (fun y => c • g y) x = c • witGauge g g x :=
    gSmul hg c (hg.reg.lower (by decide))
  simp only [witChart, witScale]
  rw [apply_residual hg hh hz (witGauge g · x) (gAdd hg) (gSmul hg) a hv (CAt.const _),
    s, gLie hg hw hv, gLie hg hw hz, gSelf hw]
  constructor
  · funext i
    simp [witChart, X.tail]
  · rintro rfl
    simp [witScale]

omit hw in
/-- Linearized Ricci applied to the metric equation. -/
private lemma conformalError {f : X 4 → ℝ} (hv : CAt 12 V x) (hf : CAt 10 f x) (a : ℝ) :
    dRic g (fun y => f y • g y) x =
      lie V (ric g) x - a • (dRic g h x + lie (witChart g h) (ric g) x) -
      dRic g (residual g h a V f) x := by
  have g₂ : MetricAt 2 g x := hg.lower (by decide)
  have g₃ : MetricAt 3 g x := hg.lower (by decide)
  rw [apply_residual hg hh hz (dRic g · x)
      (fun hi hj => dRic_add g₂ (hi.lower (by decide)) (hj.lower (by decide)))
      (fun _ _ => congrFun (dRic_smul ..) x) a hv hf,
    dRic_self g₂, dRic_lie g₃ (hv.lower (by decide)), dRic_lie g₃ (hz.lower (by decide)),
    smul_zero, add_zero, sub_sub_cancel]

omit hw hh hz in
private lemma lie_conf {f : X 4 → ℝ} (hf : CAt 2 f x) :
    let R := dRic g (fun y => f y • g y) x
    lie (gradVec g f) g x = (-2 : ℝ) • R + ((g x).trace R / 3) • g x := by
  dsimp
  rw [lie_gradVec (hg.lower (by decide)) hf, dRic_conformal (hg.lower (by decide)) hf,
    Mat.trace_sub, Mat.trace_neg, Mat.trace_smul, Mat.trace_smul,
    hg.isMetric.trace_self]
  unfold box
  module

end Exact

/-! ## The quantitative rigidity argument -/

variable [Epoch]

/-- An infinitesimal almost conformal equation on the test prism.
We work with the physical metric `g` and its *raw* physical variation
`h`. The forcing metric is canonical and multiplied by `a`. -/
structure Forced (e : ℝ) (g h : ℋ (X 4 → Mat 4))
    (a : ℋ ℝ) (V : ℋ (X 4 → X 4)) (f : ℋ (X 4 → ℝ)) : Prop where
  floor : -1 ≤ e
  mag : K.Bd 10 a
  metric {x : ℋ (X 4)} (hx : Prism x) : Ev (MetricAt 11 g x)
  gauge {x : ℋ (X 4)} (hx : Prism x) : GaugeGood K j g x
  gi {x : ℋ (X 4)} (hx : Prism x) : K.Sym j 0 (fun y => (g y).inv) x
  vh {x : ℋ (X 4)} (hx : Prism x) : K.Sym j 10 h x
  canon {x : ℋ (X 4)} (hx : Prism x) : K.Sym j 10 (witCanonical g h 0) x
  vac {x : ℋ (X 4)} (hx : Prism x) :
    K.Bd (-1000) (ric g x) ∧ K.Bd (-1000) (dRic g h x)
  vec {x : ℋ (X 4)} (hx : Prism x) : K.Sym j 100 V x
  factor {x : ℋ (X 4)} (hx : Prism x) : K.Sym j 200 f x
  eqn {x : ℋ (X 4)} (hx : Prism x) :
    K.Bd e (lie V g x - a • witCanonical g h 0 x - f x • g x)

namespace Forced
open scoped Price

variable {e : ℝ} {g h : ℋ (X 4 → Mat 4)}
  {a : ℋ ℝ} {V : ℋ (X 4 → X 4)} {f : ℋ (X 4 → ℝ)} {x : ℋ (X 4)}
  (H : Forced e g h a V f)
include H

private lemma met (hx : Prism x) : K.Sym j 0 g x :=
  (H.gauge hx).jet.apply ⟨[], by simp⟩

private lemma det (hx : Prism x) : Ev ((witMat g x).det ≠ 0) := by
  evt [H.metric hx, (H.gauge hx).safe.mem] with hg hm
  exact (tape_mem_witOpen hg.reg hg.det).mp hm

private lemma grad (hx : Prism x) : K.Sym j (200+j) (gradVec g f) x :=
  grad_sym (H.gi hx) (H.factor hx)

omit H in
private lemma jp : 0 ≤ j := (Epoch.tiny_pos _).le

private lemma shift (hx : Prism x) : K.Sym j (10+10*j) (witChart g h) x :=
  (H.gauge hx).chart jp (H.vh hx)

variable [PrismWindow] [lad : Ladder]
include lad

omit [PrismWindow] in
private lemma remainder {F : ℋ (X 4 → ℝ)} (hx : Prism x) (hF : K.Sym j 200 F x) :
    K.Sym j 300 (residual g h a V F) x := by
  have hg := H.met hx
  have l := lie_sym (H.vec hx) hg
  have p := (Gauge.Sym.kconst H.mag).ksmul (H.canon hx)
  have s := hF.ksmul hg
  exact ((l.kmono (by price only)).sub (p.kmono (by price only))).sub (s.kmono (by price only))

/-- Linearized Ricci of conformal error is small. Use the vacuum equations
and linearization up to much smaller error. -/
private lemma conf (hx : Prism x) :
    K.Bd (e+2*j) (dRic g (fun y => f y • g y) x) := by
  have hk : K.Sym j e (residual g h a V f) x :=
    sharpen (fun _ hy => H.remainder hy (H.factor hy)) (fun _ => H.eqn) hx
  have hr : K.Sym j (-1000) (ric g) x :=
    sharpen (fun _ hy => ric_sym (H.met hy) (H.gi hy)) (fun _ hy => (H.vac hy).1) hx
  have l := (lie_sym (H.vec hx) hr).kval
  have m := (lie_sym (H.shift hx) hr).kval
  have vac := H.mag.smul ((H.vac hx).2.add_max m)
  have err := (dRic_sym (H.met hx) (H.gi hx) hk).kval
  refine (((l.sub_max vac).mono (by price only [H.floor])).sub err).congr ?_
  evt [H.metric hx, (H.vh hx).uc 10 le_top, (H.shift hx).uc 12 le_top,
    (H.vec hx).uc 12 le_top, (H.factor hx).uc 10 le_top] with hg hh hz hv hf
  exact (conformalError hg hh hz hv hf a).symm

/-- Thus gradient almost Killing: use the trace to get small Hessian. -/
private lemma grad_lie (hx : Prism x) :
    K.Sym j (e+2*j) (lie (gradVec g f) g) x := by
  refine sharpen (fun _ hy => lie_sym (H.grad hy) (H.met hy)) ?_ hx
  intro y hy
  let R : ℋ (Mat 4) := dRic g (fun y => f y • g y) y
  have hR : K.Bd (e+2*j) R := H.conf hy
  have hi := (H.gi hy).kval
  have hg := (H.met hy).kval
  apply Scale.Bd.congr (x := (-2 : ℝ) • R + ((g y).trace R / 3) • g y)
  · unfold Mat.trace
    est
  · evt [H.metric hy, (H.factor hy).uc 2 le_top] with hg hf
    exact (lie_conf hg hf).symm

/-- Thus gradient small by gauge readings. -/
private lemma grad_bd (hx : Prism x) :
    K.Bd (e+12*j) (gradVec g f x) := by
  refine (((H.gauge hx).chart jp (H.grad_lie hx)).kval.neg.mono (by price only)).congr ?_
  evt [H.metric hx, H.det hx, (H.grad hx).uc 12 le_top] with hg hw hv
  funext i
  simp [witChart, gLie hg hw hv]

private lemma constant (hx : Prism x) :
    K.Bd (e+12*j) (f x - f 0) := by
  refine steady (fun _ hy => (H.factor hy).uc.diff le_top) ?_ hx
  intro y hy i
  have h := (H.met hy).kval.mv (H.grad_bd hy)
  refine ((h.coord i).mono (by simp)).congr ?_
  evt [H.metric hy] with hg
  rw [gradVec, ← Mat.mm_mv, Mat.mm_inv hg.det, Mat.one_mv]
  rfl

/-- Freeze the conformal factor; then read. -/
private lemma read (hx : Prism x) :
    K.Bd (e+22*j) (V x) ∧ ((∀ [Cur], x = 0) → K.Bd (e+22*j) (f 0)) := by
  let k : ℋ (X 4 → Mat 4) := residual g h a V (fun _ => f 0)
  have hk : K.Sym j (e+12*j) k x := by
    refine sharpen
      (fun _ hy => H.remainder hy (.kconst (H.factor Prism.zero).kval)) ?_ hx
    intro y hy
    have t := (H.constant hy).smul (H.met hy).kval
    refine (((H.eqn hy).add_max t).mono (by price only)).congr (Ev.all ?_)
    intro
    rw [sub_smul]
    exact sub_add_sub_cancel ..
  have hh : Ev (witChart g k x = -V x ∧ (x = 0 → witScale g k x = f 0)) := by
    evt [H.metric hx, H.det hx, (H.vh hx).uc 10 le_top, (H.shift hx).uc 12 le_top,
      (H.vec hx).uc 12 le_top] with hg hw hh hz hv
    exact readError hg hw hh hz hv a _
  constructor
  · refine (((H.gauge hx).chart jp hk).kval.neg.mono (by price only)).congr ?_
    evt [hh]; rw [hh.1, neg_neg]
  · intro h
    refine (((H.gauge hx).scale jp hk).mono (by price only)).congr ?_
    evt [hh]; exact hh.2 h

/-- Rigidity: both the vector and the (scaled) canonical variation are
as small as the equation error, paying for finitely many derivatives. -/
lemma rigidity (hx : Prism x) :
    K.Bd (e+23*j) (V x) ∧ K.Bd (e+23*j) (a • witCanonical g h 0 x) := by
  have hv := sharpen (fun _ => H.vec) (fun _ hy => (H.read hy).1) hx
  have hf : K.Bd (e+22*j) (f x) := by
    vdom [H.constant hx, (H.read Prism.zero).2 rfl, jp]
  refine ⟨hv.kval.mono (by price only), ?_⟩
  vdom [(lie_sym hv (H.met hx)).kval, hf.smul (H.met hx).kval, H.eqn hx, jp]

end Forced

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Infer
