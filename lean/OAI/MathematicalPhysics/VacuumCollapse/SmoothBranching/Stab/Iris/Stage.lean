module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Peep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.Study
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open Stabilization

/-! # Reaching the hard layer -/

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab

open SmoothBranching.Ultra Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Calibrating the optics

A scene has three layers:

* the site metric with base take and macroscopic wave;
* a fitted slow exterior (lilt) and its variation;
* the hard station and its high-mode song.

Here we specify the estimates required of the last layer. All
global ambient derivative bounds may cost polynomial losses. We
require hard comparison only in values and only at allowed
observations (`Scene.admitted`, in the reference geometry). The
comparison is with the slow layer, not with the macroscopic one.
-/

@[expose] public section

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Next Stabilization.Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.EAlg Stabilization.Branching.EAlg

local notation "β" => pulse.sub
local notation "poly" => pulse.poly
local notation "a₀" => pulse.a
variable {θ : Turf}

open Bichar SmoothBranching.Frame Ultra.Frame

local notation "T" => ℝ × Phase

/-- Derivative reserve: beyond the two derivatives for ODE and
interpolation on optical variables we allow high-order cancellation
at the red line. -/
def depthOrder (θ : Turf) (k : ℕ) := k + θ.a + 6

def Tuned {n : ℕ} (r : Rates) (s : ℝ → Slot n) (v : TenField) : Prop :=
  ∀ t, deriv s t = Frame.field (Reduced.decode ∘ v) r t (s t)

structure Scene (θ : Turf) where
  B : Board θ
  g : Met
  l₀ : Lilt θ
  l : Hy (Lilt θ)
  s : Hy (ℝ → Slot θ.a)
  q : Hy TenField
  admitted : Hy Sp → Prop

namespace Scene
open scoped Ultra.Grow

variable (W : Scene θ)

local notation "u" => W.B.τ.u.uncurry
local notation "r" => W.B.τ.rates
local notation "pt" => point r W.B.frame
local notation "pm" => point r W.l.frame
local notation "ph" => point r W.s

/-- Hard bounds and comparison (after undoing calibration amplitudes). -/
structure Hard (k : ℕ) (c : ℝ) (m h : Hy TenField) : Prop where
  jet (y : Hy Sp) (ht : Early (y 0)) :
    JetAt poly (depthOrder θ k) (Real.exp (y 0*c)) h y
  compare (y : Hy Sp) (ht : Early (y 0)) (hy : W.admitted y) :
    ‖h (W.l.Y y) - m (W.l.Y y)‖ ≺[poly] Real.exp (y 0*c)

structure Calibrated (k : ℕ) : Prop extends Preview W.B W.l₀ W.l where
  slow : Iris.Slow W.B.τ.rates θ.a
  drop : 2 ≤ W.B.baseDrop
  metric : W.Hard k 0 W.l.g W.q
  frame (t : Hy ℝ) : JetAt poly (depthOrder θ k) 1 W.s t
  fast (t : Hy ℝ) : ‖W.s t - W.l.frame t‖ ≺[poly] 1
  tune_base : Tuned W.B.τ.rates W.B.frame W.l₀.under
  tune_mid : Ev (Tuned W.B.τ.rates W.l.frame W.l.under)
  tune_hi : Ev (Tuned W.B.τ.rates W.s W.q)

/-- Pattern of estimates for both the field and its variation. -/
structure Record (k : ℕ) (c : ℝ) (f m h : Hy TenField) : Prop extends W.Hard k c m h where
  soft {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {P : Hy (X → Sp)} {x : Hy X} {d : Hy ℝ}
      (hp : Peep W.B P x d) (ht : Early (P x 0)) (hd : Real.exp (P x 0*(r).κ) ≲ d) :
    Pair (Real.exp (P x 0*c)) (f ∘ P) (m ∘ W.l.Y ∘ P) x ∧
    Ev (ContDiffAt ℝ ∞ (m ∘ W.l.Y ∘ P) x)

/-- Finite test neighborhood. -/
def Seat (z : Sp) : Prop :=
  z ∈ W.B.E ∧ ∀ y : Hy Sp, Near (𝓝 z) y → W.admitted y

/-- We test either at finite times or in sector coordinates. -/
def Exposed (p : Hy T) : Prop :=
  (∃ z, Near (𝓝 z) p ∧ W.Seat (pt z)) ∨
  (Depth W.B p ∧ W.admitted (pt p))

/-- Other geometric input at a test: safety of the base geometry and
closeness at the red line. -/
structure Focus (p : Hy T) (C : Snapshot θ.a) : Prop where
  expose : W.Exposed p
  frame : Near (𝓝 C.s) (W.B.frame p.1)
  velocity : Near (𝓝 C.velocity) (deriv W.B.frame p.1)
  field : Near (𝓝 C.q) (u (pt p))
  agree : Ev (W.g =ᶠ[𝓝 (pt p)] Reduced.decode ∘ u)
  reg : Ev (Regular W.g (pt p))
  close (hd : Near atBot p.1) (y : Hy (V 3)) (hy : Near (𝓝 (C.s.X 0)) y) :
    Near (𝓝 C.q) (W.q (tx p.1 y))

variable {W} {k : ℕ} {c : ℝ} {f m h : Hy TenField} {p : Hy T}
local notation "K" => depthOrder θ k

private lemma Exposed.early (e : W.Exposed p) : Early p.1 :=
  e.elim (fun ⟨_, hp, _⟩ => .inl ⟨_, hp.fst⟩) (fun hd => .inr hd.1.past)

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma jet_deriv {b : Budget} {A : Hy ℝ} {g : Hy (ℝ → F)} {x : Hy ℝ} {n : ℕ}
    (j : JetAt b (n+1) A g x) : JetAt b n A (deriv g) x := by
  have c : ‖(1:ℝ)‖ ≲[b] 1 := by rw [norm_one]
  simpa only [one_mul] using! j.fderiv.clm_apply_const c

private lemma diff_ev {g h : Hy (ℝ → F)} {x : Hy ℝ}
    (g₁ : Ev (ContDiffAt ℝ 1 g x)) (h₁ : Ev (ContDiffAt ℝ 1 h x)) :
    Ev ((deriv g - deriv h) =ᶠ[𝓝 x] deriv (g-h)) := by
  filter_upwards [g₁, h₁] with _ g₁ h₁
  filter_upwards [g₁.eventually (by simp), h₁.eventually (by simp)] with y gy hy
  exact (deriv_sub (gy.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)).symm

private lemma tint_deriv {f g h : Hy (ℝ → F)} {n : ℕ}
    (hn : 1 ≤ n) (p : ∀ y : Hy ℝ, Tint (n+1) 1 f g h y) (x : Hy ℝ) :
    Tint n 1 (deriv f) (deriv g) (deriv h) x := by
  have m : Ev (ContDiffAt ℝ 1 g x) := ((p x).middle 1).cd
  refine ⟨⟨fun j => jet_deriv ((p x).lower _), ?_⟩, jet_deriv (p x).higher, ?_, ?_⟩
  · exact fun j => (jet_deriv ((p x).error _)).congr (diff_ev m ((p x).lower 1).cd)
  · have a₁ : 1 ≤ n+1 := by omega
    have j (y : Hy ℝ) : JetAt poly (n+1) 1 (h-g) y :=
      (p y).higher.sub (((p y).middle _).mono_budget pulse.sub_le)
    have b : jnorm 1 (h-g) x ≺[poly] 1 :=
      negl_jet (fun y _ => (j y).of_le (.of_forall (by omega))) (fun y _ => (p y).fast)
    have e := diff_ev ((p x).higher.of_le (.of_forall a₁)).cd m
    have j' : JetAt poly 1 (jnorm 1 (h-g) x) (h-g) x :=
      ⟨((j x).of_le (.of_forall a₁)).cd, .rfl⟩
    exact ((jet_deriv (n := 0) j').congr e).val.trans_strict b
  · exact (p x).smooth.mono fun q => q.derivWithin (by simp)

end

namespace Calibrated
open SmoothBranching.Extensions

variable (C : W.Calibrated k)
include C

private lemma frame_tint (t : Hy ℝ) : Tint K 1 W.B.frame W.l.frame W.s t where
  toPair := (C.pair_slots t).map (ContinuousLinearMap.fst ℝ _ _)
  higher := C.frame _
  fast := C.fast _
  smooth := C.proper.mono fun g => g.fit.frame_cd.contDiffAt

private lemma velocity_tint (t : Hy ℝ) :
    Tint (k + θ.a + 5) 1 (deriv W.B.frame) (deriv W.l.frame) (deriv W.s) t :=
  tint_deriv (by omega) C.frame_tint t

lemma point_cd : ContDiff ℝ ∞ pt := by
  rw [show pt = W.B.X ∘ seat r from funext (point_chart _ _)]
  exact C.axle.X_cd.comp (cd_seat _)

private lemma slot_tint (p : Hy T) :
    Tint K 1 (W.B.frame ∘ Prod.fst) (W.l.frame ∘ Prod.fst) (W.s ∘ Prod.fst) p :=
  (C.frame_tint p.1).pre (fun _ => (stepId ..).fst) (.of_forall contDiffAt_fst)

private lemma point_tint {z} (hp : Near (𝓝 z) p) : Tint K 1 pt pm ph p := by
  have i := (Tint.global (k := K) contDiff_id hp).prodMk (C.slot_tint p)
  have a := hp.prodMk (hp.fst.map_nhds C.axle.frame_cd.continuous.continuousAt)
  have cd : ContDiff ℝ ∞ (fun y : T × Slot θ.a =>
      tx y.1.1 (y.2.X ((r).dil y.1.1 * y.1.2.1))) := by
    apply contDiff_fst.fst.tx
    exact contDiff_iff_contDiffAt.mpr fun _ => Slot.cd_X contDiffAt_snd
      (((cd_dilation _).comp contDiff_fst.fst).mul contDiff_fst.snd.fst).contDiffAt
  exact i.comp a (fun _ hy => Tint.global cd hy)

private lemma deep_point (hp : Depth W.B p)
    {s} (hs : Near (𝓝 s) (W.B.frame p.1)) :
    Step poly K ph p ∧ ‖ph p - pm p‖ ≺[poly] 1 := by
  let x (q : T) := (r).dil q.1 * q.2.1
  obtain ⟨l, hl, _⟩ := hp.angle
  have xq (j : ℕ) : Quiet β j x p 0 :=
    (deep_lift C.slow.toValid hp.past hl).fst
  have xt : Tint K 1 x x x p :=
    .diag (fun j => (xq j).jet)
      (.of_forall ((cd_dilation _).comp contDiff_fst |>.mul contDiff_snd.fst).contDiffAt)
  have cd : ContDiff ℝ ∞ (fun y : Slot θ.a × V 3 => y.1.X y.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => Slot.cd_X contDiffAt_fst contDiffAt_snd
  have a := ((C.slot_tint p).prodMk xt).comp
    (hs.prodMk (xq 0).near) (fun _ hy => Tint.global cd hy)
  refine ⟨(stepId ..).fst.tx (Step.ofJet a.higher), ?_⟩
  simp only [point, ← tx_sub, sub_self]
  simp only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
  exact a.fast

private lemma field_record : W.Record k 0 u W.l.g W.q where
  toHard := C.metric
  soft hp _ _ := by
    simp only [mul_zero, Real.exp_zero]
    exact ⟨C.pair_field hp, C.field_cd hp⟩

end Calibrated

namespace Record

variable (R : W.Record k c f m h)
include R

private lemma price {t : Hy ℝ} (ht : Early t) (y : Hy Sp) (hy : Ev (y 0 = t)) :
    JetAt poly K (Real.exp (t*c)) h y := by
  have e : Early (y 0) := by
    rcases ht with ⟨_, ht⟩ | ht
    · exact Or.inl ⟨_, ht.congr (hy.mono Eq.symm)⟩
    · exact Or.inr (ht.congr (hy.mono Eq.symm))
  exact (R.jet y e).mono (Budget.SameOrder.of_ev_eq
    (hy.mono (congrArg (fun x => Real.exp (x*c))))).1

variable (C : W.Calibrated k)
include C

private lemma pull {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Hy (X → Sp)} {x : Hy X} {d : Hy ℝ}
    (hp : Peep W.B P x d) (ht : Early (P x 0))
    (hd : Real.exp (P x 0*(r).κ) ≲ d) (hy : W.admitted (P x)) :
    Tint K (Real.exp (P x 0*c)) (f ∘ P) (m ∘ W.l.Y ∘ P) (h ∘ W.l.Y ∘ P) x := by
  obtain ⟨j, s⟩ := R.soft hp ht hd
  refine ⟨j, ?_, R.compare _ ht hy, s⟩
  have step := (hp.walk β K).chain (C.stepY ..)
  exact Step.thenJet (step.jet.mono_budget pulse.sub_le)
    (R.price ht _ (C.proper.mono fun g => g.fit.Y_time _))

omit R C in
private lemma unit {t : Hy ℝ} {t₀ : ℝ} (ht : Near (𝓝 t₀) t) (c : ℝ) :
    Real.exp (t*c) ≐ 1 := by
  have e := (ht.mul (Near.const c)).map_nhds Real.continuous_exp.continuousAt
  refine ⟨.of_big (e.tendsto.isBigO_one _), ?_⟩
  by_contra hc
  exact (Real.exp_pos _).ne' (e.unique (near_zero_iff.mpr hc))

private lemma ambient {z : Sp} (s : W.Seat z) {y : Hy Sp} (hy : Near (𝓝 z) y) :
    Tint K 1 f m h y := by
  have q (x : Hy Sp) (hx : Near (𝓝 z) x) :
      Tint K 1 f (m ∘ W.l.Y) (h ∘ W.l.Y) x :=
    (R.pull C (Peep.away C.axle s.1 hx) (Or.inl ⟨_, hx.apply 0⟩)
      (unit (hx.apply 0) _).1 (s.2 x hx)).mono ((β).of_bound (unit (hx.apply 0) _).1)
  refine ((C.tintZ hy K).comp hy q).congr (.of_forall .rfl) ?_ ?_
  · exact C.proper.mono fun g => .of_forall fun x => congrArg m (g.fit.right x).symm
  · exact C.proper.mono fun g => .of_forall fun x => congrArg h (g.fit.right x).symm

private lemma view {D : Snapshot θ.a} (d : W.Focus p D) :
    Tint K (Real.exp (p.1*c)) (f ∘ pt) (m ∘ pm) (h ∘ ph) p := by
  rcases d.expose with ⟨z, hp, s⟩ | ⟨dp, ad⟩
  · exact ((C.point_tint hp).comp (hp.map_nhds C.point_cd.continuous.continuousAt)
      (fun _ => R.ambient C s)).mono ((β).of_bound (unit hp.fst _).2)
  · have ht := d.expose.early
    have align := dp.align C.axle C.slow.toValid (C.proper.mono (·.fit))
    have q : Tint K (Real.exp (p.1*c)) (f ∘ pt) (m ∘ pm) (h ∘ pm) p :=
      (R.pull C (dp.peep C.axle C.slow.toValid C.drop) ht .rfl ad).congr
        (.of_forall .rfl) (align.mono fun a => a.fun_comp m) (align.mono fun a => a.fun_comp h)
    obtain ⟨step, fast⟩ := C.deep_point dp d.frame
    refine q.change (step.thenJet (R.jet (ph p) ht)) ?_
    simp only [Function.comp_apply]
    refine (PB.lip (A := Real.exp (p.1*c)) ?_).trans_strict ?_
    · intro y hy
      refine (R.price ht y ?_).of_le (.of_forall (by unfold depthOrder; omega))
      filter_upwards [hy] with _ hy
      rw [segment_eq_image'] at hy
      obtain ⟨_, _, eq⟩ := hy
      rw [← eq]
      simp [point]
    · ugrow [fast, show Ev (0 < Real.exp (p.1*c)) from .of_forall (Real.exp_pos _)]

end Record

/-- Weight allowance for the mode (available near the desired pole). -/
def Bright (B : Board θ) (z : Hy ℂ) : Prop :=
  ∀ t : Hy ℝ, Early t → fare B.P z t ≲ Real.exp (t*B.τ.rates.κ)*Real.exp (t*(1/2))

lemma wave {z : Hy ℂ} (hz : Bright W.B z)
    {v₀ v : Hy (Lilt θ)} (C : W.Calibrated k) (vv : Variant W.B W.l₀ W.l z v₀ v)
    (hr : Ev (EqOn v₀.g f W.B.E))
    (hard : W.Hard k (1/2) ((a₀^4)⁻¹ • v.g) h) :
    W.Record k (1/2) f ((a₀^4)⁻¹ • v.g) h where
  toHard := hard
  soft hp ht hd := by
    refine ⟨(vv.pair_field C.toPreview hp hr).mono ((β).of_bound ?_), vv.field_cd C.toPreview hp⟩
    unfold Board.fee
    ugrow [hz _ ht, hd]

/-!
## Putting the optical comparison on stage

We conclude the tail hypotheses of `Study` for a calibrated scene.
All three layers satisfy the cancellation mechanism of `Clear`.
At the red line, compatibility with a common sample of the field
is needed even for the understudies; we obtain it using their full
ambient control.
-/

open Pigment Pigment.Tri Pigment.Tri.Layer

variable (W)

def base : Lens θ.a := ⟨W.g, u, W.B.frame⟩

def lenses : Triple (Lens θ.a) :=
  trio W.base
    ⟨Reduced.decode ∘ W.l.g, W.l.g, W.l.frame⟩
    ⟨Reduced.decode ∘ W.q, W.q, W.s⟩

namespace Calibrated

variable {W} {D : Snapshot θ.a}
variable (C : W.Calibrated k) (d : W.Focus p D)

include C d

private lemma view :
    Tint K 1 (u ∘ pt) (W.l.g ∘ pm) (W.q ∘ ph) p := by
  simpa only [mul_zero, Real.exp_zero] using C.field_record.view C d

omit C in
private lemma depth (hp : Near atBot p.1) : Depth W.B p :=
  d.expose.elim
    (fun ⟨_, hn, _⟩ => (not_tendsto_nhds_of_tendsto_atBot hp _ hn.fst).elim)
    (·.1)

private lemma peep (hp : Near atBot p.1) :
    Peep W.B pt p (Real.exp (p.1 * (r).κ)) :=
  (depth d hp).peep C.axle C.slow.toValid C.drop

private lemma near_base (hp : Near atBot p.1)
    {y : Hy (V 3)} (hy : Near (𝓝 (D.s.X 0)) y) :
    Near (𝓝 D.q) (W.l₀.under (tx p.1 y)) := by
  have hn : Near (𝓝 D.q) (W.l₀.under (pt p)) := by
    refine d.field.trans_dist (near_zero_iff.mpr ?_)
    simp only [dist_eq_norm]
    exact (Budget.bound_base.mp (C.residual_lo (C.peep d hp)).val).trans_strict
      (by ugrow [near_zero_iff.mp (vanish_exp hp C.slow.κ_pos)])
  obtain ⟨_, hl, _⟩ := (depth d hp).angle
  have small := (deep_lift (b := .base) (k := 0) C.slow.toValid hp hl).near.fst
  have xn : Near (𝓝 (D.s.X 0)) ((W.B.frame p.1).X ((r).dil p.1 * p.2.1)) :=
    (d.frame.prodMk small).map_nhds
      ((Slot.cd_X (k := ∞) contDiffAt_fst contDiffAt_snd).continuousAt)
  refine hn.trans_dist (near_zero_iff.mpr ?_)
  simp only [dist_eq_norm]
  refine (Budget.bound_base.mp (PB.lip (fun z _ => C.under_base z 1))).trans_strict ?_
  apply near_zero_iff.mp
  simpa only [one_mul, point, ← tx_sub, sub_self, norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
    using (xn.sub hy).norm

omit C d in
private lemma price_sq (t s : ℝ) :
    Real.exp (t * (2*s)) = Real.exp (t*s)^2 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma low (j : ℕ) : Clear β j r W.base p D where
  agreement := by
    filter_upwards [d.agree] with _ agree
    exact C.point_cd.continuous.continuousAt.eventually agree
  slot := ⟨(C.frame_tint _).lower _, d.frame⟩
  velocity := ⟨(C.velocity_tint _).lower _, d.velocity⟩
  fieldQ := ⟨(C.view d).lower _, d.field⟩
  under hp := by
    refine ⟨W.l₀.under, fun _ hy => ⟨(C.pair_under _).lower _, C.near_base d hp hy⟩,
      .of_forall C.tune_base, ?_⟩
    simp only [price_sq]
    exact ((C.residual_lo (C.peep d hp)).mono_budget (β).base_le) j

private lemma medium (j : ℕ) : Clear β j r (W.lenses mid) p D where
  agreement := .of_forall (.of_forall fun _ => rfl)
  slot := ⟨(C.frame_tint _).middle _, (C.frame_tint _).mid_near d.frame⟩
  velocity := ⟨(C.velocity_tint _).middle _, (C.velocity_tint _).mid_near d.velocity⟩
  fieldQ := ⟨(C.view d).middle _, (C.view d).mid_near d.field⟩
  under hp := by
    refine ⟨W.l.under, fun _ hy => ⟨(C.pair_under _).middle _,
      (C.pair_under _).mid_near (C.near_base d hp hy)⟩, C.tune_mid, ?_⟩
    simp only [price_sq]
    apply (C.residual_mid (C.peep d hp) j).congr
    exact ((depth d hp).align C.axle C.slow.toValid (C.proper.mono (·.fit))).mono
      fun e => e.fun_comp (W.l.g - W.l.under)

omit C d in
private lemma order_le : k + 2 ≤ K := by unfold depthOrder; omega

omit d in
private lemma jet_q (x : Hy Sp) (ht : Early (x 0)) : JetAt poly K 1 W.q x := by
  simpa only [mul_zero, Real.exp_zero] using C.metric.jet x ht

private lemma high : Clear poly (k+2) r (W.lenses hi) p D where
  agreement := .of_forall (.of_forall fun _ => rfl)
  slot := ⟨((C.frame_tint _).of_le (by unfold depthOrder; omega)).higher,
    (C.frame_tint _).hi_near d.frame⟩
  velocity := ⟨((C.velocity_tint _).of_le (by omega)).higher,
    (C.velocity_tint _).hi_near d.velocity⟩
  fieldQ := ⟨((C.view d).of_le order_le).higher, (C.view d).hi_near d.field⟩
  under hp := ⟨W.q, fun _ hy =>
    ⟨(C.jet_q _ d.expose.early).of_le (.of_forall (by unfold depthOrder; omega)),
      d.close hp _ hy⟩, C.tune_hi, JetAt.zero.congr (.of_forall
        (.of_forall fun _ => sub_self _))⟩

private theorem stack (R : W.Record k (1/2) f m h) :
    Stack pulse (k+2) r W.lenses (trio f m h) p D := by
  have w := (R.view C d).of_le order_le
  -- pair velocity, frame precomposed by time, and sampled field
  have slot := ((C.frame_tint p.1).of_le order_le).prodMk
    ((C.velocity_tint p.1).of_le (by omega))
  have scan := (slot.pre (fun j => (stepId β j p).fst)
    (.of_forall contDiffAt_fst)).prodMk ((C.view d).of_le order_le)
  exact ⟨fun j => ⟨C.low d j, w.lower j⟩, fun j => ⟨C.medium d j, w.middle j⟩,
    ⟨C.high d, w.higher⟩, (C.frame_tint _).smooth, (C.view d).smooth, w.smooth,
    scan.slow, w.error.val, scan.fast, w.fast⟩

omit C d in
private lemma safe {o : Lens θ.a} {x : T} (t : (o.sample r x).Safe)
    (reg : Regular o.g (point r o.s x)) : o.Safe r x := by
  refine ⟨reg, ?_⟩
  change (o.ray r x).2 ≠ 0
  rw [Lens.momentum]
  exact smul_ne_zero (Real.exp_pos _).ne' t.momentum_ne

private lemma base_safe (hp : Aimed p) : Ev (W.base.Safe r p) := by
  filter_upwards [(C.low d 0).safe hp C.slow, d.reg] with _ hs hr using safe hs hr

private lemma hi_safe (hp : Aimed p) : Ev ((W.lenses hi).Safe r p) := by
  have q : Quiet poly 2 W.q (ph p) D.q :=
    ⟨(C.jet_q (ph p) d.expose.early).of_le (.of_forall (by unfold depthOrder; omega)),
      (C.view d).hi_near d.field⟩
  filter_upwards [(C.high d).safe hp C.slow, q.jet.cd, q.sliced D.sliced]
    with _ hs hc hn using safe hs ⟨Reduced.decode_cd hc, hn⟩

omit d

theorem study [ComoveAPI] {z : Port.Sky} {l : Phase} (pos : 0 < k)
    (base : W.base.Mounted r) (high : Ev ((W.lenses hi).Mounted r))
    (label : Label W.g r W.B.frame z.t z.phase l)
    (focus : ∀ p : Hy T, Along W.base r z l p → ∃ D, W.Focus p D)
    (wave : W.Record k (1/2) f m h) :
    Study pulse k r W.base z l W.lenses (trio f m h) where
  pos := pos
  slow := C.slow
  mounted := base
  label := label
  fixed := .of_forall rfl
  hi_mounted := high
  base_safe hp :=
    (focus _ hp).elim fun _ d => C.base_safe d (hp.aim base label)
  hi_safe hp :=
    (focus _ hp).elim fun _ d => C.hi_safe d (hp.aim base label)
  stack hp := (focus _ hp).imp (fun _ d => C.stack d wave)

theorem ambient {z : Sp} (s : W.Seat z) :
    Halo pulse (gain pulse θ.a r) k (trio u W.l.g W.q) z := by
  apply fuse
  intro x hx
  have q := (C.field_record.ambient C s hx).of_le
    (show k + 1 ≤ K by unfold depthOrder; omega)
  exact ⟨q.lower, q.middle, q.higher, q.slow.trans (C.slow.gain_bound pulse), q.fast, q.smooth⟩

lemma offset (t : Hy ℝ) : ‖W.s t - W.B.frame t‖ ≲[β] a₀ := by
  refine Budget.Bound.norm_gap_trans ?_ (C.frame_tint t).slow
  ugrow [C.fast t, pulse.sub_le, pulse.a_poly]

end Calibrated
end Scene

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
