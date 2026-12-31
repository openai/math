module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedRadio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSavings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Realign
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.SecondRawRecovery
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

/-!
# Interference at the source

(V H4, M6.3.) Last ingredient for Broadcast. We've reached the limit model of
`Radio`. Its data propagate under a triangular system (wave, then slots driven by
its jets). Rule out an `Oracle`: an invariant dual voice supported at the source,
with a seam twist z outside or on the unit circle.

We play back smooth **clips**, pairs u = (wave, slot signal). Their instantaneous
data (wave, time derivative; slots) can be captured up to equality of germs by honest
smooth torus data (so they have a well-defined oracle reading). We'll construct a clip
across a full period, satisfying the system up to flat wave error, whose initial and
final readings don't match.

* `Master.realize`: To plant an arbitrary seam defect, edit together a zero-data solve
  with an exact solution carrying the desired terminal data. Thus the editing errors,
  wave and slot, are time-interior; extend with pure twist z, then steer to realize
  those errors in a twisted clip (modulo wave-flat). **Subtract** the twisted clip;
  this brings back accuracy for free evolution, and cancels out of the seam defect!
* `Oracle.same`: Across such an accurate clip, reading is constant. Infinitesimal
  Duhamel variant: at any s in the period compare to an exact solution with data
  capturing those at s. Its reading is constant by invariance. The discrepancy in
  readings after a short time d is little-oh of d. Indeed the slot discrepancy is
  little-oh; wave discrepancy is spacetime-flat at the source point at s. Capture
  the discrepancy at s+d after cropping the wave data to a box of radius order
  `|d|`. Even after dividing by d this capture is small in the relevant Sobolev norm.
  Thus by continuity of the oracle, the reading on our clip has derivative zero at s.
* Now take seam defect with nonzero reading. Contradiction, by the oracle twist law
  (`Oracle.refute`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Topology
open scoped ContDiff
open Aug ER Cyl
open Source (Config)

variable {c : Config} {q : Play c} {B : Eqn} {u w : Run c ℂ} {s t : ℝ} {x y : State c}

/-- An exact invariant time-dependent functional, jointly continuous
on the high Sobolev level. It suffices to give linearity and support (at the focus,
plus slots) within one period. We require a nonzero reading at t=0 on smooth data. -/
public structure Oracle (q : Play c) (B : Eqn) extends Master q B where
  z : ℂ
  exterior : 1 ≤ ‖z‖
  read : ℝ → State c → ℂ
  nonzero : ∃ x, Deep x ∧ read 0 x ≠ 0
  sub {x y : State c} : Hi x → Hi y → ∀ t ∈ Icc 0 q.L, read t (x - y) = read t x - read t y
  smul {x : State c} : Hi x → ∀ t ∈ Icc 0 q.L, ∀ (a : ℂ), read t (a • x) = a * read t x
  invariant {x : State c} : Hi x → ∀ s t, read t (track q B s t x) = read s x
  joint {x : ℋ (State c)} {y : State c} {s : ℋ ℝ} {t : ℝ} :
    Sharp x y → Cv s t → Cv (read s x) (read t y)
  twist {x : State c} : Hi x → z * read q.L x = read 0 x
  supported {x : State c} : Hi x → x.slots = 0 → data x =ᶠ[𝓝 focus] 0 →
    ∀ t ∈ Icc 0 q.L, read t x = 0

/-! ## Capturing instantaneous data -/

/-- Snapshot: x captures u at t. The wave data need only agree near the focus. -/
structure Capture (u : Run c ℂ) (t : ℝ) (x : State c) : Prop where
  high : Hi x
  slots : x.slots = u.slots t
  germ : data x =ᶠ[𝓝 focus] couple u.g t

/-- Advance the projection reel: pack spacetime fields as smooth data, after a fixed
smooth fold (periodic clamping to a box, the identity around our source line). -/
structure Fold (F : X 4 → X 4) : Prop where
  reg (y : X 4) : CAt ⊤ F y
  per (t : ℝ) : Torus.Per (Wave.slice F t)
  near (t : ℝ) : Wave.slice F t =ᶠ[𝓝 focus] X.cons t

lemma exists_fold : ∃ F, Fold F := by
  obtain ⟨F, h, hp, -, -, he⟩ := Mirror.exists_tuck focus (by norm_num) Real.two_le_pi
  refine ⟨F, fun _ => h.contDiffAt, hp, fun t => ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds focus (show 0 < 2 / 2 by norm_num)]
  intro y hy
  exact he _ (by rwa [X.tail_cons])

def stillFrame (F : X 4 → X 4) (U : X 4 → Pair) (t : ℝ) (a : Panel c) :=
  pack (U ∘ Wave.slice F t) a

namespace Fold
variable {F : X 4 → X 4} {U : X 4 → Pair} {a : Panel c}
  (h : Fold F) (hu : ∀ y, CAt ⊤ U y)
include h hu

lemma coated {n} : Coated n (U ∘ Wave.slice F t) :=
  ⟨fun y k => congrArg U (h.per t y k),
    fun _ => ((Wave.cAt_slice (h.reg _)).thenPost (hu _)).lower le_top⟩

lemma deep : Deep (stillFrame F U t a) := by
  intro r
  obtain ⟨n, hn⟩ := exists_nat_gt (max r 3)
  obtain ⟨hr, h₃⟩ := max_lt_iff.mp hn
  exact HScale.Has.lower ((h.coated hu).has (by exact_mod_cast h₃.le) _) hr.le

lemma germ : data (stillFrame F U t a) =ᶠ[𝓝 focus] Wave.slice U t := by
  rw [stillFrame, (h.coated hu).packed]
  exact (h.near t).mono fun _ => congrArg U

end Fold

/-- Smooth. No spatial periodicity required. -/
structure Clip (u : Run c ℂ) : Prop where
  wave (y : X 4) : CAt ⊤ u.g y
  slots (t : ℝ) : CAt ⊤ u.slots t

def strip (u : Run c ℂ) (y : X 4) : Pair :=
  (u.g y, pd 0 u.g y)

lemma Clip.reg (hu : Clip u) {k} {y : X 4} : CAt k u.g y := (hu.wave y).lower le_top

lemma Clip.strip_reg (hu : Clip u) (y : X 4) : CAt ⊤ (strip u) y :=
  (hu.wave y).prodMk ((hu.wave y).pd _ le_top)

/-- Capture by smooth torus data (pack after folding). -/
lemma Clip.capture (hu : Clip u) (t : ℝ) :
    ∃ x, Deep x ∧ Capture u t x := by
  obtain ⟨F, h⟩ := exists_fold
  have hx : Deep (stillFrame F (strip u) t (u.slots t)) := h.deep hu.strip_reg
  exact ⟨_, hx, hx.hi, rfl, h.germ hu.strip_reg⟩

lemma Clip.sub (hu : Clip u) (hw : Clip w) : Clip (u - w) :=
  ⟨fun _ => hu.reg.sub hw.reg, fun t => (hu.slots t).sub (hw.slots t)⟩

lemma Capture.sub (hx : Capture u t x) (hy : Capture w t y)
    (hu : Clip u) (hw : Clip w) : Capture (u - w) t (x - y) := by
  refine ⟨hx.high.sub hy.high, congrArg₂ (· - ·) hx.slots hy.slots, ?_⟩
  rw [data_sub hx.high hy.high]
  refine (hx.germ.sub hy.germ).trans (.of_forall fun y => ?_)
  exact Prod.ext rfl (pd_sub _ hu.reg.diff1 hw.reg.diff1).symm

/-! ## Defects and homogeneous scenes -/

def defect (B : Eqn) (u : Tensor ℂ) : Tensor ℂ :=
  fun y => (B y).lhs u y

def delay (q : Play c) (u : Run c ℂ) (t : ℝ) :=
  deriv u.slots t - drive q t u.g (u.slots t)

/-- Plays the system up to error e at t. Wave equation in jets; slot ODE exactly. -/
def Accurate (q : Play c) (B : Eqn) (u e : Run c ℂ) (t : ℝ) : Prop :=
  JEq (line t) ⊤ (defect B u.g) e.g ∧ delay q u t = e.slots t

lemma accurate_sub (hc : q.Charts ⊤) (hu : Clip u) (hw : Clip w)
    {e : Run c ℂ} (ha : Accurate q B u e t) (hb : Accurate q B w e t) :
    Accurate q B (u - w) 0 t := by
  constructor
  · have : defect B (u - w).g = defect B u.g - defect B w.g :=
      funext fun _ => (B _).lhs_sub hu.reg hw.reg
    rw [this]
    change JEq _ _ _ 0
    simpa using ha.1.sub hb.1
  · have : delay q (u - w) t = delay q u t - delay q w t := by
      dsimp only [delay, Run.g, Run.slots, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
      rw [deriv_sub ((hu.slots t).diff le_top) ((hw.slots t).diff le_top),
        drive_sub hc hu.reg hw.reg, sub_sub_sub_comm]
    rw [this, ha.2, hb.2, sub_self]
    rfl

/-- The exact clip for data x at s (under master model with smooth data). -/
def scene (q : Play c) (B : Eqn) (s : ℝ) (x : State c) : Run c ℂ :=
  (film B s x, ticks q B s x)

namespace Master
variable (h : Master q B) (hx : Deep x)
include h hx

lemma clip : Clip (scene q B s x) :=
  ⟨fun _ => (h.film_smooth hx).contDiffAt, fun _ => (h.ticks_smooth hx).contDiffAt⟩

lemma capture : Capture (scene q B s x) t (track q B s t x) :=
  ⟨h.finite.track_hi hx.hi, rfl, (h.finite.value hx.hi).eventuallyEq⟩

lemma opening : Capture (scene q B s x) s x := by
  have hc := h.capture (s := s) (t := s) hx
  rwa [h.finite.init hx.hi] at hc

lemma exact_wave : defect B (scene q B s x).g = 0 :=
  funext fun y => sub_eq_zero.mpr (h.finite.wave hx.hi y)

lemma exact_slots [c.Ready] : delay q (scene q B s x) t = 0 :=
  sub_eq_zero.mpr (h.finite.tick hx.hi _).deriv

lemma accurate [c.Ready] : Accurate q B (scene q B s x) 0 t :=
  ⟨by rw [h.exact_wave hx]; exact JEq.refl contDiffAt_const, h.exact_slots hx⟩

end Master

/-! ## Twist a time-interior defect -/
variable {L : ℝ} {z : ℂ}

def center (L : ℝ) := Icc (L / 3) (2 * L / 3)
def rim (L : ℝ) := Ioo (-L / 3) (4 * L / 3)

lemma rim_contains (hL : 0 < L) : Icc 0 L ⊆ rim L := by
  rintro _ ⟨_, _⟩; constructor <;> linarith

lemma center_unique (hL : 0 < L) {n m : ℤ} (hn : t - n • L ∈ rim L)
    (hm : t - m • L ∈ center L) : m = n := by
  apply le_antisymm <;>
    rw [← Int.lt_add_one_iff, ← zsmul_lt_zsmul_iff_left hL, add_smul, one_smul]
  · linarith only [hn.2, hm.1]
  · linarith only [hm.2, hn.1]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- If errors are supported in the central third (in the time coordinate τ),
repeat with twist. Shift vector v; applies both to spacetime and time errors. -/
lemma rerun (hL : 0 < L) (hz : z ≠ 0)
    (τ : E →L[ℝ] ℝ) (v : E) (hv : τ v = L)
    {f : E → F} (hf : ∀ x, CAt ⊤ f x) (hs : ∀ x, τ x ∉ center L → f x = 0) :
    ∃ g, Steer.SmoothTw v z g ∧ ∀ x, τ x ∈ Icc 0 L → f =ᶠ[𝓝 x] g := by
  let g x := ∑' n : ℤ, z ^ n • f (x - n • v)
  have place (x : E) : ∃ n : ℤ, τ x - n • L ∈ Icc 0 L := by
    obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hL (τ x) 0
    exact ⟨n, Ico_subset_Icc_self (by simpa using hn)⟩
  have germ {x : E} {n : ℤ} (hx : τ x - n • L ∈ Icc 0 L) :
      g =ᶠ[𝓝 x] fun y => z ^ n • f (y - n • v) := by
    have hc := (τ.continuous.continuousAt (x := x)).sub_const (n • L)
    filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds (rim_contains hL hx))] with y hy
    refine tsum_eq_single n fun m hm => ?_
    rw [hs, smul_zero]
    rw [map_sub, map_zsmul, hv]
    exact fun hz => hm (center_unique hL hy hz)
  refine ⟨g, ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := place x
    exact (contDiffAt_const.smul
      ((hf _).comp x (contDiffAt_id.sub contDiffAt_const))).congr_of_eventuallyEq (germ hn)
  · obtain ⟨n, hn⟩ := place x
    have ha : τ (x + v) - (n + 1) • L ∈ Icc 0 L := by
      rwa [map_add, hv, add_smul, one_smul, add_sub_add_right_eq_sub]
    rw [(germ ha).self_of_nhds, (germ hn).self_of_nhds]
    dsimp only
    rw [zpow_add₀ hz, zpow_one,
      mul_comm, mul_smul, add_smul, one_smul, add_sub_add_right_eq_sub]
  · simpa using (germ (x := x) (n := 0) (by simpa)).symm

end

structure Splice (u w : Run c ℂ) (t : ℝ) : Prop where
  wave {y : X 4} : y 0 = t → u.g =ᶠ[𝓝 y] w.g
  slots : u.slots =ᶠ[𝓝 t] w.slots

lemma Splice.delay_eq (he : Splice u w t) (hc : q.Charts ⊤) (hu : Clip u) :
    delay q u t = delay q w t := by
  unfold delay
  rw [he.slots.deriv_eq, he.slots.self_of_nhds, drive_congr hc (JEq.of_eq hu.reg (he.wave rfl))]

lemma Splice.capture (he : Splice u w t) (hw : Capture w t x) : Capture u t x :=
  ⟨hw.high, hw.slots.trans he.slots.self_of_nhds.symm, hw.germ.trans (.of_forall fun _ =>
    Prod.ext (he.wave rfl).self_of_nhds.symm (pds_congr [0] (he.wave rfl).symm))⟩

lemma join (hL : 0 < L) (hu : Clip u) (hw : Clip w) :
    ∃ v, Clip v ∧ (∀ t < L / 3, Splice v u t) ∧ ∀ t > 2 * L / 3, Splice v w t := by
  let p := SmoothStep.step (L / 3) (2 * L / 3)
  have hab : L / 3 < 2 * L / 3 := by linarith
  have hp : ContDiff ℝ ∞ p := SmoothStep.step_contDiff ..
  refine ⟨(fun y => u.g y - p (y 0) • (u.g y - w.g y),
    fun t => u.slots t - p t • (u.slots t - w.slots t)), ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact ⟨fun _ =>
      hu.reg.sub ((hp.comp (contDiff_apply ..)).contDiffAt.smul (hu.reg.sub hw.reg)),
      fun t => (hu.slots t).sub (hp.contDiffAt.smul ((hu.slots t).sub (hw.slots t)))⟩
  · have he : ∀ᶠ r in 𝓝 t, p r = 0 := (ge_mem_nhds ht).mono fun _ => SmoothStep.step_zero hab
    refine ⟨?_, he.mono fun _ e => by simp [Run.slots, e]⟩
    rintro y rfl
    exact ((continuous_apply 0).continuousAt.eventually he).mono fun _ e => by simp [Run.g, e]
  · have he : ∀ᶠ r in 𝓝 t, p r = 1 := (le_mem_nhds ht).mono fun _ => SmoothStep.step_one hab
    refine ⟨?_, he.mono fun _ e => by simp [Run.slots, e]⟩
    rintro y rfl
    exact ((continuous_apply 0).continuousAt.eventually he).mono fun _ e => by simp [Run.g, e]

namespace Master
variable (h : Master q B)
include h

lemma defect_reg (hu : Clip u) (y : X 4) : CAt ⊤ (defect B u.g) y :=
  ((hu.wave y).pds _ le_top).sub ((h.closed.reg _ trivial).acc hu.reg)

lemma delay_reg (hu : Clip u) (t : ℝ) : CAt ⊤ (delay q u) t :=
  ((hu.slots t).pd () le_top).sub
    ((h.motor_reg t).clm_apply ((read_reg h.toCharts hu.reg).prodMk (hu.slots t)))

variable [c.Ready]

/-- Edit together exact scenes. Thus the errors admit a twisted extension e. -/
lemma edit (hL : 0 < q.L) (hz : z ≠ 0) (hx : Deep x) (hy : Deep y) :
    ∃ u e, Clip u ∧ Capture u 0 x ∧ Capture u q.L y ∧
      Steer.Twisted q.L z e ∧ ∀ t ∈ Icc 0 q.L, Accurate q B u e t := by
  obtain ⟨u, hu, h₀, h₁⟩ := join hL (h.clip (s := 0) hx) (h.clip (s := q.L) hy)
  have hs t (ht : t ∉ center q.L) : ∃ s a, Deep a ∧ Splice u (scene q B s a) t := by
    rcases not_and_or.mp ht with h | h
    · exact ⟨_, _, hx, h₀ _ (not_le.mp h)⟩
    · exact ⟨_, _, hy, h₁ _ (not_le.mp h)⟩
  obtain ⟨r, htw, hr⟩ := rerun hL hz (.proj 0) (X.cons q.L 0) rfl (h.defect_reg hu) (by
    intro z hz
    obtain ⟨_, _, ha, he⟩ := hs (z 0) hz
    exact ((B z).lhs_congr (he.wave rfl)).trans (congrFun (h.exact_wave ha) z))
  obtain ⟨d, hts, hd⟩ := rerun hL hz (.id ℝ ℝ) q.L rfl (h.delay_reg hu) (by
    intro t ht
    obtain ⟨_, _, ha, he⟩ := hs t ht
    exact (he.delay_eq h.toCharts hu).trans (h.exact_slots ha))
  exact ⟨u, (r, d), hu,
    (h₀ 0 (by positivity)).capture (h.opening hx),
    (h₁ q.L (by linarith only [hL])).capture (h.opening hy),
    ⟨htw, hts⟩, fun t ht => ⟨JEq.of_eq (h.defect_reg hu _) (hr _ ht), (hd t ht).self_of_nhds⟩⟩

end Master

/-! ## Realizing seam defects via steering -/

open Steer

lemma Clip.of_twisted (hu : Twisted L z u) : Clip u :=
  ⟨fun _ => hu.metric.cd.contDiffAt, fun _ => hu.slots.cd.contDiffAt⟩

lemma Capture.shift (hx : Capture u 0 x) (hu : Twisted L z u) : Capture u L (z • x) := by
  refine ⟨hx.high.smul _, ?_, ?_⟩
  · change z • x.slots = _
    rw [hx.slots, ← hu.slots.shift, zero_add]
  · rw [data_smul hx.high]
    filter_upwards [hx.germ] with y hy
    rw [Pi.smul_apply, hy]
    unfold couple
    rw [show X.cons L y = X.cons 0 y + X.cons L 0 by simp [← X.cons_add]]
    refine Prod.ext (hu.metric.shift _).symm ?_
    symm
    refine (congrFun (pd_comp_add_right 0 u.g (X.cons L 0)).symm _).trans ?_
    rw [funext hu.metric.shift]
    exact pd_clm _ (z • ContinuousLinearMap.id ℝ _) (Clip.of_twisted hu).reg.diff1

namespace Master
variable [c.Ready] (h : Master q B) (hc : Calibrated q B)
include h hc

/-- Transfer ray steering into the aligned coordinates. Thus arbitrary twisted
errors can be reproduced (mod wave-flat) by a purely twisted clip u. -/
lemma steer (hz : 1 ≤ ‖z‖) {e : Run c ℂ} (he : Twisted q.L z e) :
    ∃ u, Twisted q.L z u ∧ ∀ t ∈ Icc 0 q.L, Accurate q B u e t := by
  obtain ⟨host, rule, g, model, agree⟩ := hc
  have he' : Twisted q.L z ((e.g ∘ q.psi, e.slots) : Run c ℂ) :=
    ⟨he.metric.comp (contDiff_iff_contDiffAt.mpr h.psi_reg) h.toCharts.psi_shift_one, he.slots⟩
  obtain ⟨w, hw, hg, hs⟩ := rule model hz he'
  let u : Run c ℂ := (w.g ∘ q.phi, w.slots)
  have hu : Twisted q.L z u :=
    ⟨hw.metric.comp (contDiff_iff_contDiffAt.mpr h.phi_reg) h.toCharts.phi_shift_one, hw.slots⟩
  refine ⟨u, hu, fun t ht => ⟨?_, ?_⟩⟩
  · have germ : defect B u.g ∘ q.psi =ᶠ[𝓝 (q.ray t)] wave q g w.g := by
      have hψ : Tendsto q.psi (𝓝 (q.ray t)) (𝓝 (line t)) := by
        rw [← through_psi h.toCharts]; exact (h.psi_reg _).continuousAt
      filter_upwards [hψ.eventually (agree t ht)] with y hy
      rw [Function.comp_apply, defect, hy]
      refine ((h.toCharts.lower le_top).align_acc _ (Clip.of_twisted hw).reg).trans ?_
      rw [h.phi_psi]
      rfl
    have hj : JEq (q.phi (line t)) ⊤ (defect B u.g ∘ q.psi) (e.g ∘ q.psi) :=
      ⟨(h.psi_reg _).thenPost (h.defect_reg (Clip.of_twisted hu) _),
        he'.metric.cd.contDiffAt, fun l _ => (pds_congr l germ).trans (hg l t)⟩
    simpa [Function.comp_def, h.psi_phi] using hj.pre (h.phi_reg _)
  · dsimp only [delay, u, Run.g, Run.slots]
    rw [(hs t).deriv, drive_wave h.toCharts host (Clip.of_twisted hw).reg, add_sub_cancel_left]

/-- An accurate clip with arbitrary prescribed seam defect y (end data minus
z times initial data). -/
theorem realize (hL : 0 < q.L) (hz : 1 ≤ ‖z‖) (hy : Deep y) :
    ∃ u x₀ x₁, Clip u ∧ (∀ t ∈ Icc 0 q.L, Accurate q B u 0 t) ∧
      Capture u 0 x₀ ∧ Capture u q.L x₁ ∧ x₁ - z • x₀ = y := by
  obtain ⟨u, e, hu, h₀, h₁, he, hu'⟩ := h.edit hL
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)) (HScale.fast_zero _) hy
  obtain ⟨w, tw, hw'⟩ := h.steer hc hz he
  have hw := Clip.of_twisted tw
  obtain ⟨x, _, hx⟩ := hw.capture 0
  exact ⟨u - w, _, _, hu.sub hw,
    fun t ht => accurate_sub h.toCharts hu hw (hu' t ht) (hw' t ht),
    h₀.sub hx hu hw, h₁.sub (hx.shift tw) hu hw, by simp⟩

end Master

/-! ## Matching at a frame -/

/-- Formal recursion for the homogeneous system: matching to zero data gives
all spacetime jets of wave (and speed) zero here, hence slot derivative zero. -/
lemma Master.matched (h : Master q B) (hu : Clip u) (ha : Accurate q B u 0 s)
    (hz : Capture u s 0) :
    JEq (line s) ⊤ (strip u) 0 ∧ HasDerivAt u.slots 0 s := by
  have hd : pd 0 (0 : Tensor ℂ) = 0 := funext fun _ => pds_zero [0]
  have he : couple u.g s =ᶠ[𝓝 focus] 0 := by rw [← data_zero]; exact hz.germ.symm
  have agree (n : ℕ) (hn : 2 ≤ n) : ER.Frozen.Agree (line s) n u.g 0 := by
    refine ⟨hn, hu.reg, contDiffAt_const, ?_, ?_⟩
    · rw [line_tail]
      exact JEq.of_eq (Wave.cAt_slice hu.reg) (he.mono fun _ => congrArg Prod.fst)
    · rw [line_tail, hd]
      exact JEq.of_eq (Wave.cAt_slice ((hu.wave _).pd _ le_top))
        (he.mono fun _ => congrArg Prod.snd)
  have hj : JEq (line s) ⊤ u.g 0 := by
    refine ⟨hu.reg, contDiffAt_const, fun w _ => ?_⟩
    refine ((agree (w.length + 2) (by omega)).recover (ha.1.lower le_top)
      ((h.closed.reg _ trivial).lower le_top) (.of_forall fun y => ?_)).jets _ (by simp)
    simp [defect, Wave.Coeff.lhs]
  refine ⟨hj.prodMk (g' := 0) (hd ▸ hj.pd 0 le_top), ?_⟩
  have he : deriv u.slots s = 0 := by
    rw [sub_eq_zero.mp ha.2, ← hz.slots, drive_congr h.toCharts (hj.lower le_top)]
    exact drive_zero h.toCharts
  exact he ▸ ((hu.slots s).diff le_top).hasDerivAt

/-! ## Cropping flat data -/

open Gauge
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X 4 → E} {o : X 4}

def crop (o : X 4) (f : X 4 → E) (d : ℝ) (x : X 4) : E :=
  fog {o} |d| x • d⁻¹ • f x

lemma crop_reg (hf : ∀ x, CAt ⊤ f x) {d : ℝ} (hd : d ≠ 0) (x) : CAt ⊤ (crop o f d) x :=
  (fog_cAt (abs_pos.mpr hd) _ _).smul (contDiffAt_const.smul (hf x))

/-- If f is flat at o, crop to the scale |d| there, **and** multiply by d⁻¹.
As d → 0, even with this bad factor, all jets tend to zero. -/
lemma crop_cv {d : ℋ ℝ} (hd : Cv d 0) (hn : Ev (d ≠ 0))
    (hf : JEq o ⊤ f 0) (x : ℋ (X 4)) (y : X 4) (k : ℕ) :
    CvJet k (crop o f d) x 0 y := by
  have hr := hn.mono fun h => abs_pos.mpr h
  refine Sym.jet_vanish ?_ hd
  refine .of_tsupport fun hx => ?_
  have hnear : ordinary.Dom (x - o) d := by
    refine (Dom.of_le ?_).trans (Dom.refl.const_mul 2)
    evt [hr, hx]
    obtain ⟨_, rfl : _ = _, h⟩ :=
      near_of_mem_tsupport_fog hr (tsupport_smul_subset_left _ _ hx)
    simpa [abs_mul, dist_eq_norm] using h.le
  have hc : Cv x o := tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa using (hnear.cv_zero hd).norm)
  have h₀ : ordinary.Savings ⊤ f o 1 d :=
    .zero (.of_ev (.all hf.1)) fun w _ => .all ((hf.jets w le_top).trans (pds_zero w))
  -- Taylor gain to any order (here we need k+2). Pay k powers for the fog jets.
  have hsave := h₀.move hnear fun _ hs => (CvJet.fixed hf.1 (cv_segment cv_const hc hs)).sym
  have hb : ordinary.Sym k (fog {o} |d|) x 1 (d⁻¹ ^ k) := by
    refine (fog_sym _ hr _ _).decost le_top fun j hj => ?_
    apply Dom.of_le
    evt [hr, hd.abs.eventually (ge_mem_nhds (by norm_num : |(0 : ℝ)| < 1))] with h l
    simpa using pow_le_pow_right₀ ((one_le_inv₀ h).mpr l) hj
  refine (hb.smul ((Sym.const Dom.refl).smul (hsave (k + 2) _ le_top))).mono ?_
  refine Dom.refl.congr (hn.mono fun h => ?_)
  simp only [pow_add, inv_pow]
  field

end

lemma Fold.capture {F} (h : Fold F) (hu : Clip u) (ht : t ≠ s) :
    Capture u t ((↑(t - s) : ℂ) • stillFrame F (crop (line s) (strip u) (t - s)) t
      ((t - s)⁻¹ • u.slots t)) := by
  have hn := sub_ne_zero.mpr ht
  have hr := crop_reg (o := line s) hu.strip_reg hn
  refine ⟨(h.deep hr).hi.smul _, ?_, ?_⟩
  · exact (Complex.coe_smul _ _).trans (smul_inv_smul₀ hn _)
  rw [data_smul (h.deep hr).hi, Complex.coe_smul]
  have he := fog_eventually_one (abs_pos.mpr hn) (mem_singleton (line s))
    (x := X.cons t focus) (by simp [dist_eq_norm, line, ← X.cons_sub, X.norm_cons])
  have hc : Continuous (X.cons (d := 3) t) := by fun_prop
  filter_upwards [h.germ (t := t) (a := _) hr, hc.continuousAt.eventually he] with y hy hf
  rw [Pi.smul_apply, hy, Wave.slice, crop, hf, one_smul, smul_inv_smul₀ hn]
  rfl

/-- So a clip accurate here matching zero data can be captured a short time later
(or earlier) by data of size little-oh of the elapsed time. -/
lemma Master.fleeting (h : Master q B) (hu : Clip u) (ha : Accurate q B u 0 s)
    (hz : Capture u s 0) {T : ℋ ℝ} (ht : Follows T (𝓝[≠] s)) :
    ∃ v : ℋ (State c), Sharp v 0 ∧ Ev (Capture u T ((↑(T - s) : ℂ) • v)) := by
  obtain ⟨hf, hd⟩ := h.matched hu ha hz
  have hs : Cv ((T - s)⁻¹ • u.slots T) 0 := by
    have he : u.slots s = 0 := hz.slots.symm
    simpa [Function.comp_def, slope_def_module, he] using hd.tendsto_slope.comp ht
  have hn : Ev (T ≠ s) := ht.eventually self_mem_nhdsWithin
  have hc : Cv T s := ht.mono_right nhdsWithin_le_nhds
  have hδ : Cv (T - s) 0 := by simpa using hc.sub_const s
  have hδ' : Ev (T - s ≠ 0) := hn.mono fun h => sub_ne_zero.mpr h
  obtain ⟨F, hF⟩ := exists_fold
  refine ⟨_, ?_, hn.mono fun ht => hF.capture hu ht⟩
  have he : pack 0 (0 : Panel c) = 0 := by rw [← data_zero]; exact (nil_hi c).pack
  rw [← he]
  refine Coated.converge (hδ'.mono fun h => hF.coated (crop_reg hu.strip_reg h))
    ⟨fun _ _ => rfl, fun _ => contDiffAt_const⟩ hs fun {x y} hx => ?_
  exact ((((CvJet.const hc).prodMk (.id hx)).smooth X.contDiff_cons.contDiffAt).smooth
    ((hF.reg _).lower le_top)).thenPost (crop_cv hδ hδ' hf _ _ _)

/-! ## The interference contradiction -/

namespace Oracle
variable (o : Oracle q B)

lemma zero (ht : t ∈ Icc 0 q.L) : o.read t 0 = 0 := by
  simpa using o.sub (nil_hi c) (nil_hi c) t ht

lemma unique (ht : t ∈ Icc 0 q.L) (hx : Capture u t x) (hy : Capture u t y) :
    o.read t x = o.read t y := by
  rw [← sub_eq_zero, ← o.sub hx.high hy.high _ ht]
  refine o.supported (hx.high.sub hy.high) (sub_eq_zero.mpr (hx.slots.trans hy.slots.symm)) ?_ _ ht
  rw [data_sub hx.high hy.high]
  exact (hx.germ.trans hy.germ.symm).mono fun _ => sub_eq_zero.mpr

variable [c.Ready]

/-- Reading has derivative zero. See file intro. -/
lemma rate (hu : Clip u) {X : ℝ → State c} (hf : ∀ t, Capture u t (X t))
    (hs : s ∈ Icc 0 q.L) (ha : Accurate q B u 0 s) (hx : Deep (X s)) :
    HasDerivWithinAt (fun t => o.read t (X t)) 0 (Icc 0 q.L) s := by
  have hm := o.toMaster
  have hw := hm.clip (s := s) hx
  have hz := (hf s).sub (hm.opening hx) hu hw
  rw [sub_self] at hz
  have hb := accurate_sub hm.toCharts hu hw ha (hm.accurate hx)

  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply tendsto_of_follows
  intro T hT
  obtain ⟨v, hv, hr⟩ := hm.fleeting (hu.sub hw) hb hz
    (hT.mono_right (nhdsWithin_mono _ (fun _ h => h.2)))
  have hc := o.joint hv (hT.mono_right nhdsWithin_le_nhds)
  rw [o.zero hs] at hc
  refine hc.congr_ev ?_
  -- So it suffices to identify the rate quotient with that reading on v.
  -- Reading on the difference at T = reading on (T-s)•v by support,
  -- and reading on the matched scene at T = reading on X s by invariance.
  evt [hr, hv.ev, hT.eventually self_mem_nhdsWithin] with hr hv ht
  have hy := hm.capture (s := s) (t := T) hx
  have he := o.unique ht.1 ((hf T).sub hy hu hw) hr
  rw [o.sub (hf T).high hy.high _ ht.1, o.invariant hx.hi, o.smul hv _ ht.1] at he
  rw [slope_def_module, he, ← Complex.real_smul, inv_smul_smul₀ (sub_ne_zero.mpr ht.2)]

lemma same (hL : 0 ≤ q.L) (hu : Clip u) (ha : ∀ t ∈ Icc 0 q.L, Accurate q B u 0 t)
    (hx : Capture u 0 x) (hy : Capture u q.L y) :
    o.read q.L y = o.read 0 x := by
  choose X hd hf using hu.capture
  have h₀ := left_mem_Icc.mpr hL
  have h₁ := right_mem_Icc.mpr hL
  rw [o.unique h₀ hx (hf _), o.unique h₁ hy (hf _)]
  simpa [sub_eq_zero] using
    (convex_Icc (0 : ℝ) q.L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => o.rate hu hf hs (ha s hs) (hd s)) (fun _ _ => norm_zero.le) h₀ h₁

/-- No oracle for a calibrated source model. -/
public theorem refute (hL : 0 < q.L) (hc : Calibrated q B) : ¬Nonempty (Oracle q B) := by
  rintro ⟨o⟩
  obtain ⟨y, hy, hn⟩ := o.nonzero
  obtain ⟨u, x₀, x₁, hu, ha, h₀, h₁, he⟩ := o.toMaster.realize hc hL o.exterior hy
  have ht := right_mem_Icc.mpr hL.le
  apply hn
  rw [← o.twist hy.hi, ← he, o.sub h₁.high (h₀.high.smul _) _ ht, o.smul h₀.high _ ht,
    o.twist h₀.high, o.same hL.le hu ha h₀ h₁, sub_self, mul_zero]

end Oracle

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage
