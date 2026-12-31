module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Local

/-!
# Sampling the moment tests

For flow convergence. We translate the segment moment tests into
palette language. We can then build stages with these palettes, and
conclude that the derivative of the field error satisfies moment
estimates.

Here:
* The `Lab`: a setting with metric inputs, scales and tests.
* Recording on a grid.
* `Duel`: comparing two segments.
* Palette construction; conclusion for derivative via
  translation stability of its averages and smallness of field error.
* `passes`: requesting any fixed power of gain, for sufficiently
  strong parameters we get the short segment average estimate.
  It works also with perturbed segments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Bichar Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open scoped ChartNotation

open Hue ContinuousLinearMap Radial
open Function (uncurry)

local notation "Z" => ℝ × Phase
open Set

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Grid -/

structure Grid where
  n : ℕ
  pos : 0 < n

namespace Grid

variable (g : Grid)

def mesh : ℝ := (g.n : ℝ)⁻¹

def time (i : ℕ) : ℝ := (min i g.n : ℕ) * g.mesh

def avg (f : ℝ → E) : E :=
  ∑ i ∈ Finset.range g.n, g.mesh • f (g.time i)

lemma cast_pos : 0 < (g.n : ℝ) := Nat.cast_pos.mpr g.pos

lemma mesh_pos : 0 < g.mesh := inv_pos.mpr g.cast_pos

lemma total : g.n * g.mesh = (1 : ℝ) := mul_inv_cancel₀ g.cast_pos.ne'

lemma mem (i : ℕ) : g.time i ∈ band := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) g.mesh_pos.le
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) g.mesh_pos.le).trans_eq
      g.total

lemma start : g.time 0 = 0 := by simp [time]

lemma finish : g.time g.n = 1 := by rw [time,min_self,total]

lemma step {i : ℕ} (h : i < g.n) :
    g.time (i+1) - g.time i = g.mesh := by
  rw [time,time,min_eq_left h,min_eq_left h.le,Nat.cast_succ]
  ring

lemma mono : Monotone g.time :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ h)) g.mesh_pos.le

lemma weight_sum (δ : ℝ) :
    ∑ _i ∈ Finset.range g.n, g.mesh * δ = δ := by
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,total,one_mul]

lemma avg_le {f : ℝ → E} {a : ℝ} (h : ∀ t ∈ band, ‖f t‖ ≤ a) :
    ‖g.avg f‖ ≤ a :=
  (norm_sum_le_of_le _ (fun i _ => by
    rw [norm_smul,Real.norm_of_nonneg g.mesh_pos.le]
    exact mul_le_mul_of_nonneg_left (h _ (g.mem i)) g.mesh_pos.le)).trans_eq (g.weight_sum _)

open MeasureTheory (volume)
open intervalIntegral

lemma error [CompleteSpace E] {f h : ℝ → E} {δ : ℝ}
    (c : ContinuousOn f band)
    (d : ∀ t ∈ band, ∀ u ∈ band, |t-u| ≤ g.mesh → ‖f t - h u‖ ≤ δ) :
    ‖(∫ t in (0:ℝ)..1, f t) - g.avg h‖ ≤ δ := by
  have ci (i) (_ : i < g.n) :
      IntervalIntegrable f volume (g.time i) (g.time (i+1)) :=
    (c.mono (uIcc_subset_Icc (g.mem _) (g.mem _))).intervalIntegrable
  rw [← g.start,← g.finish,← sum_integral_adjacent_intervals ci,avg,← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ ?_).trans_eq (g.weight_sum δ)
  intro i hi
  replace hi := Finset.mem_range.mp hi
  have w : g.mesh • h (g.time i) =
      ∫ _t in g.time i..g.time (i+1), h (g.time i) := by
    rw [intervalIntegral.integral_const,g.step hi]
  rw [w,← intervalIntegral.integral_sub (ci i hi) intervalIntegrable_const]
  refine (norm_integral_le_of_norm_le_const (C := δ) ?_).trans_eq ?_
  · rw [uIoc_of_le (g.mono (Nat.le_succ i))]
    intro t ht
    refine d t ⟨(g.mem _).1.trans ht.1.le,ht.2.trans (g.mem _).2⟩ _ (g.mem i) ?_
    rw [abs_of_pos (sub_pos.mpr ht.1),← g.step hi]
    exact sub_le_sub ht.2 le_rfl
  · rw [g.step hi,abs_of_pos g.mesh_pos,mul_comm]

lemma tangent {f : E → F} {z : ℝ → E} {x : E}
    (d : ∀ t ∈ band, DifferentiableAt ℝ f (x + z t)) :
    HasFDerivAt (fun y => g.avg fun t => f (y + z t))
      (g.avg fun t => fderiv ℝ f (x + z t)) x := by
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact ((d _ (g.mem i)).hasFDerivAt.comp x ((hasFDerivAt_id _).add_const _)).const_smul _

/-- Difference of the discrete averages on two segments. -/
def tap : Tap where
  idx := Finset.univ ×ˢ Finset.range g.n
  loc := id
  coeff j := if j.1 then g.mesh else -g.mesh

lemma mass : g.tap.mass = 2 := by
  simp only [tap,Tap.mass,Finset.sum_product,Fintype.sum_bool]
  simp [abs_of_pos g.mesh_pos,g.total,one_add_one_eq_two]

lemma diff (f : Bool → ℝ → E) :
    g.tap.act (fun j => f j.1 (g.time j.2)) = g.avg (f true) - g.avg (f false) := by
  simp [tap,Tap.act,avg,Finset.sum_product,sub_eq_add_neg]

lemma tap_const (x : E) : g.tap.act (fun _ => x) = 0 :=
  (g.diff fun _ _ => x).trans (sub_self _)

def fine (r : ℝ) : Grid := ⟨⌈r⁻¹⌉₊ + 1, Nat.zero_lt_succ _⟩

lemma fine_mesh {r : ℝ} (hr : 0 < r) : (fine r).mesh ≤ r :=
  (inv_le_comm₀ (fine r).cast_pos hr).mpr ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_succ _)))

end Grid

/-! ## Lab -/

structure Lab where
  s : Hy Scale
  m : Hy ℕ
  rich : Rich s m
  scene : Hy Scene
  q₀ : Hy Q
  input : Input (fund s) 16 s.r 1 (Real.sqrt s.r)
    scene.refg scene.newg scene.width scene.wave q₀.1
  momentum : ‖q₀.2‖ ≐[fund s] 1
  tests (y : Hy X) : Within s.r q₀.1 y → Ev (Test s scene.refg scene.newg y)

namespace Lab

variable {L : Lab}
local notation "B" => fund L.s
local notation "r" => L.s.r
local notation "η" => L.s.η
local notation "q₀" => L.q₀

variable (L)

def base : Stage := L.input.stage L.momentum

def R : Rad B := L.base.R

def grid : Hy Grid := Grid.fine r

lemma pos : Ev (0 < r) := L.rich.r_pos

lemma small : r ≺[B] 1 := L.rich.small

lemma cap : η ≲[B] r^(0.99 : ℝ) := L.rich.η_le

lemma gap : r ≺[B] η := L.rich.gap

lemma reach : η ≺[B] L.R.r := by
  change η ≺[B] r^(0.1 : ℝ)
  ugrow [L.cap,L.small,L.pos]

lemma η_small : η ≺[B] 1 := by ugrow [L.reach,L.R.small]

lemma reach_r : r ≲[B] L.R.r := by ugrow [L.gap,L.reach]

lemma mesh : L.grid.mesh ≲[B] r := by
  ugrow [show Ev (L.grid.mesh ≤ r) from L.pos.mono Grid.fine_mesh,
    show Ev (0 < L.grid.mesh) from .of_forall L.grid.mesh_pos]

lemma test {y : Hy X} (hy : L.R.Close y q₀.1) :
    Ev (Test L.s L.scene.refg L.scene.newg y) :=
  L.tests y (L.base.within hy)

/-! ## Recording -/

def InBand (t : Hy ℝ) : Prop := Ev (t ∈ band)

lemma band_size {t : Hy ℝ} (ht : InBand t) : t ≲[B] 1 := by
  have : Ev (0 ≤ t ∧ t ≤ 1) := ht
  ugrow [(ev_and.mp this).1,(ev_and.mp this).2]

structure Recorded (f : Hy (ℝ → E)) : Prop where
  cont : Ev (ContinuousOn f band)
  bound {t : Hy ℝ} : InBand t → ‖f t‖ ≲[B] 1
  gap {t u : Hy ℝ} : InBand t → InBand u → t-u ≲[B] r → ‖f t - f u‖ ≺[B] 1

variable {L}

namespace Recorded

lemma map {f : Hy (ℝ → E)} (h : L.Recorded f) (C : E →L[ℝ] F) :
    L.Recorded (fun t => C (f t)) where
  cont := h.cont.mono fun h => C.continuous.comp_continuousOn h
  bound ht := by vgrow [h.bound ht]
  gap ht hu he := by
    simp only [← map_sub]
    vgrow [h.gap ht hu he]

lemma mul {f g : Hy (ℝ → ℝ)} (hf : L.Recorded f) (hg : L.Recorded g) :
    L.Recorded (fun t => f t * g t) where
  cont := ((hf.cont).and hg.cont).mono fun ⟨h,g⟩ => h.mul g
  bound ht := by ugrow [hf.bound ht,hg.bound ht]
  gap {t u} ht hu he := by
    have e : Ev (f t * g t - f u * g u = (f t - f u) * g t + f u * (g t - g u)) :=
      .of_forall (by intro; ring)
    ugrow [e,hf.gap ht hu he,hg.gap ht hu he,hg.bound ht,hf.bound hu]

end Recorded

lemma grid_error [CompleteSpace E] {f h : Hy (ℝ → E)}
    (c : Ev (ContinuousOn f band))
    (d : ∀ t u : Hy ℝ, InBand t → InBand u → t-u ≲[B] r → ‖f t - h u‖ ≺[B] 1) :
    ‖(∫ t in (0:ℝ)..1, f t) - L.grid.avg h‖ ≺[B] 1 := by
  obtain ⟨a,ha,-,he⟩ := ceiling_little
    (fun z : ℝ × ℝ => z.1 ∈ band ∧ z.2 ∈ band ∧ |z.1-z.2| ≤ L.grid.mesh)
    (fun z => ‖f z.1 - h z.2‖) («B» := B) (a := 1) (fun _ hz => by
      simp only [ev_and] at hz
      exact Or.inr (d _ _ hz.1 hz.2.1 (by ugrow [hz.2.2,L.mesh])))
  have : Ev (‖(∫ t in (0:ℝ)..1, f t) - L.grid.avg h‖ ≤ a) := by
    filter_upwards [c,he] with _ c e
    exact Grid.error _ c fun _ ht _ hu h => e (_,_) ⟨ht,hu,h⟩
  ugrow [this,ha]

lemma Recorded.touch [CompleteSpace E] {f : Hy (ℝ → E)} (h : L.Recorded f) :
    Touch B (∫ t in (0:ℝ)..1, f t) (L.grid.avg f) :=
  ⟨grid_error h.cont fun _ _ => h.gap⟩

lemma tap_iff [CompleteSpace E] (f : Hy (Bool → ℝ → E))
    (h : ∀ b, L.Recorded (f b)) :
    (‖L.grid.tap.act (fun j => f j.1 (L.grid.time j.2))‖ ≺[B] 1) ↔
      Touch B (∫ t in (0:ℝ)..1, f true t) (∫ t in (0:ℝ)..1, f false t) := by
  simp only [Grid.diff]
  exact ⟨fun d => (h true).touch.trans (Touch.trans ⟨d⟩ (h false).touch.symm),
    fun d => (((h true).touch.symm.trans d).trans (h false).touch).small⟩

/-! ## Fields with known continuity scale -/

variable (L)

structure Ink (x : Hy E) (f : Hy (E → F)) : Prop where
  jet {y : Hy E} : L.R.Close y x → BoostJet B 1 r 1 f y

lemma ne : Ev (r ≠ 0) := L.pos.mono fun h => h.ne'

/-- Parametrization of the segments. -/
def seg (s : Scale) (y v : E) (t : ℝ) : E := y + (t*s.η) • v

variable {L} {x y v : Hy E}

lemma seg_close (hy : L.R.Close y x) (hv : ‖v‖ ≲[B] 1) {t : Hy ℝ} (ht : InBand t) :
    L.R.Close (seg L.s y v t) x :=
  .trans (.add (by vgrow [hv,L.band_size ht,L.reach])) hy

lemma seg_gap (y : Hy E) (hv : ‖v‖ ≲[B] 1)
    {t u : Hy ℝ} (h : t-u ≲[B] r) :
    ‖seg L.s y v t - seg L.s y v u‖ ≺[B] r := by
  simp only [seg,add_sub_add_left_eq_sub,← sub_smul,← sub_mul]
  vgrow [hv,h,L.η_small,L.pos]

namespace Ink

variable {f : Hy (E → F)} (h : L.Ink x f)
include h

lemma diff (hy : L.R.Close y x) : Ev (DifferentiableAt ℝ f y) :=
  ((h.jet hy).cd L.ne).mono fun h => h.differentiableAt (by decide)

lemma cost (hy : L.R.Close y x) : ‖fderiv ℝ f y‖ ≲[B] 1/r := by
  vgrow [((h.jet hy).deriv (n := 0)).val,L.pos]

lemma replace (hy : L.R.Close y x) {z : Hy E} (hz : ‖z-y‖ ≺[B] r) :
    ‖f z - f y‖ ≺[B] 1 := by
  have : ‖f z - f y‖ ≲[B] 1/r * ‖z-y‖ := by
    refine mean_bound fun w hw => ?_
    have hw : L.R.Close w x := .trans ⟨by ugrow [hw,hz,L.reach_r]⟩ hy
    exact ⟨h.diff hw,h.cost hw⟩
  ugrow [this,hz]

lemma line (hy : L.R.Close y x) (hv : ‖v‖ ≲[B] 1) :
    L.Recorded (fun t => f (seg L.s y v t)) where
  cont := ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    (h.diff (seg_close hy hv ht)).mono fun d =>
      (d.continuousAt.comp
        (show ContinuousAt (seg L.s y v) _ by unfold seg; fun_prop)).continuousWithinAt
  bound ht := (h.jet (seg_close hy hv ht)).val
  gap _ hu he := h.replace (seg_close hy hv hu) (seg_gap _ hv he)

end Ink

variable (L)

def osc : Hy Met := Kernel.osc L.s L.scene.refg L.scene.newg
def ric : Hy Met := ricDiff L.scene.refg L.scene.newg

lemma weight : 1*Real.sqrt r ^ 2/r ≐[B] 1 := by ugrow [L.pos]

section

variable {z : Hy X} (hz : L.R.Close z L.q₀.1)
include hz

lemma duo : Duo B 46 r 1 L.scene.refg L.scene.newg z :=
  L.base.duo hz

lemma incr : BoostJet B 48 r r L.scene.h z := (L.duo hz).diff.mono (by ugrow [])

lemma src : BoostJet B 46 r 1 L.scene.T z :=
  ((L.base.T_jet hz).cut (show 46 ≤ 48 by decide)).mono L.weight.1

lemma ric_jet : BoostJet B 46 r 1 L.ric z :=
  ((L.duo hz).exchange (by ugrow [])).mpr (L.src hz)

end

lemma ric_ink : L.Ink q₀.1 L.ric :=
  ⟨fun hy => (L.ric_jet hy).cut (by decide)⟩

lemma T_ink : L.Ink q₀.1 L.scene.T :=
  ⟨fun hy => (L.src hy).cut (by decide)⟩

lemma osc_ink : L.Ink q₀.1 L.osc where
  jet hy :=
    (((L.incr hy).cut (show 1 ≤ _ by decide)).jet.const_smul (.refl r⁻¹)).mono (by ugrow [])

lemma wave_eq : Ev (∀ x, r • L.osc x = L.scene.h x) :=
  L.ne.mono fun h _ => smul_inv_smul₀ h _

lemma wave_integral : Ev (∀ y v, average L.scene.h y v η =
    r • ∫ t in (0:ℝ)..1, L.osc (seg L.s y v t)) := by
  filter_upwards [L.wave_eq] with _ h y v
  rw [← intervalIntegral.integral_smul]
  simp only [h]
  rfl

/-! ## Comparing two segments -/

structure Duel where
  start : Hy (Bool → X)
  close (b : Hy Bool) : L.R.Close (start b) q₀.1
  v : Hy X
  size : Ev (‖v‖ = 1)

lemma shift {x y : Hy X} (h : L.R.Close x y) :
    Ev (‖x-y‖ ≤ L.s.shiftRadius) := by
  unfold Scale.shiftRadius
  ugrow [show ‖x-y‖ ≲[B] r^(0.1 : ℝ) from h.bound,L.small,L.pos]

lemma pair {w : Hy X} (hw : ‖w‖ ≲[B] η) :
    Ev (‖w‖ ≤ L.s.pairRadius) := by
  unfold Scale.pairRadius
  ugrow [hw,L.gap,L.pos,L.rich.η_pos]

variable {L}

omit [NormedSpace ℝ E] in
lemma choose {x y z : Hy E} (hy : L.R.Close y x) (hz : L.R.Close z x) (b : Hy Bool) :
    L.R.Close (if b then y else z) x := by
  constructor
  rcases ev_or.mp (Ev.of_forall
    (p := (if b then y else z)-x = y-x ∨ (if b then y else z)-x = z-x)
    (by intro; split <;> simp)) with h|h
  · vgrow! [hy.bound,h]
  · vgrow! [hz.bound,h]

def duel {y z v : Hy X} (hy : L.R.Close y q₀.1) (hz : L.R.Close z q₀.1)
    (hv : Ev (‖v‖ = 1)) : L.Duel :=
  ⟨fun b => if b then y else z, choose hy hz, v,hv⟩

lemma stable {y z v : Hy X} {f : Hy (X → ℝ)}
    (h : Ev (Stable L.s z f)) (hv : Ev (‖v‖ = 1)) (hc : L.R.Close y z) :
    Touch B (mean L.s f v y) (mean L.s f v z) := by
  have : Ev (|mean L.s f v y - mean L.s f v z| < L.s.e) := by
    filter_upwards [h,hv,L.shift hc] with _ h hv w
    have d := h v (y-z) hv.ge (hv.le.trans (by norm_num)) w
    rwa [add_sub_cancel] at d
  exact ⟨by ugrow [this,L.rich.gain]⟩

namespace Duel

variable (D : L.Duel)

lemma bound : ‖D.v‖ ≲[B] 1 := by ugrow [D.size]

def line : Hy (Bool → ℝ → X) := fun b => seg L.s (D.start b) D.v

def sample : Hy (Ω → X) :=
  fun j => D.line j.1 (L.grid.time j.2)

lemma near (j : Hy Ω) : L.R.Close (D.sample j) q₀.1 :=
  seg_close (D.close _) D.bound (.of_forall (L.grid.mem _))

section

variable {w u : Hy X}

lemma moved (hw : ‖w‖ ≲[B] η) (b : Hy Bool) :
    L.R.Close (D.start b + w) q₀.1 :=
  .trans (.add (by ugrow [hw,L.reach])) (D.close b)

lemma near_add (hw : ‖w‖ ≲[B] η) (j : Hy Ω) :
    L.R.Close (D.sample j + w) q₀.1 :=
  .trans (.add (by ugrow [hw,L.reach])) (D.near j)

lemma test (hw : ‖w‖ ≲[B] η) :
    Ev (Test L.s L.scene.refg L.scene.newg (D.start false + w)) :=
  L.test (D.moved hw _)

lemma line_add [UIdx] (w : X) (b : Bool) (t : ℝ) :
    seg L.s (D.start b + w) D.v t = D.line b t + w :=
  add_right_comm ..

lemma record {f : Hy (X → E)} (hf : L.Ink q₀.1 f) (hw : ‖w‖ ≲[B] η) (b : Hy Bool) :
    L.Recorded (fun t => f (D.line b t + w)) := by
  simp only [← line_add]
  exact hf.line (D.moved hw b) D.bound

lemma tap_test {f : Hy (X → ℝ)} (hw : ‖w‖ ≲[B] η)
    (h : Ev (Stable L.s (D.start false + w) f))
    (hc : ∀ b, L.Recorded (fun t => f (D.line b t + w))) :
    ‖L.grid.tap.act (fun j => f (D.sample j + w))‖ ≺[B] 1 := by
  refine (tap_iff _ hc).mpr ?_
  simp only [← line_add]
  exact stable h D.size ((D.moved hw _).trans (D.moved hw _).symm)

lemma entry_bound {f : Hy Met} (hf : L.Ink q₀.1 f) (hw : ‖w‖ ≲[B] η)
    (i j : I) (n : Hy Ω) : ‖f (D.sample n + w) i j‖ ≲[B] 1 :=
  ((D.record hf hw n.1).map (entryL i j)).bound (.of_forall (L.grid.mem n.2))

lemma tap_osc (hw : ‖w‖ ≲[B] η) (i j : I) :
    ‖L.grid.tap.act (fun n => L.osc (D.sample n + w) i j)‖ ≺[B] 1 :=
  D.tap_test (f := fun x => L.osc x i j) hw
    ((D.test hw).mono fun h => h.osc.stable _ _)
    fun b => (D.record L.osc_ink hw b).map (entryL i j)

lemma tap_ric (hw : ‖w‖ ≲[B] η) (i j : I) :
    ‖L.grid.tap.act (fun n => L.ric (D.sample n + w) i j)‖ ≺[B] 1 :=
  D.tap_test (f := fun x => L.ric x i j) hw
    ((D.test hw).mono fun h => h.ric.stable _ _)
    fun b => (D.record L.ric_ink hw b).map (entryL i j)

lemma tap_pair (hw : ‖w‖ ≲[B] η) (hu : ‖u‖ ≲[B] η) (i j k l : I) :
    ‖L.grid.tap.act
      (fun n => L.osc (D.sample n + w) i j * L.osc (D.sample n + u) k l)‖ ≺[B] 1 := by
  have p := L.pair (w := u-w) (by vgrow [hw,hu])
  let f : Hy (X → ℝ) := fun x => L.osc x i j * L.osc (x + (u-w)) k l
  have t : Ev (Stable L.s (D.start false + w) f) := by
    filter_upwards [D.test hw,p] with _ h p using h.pair _ p i j k l
  have h (b) : L.Recorded (fun s => f (D.line b s + w)) := by
    simp only [f,add_add_sub_cancel]
    exact ((D.record L.osc_ink hw b).map (entryL i j)).mul
      ((D.record L.osc_ink hu b).map (entryL k l))
  simpa only [f,add_add_sub_cancel] using D.tap_test hw t h

end

/-! ## Moment palette -/

inductive Prim : Hy ℝ → Hy (Ω → ℝ) → Prop
  | one : Prim 1 (fun _ => 1)
  | wave {w : Hy X} (hw : ‖w‖ ≲[B] η) (i j : I) :
    Prim 1 (fun n => L.osc (D.sample n + w) i j)

def pal : Palette where
  «B» := B
  moment := L.grid.tap
  mass := by simp only [Grid.mass]; ugrow []
  prim := D.Prim
  one := .one
  bound {a x} h := by
    change D.Prim (@a) (@x) at h
    cases h with
    | one => exact fun _ => .const _
    | wave hw i j => exact D.entry_bound L.osc_ink hw i j
  isotropic {a b x y} h g := by
    change D.Prim (@a) (@x) at h
    change D.Prim (@b) (@y) at g
    cases h <;> cases g <;> simp only [one_mul,mul_one]
    · simp only [Grid.tap_const,norm_zero]; ugrow []
    · exact Or.inr (D.tap_osc ‹_› _ _)
    · exact Or.inr (D.tap_osc ‹_› _ _)
    · exact Or.inr (D.tap_pair ‹_› ‹_› _ _ _ _)

end Duel
end Lab

/-! ## More color rules -/

section

variable {P : Palette} {c : Hue} {a b : Hy ℝ}

lemma Color.pi {ι : Type} [Fintype ι] {f : Hy (Ω → ι → F)}
    (h : ∀ j, Color P c a (fun i => f i j)) :
    Color P c a f := by
  classical
  refine .reconstruct (ContinuousLinearMap.proj (φ := fun _ : ι => F))
    (ContinuousLinearMap.single ℝ (fun _ => F)) ?_ h
  intro y
  simp only [proj_apply,single_apply]
  exact Finset.univ_sum_single y

lemma Color.matrix {f : Hy (Ω → M)}
    (h : ∀ i j, Color P c a (fun n => f n i j)) :
    Color P c a f :=
  (show Color _ _ _ (fun n i j => f n i j) from .pi fun i => .pi (h i))

lemma Color.scale {f : Hy (Ω → F)} (h : Color P c a f) (x : Hy ℝ)
    (hb : x*a ≲[P.B] b) :
    Color P c b (fun i => x • f i) :=
  ((Color.const (x := x) (a := x) (by ugrow [])).smul h).mono hb

lemma Tame.posts {f : Hy (E → F)} {x : Hy E} (hf : Tame P.B f x) {u : Hy (Ω → E)}
    (h : ∀ i : Hy Ω, Touch P.B (u i) x) :
    Color P steady 1 (fun i => f (u i)) :=
  (Color.const hf.val).near fun i => Or.inr (hf.touch (h i)).small

lemma Color.quadratic [FiniteDimensional ℝ E]
    {f : Hy (Ω → E)} {g : Hy (Ω → G)}
    {w : Hy (Ω → G →L[ℝ] E →L[ℝ] F)}
    (hf : Color P linear a f) (hg : Color P linear a g) (hw : Color P steady 1 w) :
    Color P weak (a^2) (fun i => w i (g i) (f i)) :=
  (hf.bilin_linear (ContinuousLinearMap.apply ℝ F)
    (hw.bilin_steady (ContinuousLinearMap.apply ..).flip hg)).mono (by ugrow [])

lemma Color.taylor [FiniteDimensional ℝ E] [CompleteSpace F]
    {u v : Hy (Ω → E)} {f : Hy (E → F)}
    (h : Color P linear a (fun i => v i - u i)) (ha : a ≺[P.B] 1)
    (hu : Color P steady 1 u)
    (hf : ∀ i : Hy Ω, Tame P.B f (u i)) :
    Color P weak (a^2) (fun i =>
      f (v i) - f (u i) - fderiv ℝ f (u i) (v i - u i)) := by
  let j : Hy Ω := default
  have u' (i : Hy Ω) : Touch P.B (u i) (u j) :=
    ⟨by ugrow [hu.diff i j]⟩
  have t (i : Hy Ω) : Touch P.B (v i) (u i) :=
    ⟨by ugrow [h.bound i,ha]⟩
  have hw : Color P steady 1 (fun i =>
      chord (chord f) ((v i,u i),(u i,u i))) :=
    (hf j).chord_diag.chord_diag.posts fun i =>
      ((((t i).trans (u' i)).prod (u' i)).prod ((u' i).prod (u' i)))
  exact (h.quadratic (h.map (inl ..)) hw).congr fun i =>
    ((hf i).taylor (t i)).mono fun he => he.self_of_nhds.symm

lemma Reg.pd {n : ℕ} {f : Hy (Ω → X → F)}
    (h : Reg P (n+1) c a f) (hn : 1 ≤ n) (i : I) :
    Reg P n c a (fun j => pd i (f j)) :=
  (h.deriv hn).map (ContinuousLinearMap.apply ℝ F _)

lemma Reg.jet2 {f : Hy (Ω → Met)} (h : Reg P 3 c a f) :
    Color P c a (fun i => Coord.jet2 (f i) 0) := by
  have r : Reg P 1 c a (fun i => Coord.jet2 (f i)) :=
    ((h.cut (by decide)).prod (.pi fun i => (h.pd (by decide) i).cut (by decide))).prod
      (.pi fun i => .pi fun j => (h.pd (by decide) j).pd le_rfl i)
  exact r.color (.const _)

open Coord

lemma ricErr_color {g₀ g₁ : Hy (Ω → Met)}
    (ha : a ≺[P.B] 1)
    (h₀ : Reg P 3 steady 1 g₀)
    (h : Reg P 3 linear a (fun i => g₁ i - g₀ i))
    (hm : ∀ i : Hy Ω, Ev (IsMetricAt 2 (g₀ i) 0 ∧ IsMetricAt 2 (g₁ i) 0))
    (ht : ∀ i : Hy Ω, Tame P.B ricciExpr (jet2 (g₀ i) 0)) :
    Color P weak (a^2) (fun i => ricErr (g₀ i) (g₁ i) 0) := by
  have hj : Color P linear a (fun i => jet2 (g₁ i) 0 - jet2 (g₀ i) 0) :=
    h.jet2.congr fun i => (hm i).mono fun h => jet2_sub h.1 h.2
  exact (hj.taylor ha h₀.jet2 ht).congr fun i =>
    (hm i).mono fun h => (ricErr_jet h.1 h.2).symm

end

namespace Lab

variable {L : Lab}
local notation "B" => fund L.s
local notation "r" => L.s.r
local notation "η" => L.s.η
local notation "q₀" => L.q₀

namespace Duel

variable (D : L.Duel) {w : Hy X} (hw : ‖w‖ ≲[fund L.s] L.s.η)
include hw

lemma osc :
    Color D.pal linear 1 (fun n => L.osc (D.sample n + w)) :=
  .matrix fun i j => Color.of_prim (Prim.wave hw i j)

lemma wave :
    Color D.pal linear r (fun n => L.scene.h (D.sample n + w)) :=
  ((D.osc hw).scale r (by ugrow [])).congr fun _ => L.wave_eq.mono fun h => h _

lemma ric :
    Color D.pal weak 1 (fun n => L.ric (D.sample n + w)) :=
  .matrix fun i j => Color.of_weak (D.entry_bound L.ric_ink hw i j) (Or.inr (D.tap_ric hw i j))

lemma g :
    Color D.pal steady 1 (fun n => L.scene.refg (D.sample n + w)) :=
  (Color.const (P := D.pal) L.base.g.val).near fun n => Or.inr
    (L.base.g.close (show 1 ≤ 48 by decide) (D.near_add hw n)).touch.small

lemma box_reg {c : Hue} {a : Hy ℝ} {f : Hy Met}
    (hj : ∀ z : Hy X, L.R.Close z q₀.1 → BoostJet B 48 r a f z)
    (hc : ∀ u : Hy X, ‖u‖ ≲[B] η → Color D.pal c a (fun n => f (D.sample n + u))) :
    Reg D.pal 3 c a (fun n => box f (D.sample n + w) r) where
  jet {t} n ht := by
    change ‖t‖ ≲[B] 1 at ht
    have he : L.R.Close (D.sample n + w + r • t) q₀.1 :=
      .trans (.add (by vgrow [L.reach_r,ht])) (D.near_add hw n)
    exact BoostJet.affine ht (.id ..) ((hj _ he).cut (by decide))
  color {t} ht := by
    change ‖t‖ ≲[B] 1 at ht
    simp only [box,add_assoc]
    exact hc _ (by vgrow [hw,ht,L.gap])

lemma rem_box :
    Color D.pal weak (r^2)
      (fun n => ricErr (box L.scene.refg (D.sample n + w) r)
        (box L.scene.newg (D.sample n + w) r) 0) :=
  ricErr_color L.small
    (D.box_reg hw (fun _ h => (L.duo h).reg) fun _ => D.g)
    (D.box_reg hw (fun _ => L.incr) fun _ => D.wave)
    (fun n => (L.duo (D.near_add hw n)).metrics_box)
    (fun n => (L.duo (D.near_add hw n)).box_tame)

lemma rem_color :
    Color D.pal weak 1
      (fun n => ricErr L.scene.refg L.scene.newg (D.sample n + w)) := by
  refine ((D.rem_box hw).scale (r^2)⁻¹ (by ugrow [])).congr fun n => ?_
  filter_upwards [L.ne] with _ h
  rw [Box.ricErr_box,smul_zero,add_zero,inv_smul_smul₀ (pow_ne_zero _ h)]

lemma T :
    Color D.pal weak 1 (fun n => L.scene.T (D.sample n + w)) :=
  ((D.ric hw).sub (D.rem_color hw)).congr fun _ => .of_forall (sub_sub_cancel ..)

omit hw

/-! ## Stability at longer offsets, via moments -/

lemma integral {f : Hy Met} (hf : L.Ink q₀.1 f)
    (h : Color D.pal weak 1 (fun n => f (D.sample n))) :
    Touch B (∫ t in (0:ℝ)..1, f (D.line true t)) (∫ t in (0:ℝ)..1, f (D.line false t)) := by
  refine (tap_iff _ (fun b => hf.line (D.close b) D.bound)).mp ?_
  change ‖D.pal.moment.act (fun n => f (D.sample n))‖ ≺[D.pal.B] 1
  ugrow [h.moment]

lemma T_long :
    ‖average L.scene.T (D.start true) D.v η -
      average L.scene.T (D.start false) D.v η‖ ≺[B] 1 := by
  have h := D.T (w := 0) (by simp only [norm_zero]; ugrow [])
  simp only [add_zero] at h
  exact (D.integral L.T_ink h).small

lemma wave_long :
    ‖average L.scene.h (D.start true) D.v η -
      average L.scene.h (D.start false) D.v η‖ ≺[B] r := by
  let d : Hy M :=
    (∫ t in (0:ℝ)..1, L.osc (D.line true t)) - (∫ t in (0:ℝ)..1, L.osc (D.line false t))
  have h := D.osc (w := 0) (by simp only [norm_zero]; ugrow [])
  simp only [add_zero] at h
  have hd : ‖d‖ ≺[B] 1 := (D.integral L.osc_ink (h.relax (by decide))).small
  have e : Ev (average L.scene.h (D.start true) D.v η -
      average L.scene.h (D.start false) D.v η = r • d) := by
    filter_upwards [L.wave_integral] with _ h
    rw [h,h,← smul_sub]; rfl
  vgrow [e,hd,L.pos]

section

variable (test : Hy (Ω → Q)) (he : ∀ [UIdx] (j : Ω), (test j).1 = D.sample j)
include he

lemma test_h : Tested D.pal q₀ test r η linear (1*r) L.scene.h := by
  simp only [one_mul]
  constructor
  · intro w hw
    simp only [he]
    exact D.wave hw
  · intro _ _ _ _ _ hy hz _ hv
    exact (duel (L := L) ⟨hy⟩ ⟨hz⟩ hv).wave_long

lemma test_T : Tested D.pal q₀ test r η weak (1 * Real.sqrt r ^ 2 / r) L.scene.T where
  short w hw := by
    simp only [he]
    exact (D.T hw).mono L.weight.2
  long _ _ _ _ _ hy hz _ hv :=
    fun h => (duel (L := L) ⟨hy⟩ ⟨hz⟩ hv).T_long (L.weight.2.trans h)

def stage (hc : ∀ j : Hy Ω, L.R.Close (test j) q₀) : Stage where
  P := D.pal
  s := L.scene
  «q₀» := q₀
  k := 16
  ε := r
  A := 1
  τ := Real.sqrt r
  input := L.input
  momentum := L.momentum
  test := test
  spread j := (hc j).bound
  «η» := η
  η_pos := L.rich.η_pos
  seed := show r ≲[B] η by ugrow [L.gap]
  cap := L.cap
  test_h := D.test_h test he
  test_T := D.test_T test he

lemma err_moment (hc : ∀ j : Hy Ω, L.R.Close (test j) q₀) :
    ‖L.grid.tap.act (fun j => fderiv ℝ L.scene.err (pack (test j)))‖ ≺[B] 1 := by
  have : ‖L.grid.tap.act (fun j => fderiv ℝ L.scene.err (pack (test j)))‖ ≺₀[B] (1+1^2) :=
    (D.stage test he hc).d_err.color.moment
  ugrow [this]

end
end Duel

/-! ## Phase segments -/

variable (L)

def center : Hy Z := pack q₀

lemma close {y : Hy Z} (hy : L.R.Close y L.center) :
    L.R.Close (pack.symm y) q₀ := by
  have : ‖(pack.symm.toContinuousLinearMap) (y - pack q₀)‖ ≲[B] L.R.r := by
    unfold center at hy
    vgrow [hy.bound]
  constructor
  simpa only [ContinuousLinearEquiv.coe_coe,map_sub,pack.symm_apply_apply] using this

lemma phase_pair {a : Hy (Bool → Z)} {v : Hy Z}
    (ha : ∀ b : Hy Bool, L.R.Close (a b) L.center)
    (hv : ‖v‖ ≲[B] 1) (hs : Ev (‖posCLM v‖ = 1)) :
    Touch B (L.grid.avg fun t => fderiv ℝ L.scene.err (seg L.s (a true) v t))
      (L.grid.avg fun t => fderiv ℝ L.scene.err (seg L.s (a false) v t)) := by
  let D : L.Duel := ⟨fun b => posCLM (a b),fun b => (L.close (ha b)).fst,posCLM v,hs⟩
  let test : Hy (Ω → Q) := fun j => pack.symm (seg L.s (a j.1) v (L.grid.time j.2))
  have he [UIdx] (j : Ω) : (test j).1 = D.sample j := by
    change posCLM (a j.1 + _ • v) = _
    rw [map_add,map_smul]; rfl
  have hc (j : Hy Ω) : L.R.Close (test j) q₀ :=
    L.close (seg_close (ha _) hv (.of_forall (L.grid.mem _)))
  have d := D.err_moment test he hc
  simp only [test,pack.apply_symm_apply] at d
  constructor
  let f : Hy (Bool → ℝ → (Z →L[ℝ] Phase)) :=
    fun b t => fderiv ℝ L.scene.err (seg L.s (a b) v t)
  change ‖L.grid.avg (f true) - L.grid.avg (f false)‖ ≺[B] 1
  simp only [← Grid.diff]
  exact d

variable {y : Hy Z}

lemma phase_drift (hy : L.R.Close y L.center)
    {v : Hy Z} (hv : ‖v‖ ≲[B] 1) (hs : Ev (‖posCLM v‖ = 1)) :
    Touch B (L.grid.avg fun t => fderiv ℝ L.scene.err (seg L.s y v t))
      (L.grid.avg fun t => fderiv ℝ L.scene.err (seg L.s L.center v t)) :=
  L.phase_pair (a := fun b => if b then y else L.center) (choose hy .rfl) hv hs

lemma errs (hy : L.R.Close y L.center) :
    BoostJet B 16 r (1*Real.sqrt r) L.scene.err y ∧
    BoostJet B 16 r (1 + 1^2) (fderiv ℝ L.scene.err) y := by
  let S := single L.scene q₀ L.input L.momentum (pack.symm y) (L.close hy).bound
  have h := S.bounds (true,0)
  suffices BoostJet B 16 r (1*Real.sqrt r) L.scene.err (pack (pack.symm y)) ∧
      BoostJet B 16 r (1 + 1^2) (fderiv ℝ L.scene.err) (pack (pack.symm y)) by
    simpa only [pack.apply_symm_apply]
  exact ⟨h.value,h.deriv⟩

lemma err_diff (hy : L.R.Close y L.center) : Ev (DifferentiableAt ℝ L.scene.err y) :=
  ((L.errs hy).1.cd L.ne).mono fun h => h.differentiableAt (by decide)

lemma err_small (hy : L.R.Close y L.center) : ‖L.scene.err y‖ ≺[B] L.R.r := by
  change _ ≺[B] r^(0.1 : ℝ)
  ugrow [(L.errs hy).1.val,L.small,L.pos]

lemma d_ink : L.Ink L.center (fderiv ℝ L.scene.err) :=
  ⟨fun hy => ((L.errs hy).2.cut (by decide)).mono (by ugrow [])⟩

end Lab

/-! ## Vanishing by translation -/

open Metric

section

variable {B : Budget}

lemma small_op {A : Hy (E →L[ℝ] F)}
    (h : ∀ v : Hy E, Ev (‖v‖ = 1) → ‖A v‖ ≺[B] 1) :
    ‖A‖ ≺[B] 1 := by
  obtain ⟨b,hb,b₀,e⟩ := ceiling_little (B := B) (a := 1) (fun v => ‖v‖ = 1)
    (fun v => ‖A v‖) fun v hv => Or.inr (h v hv)
  have : Ev (‖A‖ ≤ b) := by
    filter_upwards [b₀,e] with _ bp e
    exact opNorm_le_of_unit_norm bp e
  ugrow [this,hb]

lemma by_translation (f : Hy (E → F)) (d : Hy (E → E →L[ℝ] F)) (x : Hy E)
    (R : Rad B)
    (hd : ∀ y : Hy E, R.Close y x → Ev (HasFDerivAt f (d y) y))
    (hf : ∀ y : Hy E, R.Close y x → ‖f y‖ ≺[B] R.r)
    (ht : ∀ y : Hy E, R.Close y x → Touch B (d y) (d x)) :
    ‖d x‖ ≺[B] 1 := by
  have close (y : Hy E) (hy : Ev (y ∈ closedBall x R.r)) : R.Close y x :=
    ⟨by vgrow [show Ev (dist y x ≤ R.r) from hy]⟩
  obtain ⟨δ,hδ,-,he⟩ := ceiling_little (B := B) (a := 1) (· ∈ closedBall x R.r)
    (fun y => ‖d y - d x‖) fun y hy => Or.inr (ht y (close y hy)).small
  have g : Ev (∀ y ∈ closedBall x R.r, HasFDerivAt f (d y) y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => hd y (close y hy)
  refine small_op fun v hv => ?_
  let y : Hy E := x + R.r • v
  have en : Ev (‖y-x‖ = R.r) := by
    filter_upwards [R.pos,hv] with _ p h
    rw [show y-x = _ from add_sub_cancel_left ..,norm_smul,h,mul_one,
      Real.norm_of_nonneg p.le]
  have m : Ev (y ∈ closedBall x R.r) :=
    en.mono fun e => by rw [mem_closedBall,dist_eq_norm,e]
  have far : Ev (‖f y - f x - d x (y-x)‖ ≤ δ * ‖y-x‖) := by
    filter_upwards [he,g,m,R.pos] with _ e h m p
    exact (convex_closedBall x R.r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun _ hy => (h _ hy).hasFDerivWithinAt) e (mem_closedBall_self p.le) m
  have : ‖d x (y-x)‖ ≺[B] R.r := by
    have hy : ‖(f y - f x) - (f y - f x - d x (y-x))‖ ≺[B] R.r := by
      vgrow [far,en,hδ,R.pos,hf y (close y m),hf _ .rfl]
    simpa only [sub_sub_cancel] using hy
  simp only [y,add_sub_cancel_left,map_smul] at this
  vgrow [this,R.pos]

end

namespace Lab

variable {L : Lab}
local notation "B" => fund L.s
local notation "r" => L.s.r
local notation "η" => L.s.η
local notation "q₀" => L.q₀

lemma grid_small {a : Hy ℝ} (ha : Ev (0 < a)) {f : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, InBand t → ‖f t‖ ≺[B] a) :
    ‖L.grid.avg f‖ ≺[B] a := by
  obtain ⟨c,hc,-,he⟩ := ceiling_little (· ∈ band) (fun t => ‖f t‖) fun t ht => Or.inr (h t ht)
  have : Ev (‖L.grid.avg f‖ ≤ c) := he.mono fun h => L.grid.avg_le h
  ugrow [this,hc,ha]

lemma line_small {v : Hy Z} (hv : ‖v‖ ≲[B] 1) (hs : Ev (‖posCLM v‖ = 1)) :
    ‖L.grid.avg (fun t => fderiv ℝ L.scene.err (seg L.s L.center v t))‖ ≺[B] 1 := by
  refine by_translation (fun y => L.grid.avg (fun t => L.scene.err (seg L.s y v t)))
    (fun y => L.grid.avg (fun t => fderiv ℝ L.scene.err (seg L.s y v t))) L.center L.R ?_ ?_
    (fun _ hy => L.phase_drift hy hv hs)
  · intro y hy
    have d : Ev (∀ t ∈ band, DifferentiableAt ℝ L.scene.err (seg L.s y v t)) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun ht => L.err_diff (seg_close hy hv ht)
    exact d.mono fun d => L.grid.tangent (z := fun t => (t*η) • v) d
  · intro y hy
    exact grid_small L.R.pos fun _ ht => L.err_small (seg_close hy hv ht)

lemma curve_small {v : Hy Z} (hv : ‖v‖ ≲[B] 1) (hs : Ev (‖posCLM v‖ = 1))
    (c : Hy (ℝ → Z))
    (hc : Ev (ContinuousOn (fun t => fderiv ℝ L.scene.err (c t)) band))
    (he : ∀ t : Hy ℝ, InBand t → ‖c t - seg L.s L.center v t‖ ≺[B] r) :
    ‖∫ t in (0:ℝ)..1, fderiv ℝ L.scene.err (c t)‖ ≺[B] 1 := by
  have g : Touch B (∫ t in (0:ℝ)..1, fderiv ℝ L.scene.err (c t))
      (L.grid.avg (fun t => fderiv ℝ L.scene.err (seg L.s L.center v t))) := by
    constructor
    refine grid_error hc fun t u ht hu h => ?_
    refine L.d_ink.replace (seg_close .rfl hv hu) ?_
    have : ‖(c t - seg L.s L.center v t) + (seg L.s L.center v t - seg L.s L.center v u)‖ ≺[B] r :=
      by vgrow [he t ht,seg_gap L.center hv h]
    simpa only [sub_add_sub_cancel] using this
  ugrow [g.norm,line_small hv hs]

end Lab

/-! ## A finite-order criterion -/

structure Spot (s : Scale) (g₀ g₁ : Met) (D : X → ℝ) (z : Z) : Prop where
  data : LocalData s g₀ g₁ D (posCLM z)
  tests : ∀ y, ‖y - posCLM z‖ ≤ s.r ^ (0.09 : ℝ) → Test s g₀ g₁ y
  lower : s.K⁻¹ ≤ ‖z.2.2‖
  upper : ‖z.2.2‖ ≤ s.K

/-- Small average, also on segments with small position error. -/
def Assay (l : ℕ) (s : Scale) (z : Z) (H : Z → E) : Prop :=
  ∀ (v : Z), ‖v‖ ≤ s.K → ‖posCLM v‖ = 1 →
  ∀ (c : ℝ → Z), ContinuousOn (fun t => H (c t)) band →
    (∀ t ∈ band, ‖c t - Lab.seg s z v t‖ ≤ s.r ^ (1.2 : ℝ)) →
    ‖∫ t in (0:ℝ)..1, H (c t)‖ ≤ (s.K ^ l)⁻¹

def Passes (l m : ℕ) : Prop :=
  ∀ s g₀ g₁ D z, Scale.Good s m → (m : ℝ) ≤ s.K → Spot s g₀ g₁ D z →
    Assay l s z (fderiv ℝ (fieldError g₀ g₁ (Scene.tool.statCorr g₀ g₁ s D)))

lemma Rich.K_power {m : Hy ℕ} {s : Hy Scale} (h : Rich s m) (l : ℕ) :
    s.K^l ≐[fund s] 1 := by
  induction l with
  | zero => simp only [pow_zero]; ugrow []
  | succ l ih => simp only [pow_succ]; ugrow [ih,h.K_bound]

lemma Lab.assay (L : Lab) (l : ℕ) :
    Ev (Assay l L.s L.center (fderiv ℝ L.scene.err)) := by
  simp only [Assay,ev_forall,ev_imp]
  intro v hv hpos c hc he
  have d := L.curve_small (by ugrow [hv,L.rich.K_bound]) hpos c hc fun t ht =>
    by ugrow [he t ht,L.pos,L.small]
  ugrow [d,L.rich.K_power l,show Ev (0 < L.s.K^l) from L.rich.K_pos.mono fun p => pow_pos p _]

theorem passes (l : ℕ) : ∀ᶠ m in atTop, Passes l m := by
  refine eventually_iff_near.mpr fun m hm => ?_
  simp only [Passes,ev_forall,ev_imp]
  intro s g₀ g₁ D z hg hk hp
  have h : Rich s m := ⟨hm,hk,hg⟩
  have lo : Ev (s.K⁻¹ ≤ ‖z.2.2‖) := hp.mono fun p => p.lower
  have hi : Ev (‖z.2.2‖ ≤ s.K) := hp.mono fun p => p.upper
  let L : Lab := {
    s := s
    m := m
    rich := h
    scene := ⟨g₀,g₁,D,fun _ => s.r⟩
    q₀ := pack.symm z
    input := h.point_input (hp.mono fun p => p.data)
    momentum := show ‖z.2.2‖ ≐[fund s] 1 by ugrow [lo,hi,h.K_bound,h.K_pos]
    tests := fun _ hy => (hp.and hy).mono fun ⟨p,m⟩ => p.tests _ m
  }
  have a : Ev (Assay l s (pack (pack.symm z))
      (fderiv ℝ (fieldError g₀ g₁ (Scene.tool.statCorr g₀ g₁ s D)))) :=
    L.assay l
  simpa only [pack.apply_symm_apply] using a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
