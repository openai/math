module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.WriteSunRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Realise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun.Timeline
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Cutting off the ray integral

We compare the local emitter to the quartic bill on a core. We cut
off the ray integral in spacetime — on a short time slab
— and therefore have to pay a *kick*. This is still expressed via
oscillatory integrals here; later we'll compare it directly to the
intended launch.

The slab field (`Input.blanket`) covers one page of one writing
job. It's a sum of `veil`s indexed by harmonics; these are the real
parts of `beam`, cut off in time and space.

Organization:

* Data; in particular the `eraser` itself. `multiplier` is the
  outer amplitude.
* Ordinary identities (no pricing): in particular the
  dictionary with the Driver's `EvalAt` test, expressed via the
  mixed-coordinate `packet` feeding both `loud` (the source we
  solved for in Ray) and `Contact` (the Driver's formula).
* Geometric groundwork. Besides the emission region (`Body`) we
  work in an elongated region `Local` where we compute everything
  including the launch term; support even outside `Local` is
  controlled (`Nest`).
* `Tone` estimates: first on `Body`, comparing the harmonic part
  of the bill (`invoice`, `charged` combine Driver with the
  dictionary); then `veil` itself (`veil_support`, `veil_type`);
  finally its residual on `Local` (`effect`).
* `Folio` estimates sum over harmonics. See `price` (the emitter
  pays the quartic bill), `blanket_type`, `blanket_dead`, and
  `repay`:
  `L blanket` equals the scaled target minus the launch (`crossing`
  times the same multiplier).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Ultra Param Tagged Cal Code Feas Low Bridge Stab
open EAlg (SymIx)
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open Micro (cis)
open Filter MeasureTheory
open scoped Topology ContDiff

def twice : (SymIx → ℂ) →L[ℝ] (SymIx → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := real2
    map_add' := by intros; ext; simp [real2, mul_add]
    map_smul' := by intros; ext; simp [real2, mul_left_comm]
  }

lemma twice_price [Scale] {a : Hy ℝ} {v : Hy (SymIx → ℂ)} (h : Cost a v) :
    Cost a (twice v) :=
  Cost.sunPi fun j => (Cost.const 2).mul_left (h.sunAp j).re

/-! ## Data -/

section

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver] [Palette]

namespace Input
variable [UIdx] (i : Input)

abbrev mark := gateMark i.k i.l
abbrev obs := tvy i.k i.l

def multiplier (p : ℤ) :=
  K i.k i.l p ^ (-(rates (cal.labelStack i.k)).m) * darkScale i.k i.l

/-- Unscaled, real. -/
def target (p : ℤ) (z : Point4) :=
  twice (∑ n ∈ harmonics i.k, i.loud p n z)

/-- Also unscaled and real, the launch waves when expressed as
oscillatory integrals in emitter coordinates. -/
def toss (p : ℤ) (b : Bool) (z : Point4) :=
  twice (∑ n ∈ harmonics i.k, i.volley p n (i.kick b) z)

/-- Ramp coordinate (absolute time input). -/
abbrev clock := Timeline.coord i.k (gateTime i.k i.l)

def hood (t : ℝ) := 1 - step (i.clock t)

def crossing (p : ℤ) (t : ℝ) (z : Point4) :=
  (i.w .ramp)⁻¹ •
    (tick (i.clock t) • i.toss p false z + tock (i.clock t) • i.toss p true z)

def small := h i.k ^ (0.5 * ρ)
def tight := h i.k ^ (0.065 : ℝ)

def crop (x : V 4) : ℝ :=
  (wheel (i.tight⁻¹ * i.obs x 1)).re * ∏ j, (wheel (i.small⁻¹ * x j)).re

def veil (p : ℤ) (n : Harm) (X : V 4) :=
  i.crop (X-i.mark) • twice (i.hood (X 0) • i.beam p n (i.obs (X-i.mark)))

def blanket (p : ℤ) : Fld :=
  i.multiplier p • (∑ n ∈ harmonics i.k, i.veil p n)

end Input

def player : Hy (ℤ → Lane → Fld → Input) := fun k l f => ⟨k,l,rd k l f⟩

@[instance_reducible]
def eraser : Erase where
  slab := fun k l f => (player k l f).blanket

end

/-! ## General utilities -/

section
variable [Scale] [Fact Scale.Ok]

lemma step_typed (s : Hy ℝ) : Typed 0 0 step s := by
  by_cases h : Ev (s < 1)
  · exact Typed.zero.congr (h.mono fun hs =>
      (gt_mem_nhds hs).mono fun _ hx => step_zero hx.le)
  by_cases g : Ev (2 < s)
  · exact (Typed.sunLit (.const 1)).congr (g.mono fun gs =>
      (lt_mem_nhds gs).mono fun _ hx => step_one hx.le)
  have hs : Ev (s ∈ slit) :=
    ((ev_not.mpr h).and (ev_not.mpr g)).mono fun e => ⟨le_of_not_gt e.1, le_of_not_gt e.2⟩
  exact (Warm.of_compact (.const slit) (.of_forall (by intro; exact isCompact_Icc)) hs).typed
    (.const step) (.of_forall (fun _ _ => step_smooth.contDiffAt))

private lemma lowJet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : Hy E} {g : Hy (E → F)}
    (h : Typed 1 (-20) g z) :
    Jet 2 0 (-1000) g z := by
  refine (h.jet (.const _)).mono_each (.of_forall ?_)
  intro _ i hi
  have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  linarith

lemma pole_shift {t t' a : Hy ℝ} (h : hh ^ price .pole ≲[sub] t) (e : Cost a (t'-t))
    (ha : Std YY a) (lt : Ev (price .pole < a)) :
    hh ^ price .pole ≲[sub] t' := by
  have hn := h.trans (Budget.SameOrder.abs_self _).2
  have p : ‖t'-t‖ ≺[sub] ‖t‖ := fun he =>
    e.strict (.base (price .pole)) lt ha (by upar) (hn.trans he)
  exact (hn.trans (Budget.SameOrder.norm_of_close p).2).trans (Budget.SameOrder.abs_self _).1

omit [Fact Scale.Ok] in
private lemma win_price {a z t : Hy ℝ} (ht : ExactCost a t) (hz : Ev (|t⁻¹ * z| ≤ 2)) :
    Cost a z :=
  (ht.cost.mul_right ((Cost.const 2).of_le hz)).congr
    (ht.pos.mono fun h => mul_inv_cancel_left₀ h.ne' _)

end

private lemma smooth_add_up {κ : Type} {s : Finset κ} {g : κ → Fld}
    (h : ∀ k ∈ s, ContDiff ℝ ∞ (g k)) :
    ContDiff ℝ ∞ (∑ k ∈ s, g k) := by
  rw [show (∑ k ∈ s, g k) = fun y => ∑ k ∈ s, g k y from funext fun _ => Finset.sum_apply ..]
  exact .sum h

section

variable [Clock] [Drum]

variable [UIdx] (f : Fld) (x : V 4)

lemma wave_smul (a : ℝ) (g : Fld) :
    lWave f (a • g) x = a • lWave f g x := by
  unfold lWave
  rw [EAlg.j2_smul, WJ.LC.resid_smul]

lemma wave_zero :
    lWave f 0 x = 0 := by
  simpa using wave_smul f x 0 0

lemma wave_dead {g : Fld} (h : g =ᶠ[𝓝 x] 0) :
    lWave f g x = 0 := by
  unfold lWave
  rw [WJ.j2_congr h]
  exact wave_zero ..

lemma wave_sum {κ : Type} (s : Finset κ) (g : κ → Fld)
    (h : ∀ k ∈ s, ContDiff ℝ ∞ (g k)) :
    lWave f (∑ k ∈ s, g k) x = ∑ k ∈ s, lWave f (g k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wave_zero]
  | @insert k s hk ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih h.2]
    have w : ContDiff ℝ ∞ (∑ k ∈ s, g k) := smooth_add_up h.2
    unfold lWave
    rw [EAlg.j2_add ((h.1.of_le (by decide)).contDiffAt)
      ((w.of_le (by decide)).contDiffAt), WJ.LC.resid_add]
end

-- Here and below use a common context across groups of internal lemmas:
-- the data constructors above and final assembly statements at cutsets
-- aren't elaborated in this scope.

set_option linter.unusedSectionVars false

section

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver] [Palette]

/-! ## Elementary identities in the two coordinates -/

namespace Input

variable [UIdx] (i : Input) (p : ℤ) (n : Harm)

abbrev note := ell i.k i.l n

def tagsAt (z y : V 4) : Tags :=
  fun j l => i.thread p n j l (if j = 0 then z 0 else i.canvas.U j y)

def varsAt (z y : V 4) : Quad.Vars → ℝ
  | .x j => y j * (i.w .emit)⁻¹
  | .v => z 1 * (i.w .v)⁻¹
  | .recip => i.w .pole / z 0
  | .angle j => i.note n j

/-- The amplitude, with emission coordinate and Eulerian
displacement as separate parameters. -/
def wash (z y : V 4) :=
  i.cell.eval (i.varsAt n z y) (i.tagsAt p n z y)

abbrev swatch (x : V 4) := i.tagsAt p n (i.obs x) x

abbrev carpet [Glow] (f : Fld) := leaf i.k i.l f p (fun _ => n)

def phaseAt (z y : V 4) :=
  let x := ν i.k i.l n
  i.high n z + (x 0 * i.canvas.U 1 y + x 1 * i.canvas.U 2 y)

def packet (z y : V 4) :=
  i.osc (z 0) • cis (i.phaseAt n z y) • i.wash p n z y

def carriers (x : V 4) :=
  ∑ j, i.canvas.carrier (h i.k) i.tilting (i.note n) j x

abbrev Contact (x : V 4) :=
  i.cell.source i.canvas (h i.k) i.tilting (i.note n) x (i.swatch p n x)

lemma paint_identity (x) : i.swatch p n x = paintTags i.k i.l p n x := by
  funext j l
  unfold swatch tagsAt thread paintTags
  split <;> rfl

lemma vars_obs (hw : i.canvas.write) (x) :
    i.canvas.vars (h i.k) (i.note n) x = i.varsAt n (i.obs x) x := by
  funext j
  cases j <;> simp only [Quad.Canvas.vars, Quad.Canvas.spread, hw, ite_true,
    varsAt, div_eq_mul_inv] <;> rfl

lemma vars_pull (z) :
    i.returning (i.node n (z 0) z) = i.varsAt n z (i.pull z) := by
  funext j
  cases j with
  | x => rw [returning, emit_node]; rfl
  | angle => exact return_angle ..
  | v | recip => rfl

lemma packet_pull (z) : i.packet p n z (i.pull z) = i.loud p n z := by
  have e : i.phase n z = i.phaseAt n z (i.pull z) := by
    rw [phase, angular, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct, Fin.sum_univ_two]
    rfl
  simp only [packet, wash, loud, Ray.sample, ray, force, location_atTime,
    tx_sp, e]
  rw [← i.vars_pull]
  rfl

lemma contact_eq (hw : i.canvas.write) (x) :
    h i.k • i.Contact p n x =
      i.osc (i.obs x 0) • cis (i.carriers n x) • i.wash p n (i.obs x) x := by
  unfold Contact Quad.Cell.source
  rw [vars_obs i n hw, smul_smul,
    show h i.k * (i.canvas.T x / h i.k ^ 2) = i.canvas.T x * (h i.k)⁻¹ by
      have := (h_pos i.k).ne'; field_simp,
    ← Complex.coe_smul]
  rfl

lemma carriers_gap (e : Q i.k n = 1 + i.tilting ⬝ᵥ i.note n) (x) :
    i.carriers n x - i.phaseAt n (i.obs x) x =
      Q i.k n / h i.k * ((∑ j, Hb.sign j * i.canvas.U j x) -
        i.a * i.canvas.V x * i.canvas.T x) := by
  have lin (j) :
      i.canvas.carrier (h i.k) i.tilting (i.note n) j x =
        Q i.k n / h i.k * (Hb.sign j * i.canvas.U j x) +
        Quad.harm (ν i.k i.l n) j * i.canvas.U j x := by
    rw [Quad.Canvas.carrier, add_mul, ← e]
    congr 1
    · ring
    congr 1
    fin_cases j <;> simp [Quad.harm, note, ell, (Real.rpow_pos_of_pos (h_pos i.k) _).ne']
  simp only [carriers, lin, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ang :
      (∑ j, Quad.harm (ν i.k i.l n) j * i.canvas.U j x) =
      ν i.k i.l n 0 * i.canvas.U 1 x + ν i.k i.l n 1 * i.canvas.U 2 x := by
    simp [Fin.sum_univ_four, Quad.harm]
  simp only [phaseAt, high, show i.obs x 0 = i.canvas.T x from rfl,
    show i.obs x 1 = i.canvas.V x from rfl, ang]
  ring

lemma swatch_arg (hw : i.canvas.write) (x j k) :
    i.swatch p n x j k = i.thread p n j k (i.canvas.arg j x) := by
  simp only [swatch, tagsAt, Quad.Canvas.arg, hw, true_and]
  split <;> rfl

lemma w_tag (hw : i.canvas.write) (j) : h i.k ^ i.canvas.tagPower j = i.w (tagWidth j) := by
  simp only [Quad.Canvas.tagPower, tagWidth, hw, ite_true]
  split <;> rfl

variable {j : Fin 4}

lemma swatch_cd (hw : i.canvas.write) (ha : ContDiff ℝ ∞ (i.canvas.arg j))
    (hb : ContDiff ℝ ∞ (i.B p n)) (k) :
    ContDiff ℝ ∞ (fun x => i.swatch p n x j k) := by
  simp only [i.swatch_arg p n hw]
  exact (thread_cd hb _ _).comp ha

lemma chain (hw : i.canvas.write) (ha : ContDiff ℝ ∞ (i.canvas.arg j))
    (hb : ContDiff ℝ ∞ (i.B p n)) (k d y) :
    pd d (fun y => i.swatch p n y j k) y =
      (pd d (i.canvas.arg j) y / h i.k ^ i.canvas.tagPower j) • i.swatch p n y j (k+1) := by
  simp only [i.swatch_arg p n hw, i.w_tag hw]
  exact Input.pd_thread hb (ha.differentiable (by simp) y) ..

end Input

/-! ## Elementary cutoff calculus -/

namespace Input

variable [UIdx] (i : Input)

lemma clock_add (x) : i.clock ((i.mark + x) 0) = x 0 / i.w .ramp := by
  simp only [clock, Timeline.coord_eq, Pi.add_apply, mark, gateTime, add_sub_cancel_left]
  rfl

lemma clock_deriv (t) : HasDerivAt i.clock (i.w .ramp)⁻¹ t := Timeline.coord_deriv ..

lemma hood_deriv (t) :
    deriv i.hood t = -(tick (i.clock t) * (i.w .ramp)⁻¹) :=
  ((step_deriv _).comp t (i.clock_deriv t) |>.const_sub 1).deriv

lemma hood_two (t) :
    iteratedDeriv 2 i.hood t = -(tock (i.clock t) * (i.w .ramp)⁻¹ * (i.w .ramp)⁻¹) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext i.hood_deriv]
  exact (((tick_deriv _).comp t (i.clock_deriv t)).mul_const _).neg.deriv

lemma hood_cd : ContDiff ℝ ∞ i.hood :=
  contDiff_const.sub (step_smooth.comp (by unfold clock Timeline.coord; fun_prop))

lemma crop_cd (h : ContDiff ℝ ∞ i.obs) : ContDiff ℝ ∞ i.crop := by
  unfold crop
  have := wheel_smooth
  fun_prop

lemma veil_cd (h : ContDiff ℝ ∞ i.obs)
    {p n} (hb : ContDiff ℝ ∞ (i.beam p n)) : ContDiff ℝ ∞ (i.veil p n) :=
  ((i.crop_cd h).comp (contDiff_id.sub contDiff_const)).smul
    (twice.contDiff.comp ((i.hood_cd.comp (show ContDiff ℝ ∞ (fun x : V 4 => x 0) from by fun_prop)).smul
      (hb.comp (h.comp (contDiff_id.sub contDiff_const)))))

omit [Brushes] [Quad.Driver] in
lemma crop_one (h : Continuous i.obs) (x)
    (hx : ∀ j, |i.small⁻¹ * x j| < 1)
    (hv : |i.tight⁻¹ * i.obs x 1| < 1) :
    i.crop =ᶠ[𝓝 x] fun _ => 1 := by
  have a (j) : ∀ᶠ y in 𝓝 x, wheel (i.small⁻¹ * y j) = 1 :=
    (show ContinuousAt (fun y : V 4 => i.small⁻¹ * y j) x
        from (continuous_const.mul (continuous_apply j)).continuousAt).eventually
      (wheel_center (hx j))
  have b : ∀ᶠ y in 𝓝 x, wheel (i.tight⁻¹ * i.obs y 1) = 1 :=
    (show ContinuousAt (fun y => i.tight⁻¹ * i.obs y 1) x by fun_prop).eventually
      (wheel_center hv)
  filter_upwards [eventually_all.mpr a, b] with y ha hb
  simp [crop, ha, hb]

lemma thickness (h : Continuous i.obs) {p n x}
    (hq : ¬ i.veil p n =ᶠ[𝓝 (i.mark+x)] 0) :
    (¬i.beam p n =ᶠ[𝓝 (i.obs x)] 0) ∧
    (∀ j, |i.small⁻¹ * x j| ≤ 2) ∧ |i.tight⁻¹ * i.obs x 1| ≤ 2 ∧
    x 0 ≤ 2 * i.w .ramp := by
  have d : Tendsto (fun y => y-i.mark) (𝓝 (i.mark+x)) (𝓝 x) := by
    simpa using! (continuous_id.sub (continuous_const (y := i.mark))).tendsto (i.mark+x)
  refine ⟨fun hb => hq ?_, fun j => ?_, ?_, ?_⟩
  · have e : ∀ᶠ y in 𝓝 (i.mark+x), i.beam p n (i.obs (y-i.mark)) = 0 :=
      d.eventually (h.continuousAt.eventually hb)
    filter_upwards [e] with y hy
    simp [veil, hy]
  · by_contra! he
    apply hq
    have e : ∀ᶠ y in 𝓝 x, wheel (i.small⁻¹ * y j) = 0 :=
      (show ContinuousAt (fun y : V 4 => i.small⁻¹ * y j) x
        from (continuous_const.mul (continuous_apply j)).continuousAt).eventually (wheel_out he)
    filter_upwards [d.eventually e] with y hy
    simp only [veil, crop]
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero, zero_smul]
    · rfl
    · rw [hy]; rfl
  · by_contra! he
    apply hq
    have e : ∀ᶠ y in 𝓝 x, wheel (i.tight⁻¹ * i.obs y 1) = 0 :=
      (show ContinuousAt (fun y => i.tight⁻¹ * i.obs y 1) x by fun_prop).eventually (wheel_out he)
    filter_upwards [d.eventually e] with y hy
    simp [veil, crop, hy]
  · by_contra! he
    apply hq
    have e : 2 < i.clock ((i.mark+x) 0) := by
      rw [clock_add]; exact (lt_div_iff₀ (i.w_pos _)).mpr he
    have b : ∀ᶠ y in 𝓝 (i.mark+x), 2 < i.clock (y 0) :=
      (continuous_apply 0).continuousAt.eventually
        ((i.clock_deriv _).continuousAt.eventually (lt_mem_nhds e))
    filter_upwards [b] with y hy
    simp [veil, hood, step_one hy.le]

end Input

namespace Input
variable [UIdx] (i : Input) (p : ℤ) (n : Harm)

def action (z : Point4) :=
  (i.st z).act (jet (i.beam p n) z)

def run (t : ℝ) (z : Point4) :=
  (i.st z).run i.hood t (jet (i.beam p n) z)

def launch (t : ℝ) (z : Point4) :=
  (i.w .ramp)⁻¹ •
    (tick (i.clock t) • i.volley p n (i.kick false) z +
      tock (i.clock t) • i.volley p n (i.kick true) z)

lemma early {t : ℝ} (h : i.clock t < 1) (z) :
    i.run p n t z - (i.loud p n z - i.launch p n t z) =
    i.hood t • (i.action p n z - i.loud p n z) := by
  have hm : i.clock t ∉ slit := fun hm => h.not_ge hm.1
  simp only [launch, run, Stencil.run, hood_deriv, hood_two, tick_zero hm, tock_zero hm]
  simp [hood, step_zero h.le, action]

lemma high_identity {z : Point4} (t : ℝ)
    (h₁ : (i.st z).com (jet (i.beam p n) z) = i.volley p n (i.kick false) z)
    (h₂ : (i.st z).d • i.beam p n z = i.w .ramp • i.volley p n (i.kick true) z)
    (l : i.loud p n z = 0) :
    i.run p n t z - (i.loud p n z - i.launch p n t z) =
    i.hood t • (i.action p n z - i.loud p n z) := by
  rw [run, Stencil.run, h₁,
    show (jet (i.beam p n) z).1.1 = i.beam p n z from rfl, h₂, hood_deriv, hood_two,
    neg_smul, neg_smul, smul_smul, inv_mul_cancel_right₀ (i.w_pos _).ne',
    launch, action, l, smul_add, sub_zero]
  simp only [smul_smul, mul_comm _ (i.w .ramp)⁻¹]
  abel

end Input

/-- No launch obligation when the clock is outside the transition. -/
lemma Input.crossing_off [UIdx] (i : Input) (p : ℤ) {t} (h : i.clock t ∉ slit) (z) :
    i.crossing p t z = 0 := by
  simp [crossing, tick_zero h, tock_zero h]

end

/-! ## Domains

Coordinates `X` are absolute; `x = X − mark`. The core size
`Body` below is where we can compare `target` to the bill, and
`Local` will contain the rest of the region of interest on the
slab.
-/

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
variable [Palette] [Low.Program] [Pitch] [PaletteOK]

variable [Scale] [Fact Scale.Ok] {i : Hy Input} {p : Hy ℤ} {q : Hy ℝ} {n : Hy Harm}
variable {x y : Hy (V 4)}

/-- Slightly enlarged core in emitter coordinates. -/
structure Body (i : Hy Input) (x : Hy (V 4)) : Prop where
  size : Cost (price .emit) x
  v : Cost (price .v) (i.obs x 1)
  t : hh ^ price .pole ≲[sub] i.obs x 0

/-- Near the gate on the scale of launch. -/
structure Local (i : Hy Input) (x : Hy (V 4)) : Prop where
  size : Cost ρ x
  v : Cost 0.07 (i.obs x 1)
  y : Cost (price .emit) (sp (sp (i.obs x)))

lemma Body.patch (b : Body i x) : Patch x := b.size.mono (by upar)

lemma Local.patch (l : Local i x) : Patch x := l.size.mono (by upar)

lemma Valid.obs_price {a : Hy ℝ} (v : Valid i) (h : Cost a x) (ha : Ev (0 ≤ a)) :
    Cost a (i.obs x) :=
  (v.arena.tvy_poly.lip_zero v.arena.tvy_zero (h.mono ha).bound_one).trans h

lemma Local.slit (l : Local i x) (v : Valid i) : Slit (i.obs x) where
  time := (v.obs_price l.size (by upar)).sunAp 0
  v := l.v.mono (by upar)
  y := l.y

lemma Body.unit (b : Body i x) : Cost 0 x := b.size.mono (by upar)

lemma Body.safe (b : Body i x) : Ev (i.obs x 0 ≠ 0) :=
  b.t.nz ((ExactCost.base _).pos.mono fun h => h.ne')

lemma Body.move (b : Body i x) (v : Valid i) (h : Mic 0.1 x y) : Body i y := by
  have d : Cost 0.1 (y-x) := h.2
  have e : Cost 0.1 (i.obs y - i.obs x) :=
    (v.arena.tvy_poly.lip_one
      (b.unit.of_diff (d.mono (by upar))).bound_one b.unit.bound_one).trans d
  exact ⟨b.size.of_diff (d.mono (by upar)), b.v.of_diff ((e.sunAp 1).mono (by upar)),
    pole_shift b.t (e.sunAp 0) (by upar) (by upar)⟩

namespace Valid

lemma v_err (v : Valid i) (h : Patch x) :
    Cost (100*A) (i.obs x 1 - (jobRed i.k i.l).V (i.mark + x)) :=
  (v.arena.red h).sunAp 1

lemma t_err (v : Valid i) (h : Patch x) :
    Cost (100*A) (i.obs x 0 - (jobRed i.k i.l).T (i.mark + x)) :=
  (v.arena.red h).sunAp 0

lemma y_err (v : Valid i) (h : Patch x) :
    Cost (100*A) (sp (sp (i.obs x)) - (jobRed i.k i.l).Y (i.mark + x)) :=
  (v.arena.red h).sunSp.sunSp

theorem core (v : Valid i)
    (h : Core i.k i.l (0.87 * δ) 0.07 (1.08 * δ) (i.mark + x)) :
    Body i x ∧ Local i x := by
  have hx : Cost (0.87*δ) x := (Cost.of_bound h.mic.2).congr (.of_forall (add_sub_cancel_left _ _))
  have hp : Patch x := hx.mono (by upar)
  have hv := (Cost.of_real h.v).of_diff ((v.v_err hp).mono (by upar))
  refine ⟨⟨hx.mono (by upar), hv.mono (by upar), pole_shift ?_ (v.t_err hp)
    (by upar) (by upar)⟩, hx.mono (by upar), hv,
    (v.obs_price hx (by upar)).sunSp.sunSp.mono (by upar)⟩
  exact ((ExactCost.base _).cost.mono (by upar)).real.trans h.t

lemma away (v : Valid i) (h : Patch x)
    (y : Cost (price .cut) (sp (sp (i.obs x))))
    (away : ¬Collar i.k i.l (i.mark + x)) :
    Cost 0.08 (i.obs x 1) := by
  apply Cost.of_diff _ ((v.v_err h).mono (by upar))
  apply Cost.of_real
  have hy : Cost (0.87*δ) ((jobRed i.k i.l).Y (i.mark+x)) :=
    (y.mono (by upar)).of_diff ((v.y_err h).symm.mono (by upar))
  by_contra hn
  exact away ⟨hy, by ugrow [hn]⟩

lemma back_to_core (v : Valid i) (s : Season q)
    (w : Wet i q (i.obs x)) (l : Local i x)
    (away : ¬Collar i.k i.l (i.mark + x)) :
    Core i.k i.l (0.875*δ) 0.071 (1.075*δ) (i.mark + x) := by
  have hc := w.tight v s ((l.slit v).size.mono (by upar)) (l.slit v).v
  have hx : Cost (price .cut) x := (v.arena.size l.patch).trans hc
  have hv := v.away l.patch hc.sunSp.sunSp away
  have ht := w.time.shift s ((v.t_err l.patch).symm.mono (by upar))
  exact ⟨Mic.of_pos (by upar) (by upar) ((hx.mono (by upar)).of_eq
      (.of_forall (add_sub_cancel_left _ _))),
    ((hv.of_diff ((v.v_err l.patch).symm.mono (by upar))).mono (by upar)).real,
    ((ExactCost.base _).cost.mono (by upar [s.bounds])).real.trans ht.same.2⟩

lemma above (v : Valid i) (h : Local i x) (s : Season q)
    (late : Ev (i.w .ramp ≤ x 0)) :
    Summit q (i.obs x 0) := by
  intro t b
  obtain ⟨u, hu, c, hu'⟩ := v.arena.time
  have hy : Cost (price .emit) (sp (i.obs x)) := Cost.sunTx (h.v.mono (by upar)) h.y
  have e : Cost (2*ρ) (i.obs x 0 - u * x 0) :=
    Cost.of_real ((hu' h.patch).trans
      ((((h.size.sunAp 0).pow (.const 2)).mono (by upar)).add (hy.norm.mono (by upar))).real)
  have eu : ExactCost 0 u :=
    (.of_same (.const zero_lt_one) hu ⟨c.1.mono level_le_sub, c.2.mono level_le_sub⟩)
  have f := ((b.cost.mono (by upar [s.bounds])).sub e).lt (eu.mul (v.width .ramp))
    (by upar) (by upar) (by upar)
  filter_upwards [f, late, hu] with _ hf hl hp
  linarith only [hf, mul_le_mul_of_nonneg_left hl hp.le]

lemma early_size (v : Valid i) (s : Season q) (h : Cost (0.5 * ρ) x)
    (hv : Cost (price .v) (i.obs x 1))
    (hy : Cost (price .cut) (sp (sp (i.obs x))))
    (endTime : Ev (x 0 ≤ 2 * i.w .ramp))
    {t : Hy ℝ} (b : Band q t) (ht : Ev (t ≤ i.obs x 0)) :
    Cost ρ x := by
  obtain ⟨u, hu, c, hu'⟩ := v.arena.time
  have p : Patch x := h.mono (by upar)
  have z : Cost ρ (sp (i.obs x)) := Cost.sunTx (hv.mono (by upar)) (hy.mono (by upar))
  have e : Cost ρ (i.obs x 0 - u * x 0) :=
    Cost.of_real ((hu' p).trans
      ((((h.sunAp 0).pow (.const 2)).mono (by upar)).add z.norm).real)
  refine (v.arena.size p).trans ?_
  have f := e.add ((Cost.of_real_one (c.1.mono level_le_sub)).mul_left
    ((Cost.const 2).mul_left (v.width .ramp).cost))
  have time : Cost ρ (i.obs x 0) := by
    apply Cost.of_le ((b.cost.abs.mono (by upar [s.bounds])).add f.abs)
    filter_upwards [hu, endTime, ht] with _ hu' end' ht'
    rw [Real.norm_eq_abs]
    have d := mul_le_mul_of_nonneg_left end' hu'.le
    apply abs_le.mpr
    have h₁ := (neg_abs_le t).trans ht'
    have h₂ := (show i.obs x 0 ≤ (i.obs x 0 - u*x 0) + u * (2 * i.w .ramp) by
      linarith only [d]).trans (le_abs_self _)
    exact ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans h₁,
      h₂.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  exact time.sunTx z

end Valid

/-! ## The gate cut -/

namespace Valid

lemma hood (v : Valid i) (t : Hy ℝ) :
    Typed ρ 0 i.hood t :=
  (Typed.sunLit (.const 1)).sub ((step_typed _).comp_centered
    (Timeline.coord_typed v.job.year (gateTime i.k i.l) t))

lemma small (v : Valid i) :
    ExactCost (0.5 * ρ) i.small :=
  (v.hCost.rpow (by upar)).shift (.of_forall (one_mul _))

lemma tight (v : Valid i) :
    ExactCost 0.065 i.tight :=
  (v.hCost.rpow (by upar)).shift (.of_forall (one_mul _))

lemma obs_cd (v : Valid i) :
    Ev (ContDiff ℝ ∞ i.obs) :=
  poly_cd v.arena.tvy_poly

lemma crop_one (v : Valid i) (l : Local i x) :
    Ev (i.crop =ᶠ[𝓝 x] fun _ => 1) := by
  have a : Ev (∀ j, |i.small⁻¹ * x j| < 1) :=
    ev_forall.mpr fun j => (v.small.inv.cost.mul (l.size.sunAp j)).norm_lt
      (.const zero_lt_one) (by upar) (by upar) (by upar)
  have b : Ev (|i.tight⁻¹ * i.obs x 1| < 1) :=
    (v.tight.inv.cost.mul l.v).norm_lt (.const zero_lt_one) (by upar) (by upar) (by upar)
  filter_upwards [v.obs_cd,a,b] with _ h ha hb
  exact i.crop_one h.continuous x ha hb

lemma crop_typed (v : Valid i) (hx : Cost ρ x) (hy : Cost 0.065 (i.obs x 1)) :
    Typed 0.1 0 i.crop x := by
  have win {g : Hy (V 4 → ℝ)} (h : Typed 0.1 0 g x) :
      Typed 0.1 0 (fun y => (wheel (g y)).re) x := by
    exact ((wheel_typed _).comp (f := g) h).map Complex.reCLM
  have a (j : Fin 4) : Typed 0.1 0 (fun y => (wheel (i.small⁻¹ * y j)).re) x := by
    apply win
    exact ((Typed.sunLit v.small.inv.cost).mul ((Typed.id hx).apply j)).mono
      (by upar) (by upar)
  have t : Typed 0.1 0.065 (fun y => i.obs y 1) x :=
    ((Typed.sunPoly v.arena.tvy_poly (hx.mono (by upar))).apply 1).sunHeight hy (by upar) (by upar)
  have b : Typed 0.1 0 (fun y => (wheel (i.tight⁻¹ * i.obs y 1)).re) x := by
    apply win
    exact ((Typed.sunLit v.tight.inv.cost).mul t).mono_cost (by upar)
  unfold Input.crop
  simp only [Fin.prod_univ_four]
  exact (b.mul ((((a 0).mul (a 1)).mul (a 2)).mul (a 3))).mono_cost (by upar)

end Valid

/-! ## Support

Even when a sharp peak is present, support is confined to the launch
scale. No angular cancellation is needed for this. -/

structure Nest (i : Hy Input) (x : Hy Point4) : Prop where
  size : Cost ρ x
  v : Cost 0.065 (i.obs x 1)
  y : Cost (price .cut) (sp (sp (i.obs x)))

lemma Nest.slit (n : Nest i x) (v : Valid i) : Slit (i.obs x) where
  time := (v.obs_price n.size (by upar)).sunAp _
  v := n.v.mono (by upar)
  y := n.y.mono (by upar)

lemma Nest.better (n : Nest i x) (v : Valid i)
    (away : ¬Collar i.k i.l (i.mark + x)) :
    Local i x :=
  ⟨n.size, (v.away (n.size.mono (by upar)) n.y away).mono (by upar), (n.slit v).y⟩

/-! ## Playback on actual input -/

variable [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [StampOK] [ListenAPI] [Glow] [GlowOK] [TraceOK] [Quartic] [Quad.DriverAgrees]

structure Actual (i : Hy Input) (f : Hy Fld) : Prop where
  valid : ValidN f
  reader : Ev (i.m = rd i.k i.l f)

variable {f : Hy Fld}

theorem play {k : Hy ℤ} {l : Hy Lane} (j : Job k l) (u : ValidN f)
    (hp : Ev (p ∈ pages (dest k))) (hq : PageExp k p q) :
    Actual (player k l f) f ∧ Folio (player k l f) p q := by
  refine ⟨⟨u, .of_forall rfl⟩, ⟨j, fun x => ?_⟩, hp, hq⟩
  exact (ListenAPI.rd_cost j (ListenAPI.valid_reads u) x).mono (.of_forall le_rfl) (by upar)

lemma Actual.reads (a : Actual i f) (v : Valid i) : ReadsJob i.k i.l i.m f := by
  intro X ht hx
  have ht' := ht.add v.mark.time_lim
  simp only [sub_add_sub_cancel] at ht'
  filter_upwards [a.reader, ListenAPI.rd_plateau v.job hx ht' f] with _ e h
  rw [e]; exact h.symm

lemma Folio.multiplier (s : Folio i p q) : Cost (q*S-16) (i.multiplier p) :=
  (((Cost.of_real (s.job.inkScale s.page s.pitch)).div s.hCost).mono (by upar)).congr
    (.of_forall (mul_div_cancel_right₀ _ (h_pos _).ne'))

/-! ## Comparing phases and tags -/

namespace Input

variable [UIdx] (i : Input)

lemma scene_eq : Quad.scene i.gate i.c = i.canvas := by
  unfold Quad.scene c
  rw [write_label]
  rfl

end Input

namespace Tone

variable (r : Tone i p q n)
include r

lemma tagsAt {g : Hy (V 4 → V 4)} (hg : Typed 0 0 g y) (hy : Cost 0 y)
    (j : Hy (Fin 4)) {l : Hy ℕ} (hl : Std Quad.driverLvl l) :
    Typed 0.1 (threadPrice j) (fun y => i.tagsAt p n (g y) y j l) y := by
  have a (j : Fin 4) : Typed 0.1 (threadPrice j) (fun y => i.tagsAt p n (g y) y j l) y := by
    have t : Typed 0 0 (fun y => if j = 0 then g y 0 else i.canvas.U j y) y := by
      by_cases e : j = 0
      · simp only [ite_eq_left e]; exact hg.apply _
      · simp only [ite_eq_right e]; exact Typed.sunPoly (r.arena.U_poly j) hy
    exact (r.thread_comp t _ (hl.mono (by decide))).mono_p (by upar)
  obtain ⟨k,e⟩ := finite_eq j
  exact ((a k).congr_cost (e.mono fun e => congrArg threadPrice e.symm)).sunEq
    (e.mono fun e => by rw [e])

lemma varsAt (b : Body i x) (by' : Body i y) :
    Typed 0.1 0 (i.varsAt n (i.obs x)) y := by
  refine Typed.pi ?_
  intro j
  cases j with
  | x j =>
    have t := (Typed.id by'.size).apply j
    exact (t.mul (.sunLit (r.width _).inv.cost)).mono (by upar) (by upar)
  | v =>
    exact .sunLit ((b.v.mul (r.width _).inv.cost).mono (by upar))
  | recip =>
    apply Typed.sunLit (Cost.of_real_one _)
    change (i.w .pole / i.obs x 0) ≲[sub] 1
    ugrow [(r.width .pole).upper, b.t]
  | angle j =>
    have h := Cost.of_bound ((ell_bound r.job r.harm).mono level_le_sub)
    exact .sunLit ((h.sunAp j).mono (by upar))

lemma coord (b : Body i x) : Cost 0 (i.obs x) :=
  r.obs_price b.unit (.of_forall le_rfl)

lemma wash (b : Body i x) (by' : Body i y) :
    Typed 0.1 (-18) (i.wash p n (i.obs x)) y := by
  refine Typed.pi fun c => ?_
  apply ((r.cell c).typed (by decide) (r.varsAt b by')
    (t := i.tagsAt p n (i.obs x)) threadPrice
    (fun j _ _ hl => r.tagsAt (.sunLit (r.coord b)) by'.unit j hl)).congr_cost
  exact .of_forall (by simp [threadPrice])

lemma packet (b : Body i x) (by' : Body i y) :
    Typed 0.1 (-19) (i.packet p n (i.obs x)) y := by
  have pose (j : Fin 2) (k : Fin 4) :
      Typed 0 (-(1.01*α)) (fun y => ν i.k i.l n j * i.canvas.U k y) y :=
    ((Typed.sunLit
      ((Cost.of_bound ((ν_bound r.job r.harm).mono level_le_sub)).sunAp j)).mul
      (Typed.sunPoly (r.arena.U_poly k) by'.unit)).congr_cost (.of_forall (add_zero _))
  have phase : Typed 0.1 0 (fun y => cis (i.phaseAt n (i.obs x) y)) y := by
    have cheap : Cost 0 (cis (i.high n (i.obs x))) :=
      (Cost.const (1:ℝ)).of_norm_eq (.of_forall (by simp))
    apply ((Typed.sunLit cheap).mul
      (((pose 0 1).add (pose 1 2)).cis_finer (q := 0.1) (by upar) (by upar))).mono_cost
      (b := 0) (by upar) |>.sunEq
    exact .of_forall (funext fun _ => (Micro.cis_add _ _).symm)
  exact ((Typed.sunLit (r.osc ((r.coord b).sunAp 0))).csmul
    (phase.csmul (r.wash b by'))).mono_cost (by upar)

lemma phase_shift (b : Body i x) :
    Cost (99*A) (cis (i.carriers n x) - cis (i.phaseAt n (i.obs x) x)) := by
  have hf := ((Cost.of_real_one r.octave.1).div r.hCost).mul (r.arena.signed b.patch)
  have d : Cost (99*A) (i.carriers n x - i.phaseAt n (i.obs x) x) :=
    (hf.mono (by upar)).of_eq ((Q_eq r.job).mono fun e => i.carriers_gap _ (e _) _)
  exact d.of_norm_le (.of_forall (Micro.norm_cis_sub_le _ _))

/-- The contact amplitude given by Driver corresponds to the upper
boundary of the ray integral. -/
lemma contact (b : Body i x) :
    Cost (90*A) (h i.k • i.Contact p n x - i.loud p n (i.obs x)) := by
  have d : Cost (90*A) (h i.k • i.Contact p n x - i.packet p n (i.obs x) x) := by
    apply (((r.osc ((r.coord b).sunAp 0)).smul
      ((r.phase_shift b).smul (r.wash b b).sunVal)).mono (by upar)).congr
    filter_upwards [r.mark.write] with _ hw
    rw [sub_smul, smul_sub, i.contact_eq p n hw]; rfl
  have e : Mic (100*A) x (i.pull (i.obs x)) :=
    Mic.of_pos (by upar) (by upar) (r.arena.left b.patch)
  have m := Typed.sunMove e (fun y hy => r.packet b (b.move r.toValid (hy.mono (by upar))))
  simp only [Input.packet_pull] at m
  exact d.tri (m.symm.mono (by upar))

/-! ## Playing back the bill -/

lemma ball (a : Actual i f) : SignalBall (-20) (i.carpet p n f) := by
  intro j
  by_cases e : j = 0
  · simp only [Input.carpet, leaf, ite_eq_left e]
    exact (GlowOK.first r.job a.valid r.page r.harm).1.ch
  · simp only [Input.carpet, leaf, ite_eq_right e]
    exact (GlowOK.rest r.job a.valid e r.harm).1.ch

lemma leaf_gap (b : Body i x) (a : Actual i f) (j : Fin 4) :
    Cost (2*A) (i.carpet p n f j (i.canvas.mark + x) -
      (i.coat j).leaf i.canvas (h i.k) i.tilting (i.note n) x (i.swatch p n x) j) := by
  refine Cost.sunPi fun c => ?_
  apply (Cost.of_bound (TraceOK.approx r.job a.valid r.page r.harm j c b.size b.v.real b.t)).of_eq
  filter_upwards [a.reader, r.mark.canvas_mark] with _ e ec
  unfold Input.coat Quad.Cell.leaf
  change i.canvas.mark = _ at ec
  rw [e, ec, Input.paint_identity, ← Complex.coe_smul, smul_comm]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, apply_ite Complex.ofReal,
    Complex.ofReal_pow, Complex.ofReal_one, ← mul_assoc]
  rfl

lemma arg_cd (j : Fin 4) : Ev (ContDiff ℝ ∞ (i.canvas.arg j)) := by
  filter_upwards [poly_cd r.arena.T_poly, poly_cd (r.arena.U_poly j)] with _ ht hu
  unfold Quad.Canvas.arg
  split
  · exact ht
  · exact hu

lemma evaluation (b : Body i x) (a : Actual i f) :
    Quad.EvalAt i.canvas (h i.k) i.tilting (i.note n) x (i.swatch p n) i.coat (i.carpet p n f) where
  vars := ((r.varsAt b b).sunVal.of_eq (r.mark.write.mono fun w => i.vars_obs n w x)).bound_one
  safe := b.safe
  typed j k hk := by
    constructor
    · filter_upwards [r.mark.write, r.arg_cd j, r.smooth] with _ hw ha hb
      exact (i.swatch_cd _ _ hw ha hb _).contDiffAt
    · refine (r.tagsAt (Typed.sunPoly r.arena.tvy_poly b.unit) b.unit j hk).mono ?_ ?_
      · filter_upwards [r.mark.write] with _ hw
        rw [Quad.Canvas.blur, ite_eq_left hw]
        norm_num
      · unfold threadPrice; split <;> exact .of_forall (by norm_num)
  chain j k _ := by
    filter_upwards [r.mark.write, r.arg_cd j, r.smooth] with _ hw ha hb
    exact .of_forall fun _ _ => i.chain _ _ hw ha hb ..
  leaf j := ((r.leaf_gap b a j).mono (by upar)).bound

lemma invoice (b : Body i x) (a : Actual i f) :
    Cost (1.99*A) (qRoot f (i.carpet p n f) (i.mark + x) - i.Contact p n x) := by
  have here : Quad.ReaderHere (Quad.scene i.gate i.c).mark (h i.k) i.m f := by
    intro X ht hx
    apply a.reads r.toValid X _ hx
    refine Budget.Bound.trans (.of_ev_eq ?_) ht
    filter_upwards [r.mark.canvas_mark] with _ ec
    rw [Input.scene_eq, ec]
    rfl
  have hz : ∀ y : Hy (V 4), Mic 0.1 x y →
      Quad.EvalAt (Quad.scene i.gate i.c) (h i.k) i.tilting (i.note n) y
        (i.swatch p n) i.coat (i.carpet p n f) := by
    simp only [Input.scene_eq]
    exact fun _ h => r.evaluation (b.move r.toValid h) a
  apply (Cost.of_bound (Quad.DriverAgrees.eval (g := i.gate) (c := i.c)
    (run r.job) r.read a.valid here r.coat (.const _) (r.ball a) hz)).congr
  filter_upwards [r.mark.canvas_mark] with _ ec
  rw [Input.scene_eq, ec]
  rfl

lemma charged (b : Body i x) (a : Actual i f) :
    Cost (1.99*A)
      (h i.k • qRoot f (i.carpet p n f) (i.mark + x) - i.loud p n (i.obs x)) := by
  have h := (r.hCost.cost.mono (b := 0) (by upar)).smul_left (r.invoice b a)
  simp only [smul_sub] at h
  exact h.tri ((r.contact b).mono (by upar))

end Tone

lemma Folio.price (s : Folio i p q) (a : Actual i f) (b : Body i x) :
    Cost (q*S + 1.98*A)
      (bill i.k i.l f p (i.mark + x) - i.multiplier p • i.target p (i.obs x)) := by
  have each :
      Cost (-1 + 1.99*A)
        ((∑ n ∈ harmonics i.k, h i.k • qRoot f (i.carpet p n f) (i.mark + x)) -
         ∑ n ∈ harmonics i.k, i.loud p n (i.obs x)) :=
    Cost.sum_big_diff s.count fun _ hn => (s.tone hn).charged b a
  apply ((s.multiplier.smul (twice_price each)).mono (by upar)).congr
  exact .of_forall (by
    simp only [bill, inkScale, map_sub, smul_sub, ← Finset.smul_sum, map_smul, smul_smul,
      Pi.smul_apply]
    intro _
    rw [show ∀ f x, twiceReal f x = twice (f x) from fun _ _ => rfl, Finset.sum_apply]
    rfl)

lemma Folio.off_core (s : Folio i p q) (l : Local i x)
    (away : ¬Collar i.k i.l (i.mark + x))
    (off : ¬ Core i.k i.l (0.875*δ) 0.071 (1.075*δ) (i.mark + x)) :
    Ev (i.target p (i.obs x) = 0) := by
  have zero : Ev (∀ n ∈ harmonics i.k, i.loud p n (i.obs x) = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hn =>
      by_contra fun h => off (s.back_to_core s.season ((s.tone hn).loud_support h) l away)
  filter_upwards [zero] with _ e
  rw [Input.target, Finset.sum_eq_zero e, map_zero]

/-! ## Global support of the field -/

namespace Tone

variable (r : Tone i p q n)
include r

lemma veil_support (h : ¬ Ev (i.veil p n =ᶠ[𝓝 (i.mark + x)] 0)) : Nest i x := by
  have d := ((ev_not.mpr h).and r.obs_cd).mono
    (fun d => i.thickness d.2.continuous d.1)
  obtain ⟨t, ht, w⟩ := r.beam_support (ev_not.mp (d.mono fun h => h.1))
  have b : Band q t := w.time
  have hx : Cost (0.5*ρ) x := .sunPi fun j => win_price r.small (d.mono fun h => h.2.1 j)
  have hv : Cost 0.065 (i.obs x 1) := win_price r.tight (d.mono fun h => h.2.2.1)
  have vg : Cost (price .v) (i.obs x 1) := hv.mono (by upar)
  have p := w.tight r.toValid r.season ((b.cost.mono (by upar [r.bounds])).sunTx
    ((r.obs_price hx (by upar)).sunSp.mono (by upar))) vg
  have y : Cost (price .cut) (sp (sp (i.obs x))) := p.sunSp.sunSp
  exact ⟨r.early_size r.season hx vg y (d.mono fun h => h.2.2.2) b ht, hv, y⟩

lemma veil_cd : Ev (ContDiff ℝ ∞ (i.veil p n)) :=
  (r.obs_cd.and r.beam_cd).mono fun h => i.veil_cd h.1 h.2

lemma veil_type :
    Typed q (-18) (i.veil p n) (i.mark + x) := by
  by_cases e : Ev (i.veil p n =ᶠ[𝓝 (i.mark+x)] 0)
  · exact Typed.zero.congr e
  have l := r.veil_support e
  have gx := (l.size.mono (b := 0) (by upar))
  have u : Typed 0 0 i.obs x := Typed.sunPoly r.arena.tvy_poly gx
  have wave := (r.beam_typed (l.slit r.toValid)).precomp_zero (f := i.obs)
    (by upar [r.bounds]) u.center
  have crop := (r.crop_typed l.size l.v).mono_p (q := q) (by upar [r.bounds])
  have shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : Hy (V 4 → E)} {a : Hy ℝ} (h : Typed q a g x) :
      Typed q a (fun X => g (X-i.mark)) (i.mark+x) := by
    simp only [sub_eq_neg_add]
    apply Typed.shift
    simp only [neg_add_cancel_left]
    exact h
  have hood := (r.hood ((i.mark+x) 0)).mono_p (q := q) (by upar [r.bounds])
    |>.comp_centered (f := fun x : V 4 => x 0) ((Typed.id_sub (p := q)).apply 0)
  exact ((shift crop).smul ((hood.smul (shift wave)).map twice)).mono_cost (by upar)

end Tone

/-! ## Residual

At an observation time, either we're above emission (in the
region where the clock has advanced to cutoff or beyond) or
the cutoff is identically one. In both cases, up to our error,

    L veil = twice (loud − launch).

We do this one harmonic at a time.
-/

variable [Drum] [StencilAccurate]

namespace Tone
variable (r : Tone i p q n)
include r

lemma run_cost (l : Local i x) :
    Cost (8*A)
      (i.run p n ((i.mark+x) 0) (i.obs x) -
        (i.loud p n (i.obs x) - i.launch p n ((i.mark+x) 0) (i.obs x))) := by
  have z := l.slit r.toValid
  apply ((r.hood ((i.mark+x) 0)).sunVal.smul_left (r.res z)).of_eq
  by_cases h : Ev (i.clock ((i.mark+x) 0) < 1)
  · exact h.mono fun h => i.early p n h _
  have top := r.above l r.season ((ev_not.mpr h).mono fun h => by
    rw [Input.clock_add] at h
    exact (one_le_div (i.w_pos _)).mp (le_of_not_gt h))
  filter_upwards [r.com z top, r.two z top, r.loud_summit top] with _ h₁ h₂ hz
  exact i.high_identity p n _ h₁ h₂ hz

lemma run_law (a : Actual i f) (l : Local i x) :
    Cost (1.98*A)
      (lWave f (i.veil p n) (i.mark+x) -
        twice (i.run p n ((i.mark+x) 0) (i.obs x))) := by
  apply (StencilAccurate.agrees r.job r.read a.valid (a.reads r.toValid)
    (F := i.veil p n) (χ := i.hood) (g := i.beam p n) (X := i.mark+x)
    _ _ _ _).congr
  · exact .of_forall (by
      simp only [Input.mark, add_sub_cancel_left]
      intro; rfl)
  · simp only [Input.mark, add_sub_cancel_left]; exact l.patch
  · filter_upwards [r.crop_one l] with _ h
    have d : Tendsto (fun y => y-i.mark) (𝓝 (i.mark+x)) (𝓝 x) := by
      simpa using! (continuous_id.sub (continuous_const (y := i.mark))).tendsto (i.mark+x)
    filter_upwards [d.eventually h] with y hy
    rw [Input.veil, hy, one_smul]; rfl
  · exact lowJet ((r.hood _).mono (by upar) (by upar))
  · simp only [Input.mark, add_sub_cancel_left]
    exact lowJet ((r.beam_typed (l.slit r.toValid)).mono (by upar [r.bounds]) (by upar))

lemma effect (a : Actual i f) (l : Local i x) :
    Cost (1.98*A)
      (lWave f (i.veil p n) (i.mark+x) -
        twice (i.loud p n (i.obs x) - i.launch p n ((i.mark+x) 0) (i.obs x))) :=
  (r.run_law a l).tri (((twice_price (r.run_cost l)).mono (by upar)).congr
    (.of_forall (map_sub _ _ _)))

end Tone

/-! ## Summing -/

namespace Folio

variable (s : Folio i p q)
include s

lemma waves_cd : Ev (∀ n ∈ harmonics i.k, ContDiff ℝ ∞ (i.veil p n)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hn => (s.tone hn).veil_cd

lemma blanket_cd : Ev (ContDiff ℝ ∞ (i.blanket p)) := by
  filter_upwards [s.waves_cd] with _ h
  exact contDiff_const.smul (smooth_add_up h)

lemma blanket_type :
    Typed q (0.999*S) (i.blanket p) (i.mark+x) := by
  have t := Typed.sum (x := i.mark+x) (f := i.veil p)
    (fun _ hn => (s.tone hn).veil_type) s.count.real
  exact (((Typed.sunLit s.multiplier).smul t).mono_cost (by upar [s.bounds])).sunEq
    (.of_forall (funext fun _ => by simp [Input.blanket, Finset.sum_apply]))

lemma blanket_dead (b : ¬ Nest i x) :
    Ev (i.blanket p =ᶠ[𝓝 (i.mark+x)] 0) := by
  have z : Ev (∀ n ∈ harmonics i.k, i.veil p n =ᶠ[𝓝 (i.mark+x)] 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hn =>
      by_contra fun h => b ((s.tone hn).veil_support h)
  filter_upwards [z] with _ h
  filter_upwards [(eventually_all_finset _ (p := fun n y => i.veil p n y = 0)).mpr h] with y hy
  rw [Input.blanket, Pi.smul_apply, Finset.sum_apply, Finset.sum_eq_zero hy, smul_zero]
  rfl

lemma blanket_support (h : Ev (i.blanket p (i.mark+x) ≠ 0)) :
    Mic (0.45*ρ) i.mark (i.mark+x) := by
  have g : Nest i x :=
    by_contra fun b => ev_not.mp h ((s.blanket_dead b).mono fun e => e.self_of_nhds)
  exact Mic.of_pos (by upar) (by upar)
    ((g.size.mono (by upar)).of_eq (.of_forall (add_sub_cancel_left ..)))

lemma dead_wave (b : ¬ Nest i x) :
    Ev (lWave f (i.blanket p) (i.mark+x) = 0) :=
  (s.blanket_dead b).mono fun h => wave_dead _ _ h

/-- The launch obligation after erasing the real slab field. -/
theorem repay (l : Local i x) (a : Actual i f) :
    Cost (q*S + 1.97*A)
      (lWave f (i.blanket p) (i.mark+x) - i.multiplier p •
        (i.target p (i.obs x) - i.crossing p ((i.mark+x) 0) (i.obs x))) := by
  have e :
      Cost (-1 + 1.98*A)
        ((∑ n ∈ harmonics i.k, lWave f (i.veil p n) (i.mark+x)) -
          ∑ n ∈ harmonics i.k, twice
            (i.loud p n (i.obs x) - i.launch p n ((i.mark+x) 0) (i.obs x))) :=
    Cost.sum_big_diff s.count fun _ hn => (s.tone hn).effect a l
  apply ((s.multiplier.smul e).mono (by upar)).congr
  filter_upwards [s.waves_cd] with _ h
  rw [Input.blanket, wave_smul, wave_sum _ _ _ _ h, smul_sub]
  simp only [Input.launch, ← map_sum, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, map_sub, map_smul, map_add]
  rfl

end Folio

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Sun.eraser

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun
