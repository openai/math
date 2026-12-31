module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll.RollListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Scale calibration of the interior linearized equation (Cg2.2)

Rolling normally changes the field representation; at the background with
calibrated bias, the field stays identical. The linearized equation with adjustment
is then exactly unchanged. In detail:

* The difference of environments is solely in the log-scale gradient jet.
* Adjustment is by subtracting a smooth scalar of time in the scale component,
  updated according to the *unadjusted* scale-channel readings.
* This scalar is locally constant at sensing times in every cell. So it does not
  affect sensing X or C, and the new scale readings are the **differences** needed
  to drive precisely the corresponding log-scale evolution.
* Thus the differences of the two state perturbations are in a null direction
  of the local equation by algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Filter Set WJ EAlg EAlg.Reduced
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

/-! ## Footprint and regularity -/

lemma footprint_recv (r : Roll) : footprint r.recv ⊆ {z | rad (sp z) ≤ 1 / 16} := by
  have H : Function.support r.recv.uncurry ⊆
      {z | ‖sp z‖ ≤ 1 / 32} ∪ {z | 1 - 1 / 32 ≤ ‖sp z‖} := by
    intro z (hz : r.recv _ (sp z) ≠ 0)
    rcases lt_or_ge ‖sp z‖ (1 - 1 / 32) with h | h; swap
    · exact Or.inr h
    have hh : bump (sp z) ≠ 0 :=
      fun e => hz (by rw [recv, kernel_eq h, e, mul_zero, zero_smul])
    left
    refine (pi_norm_le_iff_of_nonneg (by rarith)).mpr fun i => ?_
    have hi := mem_step (by rarith : (0 : ℝ) < 1 / 32)
      ((Finset.prod_ne_zero_iff.mp hh) i (Finset.mem_univ i))
    exact (Real.norm_of_nonneg hi.1).trans_le hi.2
  rintro z ⟨hz, hc⟩
  have continuous_sp : Continuous (@sp 3) := by unfold sp; fun_prop
  rcases closure_minimal H
    ((isClosed_le continuous_sp.norm continuous_const).union
      (isClosed_le continuous_const continuous_sp.norm)) hz with h | h
  · change ‖sp z‖ ≤ 1 / 32 at h
    have hs := Real.sqrt_lt' (by rarith : (0 : ℝ)<2) |>.mpr (by rarith : (3 : ℝ) < 2 ^ 2)
    apply (rad_le _).trans
    push_cast
    rarith [hs * norm_nonneg (sp z), h]
  · have : ‖sp z‖ ≤ 1 / 2 := (mem_closedBall_zero_iff.mp hc)
    change 1 - 1 / 32 ≤ ‖sp z‖ at h
    exfalso
    rarith [this, h]

lemma Valid.paint_smooth {r : Roll} (h : r.Valid) (δ : ℤ → ℝ) (k : ℕ∞) :
    (r.paint δ).Smooth k where
  dell := ⟨contDiff_const, fun _ _ _ => rfl⟩
  lam := ⟨contDiff_const, fun _ _ _ => rfl⟩
  recv := {
    cd := h.smooth_recv.of_le (WithTop.coe_le_coe.mpr le_top)
    per := fun t x n => by
      change r.recv t _ = r.recv t x
      have e : kernel (x + Micro.grid n) = kernel x := isPeriodic_kernel x n
      simp only [recv, e] }
  send := ⟨h.smooth_send.of_le (WithTop.coe_le_coe.mpr le_top), fun _ _ _ => rfl⟩

/-! ## Scale actuation -/

variable {r : Roll} {s : Setup}

def column (r : Roll) : Ground Param := fun t x => (0, r.send.j1 t x, 0)

lemma scaleWire_shrink (s : Setup) : s.shrink.scaleWire = 0 := by
  have he (t x) : s.shrink.paint.send.j1 t x = 0 :=
    Prod.ext rfl (show grad (fun _ => (0 : X)) (tx t x) = 0 by funext i; simp [grad, pd])
  funext t x
  rw [Scene.scaleWire, he]
  rfl

lemma act_add (δ : ℤ → ℝ) {m n : Signals ℝ} (hx : m.x = n.x) (hc : m.c = n.c)
    (ha : s.na = 0 ∨ m.a = n.a) (t x) :
    (r.scene s δ).act m t x = s.shrink.act n t x +
      m.scale (slabNo s.span t) • r.column t x := by
  have he : push s.span s.na s.shrink.AWire m.a t x =
      push s.span s.na s.shrink.AWire n.a t x := by
    rcases ha with h | h
    · simp [push, h]
    rw [h]
  simp only [Scene.act, hx, hc, Pi.add_apply, scaleWire_shrink, Pi.zero_apply,
    smul_zero, add_zero]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl he) rfl

namespace Valid
variable (h : r.Valid)
include h

lemma rate_local (j : ℤ) {t : ℝ}
    (ht : t - j * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :
    r.rate =ᶠ[𝓝 t] fun z => deriv r.rise (z - j * r.T) := by
  filter_upwards [(continuousAt_id.sub_const _).eventually (isOpen_Ioo.eventually_mem ht)]
    with z hz
  simpa [add_sub_cancel] using h.rate_eq j hz

lemma rate_quiet (j : ℤ) {t : ℝ}
    (ht : t - j * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8))
    (hn : t - j * r.T ∉ Icc (r.eighth 5) (r.eighth 7)) :
    r.rate =ᶠ[𝓝 t] 0 := by
  apply (h.rate_local j ht).trans
  filter_upwards [(continuousAt_id.sub_const _).eventually
    (isClosed_Icc.isOpen_compl.eventually_mem hn)] with z hz
  exact not_not.mp fun he => hz (mem_step h.rise_gap he)

lemma column_window {t x} (hne : r.column t x ≠ 0) (j : ℤ)
    (ht : t - j * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :
    t - j * r.T ∈ Icc (r.eighth 5) (r.eighth 7) := by
  by_contra hn
  have hh := h.rate_quiet j ht hn
  have c : Tendsto (fun z : X => z 0) (𝓝 (tx t x)) (𝓝 t) := by
    simpa using (continuous_apply (0 : Ix)).tendsto (tx t x)
  have ee : r.send.uncurry =ᶠ[𝓝 (tx t x)] fun _ => 0 := by
    filter_upwards [c.eventually hh] with z (hz : r.rate (z 0) = 0)
    simp [Ground.uncurry, send, hz]
  apply hne
  rw [column, ← Ground.uncurry_tx r.send.j1, Ground.uncurry_j1, j1_congr ee]
  suffices j1 (fun _ => (0 : X)) (tx t x) = 0 by rw [this]; rfl
  refine Prod.ext rfl ?_
  funext i
  simp [j1, grad, pd]

lemma cell_peak {t : ℝ} {j : ℤ} (ht : t - j * r.T ∈ Icc (r.eighth 5) (r.eighth 7)) :
    cycle r.span t = r.last j := by
  unfold eighth at ht
  rw [cycle_eq_iff h.span_pos, h.last_start]
  exact ⟨by rarith [ht.1, h.span_pos], by rarith [ht.2, h.span_pos]⟩

lemma column_cell {t x} (hne : r.column t x ≠ 0) :
    cycle r.span t = r.last (cycle r.T t) :=
  h.cell_peak (h.column_window hne _ (h.phase_open _))

lemma env_add (D : Doctrine) (hs : s.span = r.span)
    (δ : ℤ → ℝ) (u : Ground G) {t : ℝ} {j : ℤ}
    (ht : t - j * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) (x) :
    D.env (r.scene s δ) u t x = D.env s.shrink u t x +
      (r.listen u j - δ j) • r.column t x := by
  have e := act_add (r := r) (s := s) δ (m := D.signals (r.scene s δ) u)
    (n := D.signals s.shrink u) rfl rfl (Or.inr rfl) t x
  simp only [Doctrine.env, Pi.add_apply, e, ← add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  by_cases h0 : r.column t x = 0
  · rw [h0, smul_zero, smul_zero]
  have he : slabNo s.span t = r.last j := by
    rw [hs]
    exact h.cell_peak (h.column_window h0 _ ht)
  rw [he]
  change ((r.scene s δ).readScale u _ - r.bias δ _) • _ = _
  rw [h.readScale hs, h.bias_last, h.bias_last]

end Valid

def heart (r : Roll) (s : Setup) (u : Ground G) : Scene :=
  r.scene s (r.listen u)

namespace Valid
variable (h : r.Valid)
include h

lemma heart_periodic (hs : s.span = r.span) (hp : s.Periodic r.T)
    {u : Ground G} (hu : Function.Periodic u r.T) :
    (r.heart s u).Periodic r.T :=
  h.periodic hs hp fun _ => h.listen_periodic hu _ _

section
variable (hs : s.span = r.span) (u : Ground (Ten ℝ))
include hs

lemma heart_env : (r.heart s u).env u = s.shrink.env u := by
  funext t x
  unfold Scene.env heart
  simpa only [sub_self, zero_smul, add_zero] using h.env_add orthodox hs (r.listen u) u
    (show t - (cycle r.T t : ℝ) * r.T ∈ _ from h.phase_open t) x

lemma heart_state : (r.heart s u).state u = s.shrink.state u := by
  unfold Scene.state Doctrine.state
  have he := h.heart_env hs u
  unfold Scene.env at he
  rw [he]

lemma heart_F : (r.heart s u).F u = s.shrink.F u := by
  unfold Scene.F Doctrine.eval
  have he := h.heart_state hs u
  unfold Scene.state at he
  rw [he]

lemma heart_lc : (r.heart s u).lc u = s.shrink.lc u := by
  unfold Scene.lc Doctrine.lc
  have he := h.heart_state hs u
  unfold Scene.state at he
  rw [he]

lemma heart_C : (r.heart s u).C u = s.shrink.C u := by
  unfold Scene.C Doctrine.Cfull
  have he := h.heart_env hs u
  unfold Scene.env at he
  rw [he]

end

/-! ## Scale jets -/

lemma deriv_trail_local (b : ℤ → ℝ) (j : ℤ) {t}
    (ht : t - j * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) :
    deriv (r.trail b) t = r.rate t * (b j - b (j - 1)) := by
  rw [h.deriv_trail]
  by_cases h0 : r.rate t = 0
  · rw [h0, zero_mul, zero_mul]
  have hpeak : t - j * r.T ∈ Icc (r.eighth 5) (r.eighth 7) :=
    not_not.mp fun hn => h0 (h.rate_quiet _ ht hn).self_of_nhds
  rw [← h.cycle_div, h.cell_peak hpeak, h.last_div]

end Valid

lemma grad_time {f : ℝ → ℝ} {x : X} (hf : DifferentiableAt ℝ f (x 0)) :
    grad (fun y => f (y 0)) x = deriv f (x 0) • Pi.single 0 1 := by
  funext i
  change pd _ _ _ = _
  rw [pd_fun_comp hf (differentiableAt_apply 0 x), pd_proj]
  by_cases h : i = 0
  · simp [h]
  · simp [h, Ne.symm h]

lemma j1_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : X → E) (x) : j1 (c • f) x = c • j1 f x :=
  Prod.ext rfl (funext fun _ => pd_const_smul c)

lemma Valid.grad_trail {r : Roll} (h : r.Valid) (b : ℤ → ℝ) (j : ℤ) {t}
    (ht : t - j * r.T ∈ Ioo (-(r.span / 8)) (r.T + r.span / 8)) (x) :
    (2 : ℝ) • j1 (grad fun y => r.trail b (y 0)) (tx t x)
      = (b j - b (j - 1)) • r.send.j1 t x := by
  rw [← Ground.uncurry_tx r.send.j1, Ground.uncurry_j1, ← j1_smul, ← j1_smul]
  apply j1_congr
  have c : Tendsto (fun z : X => z 0 - j * r.T) (𝓝 (tx t x)) (𝓝 (t - j * r.T)) := by
    simpa using!
      ((continuous_apply (0: Ix)).sub (continuous_const (y := j * r.T))).tendsto (tx t x)
  filter_upwards [c.eventually (isOpen_Ioo.eventually_mem ht)] with z hz
  simp only [Pi.smul_apply, grad_time ((h.smooth_trail b).differentiable (by decide) _),
    h.deriv_trail_local b j hz, Ground.uncurry, send, smul_smul]
  congr 1
  ring

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Vec ℝ → E} {x : Vec ℝ}

lemma j2_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f - g) x = j2 f x - j2 g x := by
  refine Prod.ext (Prod.ext rfl (funext fun _ =>
    pd_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)))) ?_
  funext i j
  have he : pd j (f - g) =ᶠ[𝓝 x] pd j f - pd j g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with _ h k
    exact pd_sub (h.differentiableAt (by decide)) (k.differentiableAt (by decide))
  exact he.pd_eq.trans (pd_sub
    ((hf.pd j (show 1 + 1 ≤ _ by decide)).differentiableAt one_ne_zero)
    ((hg.pd j (show 1 + 1 ≤ _ by decide)).differentiableAt one_ne_zero))

end

/-! ## Null direction for local reduced equation -/

local notation "Z" => (Param × Jet1 G)
local notation "Z₂" => (Param × Jet2 G)

private lemma fderiv_C_shift' (z : Z) (f) :
    fderiv ℝ C z (shift₁ f) = 0 := by
  by_cases hd : DifferentiableAt ℝ C z
  · exact fderiv_affine hd fun t => by rw [← shift₁_smul, C_shift, smul_zero, add_zero]
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

private lemma fderiv_C_scale (z : Z) (a : ℝ) :
    fderiv ℝ C z (0, a • slot, 0) = 0 := by
  have he : shift₁ ((a, 0), 0) = (0, a • slot, 0) := by
    simp only [shift₁, shift]
    simp
    exact ⟨rfl, rfl⟩
  rw [← he, fderiv_C_shift']

/-! ## Sensors -/

namespace Valid
variable (h : r.Valid)
include h

lemma trail_first (b : ℤ → ℝ) {n : ℤ} {t} (ht : t ∈ first r.span n) :
    r.trail b =ᶠ[𝓝 t] fun _ => b (cycle r.T t - 1) := by
  let j := cycle r.T t
  have hn : n ≤ r.last j := by
    by_contra! hn
    have hk : (r.last j : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have ht' : t < j * r.T + r.T := ((cycle_eq_iff h.pos).mp rfl).2
    rarith [h.last_start j, hk * h.span_pos, ht', ht.1]
  have h1 : t - j * r.T < r.eighth 5 := by
    have hk : (n : ℝ) ≤ r.last j := by exact_mod_cast hn
    unfold eighth
    rarith [hk * h.span_pos, h.span_pos, h.last_start j, ht.2]
  have c : ContinuousAt (fun z => z - j * r.T) t := continuousAt_id.sub_const _
  filter_upwards [c.eventually (isOpen_Ioo.eventually_mem (h.phase_open t)),
    c.eventually (gt_mem_nhds h1)] with z hz hz'
  have e := h.trail_eq b j hz
  rwa [h.rise_zero (le_of_lt hz'), zero_mul, add_zero, add_sub_cancel] at e

lemma dlocal_first (δ : ℤ → ℝ) (u m : Ground G) {n : ℤ} {t}
    (ht : t ∈ first r.span n) (x) :
    (r.scene s δ).dlocalC u (r.adjust m) t x = s.shrink.dlocalC u m t x := by
  let a := r.listen m (cycle r.T t - 1)
  have he : (r.adjust m).uncurry =ᶠ[𝓝 (tx t x)] fun y => m.uncurry y - a • slot := by
    have c : Tendsto (fun y : X => y 0) (𝓝 (tx t x)) (𝓝 t) := by
      simpa using (continuous_apply (0 : Ix)).tendsto (tx t x)
    filter_upwards [c.eventually (h.trail_first (r.listen m) ht)] with y hy
    simp only [Ground.uncurry, adjust, hy, a]
  have e : ((0, (r.adjust m).j1 t x) : Z) = (0, m.j1 t x) - (0, a • slot, 0) := by
    rw [← Ground.uncurry_tx (r.adjust m).j1, ← Ground.uncurry_tx m.j1,
      Ground.uncurry_j1, Ground.uncurry_j1, j1_congr he]
    simp [j1]
    exact funext fun _ => pd_sub_const _
  change fderiv ℝ C _ (0, (r.adjust m).j1 t x) = _
  rw [e, map_sub, fderiv_C_scale, sub_zero]
  rfl

lemma readC_adjust (hs : s.span = r.span) (δ : ℤ → ℝ) (u m : Ground G) :
    s.readC ((r.scene s δ).dlocalC u (r.adjust m)) = s.readC (s.shrink.dlocalC u m) := by
  funext n i
  unfold Setup.readC senses sample
  rw [hs]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have e := h.dlocal_first (s := s) δ u m ht
  simp only [e]

end Valid

lemma readX_adjust (r : Roll) {p} (ht : s.Timed p) (m : Ground G) :
    s.readX (r.adjust m) = s.readX m := by
  funext n i
  unfold Setup.readX senses
  congr 1
  funext t x
  rw [adjust, dotProduct_sub, dotProduct_smul, dotProduct_comm _ slot, slot_dot,
    ht.scale, smul_zero, sub_zero]

/-! ## Invariance -/

lemma shrink_env_pot (s : Setup) (u : Ground G) (t x) :
    (s.shrink.env u t x).2.2.2 = 0 := by
  simp only [Scene.env, Doctrine.env, Scene.act, Pi.add_apply, push, Prod.snd_add,
    Prod.snd_sum, Prod.smul_snd, Scene.XWire, Scene.CWire, Scene.AWire, Scene.scaleWire,
    Prod.snd_zero, smul_zero, Finset.sum_const_zero, add_zero]
  rfl

namespace Valid

variable (h : r.Valid) (hs : s.span = r.span) {p : ℝ} (ht : s.Timed p) (ha : s.na = 0)
include h hs ht ha

lemma denv_adjust (δ : ℤ → ℝ) (u m : Ground G) {t : ℝ}
    (hm : r.Audible m (cycle r.T t)) (x) :
    (r.scene s δ).denv u (r.adjust m) t x = s.shrink.denv u m t x +
      (0, (2 : ℝ) • j1 (grad fun z => r.trail (r.listen m) (z 0)) (tx t x), 0) := by
  rw [h.grad_trail _ _ (h.phase_open t) x]
  refine (act_add δ (m := (r.scene s δ).dsignals u (r.adjust m))
    (n := s.shrink.dsignals u m) (r.readX_adjust ht m)
    (h.readC_adjust hs δ u m) (Or.inl ha) t x).trans ?_
  refine congrArg₂ (· + ·) rfl ?_
  rw [← h.listen_adjust hm]
  change (r.scene s δ).readScale (r.adjust m) _ • _ = _
  rw [h.readScale hs, hs]
  calc
    _ = r.listen (r.adjust m) (cycle r.T t) • r.column t x := by
      by_cases he : r.column t x = 0
      · rw [he, smul_zero, smul_zero]
      have he' : slabNo r.span t = _ := h.column_cell he
      rw [he', h.bias_last]
    _ = _ := by simp only [column, Prod.smul_mk, smul_zero]

variable (u : Ground (Ten ℝ)) {m : Ground (Ten ℝ)} {t : ℝ} {x : V 3}
variable (hm : r.Audible m (cycle r.T t)) (hcd : ContDiffAt ℝ 2 m.uncurry (tx t x))
include hm hcd

lemma adjust_tangent :
    ((r.heart s u).denv u (r.adjust m) t x, (r.adjust m).j2 t x) =
      (s.shrink.denv u m t x, m.j2 t x) -
        shift (j2 (fun z => r.trail (r.listen m) (z 0)) (tx t x)) := by
  have hh : ContDiffAt ℝ 2 (fun z => r.trail (r.listen m) (z 0)) (tx t x) :=
    (((h.smooth_trail _).of_le (by decide)).comp (contDiff_apply ℝ ℝ _)).contDiffAt
  rw [shift_j2 hh, heart, h.denv_adjust hs ht ha _ u m hm]
  refine Prod.ext ?_ ?_
  · simp [sub_eq_add_neg]
  · simp only [Prod.snd_sub]
    rw [← Ground.uncurry_tx m.j2, ← Ground.uncurry_tx (r.adjust m).j2,
      Ground.uncurry_j2, Ground.uncurry_j2]
    exact j2_sub hcd (hh.smul contDiffAt_const)

lemma adjust_dC :
    (r.heart s u).dC u (r.adjust m) t x = s.shrink.dC u m t x := by
  have e := h.adjust_tangent hs ht ha u hm hcd
  have e₁ : ((r.heart s u).denv u (r.adjust m) t x, (r.adjust m).j1 t x) =
      (s.shrink.denv u m t x, m.j1 t x) - shift₁ _ :=
    congrArg (fun z : Z₂ => (z.1, z.2.1)) e
  change fderiv ℝ C ((r.heart s u).env u _ _, _)
    ((r.heart s u).denv u _ _ _, _) = _
  rw [h.heart_env hs u, e₁, map_sub, fderiv_C_shift', sub_zero]
  rfl

variable {u}

lemma adjust_dF (hg : Good (u t x)) :
    (r.heart s u).dF u (r.adjust m) t x = s.shrink.dF u m t x := by
  change fderiv ℝ form.resid ((r.heart s u).state u _ _)
    ((r.heart s u).denv u _ _ _, _) = _
  rw [h.heart_state hs u, h.adjust_tangent hs ht ha u hm hcd,
    map_sub, fderiv_resid_shift _ (shrink_env_pot s u t x), sub_zero]
  · rfl
  exact hg

lemma adjust_dlin (hg : Good (u t x)) :
    fderiv ℝ form.lin ((r.heart s u).state u t x)
        ((r.heart s u).denv u (r.adjust m) t x, (r.adjust m).j2 t x) =
      fderiv ℝ form.lin (s.shrink.state u t x)
        (s.shrink.denv u m t x, m.j2 t x) := by
  rw [h.heart_state hs u, h.adjust_tangent hs ht ha u hm hcd,
    map_sub, fderiv_lin_shift _ (shrink_env_pot s u t x), sub_zero]
  exact hg
end Valid

/-! ## Translation by whole periods -/

lemma Valid.trail_shift (h : r.Valid) (b : ℤ → ℝ) (t) (k : ℤ) :
    r.trail (fun j => b (j + k)) t = r.trail b (t + k * r.T) := by
  let i := cycle r.T t
  have e := h.trail_eq (fun j => b (j + k)) i (h.phase_open t)
  have et : i * r.T + phase r.T t = t := add_sub_cancel ..
  rw [et] at e
  have et' : ((i + k : ℤ) : ℝ) * r.T + phase r.T t = t + k * r.T := by
    push_cast
    rw [add_mul, add_right_comm, et]
  rw [e, ← et', h.trail_eq b _ (h.phase_open t), add_sub_right_comm]

lemma Valid.adjust_shift (h : r.Valid) (m : Ground G) (k : ℤ) :
    r.adjust (fun t => m (t + k * r.T)) = fun t => r.adjust m (t + k * r.T) := by
  have e : r.listen (fun t => m (t + k * r.T)) = fun j => r.listen m (j + k) :=
    funext fun j => (h.listen_shift m j k).symm
  funext t x
  rw [adjust, adjust, e, h.trail_shift]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll
