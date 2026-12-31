module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Relaying the variation through a flow

Toward Md3 beat measurement. Here everything is exact.

* `Scan` relays a pair of current components through differentiation under
  an integral.
* `Splice` computes mismatch integrand for the final phase and angle.
* `Ribbon` projects the phase component on taut; specializes to our endpoint
  readings and gives the mixed source formula.
* `Spring` singles via Hamiltonian.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open MeasureTheory Set

section
variable {M X Y : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {m : M} {x : X} {n : ℕ}

/-- Directional first derivative. -/
def ds (u : M) (f : M → Y) (m : M) := fderiv ℝ f m u

lemma ds_cd {f : M → Y} (h : ContDiffAt ℝ (n + 1 : ℕ) f m) (u) :
    ContDiffAt ℝ n (ds u f) m := (h.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma ds_ds {f : M → Y} (h : ContDiffAt ℝ 2 f m) (u v) :
    ds u (ds v f) m = fderiv ℝ (fderiv ℝ f) m u v :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ Y v).hasFDerivAt.comp m
    ((h.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)).hasFDerivAt).fderiv u

def mix (r : Rect M) (f : M → Y) (m : M) := (r.map f m).w

lemma mix_eq {f : M → Y} (h : ContDiffAt ℝ 2 f m) (r) :
    mix r f m = ds r.u (ds r.v f) m + ds r.w f m := by rw [ds_ds h]; rfl

lemma ds_congr {f g : M → Y} (e : f =ᶠ[𝓝 m] g) (u) : ds u f m = ds u g m :=
  DFunLike.congr_fun e.fderiv_eq u

variable {f : M → X → Y}

lemma joint_right (h : Probe.Joint (n + 1) f m x) (v) : Probe.Joint n (fun m => ds v (f m)) m x :=
  h.fd.clm_apply contDiffAt_const

lemma joint_flip (h : Probe.Joint n f m x) : Probe.Joint n (fun x m => f m x) x m :=
  h.comp (x, m) (contDiffAt_snd.prodMk contDiffAt_fst)

lemma joint_left (h : Probe.Joint (n + 1) f m x) (u) :
    Probe.Joint n (fun m x => ds u (fun m => f m x) m) m x :=
  joint_flip (joint_right (joint_flip h) u)

lemma left_eq (h : Probe.Joint 1 f m x) (u) :
    ds u (fun m => f m x) m = ds (u, (0 : X)) (Function.uncurry f) (m, x) :=
  DFunLike.congr_fun ((h.differentiableAt (by simp)).hasFDerivAt.comp (f := fun m => (m, x)) m
    ((hasFDerivAt_id m).prodMk (hasFDerivAt_const x m))).fderiv u

lemma right_eq (h : Probe.Joint 1 f m x) (v) :
    ds v (f m) x = ds ((0 : M), v) (Function.uncurry f) (m, x) :=
  DFunLike.congr_fun ((h.differentiableAt (by simp)).hasFDerivAt.comp x
    ((hasFDerivAt_const m x).prodMk (hasFDerivAt_id x))).fderiv v

def bothD (f : M → X → Y) (m : M) (x : X) := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (m, x)

lemma lr (h : Probe.Joint 2 f m x) (u v) :
    ds u (fun m => ds v (f m) x) m = bothD f m x (u, 0) (0, v) := by
  rw [left_eq (joint_right (n := 1) h v)]
  refine (ds_congr ((h.trim (show 1 ≤ 2 by decide)).ev.mono fun _ e => right_eq e v) _).trans
    (ds_ds ?_ _ _)
  exact h

lemma rl (h : Probe.Joint 2 f m x) (u v) :
    ds v (fun x => ds u (fun m => f m x) m) x = bothD f m x (0, v) (u, 0) := by
  rw [right_eq (joint_left (n := 1) h u)]
  refine (ds_congr ((h.trim (show 1 ≤ 2 by decide)).ev.mono fun _ e => left_eq e u) _).trans
    (ds_ds ?_ _ _)
  exact h

lemma ds_comm (h : Probe.Joint 2 f m x) (u v) :
    ds u (fun m => ds v (f m) x) m = ds v (fun x => ds u (fun m => f m x) m) x := by
  rw [lr h, rl h]
  exact h.isSymmSndFDerivAt (by simp) _ _

variable {i : ℕ}

lemma joint_tap (h : Probe.Joint (i + n) f m x) (v : Fin i → X) :
    Probe.Joint n (fun m => tap v (f m)) m x :=
  (ContinuousMultilinearMap.apply ℝ _ Y v).contDiff.contDiffAt.comp _ (h.iter le_rfl)

lemma tap_ds (h : Probe.Joint (i + 1) f m x) (v : Fin i → X) (u) :
    ds u (fun m => tap v (f m) x) m = tap v (fun x => ds u (fun m => f m x) m) x := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [tap_succ _ (joint_left h u).baseline]
    refine (ds_congr ((h.trim (Nat.le_succ _)).ev_param.mono fun _ e => tap_succ v e.baseline)
      _).trans ?_
    refine (ih (joint_right h _) _).trans (tap_congr _ ?_)
    filter_upwards [((joint_flip h).trim (show 2 ≤ _ by omega)).ev_param] with z hz
    exact ds_comm (joint_flip hz) _ _

lemma tap_add {f g : X → Y} (h : ContDiffAt ℝ i f x) (k : ContDiffAt ℝ i g x) (v : Fin i → X) :
    tap v (f + g) x = tap v f x + tap v g x := by
  rw [tap, iteratedFDeriv_add_apply h k]; rfl

lemma tap_mix (h : Probe.Joint (i + 2) f m x) (v : Fin i → X) (r) :
    mix r (fun m => tap v (f m) x) m = tap v (fun x => mix r (fun m => f m x) m) x := by
  have w := h.trim (Nat.le_succ _)
  have e : ds r.v (fun m => tap v (f m) x) =ᶠ[𝓝 m] fun m => tap v
    (fun x => ds r.v (fun m => f m x) m) x :=
    w.ev_param.mono fun _ k => tap_ds k v _
  rw [mix_eq (joint_tap h v).param, ds_congr e, tap_ds w, tap_ds (joint_left h _),
    ← tap_add (joint_left (joint_left h _) _).baseline (joint_left w _).baseline]
  apply tap_congr
  filter_upwards [((joint_flip h).trim (show 2 ≤ _ by omega)).ev_param] with z hz
  exact (mix_eq hz.baseline r).symm

/-! ### Bend rule -/

private lemma mid (r : Rect M) : r.map id m = r := Rect.map_id

lemma block (h : Probe.Joint 2 f m x) (r : Rect M) (s : Rect X) :
    mix (r.prod s) (Function.uncurry f) (m, x) =
    mix r (fun m => f m x) m + mix s (f m) x +
    (ds s.v (fun x => ds r.u (fun m => f m x) m) x +
      ds s.u (fun x => ds r.v (fun m => f m x) m) x) := by
  have a := congrArg Rect.w (Rect.map_comp (r := r) (contDiffAt_id.prodMk contDiffAt_const) h)
  have b := congrArg Rect.w (Rect.map_comp (r := s) (contDiffAt_const.prodMk contDiffAt_id) h)
  rw [Rect.map_prod contDiffAt_id contDiffAt_const] at a
  rw [Rect.map_prod contDiffAt_const contDiffAt_id] at b
  simp only [id_eq, mid, Rect.map_const] at a b
  unfold mix
  rw [a, b, ← ds_comm h r.u, lr h, rl h]
  have split (u : M) (v : X) : (u, v) = (u, (0 : X)) + ((0 : M), v) := by simp
  simp only [bothD, Rect.map, Rect.prod, Rect.pure]
  unfold Function.uncurry
  rw [split r.u s.u, split r.v s.v, split r.w s.w]
  simp only [map_add, _root_.add_apply]
  abel

lemma bend {z : M → X} (cz : ContDiffAt ℝ 2 z m) (h : Probe.Joint 2 f m (z m))
    (e : f m =ᶠ[𝓝 (z m)] 0) (r) :
    mix r (fun m => f m (z m)) m = mix r (fun a => f a (z m)) m +
    (ds (ds r.v z m) (fun x => ds r.u (fun m => f m x) m) (z m) +
      ds (ds r.u z m) (fun x => ds r.v (fun m => f m x) m) (z m)) := by
  rw [mix, show (fun m => f m (z m)) = (fun m => Function.uncurry f (id m, z m)) from rfl,
    Rect.map_comp (g := Function.uncurry f) (contDiffAt_id.prodMk cz) h,
      Rect.map_prod contDiffAt_id cz, id_eq, mid, ← mix,
    block h, show mix (r.map z m) (f m) (z m) = 0 by
      rw [mix, Rect.map_congr (g := fun _ => 0) e, Rect.map_const]; rfl, add_zero]
  rfl

lemma ds_bend {z : M → X} (cz : ContDiffAt ℝ 1 z m) (h : Probe.Joint 1 f m (z m))
    (e : f m =ᶠ[𝓝 (z m)] 0) (u) :
    ds u (fun m => f m (z m)) m = ds u (fun a => f a (z m)) m := by
  let v := ds u z m
  have t : ds v (f m) (z m) = 0 := by rw [ds_congr (g := fun _ => 0) e]; simp [ds]
  rw [← add_zero (ds u (fun a => f a (z m)) m), ← t, left_eq h, right_eq h]
  unfold ds
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact DFunLike.congr_fun
    ((h.differentiableAt (by simp)).hasFDerivAt.comp (f := fun m => (m, z m)) m
      ((hasFDerivAt_id _).prodMk (cz.differentiableAt (by decide)).hasFDerivAt)).fderiv _

lemma joint_mix (h : Probe.Joint (n + 2) f m x) (r) :
    Probe.Joint n (fun m x => mix r (fun a => f a x) m) m x := by
  apply ContDiffAt.congr_of_eventuallyEq
    ((joint_left (joint_left h _) _).add (joint_left (h.trim (Nat.le_succ _)) _))
  filter_upwards [h.ev] with p k
  exact mix_eq (k.trim (show 2 ≤ _ by omega)).param r

/-! ### Relay an integral through jets -/

def polarity (a b : ℝ) : ℝ := if a ≤ b then 1 else -1

lemma polar_I (a b : ℝ) (g : ℝ → Y) :
    (∫ t in a..b, g t) = polarity a b • ∫ t in uIcc a b, g t := by
  unfold polarity
  split
  · rw [intervalIntegral.integral_of_le ‹_›, uIcc_of_le ‹_›, integral_Icc_eq_integral_Ioc, one_smul]
  · have l : b ≤ a := le_of_not_ge ‹_›
    rw [intervalIntegral.integral_of_ge l, uIcc_of_ge l, integral_Icc_eq_integral_Ioc, neg_one_smul]

def Relay (n : ℕ) (a b : ℝ) (g : M → ℝ → Y) (m : M) : Prop :=
  ∀ t ∈ uIcc a b, Probe.Joint n g m t

namespace Relay

variable {a b : ℝ} {g : M → ℝ → Y}

lemma cd (h : Relay n a b g m) : ContDiffAt ℝ n (fun m => ∫ t in a..b, g m t) m := by
  simp_rw [polar_I]
  exact contDiffAt_const.smul (contDiffAt_setIntegral_compact isCompact_uIcc h (by simp))

lemma integral (h : Relay n a b g m) : IntervalIntegrable (g m) volume a b :=
  (show ContinuousOn (g m) (uIcc a b) from fun _ t =>
    (h _ t).baseline.continuousAt.continuousWithinAt).intervalIntegrable

lemma near (h : Relay n a b g m) : ∀ᶠ z in 𝓝 m, Relay n a b g z :=
  isCompact_uIcc.eventually_forall_of_forall_eventually (fun _ s => (h _ s).ev)

lemma trim (h : Relay n a b g m) (l : i ≤ n) : Relay i a b g m :=
  fun _ s => (h _ s).trim l

lemma partial_ds (h : Relay (n + 1) a b g m) (u) :
    Relay n a b (fun m t => ds u (fun m => g m t) m) m :=
  fun _ t => joint_left (h _ t) u

lemma push (h : Relay 1 a b g m) (u) :
    ds u (fun m => ∫ t in a..b, g m t) m = ∫ t in a..b, ds u (fun m => g m t) m := by
  simp_rw [polar_I, ds]
  show fderiv ℝ (polarity a b • (fun m => ∫ t in uIcc a b, g m t)) m u = _
  rw [((hasFDerivAt_setIntegral_compact isCompact_uIcc h).const_smul (polarity a b)).fderiv,
    _root_.smul_apply,
    ContinuousLinearMap.integral_apply]
  exact (show ContinuousOn _ (uIcc a b) from fun _ t =>
    (joint_flip ((joint_flip
      (h _ t)).fd)).baseline.continuousAt.continuousWithinAt).integrableOn_compact isCompact_uIcc

lemma push_mix (h : Relay 2 a b g m) (r) :
    mix r (fun m => ∫ t in a..b, g m t) m = ∫ t in a..b, mix r (fun m => g m t) m := by
  have k := h.trim (show 1 ≤ 2 by decide)
  rw [mix_eq h.cd, ds_congr (k.near.mono fun _ t => t.push _), (h.partial_ds _).push, k.push,
    ← intervalIntegral.integral_add (((h.partial_ds _).partial_ds _).integral)
      ((k.partial_ds _).integral)]
  exact intervalIntegral.integral_congr (fun _ t => (mix_eq (h _ t).param r).symm)

lemma push_tap (h : Relay i a b g m) (v : Fin i → M) :
    tap v (fun m => ∫ t in a..b, g m t) m = ∫ t in a..b, tap v (fun m => g m t) m := by
  induction i generalizing g with
  | zero => simp
  | succ i ih =>
    rw [tap_succ _ h.cd]
    refine (tap_congr _ ((h.trim (show 1 ≤ _ by omega)).near.mono fun _ t => t.push
      (v (Fin.last i)))).trans ((ih (h.partial_ds _) _).trans ?_)
    exact intervalIntegral.integral_congr (fun _ t => (tap_succ v (h _ t).param).symm)

end Relay

lemma mix_post {f : M → X} (h : ContDiffAt ℝ 2 f m) (L : X →L[ℝ] Y) (r) :
    mix r (fun m => L (f m)) m = L (mix r f m) :=
  congrArg Rect.w (Rect.map_post h L)

lemma ds_post {f : M → X} (h : ContDiffAt ℝ 1 f m) (L : X →L[ℝ] Y) (u) :
    ds u (fun m => L (f m)) m = L (ds u f m) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp m (h.differentiableAt (by decide)).hasFDerivAt).fderiv u

end

/-! ### Scan current components for observed slots -/

namespace Scan

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {m : M} {x : Phase} {j n : ℕ}

def scan (j : ℕ) (f : Phase → V 2) (x : Phase) : Slot j :=
  (fun t => tap t.letters f x 0, if 0 < j then f x 1 else 0)

lemma cd {f : M → Phase → V 2} (h : Probe.Joint (j + n) f m x) :
    ContDiffAt ℝ n (fun m => scan j (f m) x) m := by
  have k := h.trim (show n ≤ _ by omega)
  refine (contDiffAt_pi.mpr (fun t : Tap Phase j =>
    contDiffAt_pi.mp (joint_tap (h.trim (Nat.add_le_add t.le le_rfl)) t.letters).param 0)).prodMk ?_
  split_ifs
  · exact contDiffAt_pi.mp k.param 1
  · exact contDiffAt_const

def eye (j : ℕ) : V 2 →L[ℝ] ℝ := if 0 < j then ContinuousLinearMap.proj 1 else 0

def beatLens (t : Tap Phase j) : Slot j →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ..)

def angleLens (j : ℕ) : Slot j →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ..

lemma ext {v w : Slot j} (e : ∀ t, beatLens t v = beatLens t w)
    (l : angleLens j v = angleLens j w) : v = w := Prod.ext (funext e) l

lemma eye_eq (f : Phase → V 2) (x) :
    angleLens j (scan j f x) = eye j (f x) := by
  show (if _ then _ else _) = _
  unfold eye
  split <;> rfl

lemma push_mix {f : M → Phase → V 2} (h : Probe.Joint (j + 2) f m x) (r) :
    mix r (fun m => scan j (f m) x) m = scan j (fun x => mix r (fun m => f m x) m) x := by
  refine ext (fun t => ?_) ?_
  · show beatLens t _ = _
    have w := h.trim (Nat.add_le_add t.le le_rfl)
    rw [← mix_post (cd h)]
    refine (mix_post (joint_tap w t.letters).param (ContinuousLinearMap.proj 0) r).trans ?_
    rw [tap_mix w]; rfl
  · show angleLens j _ = angleLens j _
    rw [← mix_post (cd h)]
    simp_rw [eye_eq]
    exact mix_post (h.trim (show 2 ≤ _ by omega)).param _ _

lemma scan_congr {f g : Phase → V 2} (e : f =ᶠ[𝓝 x] g) :
    scan j f x = scan j g x := by
  unfold scan
  simp_rw [tap_congr _ e, e.self_of_nhds]

lemma scan_sub {f g : Phase → V 2} (h : ContDiffAt ℝ j f x) (k : ContDiffAt ℝ j g x) :
    scan j (f - g) x = scan j f x - scan j g x := by
  refine Prod.ext (funext fun t => ?_) ?_
  · exact congrFun (tap_sub _ (h.of_le (by exact_mod_cast t.le))
      (k.of_le (by exact_mod_cast t.le))) 0
  · simp [scan]; split <;> simp

variable {a b : ℝ}

lemma integral {f : Phase → ℝ → V 2} (h : Relay j a b f x) :
    scan j (fun x => ∫ t in a..b, f x t) x = ∫ t in a..b, scan j (fun x => f x t) x := by
  have k (t) (ht : t ∈ uIcc a b) : Probe.Joint (j + 0) (fun t x => f x t) t x := joint_flip (h t ht)
  have i : IntervalIntegrable (fun t => scan j (fun x => f x t) x) volume a b :=
    (show ContinuousOn _ _ from fun t ht =>
      (cd (k t ht)).continuousAt.continuousWithinAt).intervalIntegrable
  refine ext (fun t => ?_) ?_
  · rw [← (beatLens t).intervalIntegral_comp_comm i]
    have w := h.trim t.le
    show tap t.letters (fun x => ∫ t in a..b, f x t) x 0 = _
    rw [w.push_tap]
    exact ((ContinuousLinearMap.proj 0 : V 2 →L[ℝ] ℝ).intervalIntegral_comp_comm
      ((show ContinuousOn _ _ from fun s hs =>
        (joint_tap (n := 0) (joint_flip (w s hs))
          t.letters).param.continuousAt.continuousWithinAt).intervalIntegrable)).symm
  · rw [← (angleLens j).intervalIntegral_comp_comm i]
    simp_rw [eye_eq]
    exact ((eye j).intervalIntegral_comp_comm h.integral).symm

structure Readout (j : ℕ) (a b : ℝ) (f : M → Phase → V 2)
    (g : M → Phase → ℝ → V 2) (m : M) (x : Phase) : Prop where
  route : Relay (j + 2) a b (Function.uncurry g) (m, x)
  eq : Function.uncurry f =ᶠ[𝓝 (m, x)] fun z => ∫ t in a..b, g z.1 z.2 t

namespace Readout

variable {f : M → Phase → V 2} {g : M → Phase → ℝ → V 2} (h : Readout j a b f g m x)
include h

lemma joint : Probe.Joint (j + 2) f m x := h.route.cd.congr_of_eventuallyEq h.eq

lemma fixed : Relay j a b (g m) x :=
  fun _ t => ((h.route _ t).trim (show j ≤ _ by omega)).pull
    (contDiffAt_const.prodMk contDiffAt_fst) contDiffAt_snd rfl rfl

lemma read :
    scan j (f m) x = ∫ t in a..b, scan j (fun x => g m x t) x :=
  (scan_congr (h.eq.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))).trans
    (integral h.fixed)

lemma near : ∀ᶠ m in 𝓝 m, Readout j a b f g m x :=
  ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (h.route.near.and h.eq.eventually_nhds)).mono fun _ p => ⟨p.1, p.2⟩

lemma collector : Relay 2 a b (fun m t => scan j (fun x => g m x t) x) m :=
  fun _ t => cd (f := fun (z : M × ℝ) x => g z.1 x z.2)
    ((h.route _ t).pull (contDiffAt_fst.fst.prodMk contDiffAt_snd) contDiffAt_fst.snd rfl rfl)

lemma joint_at (t) (ht : t ∈ uIcc a b) : Probe.Joint (j + 2) (fun m x => g m x t) m x :=
  (h.route t ht).param

end Readout
end Scan

/-- A value represented by an integrable source. -/
structure RelaySum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (v : E) (g : ℝ → E) : Prop where
  cont : ContinuousOn g (uIcc a b)
  eq : v = ∫ t in a..b, g t

namespace RelaySum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {v w : E} {f g : ℝ → E}

lemma integral (h : RelaySum a b v f) : IntervalIntegrable f volume a b := h.cont.intervalIntegrable

lemma congr (h : RelaySum a b v f) (e : ∀ t ∈ uIcc a b, f t = g t) : RelaySum a b v g :=
  ⟨h.cont.congr (fun t m => (e t m).symm), h.eq.trans (intervalIntegral.integral_congr e)⟩

lemma sub (h : RelaySum a b v f) (k : RelaySum a b w g) :
    RelaySum a b (v - w) (fun t => f t - g t) :=
  ⟨h.cont.sub k.cont, by rw [h.eq, k.eq, intervalIntegral.integral_sub h.integral k.integral]⟩

end RelaySum

namespace Scan.Readout

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {m : M} {x : Phase} {j : ℕ} {a b : ℝ}
  {f : M → Phase → V 2} {g : M → Phase → ℝ → V 2} (h : Readout j a b f g m x)
include h

lemma mixed (r : Rect M) :
    RelaySum a b (mix r (fun m => scan j (f m) x) m)
    (fun t => scan j (fun x => mix r (fun m => g m x t) m) x) := by
  refine RelaySum.congr ?_ (fun t m => push_mix (h.joint_at t m) r)
  refine ⟨fun t m => (joint_mix (n := 0)
    (h.collector t m) r).baseline.continuousAt.continuousWithinAt,
    (congrArg Rect.w (Rect.map_congr (h.near.mono fun _ k => k.read))).trans
      (h.collector.push_mix r)⟩

lemma mixed_sub (r s : Rect M) :
    RelaySum a b (mix r (fun m => scan j (f m) x) m - mix s (fun m => scan j (f m) x) m)
    (fun t => scan j (fun x => mix r (fun m => g m x t) m - mix s (fun m => g m x t) m) x) :=
  ((h.mixed r).sub (h.mixed s)).congr (fun t m =>
    (scan_sub (joint_mix (h.joint_at t m) r).baseline (joint_mix (h.joint_at t m) s).baseline).symm)

end Scan.Readout

/-! ## Relay through rays -/

namespace Splice
open SmoothBranching.Extensions

open SmoothBranching.Spin (turn turnAngle InPatch)

abbrev Pair := Phase × ℝ

variable (k : Fin 3) (g h : Met)

/-- Angle-to-go differential. -/
def tail (q : ℝ) (y : Phase) (b : ℝ) :=
  fderiv ℝ (fun z => turnAngle k g q z b) y

def flow (q : ℝ) (y : Phase) (b : ℝ) : Pair := (ray g q y b, turnAngle k g q y b)

def fromEnd (a b : ℝ) (x : Phase) := flow k h a x b - flow k g a x b

def drift (q : ℝ) (y : Phase) := turn k g (tx q y.1) y.2

/-- Mismatch at phase y; propagate by the old flow to time b. -/
def thread (q : ℝ) (y : Phase) (b : ℝ) : Pair :=
  let w := field h (q, y) - field g (q, y)
  (phaseD (ray g) q y b w, tail k g q y b w + (drift k h q y - drift k g q y))

def feed (a b : ℝ) (x : Phase) (q : ℝ) := thread k g h q (ray h a x q) b

lemma thread_zero (q y b) : thread k g g q y b = 0 := by simp [thread]

variable {k g h} {a q b : ℝ} {x y : Phase}

lemma deriv_angle (l : InPatch k g q y b) (v : Phase) :
    fderiv ℝ (inputs (turnAngle k g)) (q, y, b) (1, v, 0) =
    tail k g q y b (v - field g (q, y)) - drift k g q y := by
  have d := ((Spin.cd1_angle l).differentiableAt (by decide)).hasFDerivAt
  have i := l.sub left_mem_uIcc
  have p := d.comp_hasDerivAt_of_eq q
    ((hasDerivAt_id' q).prodMk (i.lives.deriv.prodMk (hasDerivAt_const q b))) (by simp)
  have r := (i.deriv.add p).unique ((hasDerivAt_const q (turnAngle k g q y b)).congr_of_eventuallyEq
    (((tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      i.eventually).mono fun _ h => h.comp l))
  simp only [Spin.rate, event, Spin.momentum, ray_self] at r
  have e := DFunLike.congr_fun (d.comp (f := fun y => (q, y, b)) y
    ((hasFDerivAt_const q y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const b y)))).fderiv
      (v - field g (q, y))
  change tail k g q y b (v - field g (q, y)) = fderiv ℝ (inputs (turnAngle k g)) _
    (0, v - field g (q, y), 0) at e
  rw [e, show ((0 : ℝ), v - field g (q, y), (0 : ℝ)) =
    (1, v, 0) - (1, field g (q, y), 0) by simp, map_sub, sub_sub,
    add_comm _ (drift ..), drift, r, sub_zero]

lemma replay_eq (t : InPatch k h a x b)
    (patch : ∀ q ∈ uIcc a b, InPatch k g q (ray h a x q) b)
    (i : IntervalIntegrable (feed k g h a b x) volume a b) :
    fromEnd k g h a b x = ∫ q in a..b, feed k g h a b x q := by
  let f (q : ℝ) : Pair :=
    (ray g q (ray h a x q) b, turnAngle k g q (ray h a x q) b + turnAngle k h a x q)
  have d (q) (m : q ∈ uIcc a b) : HasDerivAt f (feed k g h a b x q) q := by
    have r := patch q m
    have u := t.sub m
    have e := (hasDerivAt_id' q).prodMk (u.lives.deriv.prodMk (hasDerivAt_const q b))
    have l := (r.lives.cd1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q e
    have w := ((Spin.cd1_angle r).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q e
    rw [r.lives.fderiv_ray, one_smul, zero_smul, add_zero] at l
    rw [deriv_angle r] at w
    unfold feed thread
    dsimp only
    rw [← add_sub_assoc, ← sub_add_eq_add_sub]
    exact l.prodMk (w.add u.deriv)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d i]
  simp [f, fromEnd, flow]

private lemma partial_cd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℝ → Phase → ℝ → Y} {n : ℕ} (c : ContDiffAt ℝ (n + 1 : ℕ) (inputs r) (q, y, b)) :
    ContDiffAt ℝ n (fun z => fderiv ℝ (fun y => r z.1 y z.2.2) z.2.1) (q, y, b) :=
  ContDiffAt.fderiv (f := fun z : ℝ × Phase × ℝ => fun y => r z.1 y z.2.2)
    (c.comp ((q, y, b), y)
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd)))
    contDiffAt_snd.fst (by simp)

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {m : M} {G : M → Met} {n : ℕ}

lemma field_cd (p : Plots n G m) (w : (q, y) ∈ domain (G m)) :
    Probe.Joint (n + 1) (fun m => field (G m)) m (q, y) :=
  (tends_field_param (l := pure ())
    ((p.get w.1 (by norm_cast; omega)).plot (by norm_cast; omega)).tends w.1.sliced w.2).contDiffAt

lemma drift_cd (p : Plots n G m) (w : (q, y) ∈ domain (G m)) (s : y.2 k ≠ 0) :
    Probe.Joint (n + 1) (fun m z => drift k (G m) z.1 z.2) m (q, y) :=
  (Spin.tends_turn_param (l := pure ())
    ((p.get w.1 (by norm_cast; omega)).plot (by norm_cast; omega)) s).contDiffAt.comp
    (m, q, y) ((contDiffAt_fst.prodMk (contDiffAt_snd.fst.tx contDiffAt_snd.snd.fst)).prodMk
      contDiffAt_snd.snd.snd)

variable [CompleteSpace M] (p : Plots n G m)
include p

lemma phase_cd (l : Lives (G m) q y b) :
    ContDiffAt ℝ (n + 1 : ℕ) (fun z => phaseD (ray (G m)) z.1 z.2.1 z.2.2) (q, y, b) :=
  partial_cd (p.joint l).baseline

lemma angle_cd (l : InPatch k (G m) q y b) :
    Probe.Joint (n + 2) (fun m => inputs (turnAngle k (G m))) m (q, y, b) :=
  Spin.cd_angle_param l (by norm_cast; omega) (by simp) (p.along l.lives (by norm_cast))

lemma tail_cd (l : InPatch k (G m) q y b) :
    ContDiffAt ℝ (n + 1 : ℕ) (fun z => tail k (G m) z.1 z.2.1 z.2.2) (q, y, b) :=
  partial_cd (angle_cd p l).baseline

lemma thread_cd (l : InPatch k (G m) q y b) :
    Probe.Joint (n + 1) (fun m' z => thread k (G m) (G m') z.1 z.2 b) m (q, y) := by
  have c := field_cd p l.lives.start
  have d := drift_cd p l.lives.start l.start
  have g := c.sub (Joint.fixed (m := m) c.baseline)
  have u : ContDiffAt ℝ (n + 1 : ℕ) (fun z => (z.2.1, z.2.2, b)) (m, q, y) := by fun_prop
  exact (((phase_cd p l.lives).comp (m, q, y) u).clm_apply g).prodMk
    ((((tail_cd p l).comp (m, q, y) u).clm_apply g).add (d.sub (Joint.fixed d.baseline)))

lemma ray_cd (l : Lives (G m) a x q) :
    ContDiffAt ℝ (n + 1 : ℕ) (fun z => ray (G z.1.1) a z.1.2 z.2) ((m, x), q) :=
  ((p.joint l).trim (Nat.le_succ _)).pull contDiffAt_fst.fst
    (contDiffAt_const.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)) rfl rfl

lemma route (l : InPatch k (G m) a x b) :
    Relay (n + 1) a b (fun z => feed k (G m) (G z.1) a b z.2) (m, x) :=
  fun _ t => (thread_cd p ((l.sub t).changeStart l)).pull contDiffAt_fst.fst
    (contDiffAt_snd.prodMk (ray_cd p (l.lives.sub t))) rfl rfl

lemma near (l : InPatch k (G m) a x b) :
    ∀ᶠ z : M × Phase in 𝓝 (m, x), fromEnd k (G m) (G z.1) a b z.2 = ∫ q in a..b,
      feed k (G m) (G z.1) a b z.2 q := by
  have L := ((continuousAt_fst.prodMk
    (continuousAt_const.prodMk (continuousAt_snd.prodMk continuousAt_const))).tendsto
    (x := (m, x))).eventually (p.ev l.lives)
  have u : ∀ᶠ z : M × Phase in 𝓝 (m, x), ∀ q ∈ uIcc a b,
    InPatch k (G m) q (ray (G z.1) a z.2 q) b :=
    isCompact_uIcc.eventually_forall_of_forall_eventually (fun q t =>
      (continuousAt_snd.prodMk
        ((ray_cd p (l.lives.sub t)).continuousAt.prodMk continuousAt_const)).tendsto.eventually
      ((l.sub t).changeStart l).eventually)
  filter_upwards [L, u, (route p l).near] with z l u t
  exact replay_eq ⟨l, fun _ h => (u _ h).start⟩ u t.integral

lemma thread_fixed (l : InPatch k (G m) q y b) :
    Probe.Joint (n + 1) (fun z v => thread k (G m) (G z) q v b) m y :=
  (thread_cd p l).pull contDiffAt_fst (contDiffAt_const.prodMk contDiffAt_snd) rfl rfl

lemma thread_ds (l : InPatch k (G m) q y b) (u) :
    (ds u (fun m' => thread k (G m) (G m') q y b) m).1 =
    phaseD (ray (G m)) q y b (ds u (fun m => field (G m) (q, y)) m) := by
  have c := ((thread_fixed p l).trim (show 1 ≤ _ by omega)).param
  have d := ((field_cd p l.lives.start).trim (show 1 ≤ _ by omega)).param
  let L := phaseD (ray (G m)) q y b
  refine (ds_post c (ContinuousLinearMap.fst ..) u).symm.trans ?_
  show ds u (fun z => L (field (G z) (q, y) - _)) m = _
  refine (ds_post (d.sub contDiffAt_const) L u).trans ?_
  rw [ds, fderiv_sub_const]; rfl

lemma ray_ds (l : InPatch k (G m) a x b) (u) :
    ds u (fun m => ray (G m) a x b) m =
    ∫ q in a..b, phaseD (ray (G m)) q (ray (G m) a x q) b
      (ds u (fun m' => field (G m') (q, ray (G m) a x q)) m) := by
  let g (m' : M) q := feed k (G m) (G m') a b x q
  have t : Relay 1 a b g m := fun q w =>
    ((route p l).trim (show 1 ≤ _ by omega) q w).pull
      (contDiffAt_fst.prodMk contDiffAt_const) contDiffAt_snd rfl rfl
  have e := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (near p l)
  let F := ContinuousLinearMap.fst ℝ Phase ℝ
  have z : (fun m' => ray (G m') a x b - ray (G m) a x b) =ᶠ[𝓝 m] fun m' => F
    (∫ q in a..b, g m' q) := e.mono fun _ t => congrArg F t
  have r := (ds_congr z u).trans (ds_post t.cd F u)
  rw [ds, fderiv_sub_const, t.push,
    ← F.intervalIntegral_comp_comm (t.partial_ds (n := 0) u).integral] at r
  refine r.trans (intervalIntegral.integral_congr fun q w => ?_)
  have j := (l.sub w).changeStart l
  refine (congrArg F (ds_bend (z := fun m => ray (G m) a x q)
    (((p.joint (l.lives.sub w)).trim (show 1 ≤ _ by omega)).param)
    ((thread_fixed p j).trim (show 1 ≤ _ by omega)) (.of_forall fun _ => thread_zero ..) u)).trans
      ?_
  exact thread_ds p j u

end Splice

/-! ### The cut -/

open SmoothBranching.Spin (InPatch turnAngle)
open Splice (fromEnd thread tail feed drift)

/-- Arc data (take initial phase-space point at event slice t).
`a` and `b` are entrance and exit times; `k` labels a screen frame. -/
structure Ribbon where
  k : Fin 3
  g : Met
  a : ℝ
  t : ℝ
  b : ℝ

namespace Ribbon

variable (d : Ribbon)

def atTime (q : ℝ) (x : Phase) := ray d.g d.t x q

def entrance := d.atTime d.a

def exit := d.atTime d.b

def lit (h : Met) (x : Phase) (q : ℝ) := ray h d.a (d.entrance x) q

structure Ready (x : Phase) : Prop where
  left : InPatch d.k d.g d.t x d.a
  right : InPatch d.k d.g d.t x d.b

def projector (e : Phase) : Splice.Pair →L[ℝ] V 2 := LinearMap.toContinuousLinearMap
  { toFun := fun w => ![tautB e w.1, w.2]
    map_add' := by intros; ext i; fin_cases i <;> simp
    map_smul' := by intros; ext i; fin_cases i <;> simp }

def output (h : Met) (x : Phase) : V 2 :=
  projector (d.exit x) (fromEnd d.k d.g h d.a d.b (d.entrance x))

def source (h : Met) (x : Phase) (q : ℝ) : V 2 :=
  projector (d.exit x) (feed d.k d.g h d.a d.b (d.entrance x) q)

lemma project_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {e : E → Phase} {w : E → Splice.Pair} {x}
    (he : ContDiffAt ℝ n e x) (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun x => projector (e x) (w x)) x := by
  apply contDiffAt_pi.mpr
  intro i; fin_cases i
  · exact (tautB.contDiff.contDiffAt.comp x he).clm_apply hw.fst
  · exact hw.snd

variable {d} {x : Phase} {q : ℝ}
namespace Ready

variable (l : d.Ready x)
include l

lemma near : ∀ᶠ z in 𝓝 x, d.Ready z :=
  ((tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    l.left.eventually).mp
    (((tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      l.right.eventually).mono fun _ r m => ⟨m, r⟩)

lemma full : InPatch d.k d.g d.a (d.entrance x) d.b := l.left.changeStart l.right

lemma part (w : q ∈ uIcc d.a d.b) : InPatch d.k d.g d.t x q := l.left.trans (l.full.sub w)

lemma lit_eq (w : q ∈ uIcc d.a d.b) : d.lit d.g x q = d.atTime q x :=
  l.left.lives.comp (l.part w).lives

lemma suffix (w : q ∈ uIcc d.a d.b) : InPatch d.k d.g q (d.atTime q x) d.b :=
  (l.part w).changeStart l.right

lemma outBeat (h : Met) :
    d.output h x 0 = beat d.g h d.a d.t d.b x := by
  show taut (d.exit x) (d.lit h x d.b - d.lit d.g x d.b) = _
  rw [l.lit_eq right_mem_uIcc]; rfl

end Ready

lemma outSpin (h : Met) :
    d.output h x 1 = turnAngle d.k h d.a (d.entrance x) d.b - turnAngle d.k d.g d.a
      (d.entrance x) d.b := rfl

def atSource (d : Ribbon) (q : ℝ) (y : Phase) (h : Met) : V 2 :=
  ![ham (h (tx q y.1)) y.2, drift d.k h q y + tail d.k d.g q y d.b (field h (q, y))]

lemma Ready.via (l : d.Ready x) (w : q ∈ uIcc d.a d.b) {h : Met}
    (s : Sliced (h (tx q (d.atTime q x).1))) :
    projector (d.exit x) (thread d.k d.g h q (d.atTime q x) d.b) =
    d.atSource q (d.atTime q x) h - d.atSource q (d.atTime q x) d.g := by
  let y := d.atTime q x
  have e := l.suffix w
  have r : ray d.g q y d.b = d.exit x := (l.part w).lives.comp l.right.lives
  ext i; fin_cases i
  · show taut (d.exit x) (phaseD _ _ y _ (field h (q, y) - field d.g (q, y))) =
      ham (h (tx q y.1)) y.2 - ham (d.g (tx q y.1)) y.2
    rw [← r, e.lives.taut_ray]
    show y.2 ⬝ᵥ (Bichar.vel _ _ - Bichar.vel _ _) = _
    rw [dotProduct_sub, dot_vel s e.lives.start.2, dot_vel e.lives.start.1.sliced e.lives.start.2]
  · show tail _ _ _ y _ (field h (q, y) - field d.g (q, y)) + (drift _ _ _ y - drift _ _ _ y) =
      drift _ _ _ y + tail _ _ _ y _ (field h (q, y)) -
        (drift _ _ _ y + tail _ _ _ y _ (field d.g (q, y)))
    rw [map_sub]; abel

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {G : M → Met} {m : M} {n : ℕ}

structure Stage (n : ℕ) (d : Ribbon) (G : M → Met) (m : M) : Prop where
  plots : Plots n G m
  base : G m = d.g

namespace Stage

variable [CompleteSpace M] (p : Stage n d G m)
include p

lemma cd (l : Lives d.g d.t x q) :
    ContDiffAt ℝ (n + 2 : ℕ) (d.atTime q) x := by
  unfold atTime
  rw [← p.base] at *
  exact (p.plots.joint l).pull contDiffAt_const
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)) rfl rfl

variable (l : d.Ready x)
include l

lemma relay :
    Relay (n + 1) d.a d.b (fun z => d.source (G z.1) z.2) (m, x) := by
  intro q w
  have r := Splice.route p.plots
    (show InPatch d.k (G m) d.a (d.entrance x) d.b by rw [p.base]; exact l.full) q w
  rw [p.base] at r
  have i : ContDiffAt ℝ (n + 1 : ℕ) d.entrance x := (p.cd l.left.lives).of_le (by norm_cast; omega)
  have o : ContDiffAt ℝ (n + 1 : ℕ) d.exit x := (p.cd l.right.lives).of_le (by norm_cast; omega)
  exact project_cd (o.comp ((m, x), q) contDiffAt_fst.snd)
    (r.pull (contDiffAt_fst.fst.prodMk (i.comp ((m, x), q) contDiffAt_fst.snd))
      contDiffAt_snd rfl rfl)

lemma out :
    (fun z => d.output (G z.1) z.2) =ᶠ[𝓝 (m, x)] fun z => ∫ q in d.a..d.b,
      d.source (G z.1) z.2 q := by
  have a : InPatch d.k (G m) d.a (d.entrance x) d.b := by rw [p.base]; exact l.full
  have h := (Splice.near p.plots a).and (Splice.route p.plots a).near
  rw [p.base] at h
  have t : Tendsto (fun z => (z.1, d.entrance z.2)) (𝓝 (m, x)) (𝓝 (m, d.entrance x)) :=
    continuousAt_fst.prodMk_nhds ((p.cd l.left.lives).continuousAt.comp continuousAt_snd)
  filter_upwards [t.eventually h] with z k
  exact (congrArg _ k.1).trans
    ((projector (d.exit z.2)).intervalIntegral_comp_comm k.2.integral).symm

lemma readout {j} (le : j + 1 ≤ n) :
    Scan.Readout j d.a d.b (fun m => d.output (G m)) (fun m => d.source (G m)) m x :=
  ⟨(p.relay l).trim (by omega), p.out l⟩

end Stage

/-- Bend term in the mixed variation of `thread`, from differentiating
in the phase slot along the variation of the trajectory. -/
def snag (d : Ribbon) (G : M → Met) (m u v : M) (x : Phase) (q : ℝ) : Splice.Pair :=
  ds (ds v (fun z => d.lit (G z) x q) m)
    (fun y => ds u (fun z => thread d.k d.g (G z) q y d.b) m) (d.atTime q x)

namespace Stage

variable [CompleteSpace M] (p : Stage n d G m) (l : d.Ready x)
  (w : q ∈ uIcc d.a d.b) (hn : 1 ≤ n)
include p l w hn

lemma mixed (r : Rect M) :
    mix r (fun m => d.source (G m) x q) m =
    mix r (fun m => d.atSource q (d.atTime q x) (G m)) m +
    projector (d.exit x) (d.snag G m r.u r.v x q + d.snag G m r.v r.u x q) := by
  let y := d.atTime q x
  let z m := d.lit (G m) x q
  let f m y := thread d.k d.g (G m) q y d.b
  let L := projector (d.exit x)
  have e : z m = y := by unfold z; rw [p.base, l.lit_eq w]
  have i := l.suffix w
  have cz : ContDiffAt ℝ 2 z m :=
    ((p.plots.joint (by rw [p.base]; exact l.full.lives.sub w)).trim (show 2 ≤ _ by omega)).param
  have h : Probe.Joint 2 f m y := by
    have k := Splice.thread_fixed p.plots (show InPatch d.k (G m) q y d.b by rw [p.base]; exact i)
    rw [p.base] at k
    exact k.trim (by omega)
  have k : Probe.Joint 2 f m (z m) := by rwa [e]
  have t : f m =ᶠ[𝓝 (z m)] 0 :=
    .of_forall fun _ => by unfold f; rw [p.base, Splice.thread_zero]; rfl
  have a := mix_post (k.pull contDiffAt_id cz rfl rfl) L r
  simp only [id_eq] at a
  rw [bend cz k t, e, map_add, ← mix_post h.param] at a
  refine a.trans (congrArg (· + _) ?_)
  have reg : Bichar.Regular (G m) (tx q y.1) := by rw [p.base]; exact i.lives.start.1
  have s := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ((p.plots _ reg).sliced_near)
  rw [mix, Rect.map_congr (f := fun m => L (f m y)) (s.mono (fun _ h => l.via w h))]
  simp [mix, Rect.map, fderiv_sub_const]
  congr 3
  exact funext (fun _ => fderiv_sub_const ..)

end Stage

/-- Propagate single-phase field. -/
def carry (d : Ribbon) (v : ℝ × Phase → Phase) (q b : ℝ) (y : Phase) :=
  phaseD (ray d.g) q y b (v (q, y))

def integrate (d : Ribbon) (v : ℝ × Phase → Phase) (x : Phase) (q : ℝ) :=
  ∫ s in d.a..q, d.carry v s q (d.atTime s x)

/-- For expressing the phase component of the bend term using just
phase-velocity variations. -/
def bendForce (d : Ribbon) (u v : ℝ × Phase → Phase) (x : Phase) (q : ℝ) :=
  ds (d.integrate v x q) (d.carry u q d.b) (d.atTime q x)

namespace Stage

variable [CompleteSpace M] (p : Stage n d G m) (l : d.Ready x) (w : q ∈ uIcc d.a d.b) (hn : 1 ≤ n)
include p l w

def Traces (d : Ribbon) (G : M → Met) (m u : M) (v : ℝ × Phase → Phase) : Prop :=
  ∀ q, (q ∈ domain d.g) → ds u (fun m => field (G m) q) m = v q

lemma lit_ds {u v} (t : Traces d G m u v) :
    ds u (fun m => d.lit (G m) x q) m = d.integrate v x q := by
  have i : InPatch d.k (G m) d.a (d.entrance x) q := by rw [p.base]; exact l.full.sub w
  unfold lit
  rw [Splice.ray_ds p.plots i]
  rw [p.base]
  exact intervalIntegral.integral_congr (fun s m => by
    have k := uIcc_subset_uIcc left_mem_uIcc w m
    rw [t _ (l.full.lives.sub k).finish, ← lit, l.lit_eq k]; rfl)

include hn in
lemma snag_first {u v U V} (i : Traces d G m u U) (j : Traces d G m v V) :
    (d.snag G m u v x q).1 = d.bendForce U V x q := by
  have a := l.suffix w
  have a' := a
  rw [← p.base] at a'
  have c := (joint_left
    ((Splice.thread_fixed p.plots a').trim (show 1 + 1 ≤ _ by omega)) u).baseline
  rw [p.base] at c
  unfold snag bendForce
  rw [p.lit_ds l w j]
  refine (ds_post c (ContinuousLinearMap.fst ..) _).symm.trans (ds_congr ?_ _)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually a.eventually] with y s
  have t := s
  rw [← p.base] at t
  have k := Splice.thread_ds p.plots t u
  rw [p.base, i _ s.lives.start] at k
  exact k

lemma snag_zero {v V} (u) (j : Traces d G m v V) (e : d.integrate V x q = 0) :
    d.snag G m u v x q = 0 := by
  rw [snag, p.lit_ds l w j, e, ds, map_zero]

end Stage
end Ribbon

/-! ## Single phase force via Hamiltonian -/

namespace Spring

abbrev State := ℝ × Phase

def pos : State →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp ((ContinuousLinearMap.fst ..).prod
    ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)))

def mom : State →L[ℝ] V 3 :=
  (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)

def crown (g : Met) (y : State) := ham (g (pos y)) (mom y)

def charge (g h : Met) (y : State) := hamVar (g (pos y)) (mom y) (h (pos y))

def lift : (State →L[ℝ] ℝ) →L[ℝ] Phase :=
  (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (0, 0, Pi.single i 1))).prod
  (ContinuousLinearMap.pi (fun i => -ContinuousLinearMap.apply ℝ ℝ ((0, Pi.single i 1, 0) : State)))

def jump (g h : Met) (y : State) := lift (fderiv ℝ (charge g h) y)

lemma field_eq {g : Met} {y : State} (s : y ∈ domain g) :
    field g y = lift (fderiv ℝ (crown g) y) := by
  have d : Bichar.Regular g (pos y) := s.1
  have n : mom y ≠ 0 := s.2
  have r := (d.cd.differentiableAt (by decide)).hasFDerivAt.comp y pos.hasFDerivAt
  have E (v) : fderiv ℝ (crown g) y v = hamVar (g (pos y)) (mom y) (fderiv ℝ g (pos y) (pos v)) +
    mom v ⬝ᵥ Bichar.vel (g (pos y)) (mom y) := by
    have e := fderiv_ham_apply r.differentiableAt mom.differentiableAt
      ((pos.continuous.tendsto y).eventually d.sliced_near) n v
    rw [r.fderiv, mom.fderiv] at e
    exact e
  ext i
  · show Bichar.vel (g (pos y)) (mom y) i = fderiv ℝ (crown g) y (0, 0, Pi.single i 1)
    rw [E, show pos (0, 0, _) =
      0 by change tx 0 0 = 0; simp, show mom (0, 0, Pi.single i 1) = Pi.single i 1 from rfl]; simp
  · show force g (pos y) (mom y) i = -fderiv ℝ (crown g) y (0, Pi.single i 1, 0)
    rw [E, show mom (0, Pi.single i 1, 0) = 0 from rfl, zero_dotProduct, add_zero]
    simpa using! d.force n (Pi.single i 1)

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {m : M} {G : M → Met} {n : ℕ}

lemma domain_near (p : Plots n G m) {y} (s : y ∈ domain (G m)) :
    ∀ᶠ m in 𝓝 m, y ∈ domain (G m) := by
  have w := p.get s.1 (show 2 ≤ _ by norm_cast; omega)
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    ((w.cd.eventually (by decide)).and w.sliced_near.eventually_nhds)] with m h
  exact ⟨⟨h.1.comp _ (contDiffAt_const.prodMk contDiffAt_id),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.2⟩, s.2⟩

lemma crown_cd (p : Plots n G m) {y} (s : y ∈ domain (G m)) :
    Probe.Joint 2 (fun m => crown (G m)) m y := by
  have u := p.get (z := pos y) s.1 (show 2 ≤ _ by norm_cast; omega)
  exact (cd_ham s.1.sliced s.2).comp (m, y)
    ((u.cd.comp (m, y) (contDiffAt_fst.prodMk
      (pos.contDiff.contDiffAt.comp _ contDiffAt_snd))).prodMk
      (mom.contDiff.contDiffAt.comp _ contDiffAt_snd))

def var (G : M → Met) (m u : M) : Met := fun z => ds u (fun m => G m z) m

lemma crown_ds (p : Plots n G m) {y} (s : y ∈ domain (G m)) (u) :
    ds u (fun m => crown (G m) y) m = charge (G m) (var G m u) y := by
  have w := p.get (z := pos y) s.1 (show 2 ≤ _ by norm_cast; omega)
  have c : Probe.Joint 2 G m (pos y) := w.cd
  have t := fderiv_ham_apply (c.param.differentiableAt (by simp)) (differentiableAt_const (mom y))
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually w.sliced_near) s.2 u
  simpa [crown, ds, charge, var] using t

lemma field_ds (p : Plots n G m) {y} (s : y ∈ domain (G m)) (u) :
    ds u (fun m => field (G m) y) m = jump (G m) (var G m u) y := by
  have c := (crown_cd p s)
  have d := c.fd (n := 1)
  refine ((ds_congr ((domain_near p s).mono fun _ t => field_eq t) u).trans
    (ds_post d.param lift u)).trans (congrArg lift ?_)
  apply DFunLike.ext
  intro v
  refine (ds_post d.param (ContinuousLinearMap.apply ℝ ℝ v) u).symm.trans ((ds_comm c u v).trans ?_)
  exact ds_congr (((isOpen_domain _).eventually_mem s).mono fun _ t => crown_ds p t u) v

lemma traces {d : Ribbon} (p : Ribbon.Stage n d G m) (u : M) {h} (e : var G m u = h) :
    Ribbon.Stage.Traces d G m u (jump d.g h) := by
  intro y s
  rw [← p.base, ← e]
  exact field_ds p.plots (by rwa [p.base]) u

end Spring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
