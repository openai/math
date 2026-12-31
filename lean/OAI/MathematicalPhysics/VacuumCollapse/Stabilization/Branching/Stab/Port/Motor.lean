module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Force
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Input
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.RoofProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Bell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ComoveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailStationTail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

open scoped Names

open_stabilization_methods

/-!
# From seam to port

Macro response estimates at a scope (Hi1–2). The main result here:
`Pod.macro_of_lights`, together with `Pod.spire` and `Spire.lights`.
In particular we prove high smoothness of the reading for an unstable
mode, despite the finite regularity at red points.

The remote endpoint is handled using compactification and the wedge
estimates for the Hamiltonian. See also `Bell` (corner identity and
calculus of folding at infinity).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

/-!
## Reception on smooth inputs: reductions

We organize the reading estimates in the macro theory (Hi1).
It suffices to make the remote-end reading estimates on modes
and whole-line Green responses. For retarded responses we can
truncate an input to the future; for the green reading late we
translate and rescale.
-/

section
namespace Scope
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Distr MeasureTheory Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {β : Budget}

variable (b : Scope e n) in
/-- Regular outputs and estimates. -/
structure Reception (β : Budget) (A : Hy ℝ) (a : Hy (Song e.θ)) : Prop where
  field {x} : x ∈ b.heart → ∀ᶠ t in 𝓝 x, ∀ {y : Hy (V 4)}, Near (𝓝 t) y → AllJetAt β A a.u.uncurry y
  sky {z} : z ∈ b.recv → ∀ {w : Hy Sky}, Near (𝓝 z) w →
    Ev (b.Reads a w) ∧ AllJetAt β A (b.read a) w

variable {b : Scope e n}

section Reads
variable {A : Hy ℝ} {a c : Song e.θ} {z : Sky}

lemma Reception.reads (h : b.Reception β A a) (hz : z ∈ b.recv) : b.Reads a z :=
  ev_const.mp (h.sky hz (w := z) tendsto_const_nhds).1

lemma Reception.smooth_field (h : b.Reception β A a) {x} (hx : x ∈ b.heart) :
    Sm a.u.uncurry x :=
  (h.field hx).mono fun t hj =>
    contDiffAt_infty.mpr (fun k => ev_const.mp (hj (y := t) tendsto_const_nhds k).cd)

lemma Reception.smooth_sky (h : b.Reception β A a) (ho : IsOpen b.recv)
    (hz : z ∈ b.recv) : Sm (b.read a) z :=
  (ho.eventually_mem hz).mono fun t ht =>
    contDiffAt_infty.mpr (fun k => ev_const.mp
      ((h.sky ht (w := t) tendsto_const_nhds).2 k).cd)

variable [Sky.ReadAPI]

lemma Reads.add (ha : b.Reads a z) (hc : b.Reads c z) : b.Reads (a+c) z := by
  rw [Scope.Reads, map_add, map_add]
  exact Sky.ReadAPI.add ha hc

lemma Reads.congr (ha : b.Reads a z)
    (vu : ∀ t, t ≤ z.t → a.u.uncurry (z.atTime b.g t).1 = c.u.uncurry (z.atTime b.g t).1)
    (vs : ∀ᶠ t in atBot, a.slots t = c.slots t) :
    b.Reads c z ∧ b.read c z = b.read a z := by
  suffices h : Sky.Reads b.g (fun t => (b.τ.slots t).frame) (b.s.portVary c) z (b.read a z) by
    have he : b.read c z = b.read a z := Sky.ReadAPI.read_eq h
    exact ⟨by rw [Scope.Reads, he]; exact h, he⟩
  unfold Scope.Reads at ha
  let f (s : Song e.θ) (t : ℝ) := Sky.rhs b.g (b.s.portVary s).1 (z.atTime b.g t)
  have eq (u : ℝ) (hu : u ≤ z.t) : EqOn (f a) (f c) (uIcc u z.t) := by
    rw [uIcc_of_le hu]
    intro t ht
    simp only [f, Sky.rhs]
    have : (b.s.portVary a).1 (z.atTime b.g t).1 = (b.s.portVary c).1 (z.atTime b.g t).1 :=
      congrArg (fun v => ten (fderiv ℝ Reduced.decode (b.s.u.uncurry (z.atTime b.g t).1) v))
        (vu t ht.2)
    rw [this]
  refine ⟨ha.lives, fun t ht => (ha.integrable t ht).congr
    ((eq t ht).mono uIoc_subset_uIcc), ha.tendsto.congr' ?_⟩
  filter_upwards [vs, eventually_le_atBot z.t] with t ht h
  refine congrArg₂ (· + ·) ?_ (intervalIntegral.integral_congr (eq t h))
  have : (b.s.portVary a).2 (z.atTime b.g t).t = (b.s.portVary c).2 (z.atTime b.g t).t :=
    congrArg (fun v => v.frame) ht
  simp only [Sky.corner, this]

lemma Reads.dilate (ha : b.Reads a z) {r} (hr : 0 < r) :
    b.read a (z.dilate r) = r * b.read a z :=
  Sky.ReadAPI.read_eq (Sky.ReadAPI.dilate ha hr)

lemma Reads.shift {k : ℤ} (ha : b.Reads a (z.shift (k * b.P)))
    (g : Function.Periodic b.g (tx (k * b.P) 0))
    (u : Function.Periodic b.s.u (k * b.P))
    (s : Function.Periodic b.s.slots (k * b.P)) :
    b.read a (z.shift (k * b.P)) = b.read (Song.shift b.P k a) z := by
  have h := (Sky.ReadAPI.shift g (s.comp _)).mp ha
  have eq : b.s.portVary (Song.shift b.P k a) =
      ((fun x => (b.s.portVary a).1 (x + tx (k * b.P) 0)),
        fun t => (b.s.portVary a).2 (t + k * b.P)) := by
    refine Prod.ext (funext fun x => ?_) rfl
    let y := x + tx (k * b.P) 0
    change ten (fderiv ℝ Reduced.decode (b.s.u.uncurry x)
      ((Song.shift b.P k a).u.uncurry x)) =
      ten (fderiv ℝ Reduced.decode (b.s.u.uncurry y) (a.u.uncurry y))
    simp only [y, Ground.uncurry_apply, Pi.add_apply, sp_add, sp_tx, tx_zero, add_zero, u _]
    rfl
  rw [← eq] at h
  exact (Sky.ReadAPI.read_eq h).symm

lemma reads_zero (rz : b.Reads 0 z) {t} (ht : z.t ≤ t)
    (hp : ∀ u, u ≤ t → a.u u = 0 ∧ a.slots u = 0) :
    b.Reads a z ∧ b.read a z = 0 := by
  rw [← show b.read 0 z = 0 by rw [map_zero]; rfl]
  exact rz.congr
    (fun u hu => (congrFun (hp u (hu.trans ht)).1 _).symm)
    ((eventually_le_atBot t).mono fun u hu => (hp u hu).2.symm)

end Reads

section Reception
variable [Sky.ReadAPI] {A : Hy ℝ} {a c : Hy (Song e.θ)}

lemma Reception.add (ha : b.Reception β A a) (hc : b.Reception β A c) :
    b.Reception β A (a+c) where
  field hx := by
    filter_upwards [ha.field hx, hc.field hx] with x h k y hy
    exact (h hy).add (k hy)
  sky hz _ hw :=
    ⟨((ha.sky hz hw).1.and (hc.sky hz hw).1).mono fun h => h.1.add h.2,
      by simp only [map_add]; exact (ha.sky hz hw).2.add (hc.sky hz hw).2⟩

/-- Localization in time. -/
lemma Reception.patch (ho : IsOpen b.recv) (rz : ∀ z ∈ b.recv, b.Reads 0 z)
    (h : ∀ t : ℝ, ∃ c : Hy (Song e.θ), b.Reception β A c ∧
      Ev (∀ u, u ≤ t → (a - c).u u = 0 ∧ (a - c).slots u = 0)) :
    b.Reception β A a where
  field {x} hx := by
    obtain ⟨t, ht⟩ := exists_gt (x 0)
    obtain ⟨c, hc, hp⟩ := h t
    have o : IsOpen {x : V 4 | x 0 < t} := isOpen_lt (continuous_apply 0) continuous_const
    filter_upwards [hc.field hx, o.eventually_mem ht] with v hj hv y hy
    apply (hj hy).congr
    filter_upwards [hy.eventually (o.eventually_mem hv), hp] with i hy hp
    filter_upwards [o.eventually_mem hy] with u hu
    exact sub_eq_zero.mp (congrFun (hp _ (show u 0 < t from hu).le).1 _)
  sky {z} hz w hw := by
    obtain ⟨t, ht⟩ := exists_gt z.t
    obtain ⟨c, hc, hp⟩ := h t
    let O := b.recv ∩ {v | v.t < t}
    have o : IsOpen O :=
      ho.inter (isOpen_lt (by unfold Sky.t; fun_prop) continuous_const)
    have ow : Ev (w ∈ O) := hw.eventually (o.eventually_mem ⟨hz, ht⟩)
    constructor
    · filter_upwards [ow, hp, (hc.sky hz hw).1] with i hw hp rc
      rw [← sub_add_cancel a c]
      exact (reads_zero (rz _ hw.1) (show w.t < t from hw.2).le hp).1.add rc
    · apply (hc.sky hz hw).2.congr
      filter_upwards [ow, hp] with i hw hp
      filter_upwards [o.eventually_mem hw] with v hv
      simpa only [map_sub, Pi.sub_apply, sub_eq_zero] using
        (reads_zero (rz _ hv.1) (show v.t < t from hv.2).le hp).2

end Reception

def ramp (t u : ℝ) : ℝ := Real.smoothTransition (t + 1 - u)

private lemma ramp_cd (t : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ramp t) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

def damp (t : ℝ) (f : Ground G) : Ground G :=
  fun u => ramp t u • f u

lemma damp_off (t : ℝ) (f : Ground G) : Past t (f - damp t f) := by
  intro u hu
  rw [Pi.sub_apply, damp, ramp, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    sub_self]

lemma damp_tame (t : ℝ) {f : Hy (Ground G)} (hf : TameRet β f) :
    TameBrief β (damp t f) where
  profile := hf.profile.mono fun h =>
    ⟨((ramp_cd _).comp (contDiff_apply ..)).smul h.cd,
      fun u _ _ => congrArg (ramp t u • ·) (h.per _ _ _)⟩
  past := ⟨_, hf.past.choose_spec.mono fun h _ hu => by rw [damp, h _ hu, smul_zero]⟩
  future := ⟨t+1, .of_forall (fun u hu => by
    rw [damp, ramp, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), zero_smul])⟩
  jets x hx := by
    -- x 0 bounded but spatial unbounded
    let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have itm : AllJetAt β 1 (fun y : V 4 => y 0) x :=
      AllJetAt.of_clm (L := L) (x := x)
        (β.of_bound (.const ‖L‖)) (β.of_bound hx.abs)
    obtain ⟨C, hc⟩ := bound_one_iff.mp hx
    have it := itm.comp_left (AllJetAt.of_compact (isCompact_Icc (a := -C) (b := C))
      (fun _ _ => (ramp_cd t).contDiffAt) (hc.mono fun h => abs_le.mp h))
    simpa only [one_mul] using! it.smul (hf.jets x hx)

variable [Tracks] [Sky.ReadAPI]

lemma ret_reception
    (ho : IsOpen b.recv)
    (hm : ∀ {v : Hy (V n)}, ‖v‖ ≲[β] 1 → b.Reception β 1 (b.mode v))
    (hg : ∀ {f : Hy (Ground G)}, TameFull β b.r f → b.Reception β 1 (b.green f))
    (hzero : ∀ {f t}, RetForce f → Past t f → ∀ u, u ≤ t →
      (b.ret f).u u = 0 ∧ (b.ret f).slots u = 0)
    (hrg : ∀ {f}, Brief f → b.ret f - b.green f = b.mode (b.B f))
    (hB : ∀ {f : Hy (Ground G)}, TameBrief β f → ‖b.B f‖ ≲[β] 1)
    {f : Hy (Ground G)} (hf : TameRet β f) : b.Reception β 1 (b.ret f) := by
  have rz : ∀ z ∈ b.recv, b.Reads 0 z := by
    intro z hz
    rw [← map_zero b.mode]
    exact (hm (β.of_bound (.const _))).reads hz
  refine Reception.patch ho rz (fun t => ?_)
  have hd := damp_tame t hf
  refine ⟨_, (hg (hd.full b.r)).add (hm (hB hd)), ?_⟩
  filter_upwards [hd.brief, hf.ret] with i hd hf
  rw [← hrg hd, add_sub_cancel, ← map_sub]
  exact hzero (hf.sub hd.ret) (damp_off t f)

omit [Sky.ReadAPI] in
lemma green_sky
    (hg : ∀ {f : Hy (Ground G)}, TameFull β b.r f → b.Reception β 1 (b.green f))
    (ho : IsOpen b.recv)
    (play : ∀ {f}, FullForce b.r f → b.Played f (b.green f))
    (shift : ∀ {f}, FullForce b.r f → ∀ k : ℤ,
      Song.shift b.P k (b.green f) = b.green (shiftForce (k * b.P) f))
    {f : Hy (Ground G)} (hf : TameFull β b.r f) (k : Hy ℤ) {z} (hz : z ∈ b.recv)
    {w : Hy Sky} (hw : Near (𝓝 z) w) :
    AllJetAt β (Real.exp (b.r * (k * b.P)))
      (fun a : Sky => b.read (b.green f) (a.shift (k * b.P))) w := by
  let T : Hy ℝ := b.r * (k * b.P)
  have h := ((hg (hf.shift (k * b.P))).sky hz hw).2.const_smul
    (Budget.Bound.refl (Real.exp T))
  simp only [mul_one] at h
  apply h.congr
  filter_upwards [hf.full, hw.eventually (ho.eventually_mem hz)] with i hf hw
  filter_upwards [ho.eventually_mem hw] with a ha
  simp only [(play hf).read_shift ha k, shift hf, map_smul, Pi.smul_apply]
  rw [← mul_smul, ← Real.exp_add, show T + -(b.r * (k * b.P)) = 0 by exact add_neg_cancel _,
    Real.exp_zero, one_smul]

end Scope
end

/-!
## W-edge estimates for modes

For a mode we need a two-sided exponential envelope to apply the
regularity theory. (Towards the future it may have to grow very
fast.) This also lets us charge differently shifted modes at their
respective remote sampling times, for use in the corner law.
-/

section
namespace Scope
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {e : Cal.Env} {n : ℕ} {β : Budget}

variable [Tracks] (b : Scope e n) in
/-- Growth condition yielding good bounds through times ≤ T − D,
for any ordinary T. -/
def Rises (β : Budget) (s : Hy (Song e.θ)) (D : Hy ℝ) : Prop :=
  ∃ A : Hy (ℝ → ℝ),
    Ev (s.rates = 0) ∧ (∀ lo : ℝ, WInput β b.τ lo s A) ∧
    ∀ (T : ℝ) (t : Hy ℝ), Ev (t ≤ T - D) → A t ≲ Real.exp (b.r * t)

private def env (r w D t : ℝ) : ℝ :=
  Real.exp (r * (t + D)) + Real.exp (w * (t + D))

private lemma plus {x y a b : Hy ℝ} (ga : Ev (0 ≤ a)) (gb : Ev (0 ≤ b))
    (hx : x ≲ a) (hy : y ≲ b) : x+y ≲ a+b :=
  (hx.trans (.of_le ga (gb.mono le_add_of_nonneg_right))).add
    (hy.trans (.of_le gb (ga.mono le_add_of_nonneg_left)))

private lemma breath_env {κ r w : ℝ} (h : -(0.1 * κ) ≤ r) (hw : r ≤ w)
    (D : Hy ℝ) : Breath κ (env r w D) := by
  have hr := Breath.exp (.const r) (.of_forall h)
  have hw := Breath.exp (.const w) (.of_forall (h.trans hw))
  unfold env
  exact {
    pos := .of_forall (fun _ => by positivity)
    cont := .of_forall (by fun_prop)
    ratio := fun s t hst => by
      have hst : s + D - (t + D) ≲ 1 := by simpa using hst
      exact plus (.of_forall (by intro; positivity)) (.of_forall (by intro; positivity))
        (hr.ratio _ _ hst) (hw.ratio _ _ hst)
    past := fun s t hst => by
      have hst : Ev (s + D ≤ t + D) := by simpa using hst
      simpa only [add_sub_add_right_eq_sub, add_mul] using
        plus (.of_forall (by intro; positivity)) (.of_forall (by intro; positivity))
          (hr.past _ _ hst) (hw.past _ _ hst)
  }

private lemma cost_env {D t : Hy ℝ} {r w T : ℝ}
    (hD : Ev (0 ≤ D)) (hr : r ≤ 0) (hw : r ≤ w)
    (ht : Ev (t ≤ T - D)) : env r w D t ≲ Real.exp (r * t) := by
  have he : Real.exp (r * (t + D)) ≲ Real.exp (r * t) :=
    .of_le (.of_forall (Real.exp_pos _).le) (hD.mono fun h =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right h) hr))
  apply he.add
  apply Bound.trans _ he
  apply Bound.of_at (Real.exp ((w-r)*T))
  filter_upwards [ht] with i ht
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    Real.exp_le_exp, ← sub_le_iff_le_add, ← sub_mul]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp ht) (sub_nonneg.mpr hw)

variable {b : Scope e n}

/-- Exponential power bound in the other direction (also used
when charging behavior through moderately many future periods). -/
lemma forward {A : V n ≃ₗ[ℝ] V n} {P : ℝ} (hp : 0 < P) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ (m : ℤ), 0 ≤ m → ∀ v : V n,
      ‖(A ^ m) v‖ ≤ Real.exp (w * (m * P)) * ‖v‖ := by
  let L := LinearMap.toContinuousLinearMap A.toLinearMap
  let w := ‖L‖ / P
  refine ⟨w, div_nonneg (norm_nonneg _) hp.le, fun m hm v => ?_⟩
  induction m, hm using Int.leInduction with
  | base => simp
  | succ k _ ih =>
    rw [add_comm k 1, zpow_add, zpow_one, add_comm (1:ℤ) k, LinearEquiv.mul_apply,
      Int.cast_add, add_mul, mul_add, Real.exp_add, Int.cast_one, one_mul, mul_comm (Real.exp (w * (k * P))), mul_assoc]
    refine (L.le_opNorm _).trans (mul_le_mul ?_ ih (norm_nonneg _) (Real.exp_pos _).le)
    unfold w
    rw [div_mul_cancel₀ _ hp.ne']
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

private lemma center (hp : 0 < b.P) (hr : b.r ≤ 0)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ), k ≤ 0 → ∀ v,
      ‖(b.A ^ k) v‖ ≤ C * Real.exp (b.r * (k * b.P)) * ‖v‖) :
    ∃ w, b.r ≤ w ∧ ∀ (j k : Hy ℤ) (v : Hy (V n)), ‖v‖ ≲[β] 1 →
      ‖(b.A ^ j) ((b.A ^ k) v)‖ ≲[β] env b.r w (k * b.P) (j * b.P) := by
  obtain ⟨C, hpC, hb⟩ := h
  obtain ⟨w, hω, hw⟩ := forward (A := b.A) hp
  refine ⟨w, hr.trans hω, fun j k v hv => ?_⟩
  have hh := (Budget.Bound.refl (env b.r w (k * b.P) (j * b.P))).mul
    ((β.of_bound (.const (max C 1))).mul hv)
  simp only [mul_one] at hh
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) hh
  intro
  rw [← LinearEquiv.mul_apply, ← zpow_add, env, ← add_mul, ← Int.cast_add,
    ← mul_assoc, mul_comm _ (max C 1)]
  rcases le_total (j+k) 0 with h|h
  · refine (hb _ h _).trans ?_
    gcongr
    · exact le_max_left ..
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · refine (hw _ h _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_add_of_nonneg_left (Real.exp_pos _).le).trans
      (le_mul_of_one_le_left (by positivity) (le_max_right ..))

variable [Tracks]

lemma rises_mode
    (hp : 0 < b.P) (hr : b.r ≤ 0) (hr' : -(0.1 * b.τ.rates.κ) ≤ b.r)
    (back : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ), k ≤ 0 → ∀ v,
      ‖(b.A ^ k) v‖ ≤ C * Real.exp (b.r * (k * b.P)) * ‖v‖)
    (shift : ∀ (j : ℤ) v, Song.shift b.P j (b.mode v) = b.mode ((b.A ^ j) v))
    (flow : ∀ v, b.τ.Flows (b.mode v))
    (drive : ∀ v, (b.mode v).drive = 0)
    (bound : ∀ v : Hy (V n),
      b.τ.slice 0 (b.mode v) ≲g[β, stGauge e.θ e.θ.mid] ‖v‖)
    (k : Hy ℤ) (hk : Ev (0 ≤ k)) (v : Hy (V n)) (hv : ‖v‖ ≲[β] 1) :
    b.Rises β (b.mode ((b.A ^ k) v)) (k * b.P) := by
  obtain ⟨w, hw, h⟩ := center (β := β) hp hr back
  refine ⟨env b.r w (k * b.P), .of_forall (congrArg Drive.rates (drive _)), fun lo => ?_,
    fun _ _ => cost_env (hk.mono fun hk => mul_nonneg (by exact_mod_cast hk) hp.le) hr hw⟩
  refine WInput.of_zero_force (breath_env hr' hw _) (.of_forall (flow _)) ?_ ?_ ?_ ?_
  · intro j
    simp only [shift]
    exact (bound _).trans (h j k v hv)
  · simp [drive, ev_const]
  · intro t
    simp only [Song.rates, drive, map_zero, norm_zero]
    exact .zero
  · simp only [Song.tape, drive, map_zero]
    exact .zero

omit [Tracks] in
private lemma taped_off {p : Hy (ℤ → Page)} {r : Hy Frame.Rates} {lo : Hy ℝ}
    {M : Hy (ℤ → ℝ → ℝ)} (h : Ev (p = 0)) : Taped β r lo M p := by
  obtain ⟨⟨Q, hQ, hb⟩, hc, hs⟩ : Taped β r lo M 0 := .zero
  exact {
    box := ⟨Q, hQ, (hb.and h).mono (fun h => by rw [h.2]; exact h.1)⟩
    clears := (hc.and h).mono fun h => by rw [h.2]; exact h.1
    size := fun k j t => .trans
      (.of_abs_le (h.mono fun h => by rw [h])) (hs k j t)
  }

lemma rises_green {f : Hy (Ground (EAlg.Ten ℝ))}
    (hr : -(0.1 * b.τ.rates.κ) ≤ b.r) (hf : TameFull β b.r f)
    (flow : Ev (b.τ.Flows (b.green f)))
    (drive : Ev ((b.green f).drive = Drive.accel f))
    (seam : ∀ k : Hy ℤ, b.τ.slice 0 (Song.shift b.P k (b.green f))
      ≲g[β, stGauge e.θ e.θ.mid] Real.exp (b.r * (k * b.P))) :
    b.Rises β (b.green f) 0 := by
  refine ⟨fun t => Real.exp (b.r * t), drive.mono (fun h => congrArg Drive.rates h),
    fun lo => ?_, fun _ _ _ => .rfl⟩
  have force : Ev ((b.green f).force = f) := drive.mono fun hd => congrArg Drive.force hd
  exact {
    breath := .exp (.const _) (.of_forall hr)
    flows := flow
    seam := seam
    per := by
      filter_upwards [hf.full, force] with i hf he
      rw [he]
      exact fun t _ => hf.1.per _
    force := fun x => (hf.jets x).congr (force.mono fun he => by rw [he])
    rates := fun _ => .of_abs_le <| drive.mono fun h => by
      have : (b.green f).rates = 0 := congrArg Drive.rates h
      rw [this, norm_zero, abs_zero]
      exact abs_nonneg _
    tape := taped_off <| drive.mono fun h => congrArg Drive.tape h
  }

end Scope
end

/-!
## Seam operations at a scope
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances

local notation "G" => Ten ℝ
variable {β : Budget} {e : Cal.Env} {n : ℕ}

section
variable {f : Ground G} {t : ℝ}

lemma Past.mute (h : Past t f) : (Drive.accel f).Mute (Iic t) :=
  Drive.mute_accel.mpr fun _ => h _

lemma Future.mute (h : Future t f) : (Drive.accel f).Mute (Ici t) :=
  Drive.mute_accel.mpr fun _ => h _

lemma RetForce.early (h : RetForce f) : (Drive.accel f).Early :=
  h.2.choose_spec.mute.early

lemma classes (h : Ha.Profile ⊤ f) (k) : f.Class k univ :=
  fun _ _ _ => contDiffAt_infty.mp h.cd.contDiffAt _

lemma periods (h : Ha.Profile ⊤ f) : f.Per univ := fun _ _ => h.per _

end

section Loud
variable {b : Scope e n} [Ground.RegAPI]

lemma TameFull.loud (hp : 0 < b.P) {f : Hy (Ground G)} (h : TameFull β b.r f) (j : ℝ) :
    Drive.accel f ≲g[β, b.τ.loud j 1 b.r] 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (j - 1)
  let k := e.θ.S + n
  obtain ⟨C, -, hb⟩ := loudGauge_of_jet (θ := e.θ) hp b.r (k := k) (j := j)
    (by unfold k; omega) (hn.le.trans (by unfold k; gcongr; omega))
  obtain ⟨d, ok, pos, hd⟩ := β.uniform (fun _ => True) (jnorm (k+1) f.uncurry)
    (fun x => Real.exp (b.r * x 0)) (fun x _ => (h.jets x (k+1)).bound)
  refine ⟨C*d, ?_, ?_⟩
  · filter_upwards [pos, h.full, hd] with i pos hf hd
    apply hb pos.le (periods hf.1) (classes hf.1 _) (fun z => ?_)
    simpa only [abs_of_nonneg (jnorm_nonneg ..), abs_of_pos (Real.exp_pos _)] using hd z trivial
  · exact β.bound_one.mpr (β.mul (β.const _) ok)

lemma FullForce.heard (hp : 0 < b.P) {f : Ground G} (h : FullForce b.r f) :
    b.τ.Heard b.r (Drive.accel f) := by
  obtain ⟨_, hd, -⟩ := (h.tame (β := .base)).loud hp e.θ.high
  exact ⟨1, one_pos, ev_const.mp (hd.mono fun hd => ⟨_, hd⟩)⟩

end Loud

namespace Scope.Pod

variable [Cal.SiteCore] [Tracks] [Cusp.Engine] {b : Scope e n} (p : b.Pod)
include p

section Ret
variable [Ground.RegAPI] [StateAPI] {f : Ground G}

lemma playback (h : RetForce f) : b.τ.PlayedBack e.θ.high (Drive.accel f) :=
  p.ready.playedBack p.ready.high
    (Take.admit_accel p.pos (k := e.θ.S + 80) (by omega)
      (by unfold Turf.high; push_cast; linarith) (periods h.1) (classes h.1 _)) h.early

lemma ret_zero {t} (h : RetForce f) (ht : Past t f) (u) (hu : u ≤ t) :
    (b.ret f).u u = 0 ∧ (b.ret f).slots u = 0 :=
  ((p.playback h).zero u (ht.mono hu).mute).2

lemma ret_shift (h : RetForce f) (k : ℤ) :
    Song.shift b.P k (b.ret f) = b.ret (shiftForce (k * b.P) f) := by
  simpa only [Drive.shift_accel] using! (p.playback h).shift k

end Ret

section Green
variable [Ground.RegAPI] [MotionAPI]

lemma streams {f} (h : FullForce b.r f) :
    b.τ.Streams b.r (Drive.accel f) (b.green f) :=
  p.ready.green p.deck.rate p.deck.gap (h.heard p.pos)

lemma green_shift {f} (h : FullForce b.r f) (k : ℤ) :
    Song.shift b.P k (b.green f) = b.green (shiftForce (k * b.P) f) := by
  simpa only [Drive.shift_accel] using!
    p.ready.green_shift p.deck.rate p.deck.gap (h.heard p.pos) k

lemma green_slice_shift {f} (h : FullForce b.r f) (k : ℤ) :
    b.τ.slice 0 (Song.shift b.P k (b.green f)) = b.τ.slices (b.green f) k := by
  have s := p.streams h
  have spool : b.τ.Spool (b.green f).tape := by
    rw [Song.tape, s.drive]
    exact (h.heard p.pos).spool
  rw [p.ready.slice_shift s.plays.1 spool, zero_add]
  rfl

variable [StateAPI] {f : Hy (Ground G)}

lemma green_seam (h : TameFull β b.r f) (k : Hy ℤ) :
    b.τ.slice 0 (Song.shift b.P k (b.green f))
      ≲g[β, stGauge e.θ e.θ.mid] Real.exp (b.r * (k * b.P)) := by
  obtain ⟨M, a⟩ := p.ready.amp_high p.deck.rate p.deck.gap zero_lt_one
  obtain ⟨c, hc, cheap⟩ := h.loud p.pos e.θ.high
  refine ⟨M*c*Green.weight (b.r * b.P) k, ?_, ?_⟩
  · filter_upwards [h.full, hc] with i hf hc
    rw [p.green_slice_shift hf k]
    exact st_down (Green.full_at (a.slices.2 hc) k)
      (by unfold Turf.high Turf.mid; linarith)
  · have eq (k : ℤ) : Green.weight (b.r * b.P) k = Real.exp (b.r * (k * b.P)) := by
      unfold Green.weight; congr 1; ring
    simpa only [eq, one_mul] using ((β.of_bound (.const M)).mul cheap).mul
      (Budget.Bound.refl (Green.weight (b.r * b.P) k))

lemma green_slice (h : TameFull β b.r f) :
    b.τ.slice 0 (b.green f) ≲g[β, stGauge e.θ e.θ.mid] 1 := by
  simpa using p.green_seam h 0

lemma rises_green (h : TameFull β b.r f) : b.Rises β (b.green f) 0 :=
  Scope.rises_green p.gentle h (h.full.mono fun hf => (p.streams hf).plays.1)
    (h.full.mono fun hf => (p.streams hf).drive) (p.green_seam h)

end Green

section Power
variable [TransportAPI]

omit p [Cal.SiteCore] [Cusp.Engine] in
lemma A_back_at {r : ℝ} (d : b.τ.Deck r b.f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ), k ≤ 0 → ∀ v,
      ‖(b.A ^ k) v‖ ≤ C * Real.exp (r * (k * b.P)) * ‖v‖ := by
  obtain ⟨M, c⟩ := d.cost d.ready
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right ..), fun k hk v => ?_⟩
  have eq : Green.weight (r * b.P) k = Real.exp (r * (k * b.P)) := by
    unfold Green.weight; congr 1; ring
  refine (c.action k hk v).trans ?_
  rw [eq, mul_right_comm M]
  gcongr
  exact le_max_left ..

end Power

variable [StateAPI] [Green.Cold] [Green.Dichotomy]

section Mode

lemma extends_mode (v) : b.τ.Extends b.r (b.f.emb v) (b.mode v) :=
  p.deck.extends_slow v

lemma mode_shift (k : ℤ) (v) :
    Song.shift b.P k (b.mode v) = b.mode ((b.A ^ k) v) :=
  p.deck.slow_shift v k

variable [TransportAPI]

lemma mode_slice (v : Hy (V n)) :
    b.τ.slice 0 (b.mode v) ≲g[β, stGauge e.θ e.θ.mid] ‖v‖ := by
  obtain ⟨M, c⟩ := p.deck.cost p.ready
  refine ⟨M*‖v‖, .of_forall ?_, ?_⟩
  · intro
    dsimp only
    rw [(p.extends_mode v).slice]
    exact st_down (c.emb.2 le_rfl) (by unfold Turf.mid; upar at p.valid.tower)
  · simpa using (β.of_bound (.const M)).mul (Budget.Bound.refl ‖v‖)

lemma rises_mode {k : Hy ℤ} (hk : Ev (0 ≤ k)) {v : Hy (V n)} (hv : ‖v‖ ≲[β] 1) :
    b.Rises β (b.mode ((b.A ^ k) v)) (k * b.P) :=
  Scope.rises_mode p.pos p.neg.le p.gentle (A_back_at p.deck) p.mode_shift
    (fun v => (p.extends_mode v).flows) (fun v => (p.extends_mode v).drive)
    p.mode_slice k hk v hv

lemma rises_mode_zero {v : Hy (V n)} (hv : ‖v‖ ≲[β] 1) :
    b.Rises β (b.mode v) 0 := by
  simpa using p.rises_mode (k := 0) (.of_forall le_rfl) hv

end Mode

variable [Ground.RegAPI] [MotionAPI]

lemma ret_green {f} (h : Brief f) :
    b.ret f - b.green f = b.mode (b.B f) :=
  (p.deck.slow_cue ((h.full _).heard p.pos) h.ret.early).symm

lemma B_shift {f} (h : Brief f) (k : ℤ) :
    b.B (shiftForce (k * b.P) f) = (b.A ^ k) (b.B f) := by
  simpa only [Drive.shift_accel] using!
    p.deck.cue_shift ((h.full _).heard p.pos) h.ret.early k

omit [Green.Cold] [Green.Dichotomy] in
lemma B_future {f} (h : Brief f) (t : Future 0 f) :
    b.B f = b.f.get (b.τ.slice 0 (b.ret f)) :=
  p.deck.cue_after_zero ((h.full _).heard p.pos) t.mute

lemma B_early {f} (h : Brief f) (k : ℤ) (hk : Past (k*b.P) f) :
    b.B f = (b.A ^ k).symm (-b.f.get (b.τ.slice 0 (Song.shift b.P k (b.green f)))) := by
  have t : Past 0 (shiftForce (k*b.P) f) := by simpa using hk.shift (k*b.P)
  symm
  rw [LinearEquiv.symm_apply_eq, ← p.B_shift h, p.green_shift (h.full _)]
  exact (p.deck.cue_before_zero (((h.shift _).full _).heard p.pos) t.mute).symm

variable [TransportAPI] {f : Hy (Ground G)}

lemma B_bound (h : TameBrief β f) : ‖b.B f‖ ≲[β] 1 := by
  obtain ⟨s, hs⟩ := h.past
  obtain ⟨k, hk⟩ := exists_int_lt (s/b.P)
  let L := LinearMap.toContinuousLinearMap (b.A ^ k).symm.toLinearMap
  obtain ⟨M, c⟩ := p.deck.cost p.ready
  obtain ⟨d, hd, hb⟩ := p.green_seam (h.full _) k
  have cost : ‖L‖ * (M*d) ≲[β] 1 := by
    simpa only [mul_one] using
      (β.of_bound (.const ‖L‖)).mul ((β.of_bound (.const M)).mul
        (hb.trans (β.of_bound (.const _))))
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) cost
  filter_upwards [h.brief, hs, hd] with i hf hs hd
  rw [p.B_early hf k (hs.mono ((lt_div_iff₀ p.pos).mp hk).le)]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_neg]
  exact c.get.2 (st_down hd (by unfold Turf.mid Turf.readLevel; linarith))

lemma ret_slice (h : TameRet β f) :
    b.τ.slice 0 (b.ret f) ≲g[β, stGauge e.θ e.θ.mid] 1 := by
  have v : EvValid (stGauge e.θ e.θ.mid) := .of_forall st_valid
  have d := damp_tame 0 h
  apply (v.add (p.green_slice (d.full _)) ((p.mode_slice _).trans (p.B_bound d))).congr
  filter_upwards [h.ret, d.brief] with i hf hd
  rw [← p.ret_green hd, ← map_add, add_sub_cancel,
      eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub]
  exact ((p.playback (hf.sub hd.ret)).zero _ (damp_off 0 f).mute).1

lemma B_small (h : TameBrief .base f)
    (low : ∀ k : ℕ, ∀ x : Hy (V 4), jnorm k f.uncurry x ≺ 1) :
    ‖b.B f‖ ≺ 1 := by
  have up (k : ℕ) (x : Hy (V 4)) : (k:ℝ)*jnorm k f.uncurry x ≺ 1 := by
    simpa [mul_comm] using (low k x).mul_bound (.const (k:ℝ)) (.of_forall one_ne_zero)
  obtain ⟨n, hn, v⟩ := overspill (fun k => ∀ x, (k:ℝ)*jnorm k f.uncurry x ≤ 1)
    (fun k => ev_forall.mpr fun x => (up k x).lt.mono fun h =>
      (le_abs_self _).trans (by simpa using h.le))
  have g : TameBrief .base ((n:ℝ) • f) := {
    past := ⟨_, h.past.choose_spec.mono fun hp => hp.smul _⟩
    future := ⟨_, h.future.choose_spec.mono fun hp => hp.smul _⟩
    profile := h.profile.mono fun hp => profile_smul hp _
    jets := fun x hx k => by
      have cd := (h.jets x hx k).cd
      refine ⟨cd.mono (fun c => (contDiffAt_const (c := (n:ℝ))).smul c),
        .of_le (.of_forall (jnorm_nonneg ..)) ?_⟩
      filter_upwards [cd, near_atTop.mp hn k, v] with i cd kn v
      change jnorm k ((n:ℝ) • f.uncurry) x ≤ _
      rw [jnorm_const_smul _ cd, Real.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (jnorm_mono kn) (by positivity)).trans (v _)
  }
  have hb := Budget.bound_base.mp (p.B_bound g)
  simp only [map_smul, norm_smul, Real.norm_natCast] at hb
  intro big
  let t : Hy ℝ := n
  have hn' : t ≲ 1 := by
    simpa using (((Bound.refl t).mul big).trans hb)
  obtain ⟨C, hC⟩ := bound_one_iff.mp hn'
  have larger := (tendsto_natCast_atTop_atTop.comp hn.tendsto).eventually
    (eventually_gt_atTop C)
  exact (hC.and larger).exists.elim fun _ h =>
    h.2.not_ge ((le_abs_self _).trans h.1)

end Scope.Pod

namespace Scope

variable [Tracks] {b : Scope e n}
variable {f : Ground G} {s : Song e.θ}

/-- A cleanly driven solution qualified at every seam. -/
structure Air (b : Scope e n) (f : Ground G) (s : Song e.θ) : Prop where
  force : Ha.Profile ⊤ f
  drive : s.drive = Drive.accel f
  shifts (k : ℤ) : b.τ.Plays (Song.shift b.P k s)

lemma Air.plays (a : b.Air f s) : b.τ.Plays s := by simpa using a.shifts 0

lemma Air.spool (a : b.Air f s) : b.τ.Spool s.tape := by
  rw [Song.tape, a.drive]
  exact Take.Spool.zero

omit [Tracks] in
lemma drum [Ground.RegAPI] (hf : Ha.Profile ⊤ f) {a z} (lt : a < z) :
    (DrumForce e.θ e.θ.mid (Icc a z)).mem f :=
  drum_mem_of_iso (n := e.θ.S + 50) (fun _ _ => hf.per _) (by omega)
    (by unfold Turf.mid; push_cast; linarith)
    (((classes hf _).mono (subset_univ _)).iso_compact (periods hf) (.Icc lt) isCompact_Icc)

variable [Cal.SiteCore] [Cusp.Engine] [LawAPI]

lemma Air.tune (a : b.Air f s) (p : b.Pod) : b.τ.TuneOn true univ s :=
  a.plays.1.tune p.basic

lemma Air.profile [StateAPI] [Ground.RegAPI] (a : b.Air f s) (p : b.Pod) :
    Ha.Profile (↑(e.θ.S / 10 : ℕ)) s.u := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun t => (a.tune p).per t trivial⟩
  obtain ⟨k, hk⟩ := exists_int_lt (x 0/b.P)
  have lo := (lt_div_iff₀ p.pos).mp hk
  obtain ⟨z, hi⟩ := exists_gt (x 0)
  have hz := lo.trans hi
  have start := p.ready.start k
  obtain ⟨_, d⟩ := p.ready.desk hz start p.ready.mid zero_lt_one
  obtain ⟨_, hs⟩ := (a.shifts k).2
  rw [p.ready.slice_shift a.plays.1 a.spool, zero_add] at hs
  obtain ⟨_, hd⟩ : (b.τ.vol e.θ.mid (Icc (k*b.P) z) 1).mem s.drive := by
    rw [a.drive]
    obtain ⟨_, h⟩ := drum (e := e) a.force hz
    exact ⟨_, volume_accel h⟩
  have vol := (d.bound
    (p.ready.restrict a.plays.1 (subset_univ _) .univ start.stage)
    (Take.vol_valid.mono hd (le_max_left ..)) (st_valid.mono hs (le_max_right ..))).1
  exact (Ground.Iso_class
    (Ground.Iso_of_le (Ground.Iso_mono vol.1 Ioo_subset_Icc_self) (by upar at p.valid.tower))
    isOpen_Ioo).at ⟨lo, hi⟩

lemma Air.dF (a : b.Air f s) (p : b.Pod) {x} (hx : sp x ∈ Ha.ki) :
    (b.τ.scene.dF b.τ.u s.u).uncurry x = f.uncurry x := by
  have eq := (a.tune p).eqn (x 0) trivial hx
  have h : s.force = f := congrArg Drive.force a.drive
  rw [h] at eq
  simpa [Take.linF, Take.dF, p.k_zero] using! eq

open Branching.Ha SmoothBranching.Ha SmoothBranching.Distr
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

omit [LawAPI] in
lemma Pod.split_dF (p : b.Pod) (v : Ground G) {x} (hx : sp x ∈ ki)
    (hd : orthodox.denvξ b.τ.scene b.τ.u v 0 (x 0) (sp x) = 0) :
    (b.τ.scene.dF b.τ.u v).uncurry x = lapp b.lc v.uncurry x := by
  have sm : orthodox.form.smoothAt
      (orthodox.env b.τ.scene b.τ.u (x 0) (sp x), b.τ.u (x 0) (sp x)) :=
    Reduced.form_smoothAt (p.basic.studio.good _ _ hx)
  rw [lapp, ← Ground.uncurry_j2]
  refine (orthodox.devalξ_split v 0 sm).trans ?_
  rw [hd, map_zero, add_zero]
  rfl

omit [LawAPI] in
lemma Pod.off (p : b.Pod) (v : Ground G) {x} (hx : sp x ∈ ki)
    (hx' : x ∉ b.τ.setup.locus) :
    (b.τ.scene.dF b.τ.u v).uncurry x = lapp b.lc v.uncurry x := by
  have hs : x ∉ b.τ.scene.senders := by
    rw [p.basic.shrink, Setup.shrink_senders]
    exact fun h => hx' (.inr h)
  exact p.split_dF v hx
    (eventually_zero_of_notMem_footprint (ki_cube hx)
      (fun h => hs (orthodox.denvξ_subset b.τ.scene b.τ.u v 0 h))).self_of_nhds

lemma Air.played [StateAPI] [Ground.RegAPI] [Sky.ReadAPI]
    (a : b.Air f s) (p : b.Pod) (h : b.Reception .base 1 s) :
    b.Played f s where
  drive := a.drive
  plays := a.plays
  reads := h.reads
  field := h.smooth_field
  sky := h.smooth_sky p.geom.recv.isOpen
  read_shift hz k := (h.reads (p.geom.recv.shift hz k)).shift
    (p.per_g k) (p.per_u k) (p.per_slots k)
  read_dilate hz := (h.reads hz).dilate
  profile := a.profile p
  dF := a.dF p
  resid hx off := (p.off _ hx off).symm.trans (a.dF p hx)

end Scope

namespace Scope.Pod

variable [Cal.SiteCore] [Tracks] [Cusp.Engine] {b : Scope e n}
variable (p : b.Pod)
include p

lemma ret_air [Ground.RegAPI] [StateAPI] {f} (h : RetForce f) :
    b.Air f (b.ret f) where
  force := h.1
  drive := (p.playback h).drive
  shifts k := by
    rw [p.ret_shift h]
    exact (p.playback (h.shift _)).plays e.θ.mid_le

lemma green_air [Ground.RegAPI] [MotionAPI] {f} (h : FullForce b.r f) :
    b.Air f (b.green f) where
  force := h.1
  drive := (p.streams h).drive
  shifts k := by
    rw [p.green_shift h]
    exact (p.streams (h.shift _)).plays

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]

lemma mode_air (v : V n) : b.Air 0 (b.mode v) where
  force := Brief.zero.1
  drive := by rw [map_zero, (p.extends_mode v).drive]
  shifts k := by
    rw [p.mode_shift]
    exact p.deck.plays_slow _

end Scope.Pod

namespace Scope

variable [Tracks]

/-- The remaining arc estimates for macros. A fixed station throughout;
perturbations of the operators are not covered here. -/
structure Lights (b : Scope e n) : Prop where
  receive {β : Budget} {s : Hy (Song e.θ)} : b.Rises β s 0 → b.Reception β 1 s
  corner {z} (hz : z ∈ b.recv) (v : V n) (t₀ : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      let a := b.mode ((b.A ^ (k : ℤ)) v)
      let t := t₀ - k * b.P
      let y := z.atTime b.g t
      let c := Sky.corner (fun u => (b.τ.slots u).frame) (fun u => (a.slots u).frame) y
      |b.read a y + c| < Real.exp (t * (0.02 * e.θ.α * b.τ.rates.κ))

variable {b : Scope e n}

lemma Reception.tame {s : Hy (Song e.θ)} (h : b.Reception β 1 s)
    (sl : b.τ.slice 0 s ≲g[β, stGauge e.θ e.θ.mid] 1) :
    b.Tame β 1 s where
  slice := sl
  field hx _ hy := (h.field hx).self_of_nhds hy
  sky hz _ hw := (h.sky hz hw).2

theorem Pod.macro_of_lights
    [Cal.SiteCore] [Cusp.Engine] [Sky.ReadAPI] [Ground.RegAPI]
    [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [MotionAPI] [TransportAPI]
    (p : b.Pod) (l : b.Lights)
    (rep : ∀ {m : ℕ}, 0 < m → ∀ {a}, b.τ.Plays a →
      a.tape = 0 → a.rates = 0 →
      (b.τ.rep m).Plays a ∧ (b.τ.rep m).slice 0 a = b.τ.slice 0 a) :
    b.Macros := by
  have m {β : Budget} {v : Hy (V n)} (hv : ‖v‖ ≲[β] 1) :=
    l.receive (p.rises_mode_zero hv)
  have g {β : Budget} {f : Hy (Ground G)} (hf : TameFull β b.r f) :=
    l.receive (p.rises_green hf)
  have r {β : Budget} {f : Hy (Ground G)} (hf : TameRet β f) :=
    ret_reception p.geom.recv.isOpen m g p.ret_zero p.ret_green p.B_bound hf
  have play_m v := (p.mode_air v).played p (m (Budget.base.of_bound (.const _)))
  have play_g {f} (hf : FullForce b.r f) := (p.green_air hf).played p (g hf.tame)
  have rz {z} (hz : z ∈ b.recv) : b.Reads 0 z := by simpa using (play_m 0).reads hz
  exact {
    mode := play_m
    mode_slice := fun v => (p.extends_mode v).slice
    mode_shift := p.mode_shift
    ret := fun h => (p.ret_air h).played p (r h.tame)
    ret_shift := p.ret_shift
    ret_zero := p.ret_zero
    ret_read_zero := fun h hs _ hz le => (reads_zero (rz hz) le (p.ret_zero h hs)).2
    green := play_g
    green_shift := p.green_shift
    ret_green := p.ret_green
    B_shift := p.B_shift
    B_future := p.B_future
    A_back := Pod.A_back_at p.deck'
    mode_bound := fun h => (m h).tame ((p.mode_slice _).trans h)
    ret_bound := fun h => (r h).tame (p.ret_slice h)
    green_bound := fun h => (g h).tame (p.green_slice h)
    green_sky := fun h => green_sky g p.geom.recv.isOpen play_g p.green_shift h
    B_bound := p.B_bound
    B_small := p.B_small
    corner := l.corner
    rep := rep
  }

end Scope

end

/-!
## Rays on the compactified arc

We give this argument independently of how frame labels were constructed.
We start from the existence and convergence of the comoving phase, then
bootstrap to smoothness to (and past) the past endpoint on suitable rays.
It's important to control the entire comoving phase, not just position,
for future non-stationary phase tests.
-/

section
namespace Bell
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Bell

open _root_.Filter _root_.Set Topology _root_.Frame SmoothBranching.Frame SmoothBranching.Bichar
open scoped _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed
sb_fix_matrix

lemma via {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {k : ℕ∞ω} {x : E} {f : E → F} {g : F → G}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (g ∘ f) x := hg.comp x hf

section Field

abbrev Energy := ℝ × Phase → ℝ

def X (H : Energy) (p : ℝ × Phase) : Phase :=
  hamVec (fderiv ℝ (fun l => H (p.1, l)) p.2)

abbrev travel (H : Energy) := odeC (X H)

variable {T b t : ℝ} {l : Phase} {H : Energy} {k m : ℕ∞ω}

lemma X_cd (km : k + 1 ≤ m) (h : ContDiffAt ℝ m H (t, l)) :
    ContDiffAt ℝ k (X H) (t, l) := by
  have d : ContDiffAt ℝ k (fun p => fderiv ℝ (fun v => H (p.1, v)) p.2) (t, l) :=
    ContDiffAt.fderiv
      (via (x := ((t, l), l)) (contDiffAt_fst.fst.prodMk contDiffAt_snd) h)
      contDiffAt_snd km
  exact (contDiffAt_pi.mpr (fun i => d.clm_apply contDiffAt_const)).prodMk
    (contDiffAt_pi.mpr fun i => (d.clm_apply contDiffAt_const).neg)

lemma fold_cd (hb : 0 < b) (h : ContDiffAt ℝ k H (time T b, l)) :
    ContDiffAt ℝ k (fold T H) (b, l) := by
  have f : ContDiffAt ℝ k Prod.fst (b, l) := contDiffAt_fst
  have c : ContDiffAt ℝ k (fun p => (time T p.1, p.2)) (b, l) :=
    (via f (cd_time hb.ne')).prodMk contDiffAt_snd
  refine (((f.inv hb.ne').pow 2).smul (via c h)).congr_of_eventuallyEq ?_
  exact (f.continuousAt.eventually (lt_mem_nhds hb)).mono fun _ hp => ite_eq_left hp

lemma X_fold (hb : 0 < b) :
    X (fold T H) (b, l) = (b⁻¹^2) • X H (time T b, l) := by
  have e : (fun v => fold T H (b, v)) = b⁻¹^2 • (fun v => H (time T b, v)) :=
    funext fun _ => ite_eq_left hb
  rw [X, X, e, fderiv_const_smul_field]
  exact Prod.ext rfl (funext fun _ => (mul_neg (b⁻¹ ^ 2) _).symm)

lemma time_le (hb : 0 < b) (le : b ≤ tick T t) :
    time T b ≤ t :=
  le_trans (b := time T (tick T t)) (by exact sub_le_sub_left (inv_anti₀ hb le) T) time_tick.le

end Field

variable {a : ℕ}

def start (r : Rates) (s : ℝ → Slot a) (z : Sky) : Phase :=
  comoving r s z.t z.phase

def energy (T : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) : Energy :=
  fold T (Function.uncurry (movingH g r s))

def orbit (T : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) (z : Sky) : ℝ → Phase :=
  (travel (energy T g r s)).flow (tick T z.t) (start r s z)

def pass (g : Met) (r : Rates) (s : ℝ → Slot a) (z : Sky) (t : ℝ) : Phase :=
  comoving r s t (Bichar.ray g z.t z.phase t)

variable {T : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} {z : Sky} {l : Phase} {t b : ℝ}

section Past
variable (mo : Motion g r s) (lt : z.t < T) (lab : Label g r s z.t z.phase l)
include mo lt lab

lemma follow (ht : t ≤ z.t) :
    (travel (energy T g r s)).Lives (tick T z.t) (start r s z) (tick T t) ∧
      orbit T g r s z (tick T t) = pass g r s z t := by
  let P := travel (energy T g r s)
  let c b := pass g r s z (time T b)
  have good : P.Good := odeC_good _
  have ini : c (tick T z.t) = start r s z := by
    simp only [c, pass, start, time_tick, ray_self]
  unfold orbit
  rw [← ini, ← time_tick (T := T) (t := t)] -- tick_time
  rw [tick_time]
  have hi : tick T z.t ∈ Ioc 0 (tick T z.t) := ⟨tick_pos lt, le_rfl⟩
  have hj : tick T t ∈ Ioc 0 (tick T z.t) := ⟨tick_pos (ht.trans_lt lt), tick_le ht lt⟩
  suffices sol : P.Sol c (Ioc 0 (tick T z.t)) from
    ⟨good.lives_of_sol isPreconnected_Ioc sol hi hj, good.eq_of_sol isPreconnected_Ioc sol hi hj⟩
  intro b hb
  have liv := lab.lives _ (time_le hb.1 hb.2)
  constructor
  · refine X_cd (k := 1) (m := 2) le_rfl (fold_cd hb.1 (mo.cd ?_))
    dsimp only [c, pass]
    rw [mo.left]
    exact liv.finish
  · rw [energy, X_fold hb.1]
    exact ((mo.deriv liv).scomp b (deriv_time hb.1.ne')).hasDerivWithinAt

lemma close (tail : ContDiffAt ℝ ∞ (energy T g r s) (0, l)) :
    (travel (energy T g r s)).Lives (tick T z.t) (start r s z) 0 ∧ orbit T g r s z 0 = l := by
  have hi := eventually_le_atBot z.t
  have tend : Tendsto (orbit T g r s z ∘ tick T) atBot (𝓝 l) :=
    lab.tendsto.congr' <| hi.mono fun _ ht => (follow mo lt lab ht).2.symm
  have good : (travel (energy T g r s)).Good := odeC_good _
  have h := good.lives_of_mapClusterPt (hi.mono (fun _ ht => (follow mo lt lab ht).1))
    tendsto_tick tend.mapClusterPt (X_cd (k := 1) (WithTop.coe_le_coe.mpr le_top) tail)
  exact ⟨h, tendsto_nhds_unique ((good.continuousAt_flow h).tendsto.comp tendsto_tick) tend⟩

end Past

structure Arc (T : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) (z : Sky) : Prop where
  lt : z.t < T
  lives : (travel (energy T g r s)).Lives (tick T z.t) (start r s z) 0
  lab : Label g r s z.t z.phase (orbit T g r s z 0)
  eq {t : ℝ} : t ≤ z.t → orbit T g r s z (tick T t) = pass g r s z t
  cd {b : ℝ} : b ∈ Icc 0 (tick T z.t) →
    ContDiffAt ℝ ∞ (energy T g r s) (b, orbit T g r s z b)
  ini : ContDiffAt ℝ ∞ (start r s) z

lemma either (hb : b ∈ Icc 0 (tick T t)) :
    b = 0 ∨ ∃ u ≤ t, b = tick T u :=
  hb.1.eq_or_lt.imp Eq.symm (fun lt => ⟨_, time_le lt hb.2, tick_time.symm⟩)

lemma makeArc (mo : Motion g r s) (lt : z.t < T) (lab : Label g r s z.t z.phase l)
    (ini : ContDiffAt ℝ ∞ (start r s) z)
    (high : ∀ t ≤ z.t, ContDiffAt ℝ ∞ (Function.uncurry (movingH g r s)) (t, pass g r s z t))
    (tail : ContDiffAt ℝ ∞ (energy T g r s) (0, l)) :
    Arc T g r s z := by
  obtain ⟨hl, rfl⟩ := close mo lt lab tail
  refine ⟨lt, hl, lab, (fun ht => (follow mo lt lab ht).2), fun {b} hb => ?_, ini⟩
  rcases either hb with rfl | ⟨t, ht, rfl⟩
  · exact tail
  rw [(follow mo lt lab ht).2]
  apply fold_cd (tick_pos (ht.trans_lt lt))
  rw [time_tick]
  exact high t ht

lemma cd_t : ContDiffAt ℝ ∞ Sky.t z :=
  (contDiffAt_pi.mp contDiffAt_fst) 0

namespace Arc

variable (h : Arc T g r s z)
include h

lemma seg (hb : b ∈ Icc 0 (tick T z.t)) :
    (travel (energy T g r s)).Lives (tick T z.t) (start r s z) b :=
  (odeC_good _).uIcc_life h.lives (by rwa [uIcc_of_ge (tick_pos h.lt).le])

lemma cd_flow (hb : b ∈ Icc 0 (tick T z.t)) :
    ContDiffAt ℝ ∞ (travel (energy T g r s)).flowMap (tick T z.t, start r s z, b) := by
  apply (odeC_good _).contDiffAt_flowMap (h.seg hb) (by simp) (by simp)
  rw [uIcc_of_ge hb.2]
  exact fun _ hu => X_cd (by simp) (h.cd ⟨hb.1.trans hu.1, hu.2⟩)

lemma cd_tick : ContDiffAt ℝ ∞ (fun z : Sky => tick T z.t) z :=
  (via (cd_t (z := z)) (Bell.cd_tick h.lt) :)

lemma path (hb : b ∈ Icc 0 (tick T z.t)) :
    ContDiffAt ℝ ∞ (Function.uncurry (orbit T g r s)) (z, b) := by
  have f : ContDiffAt ℝ ∞ Prod.fst (z, b) := contDiffAt_fst
  exact via ((via f h.cd_tick).prodMk ((via f h.ini).prodMk contDiffAt_snd)) (h.cd_flow hb)

lemma at_b (hb : b ∈ Icc 0 (tick T z.t)) :
    ContDiffAt ℝ ∞ (orbit T g r s z) b :=
  (via (x := b) ((contDiffAt_const (c := z)).prodMk contDiffAt_id) (h.path hb) :)

end Arc

end Bell
end

/-!
## Geometry of arcs at a scope
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Filter _root_.Set Topology _root_.Frame SmoothBranching.Frame SmoothBranching.Bichar SmoothBranching.Ultra
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed
sb_fix_matrix

namespace Bell
open SmoothBranching.Stab.Port.Bell

variable {a : ℕ}

/-- Stack of instantaneous inputs except for the metric value. -/
abbrev Pack (a : ℕ) := Rates × Slot a × Slot a × ℝ × Phase

def target (y : Pack a) : V 4 :=
  tx y.2.2.2.1 (y.2.1.X (y.1.dilPhase y.2.2.2.1 y.2.2.2.2).1)

def price (p : Pack a × Mat 4 4) : ℝ :=
  comovingHam (fun _ => p.2) p.1.1 p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.2

section Regularity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
local notation "C" f:max => ContDiffAt ℝ ∞ f x

lemma cd_speed {r : E → Rates} (hr : C r) : C (fun x => (r x).speed) :=
  hr.fst.tx hr.snd.fst

lemma cd_dil {r : E → Rates} {t : E → ℝ} (hr : C r) (ht : C t) :
    C (fun x => (r x).dil (t x)) :=
  contDiffAt_pi.mpr fun i => (ht.mul (contDiffAt_pi.mp (cd_speed hr) i)).exp

lemma cd_phase {r : E → Rates} {t : E → ℝ} {l : E → Phase}
    (hr : C r) (ht : C t) (hl : C l) :
    C (fun x => (r x).dilPhase (t x) (l x)) := by
  simp only [Rates.dilPhase, ← Rates.dil_neg]
  exact ((cd_dil hr ht).mul hl.fst).prodMk ((cd_dil hr ht.neg).mul hl.snd)

lemma cd_back {s : E → Slot a} {l : E → Phase} (hs : C s) (hl : C l) (ok : (s x).OK) :
    C (fun x => (s x).back (l x)) := by
  have v := Slot.cd_inv hs hl.fst ok
  exact v.prodMk ((Slot.cd_DX hs v).matrix_transpose.matrix_mulVec hl.snd)

lemma phase_ne {r : Rates} {t : ℝ} {l : Phase} (hn : l.2 ≠ 0) :
    (r.dilPhase t l).2 ≠ 0 := fun he => hn <| funext fun i =>
  (mul_eq_zero.mp (congrFun he i)).resolve_left (inv_ne_zero (r.dil_pos _ _).ne')

lemma cd_cost {r : E → Rates} {s v : E → Slot a} {t : E → ℝ} {l : E → Phase}
    {G : E → Mat 4 4} (hr : C r) (hs : C s) (hv : C v) (ht : C t) (hl : C l) (hG : C G)
    (ok : (s x).OK) (ne : (l x).2 ≠ 0) (hg : Sliced (G x)) :
    C (fun x => price ((r x, s x, v x, t x, l x), G x)) := by
  have ph := cd_phase hr ht hl
  have M := hG.pull (Slot.cd_Xjet hs hv ph.fst)
  have sl := ok.sliced (v x) (x := ((r x).dilPhase (t x) (l x)).1)
    (t := t x) (g := fun _ => G x) hg
  have h := via (M.prodMk ph.snd) (cd_ham sl (phase_ne ne))
  exact h.sub (hl.snd.dotProduct ((cd_speed hr).mul hl.fst))

end Regularity

lemma cd_price {r : Rates} {s v : Slot a} {t : ℝ} {l : Phase} {G : Mat 4 4}
    (ok : s.OK) (ne : l.2 ≠ 0) (hg : Sliced G) :
    ContDiffAt ℝ ∞ price ((r, s, v, t, l), G) := by
  have f : ContDiffAt ℝ ∞ Prod.fst ((r, s, v, t, l), G) := contDiffAt_fst
  exact cd_cost f.fst f.snd.fst f.snd.snd.fst f.snd.snd.snd.fst f.snd.snd.snd.snd
    contDiffAt_snd ok ne hg

lemma cd_target {p : Pack a} : ContDiffAt ℝ ∞ target p := by
  have f : ContDiffAt ℝ ∞ id p := contDiffAt_id
  have t := f.snd.snd.snd.fst
  exact t.tx (Slot.cd_X f.snd.fst (cd_phase f.fst t f.snd.snd.snd.snd).fst)

lemma cd_start {r : Rates} {s : ℝ → Slot a} {z : Sky}
    (hs : ContDiff ℝ ∞ s) (ok : (s z.t).OK) :
    ContDiffAt ℝ ∞ (start r s) z :=
  cd_phase contDiffAt_const cd_t.neg
    (cd_back (via (cd_t (z := z)) hs.contDiffAt) (contDiffAt_fst.sp.prodMk contDiffAt_snd) ok)

variable {g : Met} {r : Rates} {s : ℝ → Slot a} {z : Sky} {t : ℝ}

lemma target_pass (mo : Motion g r s) (v : Slot a) :
    target (r, s t, v, t, pass g r s z t) = (z.atTime g t).1 :=
  congrArg (fun e : Phase => tx t e.1) (mo.left t _)

lemma pass_ne (mo : Motion g r s) (h : Lives g z.t z.phase t) :
    (pass g r s z t).2 ≠ 0 := by
  have d := mo.domain t (pass g r s z t)
  unfold pass at d
  rw [mo.left] at d
  exact (d.mp h.finish).2

lemma cd_moving [ComoveAPI] {P : ℝ} (al : Aligned P g r s) (hs : ContDiff ℝ ∞ s)
    (h : Lives g z.t z.phase t) (hg : ContDiffAt ℝ ∞ g (z.atTime g t).1) :
    ContDiffAt ℝ ∞ (Function.uncurry (movingH g r s)) (t, pass g r s z t) := by
  let v := fun t => Frame.field g r t (s t)
  let q (x : ℝ × Phase) : Pack a := (r, s x.1, v x.1, x.1, x.2)
  let x := (t, pass g r s z t)
  have hv : ContDiff ℝ ∞ v := by
    rw [show v = deriv s from funext fun t => (al.hasDerivAt t).deriv.symm]
    exact ContDiff.deriv' (by simpa using hs)
  have f : ContDiffAt ℝ ∞ Prod.fst x := contDiffAt_fst
  have c : ContDiffAt ℝ ∞ q x :=
    contDiffAt_const.prodMk ((via f hs.contDiffAt).prodMk ((via f hv.contDiffAt).prodMk contDiffAt_id))
  have e : target (q x) = _ := target_pass al.motion (v t)
  have cg : ContDiffAt ℝ ∞ g (target (q x)) := e.symm ▸ hg
  have sl : Sliced (g (target (q x))) := by rw [e]; exact h.finish.1.sliced
  have d := via (c.prodMk (via (via c cd_target) cg))
    (cd_price (al.good t).ok (pass_ne al.motion h) sl)
  exact d

end Bell

namespace Scope

open SmoothBranching.Geometry Branching.Wedge SmoothBranching.Wedge Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {z : Sky} {T t : ℝ}

lemma Hut.frameLabel [Cal.SiteCore] [Sheet.ZoomGentleAPI] [Sheet.LabelAPI] [Sheet.RayAPI]
    (h : b.Hut) (hz : z ∈ b.recv) :
    ∃ l, Label b.g b.τ.rates b.τ.frame z.t z.phase l ∧ sp l.1 ≠ 0 := by
  obtain ⟨-, -, a, hs, hk⟩ := hz
  obtain ⟨_, lab⟩ := h.matched.labeling
  have diff {q} (o : b.sheet.Orbit b.g q)
      (ne : b.sheet.label b.g z.t z.phase ≠ q z.t) :
      b.sheet.labelAt b.g z.t z.phase 0 ≠ q 0 := by
    unfold Sheet.labelAt
    intro e
    rw [← h.raw.step_inv z.t (lab.label_unit a) 0, e, o.step] at ne
    exact ne rfl
  have nk := diff h.sink hk
  have zo := h.matched.zoom
  obtain ⟨l, hl⟩ := zo.ray.mpr ⟨a, nk⟩
  refine ⟨l, hl, fun e => diff h.source hs ?_⟩
  rw [← zo.toA_toY (by apply Sheet.rad_step) nk, ← zo.angular hl, e, zo.toA_zero]

open Branching.EAlg SmoothBranching.EAlg

variable (b) in
abbrev loop (T : ℝ) := orbit T b.g b.τ.rates b.τ.frame

abbrev tilt {θ : Turf} (a : Song θ) (t : ℝ) : Slot θ.a :=
  (a.slots t).frame

variable (b)

abbrev ripple (a : Song e.θ) : Met := b.τ.dI a.u

/-- Uses actual frame velocities, not factory velocities on off-shell
arguments. The metric here is the station chamber metric (agrees with
site I in the working region). -/
def brew (a : Song e.θ) (σ : ℝ) (p : ℝ × Phase) : ℝ :=
  let s := b.τ.frame + σ • tilt a
  comovingHam (b.τ.I + σ • b.ripple a) b.τ.rates p.1 (s p.1) (deriv s p.1) p.2

def jump (a : Song e.θ) (p : ℝ × Phase) : ℝ :=
  deriv (fun σ => b.brew a σ p) 0

structure Varies (a : Song e.θ) : Prop where
  tilt : Differentiable ℝ (Port.Scope.tilt a)
  diff {x : V 4} : x ∈ b.heart → DifferentiableAt ℝ (b.ripple a) x

/-- Cheap jets at ordinary points. -/
structure Rides (β : Budget) (a : Hy (Song e.θ)) : Prop where
  varies : Ev (b.Varies a)
  slot {t : ℝ} {u : Hy ℝ} : Near (𝓝 t) u → AllJetAt β 1 (tilt a) u
  field {x} : x ∈ b.heart → ∀ᶠ t in 𝓝 x, ∀ {y : Hy (V 4)}, Near (𝓝 t) y →
    AllJetAt β 1 a.u.uncurry y

def glowRate : ℝ := e.θ.α * b.τ.rates.κ

def Remote (l : Phase) : Prop := 0 < l.2 0 ∧ sp l.1 ≠ 0

lemma symm_ripple (a : Song e.θ) (x : V 4) : (b.ripple a x).IsSymm := by
  change (fderiv ℝ Reduced.decode (b.τ.u.uncurry x) (a.u.uncurry x)).IsSymm
  rw [Reduced.fderiv_decode]
  exact (isSymm_mat _).smul _

lemma cd_decode (v : Ten ℝ) : ContDiffAt ℝ ∞ (fderiv ℝ Reduced.decode) v :=
  (Reduced.decode_cd (n := ∞) contDiffAt_id).fderiv_right (by simp)

variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

structure Spire : Prop where
  pod : b.Pod
  frame : ContDiff ℝ ∞ b.τ.frame
  motion : Motion b.g b.τ.rates b.τ.frame
  arc {T : ℝ} {z : Sky} : z ∈ b.recv → z.t < T →
    Arc T b.g b.τ.rates b.τ.frame z ∧ Remote (b.loop T z 0)
  rides {β} {a : Hy (Song e.θ)} : b.Rises β a 0 → b.Rides β a
  tail {β} {a : Hy (Song e.θ)} {D : Hy ℝ} :
    b.Rises β a D → ∀ {l₀}, Remote l₀ →
    ∀ (T : ℝ) (t : Hy ℝ), Near atBot t → Ev (t ≤ T - D) →
    ∀ (l : Hy Phase), Near (𝓝 l₀) l →
      AllJetAt β (Real.exp (0.4 * b.glowRate * t)) (b.jump a) (t, l)

variable {b}

namespace Pod

variable (p : b.Pod)
include p

lemma rate_pos : 0 < b.glowRate := mul_pos p.α_pos p.κ_pos

lemma past_heart (hz : z ∈ b.recv) (ht : t ≤ z.t) : (z.atTime b.g t).1 ∈ b.heart :=
  p.geom.inside_heart (p.geom.recv_past hz ht).1

lemma varies [LawAPI] {a} (flow : b.τ.Flows a) : b.Varies a := by
  have t := flow.tune p.basic
  refine ⟨fun x => (t.slots _ trivial).fst.differentiableAt (by simp), fun {x} hx => ?_⟩
  have u := via (p.hut.u_sm x hx).self_of_nhds (cd_decode _)
  have v := t.smooth.at (z := x) trivial
  exact (u.differentiableAt (by simp)).clm_apply (v.differentiableAt (by
    simp; unfold Turf.xt; upar at p.valid.tower))

lemma arc [Sheet.ZoomGentleAPI] [Sheet.LabelAPI] [Sheet.RayAPI] [ComoveAPI]
    (fr : ContDiff ℝ ∞ b.τ.frame)
    (tail : ∀ (l : Phase), Remote l → ∀ k, Decays .base k 1
      (Function.uncurry (movingH b.g b.τ.rates b.τ.frame)) l)
    (hz : z ∈ b.recv) (lt : z.t < T) :
    Arc T b.g b.τ.rates b.τ.frame z ∧ Remote (b.loop T z 0) := by
  obtain ⟨l, hl, n⟩ := p.hut.frameLabel hz
  have a := makeArc p.hut.align.motion lt hl (cd_start fr (p.hut.slot_ok _))
    (fun t ht => cd_moving p.hut.align fr (hl.lives t ht)
      (p.hut.sm _ (p.past_heart hz ht)).self_of_nhds)
    (contDiffAt_infty.mpr (fun k => (tail l ⟨hl.pos, n⟩ k).cd T))
  obtain rfl := tendsto_nhds_unique hl.tendsto a.lab.tendsto
  exact ⟨a, hl.pos, n⟩

end Pod

section
omit [Cal.SiteCore] [Tracks] [Cusp.Engine]
lemma real_cost {y : Hy ℝ} {x : ℝ} (hy : Near (𝓝 x) y) : y ≲ 1 :=
  bound_one_iff.mpr ⟨_, hy.bounded.choose_spec.2.mono fun h => h.le⟩

lemma near_cost {E : Type} [NormedAddCommGroup E] {y : Hy E} {x : E} {β : Budget}
    (hy : Near (𝓝 x) y) : ‖y‖ ≲[β] 1 := β.of_bound (real_cost hy.norm)

lemma real_rev {y : Hy ℝ} {x : ℝ} (hy : Near (𝓝 x) y) (hx : x ≠ 0) : 1 ≲ y := by
  by_contra h
  have hh : y ≺ 1 := h
  exact hx (tendsto_nhds_unique hy.tendsto (near_zero_iff.mpr hh).tendsto)
end

namespace Pod

variable (p : b.Pod)
include p

lemma coord_cd (fr : ContDiff ℝ ∞ b.τ.frame) : ContDiff ℝ ∞ b.τ.view.coord :=
  contDiff_iff_contDiffAt.mpr fun x => Slot.cd_inv
    (via (contDiffAt_pi.mp (contDiffAt_id (x := x)) 0) fr.contDiffAt :)
    contDiffAt_id.sp (p.hut.slot_ok _)

lemma rides [Gear.Climate] [RegularityAPI] [MoldAPI] [LawAPI]
    {M : Mold} (vo : Vocal b.s b.τ M)
    {β} {a : Hy (Song e.θ)} (r : b.Rises β a 0) : b.Rides β a := by
  obtain ⟨A, -, wi, cost⟩ := r
  have h := vo.sounds_song (wi _)
  have cheap {t : ℝ} {u : Hy ℝ} (hu : Near (𝓝 t) u) : A u ≲[β] 1 := by
    obtain ⟨T, hT⟩ := exists_gt t
    exact β.of_bound ((cost T u (by simpa using hu.ev (ge_mem_nhds hT))).trans
      (real_cost (hu.map (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)) )))
  refine ⟨(wi 0).flows.mono p.varies, fun hu => (h.slots _).fst.mono (cheap hu), ?_⟩
  intro x hx
  filter_upwards [eventually_eventually_nhds.mpr (p.hut.near_D vo.built hx),
    p.hut.punctured_open.mem_nhds hx.2] with t hD off y hy
  have hi := (hy.map (p.coord_cd vo.sounds.smooth_slots.fst).continuous.continuousAt).norm
  exact (h.away.jet_coord (hy.ev hD)
    (β.of_bound (real_rev hi (norm_ne_zero_iff.mpr (p.hut.away off))))).mono
      (cheap (hy.map (continuous_apply 0).continuousAt))

end Pod

end Scope

end

/-!
## The lights are on

Integrate moving Hamiltonian variations over compact arcs, with
jets. This gives the reading estimates for a fixed station and the
quantitative echo bound on modes.
-/

namespace Scope
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Filter _root_.Set Topology _root_.Frame SmoothBranching.Frame SmoothBranching.Bichar SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {β : Budget}

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] {x : Hy E}

/-- Near with cheap jet. -/
structure Spot (β : Budget) (x : Hy E) (f : Hy (E → F)) (p : F) : Prop where
  near : Near (𝓝 p) (f x)
  jet : AllJetAt β 1 f x

namespace Spot

variable {f : Hy (E → F)} {g : Hy (E → G)} {p : F} {q : G}

lemma id {t : E} (h : Near (𝓝 t) x) : Spot β x id t :=
  ⟨h, .id (near_cost h)⟩

lemma const (p : F) : Spot β x (fun _ => p) p :=
  ⟨.const p, .const (β.of_bound (.const _))⟩

lemma prod (hf : Spot β x f p) (hg : Spot β x g q) : Spot β x (fun y => (f y, g y)) (p, q) :=
  ⟨hf.near.tendsto.prodMk_nhds hg.near.tendsto, hf.jet.prodMk hg.jet⟩

lemma post {g : F → G} (hf : Spot β x f p) (hg : ContDiffAt ℝ ∞ g p) :
    Spot β x (g ∘ f) (g p) :=
  ⟨hf.near.map hg.continuousAt, hf.jet.comp_left (.of_near hg hf.near)⟩

lemma fst {f : Hy (E → F × G)} {z} (h : Spot β x f z) :
    Spot β x (fun y => (f y).1) z.1 := h.post contDiffAt_fst

lemma snd {f : Hy (E → F × G)} {z} (h : Spot β x f z) :
    Spot β x (fun y => (f y).2) z.2 := h.post contDiffAt_snd

lemma vary {v : Hy (E → F)} {r : Hy (E → ℝ)} (hf : Spot β x f p)
    (hr : AllJetAt β 1 r x) (hz : Ev (r x = 0)) (hv : AllJetAt β 1 v x) :
    Spot β x (fun y => f y + r y • v y) p :=
  ⟨hf.near.tendsto.congr' (hz.mono (fun h => by change f x = f x + _; rw [h, zero_smul, add_zero])),
    hf.jet.add ((hr.smul hv).mono (by ugrow []))⟩

end Spot

lemma jet_deriv {r : Hy ℝ} {f : Hy (ℝ → F)} (hf : AllJetAt β 1 f r) :
    AllJetAt β 1 (deriv f) r :=
  (hf.fderiv.clm_apply (.const (β.of_bound (.const ‖(1 : ℝ)‖)))).mono (by ugrow [])

lemma jet_delta (hf : ‖x‖ ≲[β] 1) {f : Hy (ℝ × E → F)} (h : AllJetAt β 1 f (0, x)) :
    AllJetAt β 1 (fun y => deriv (fun r => f (r, y)) 0) x := by
  have v := (AllJetAt.zero.prodMk (AllJetAt.id hf)).comp_left h.fderiv
  refine ((v.clm_apply (.const (β.of_bound (.const ‖((1, 0) : ℝ × E)‖)))).mono
    (by ugrow [])).congr ((h 1).cd.mono fun c => ?_)
  have e : ContinuousAt (fun y => ((0:ℝ), y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [e.eventually (c.eventually (by simp))] with y cy
  exact ((cy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun t => (t, y))
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y))).deriv

end

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {T t : ℝ} {z : Sky}

lemma d_shift {a : Song e.θ} (fr : Differentiable ℝ b.τ.frame) (v : b.Varies a)
    (σ : ℝ) (u : ℝ) :
    deriv (b.τ.frame + σ • tilt a) u = deriv b.τ.frame u + σ • deriv (tilt a) u :=
  ((fr u).hasDerivAt.add ((v.tilt u).hasDerivAt.const_smul σ)).deriv

variable [Cal.SiteCore] [Tracks] [Cusp.Engine]

namespace Spire
open SmoothBranching.Ultra.Extensions

variable (s : b.Spire)
include s

lemma df : Differentiable ℝ b.τ.frame := s.frame.differentiable (by simp)

lemma west {x} (hx : x ∈ b.heart) : b.τ.I =ᶠ[𝓝 x] b.g := by
  have h := s.pod.hut.radius hx.1
  have c := (continuous_rad.comp continuous_sp).continuousAt (x := x)
  exact (c.eventually (gt_mem_nhds h)).mono fun _ hm =>
    (s.pod.hut.west (hm.le.trans (by norm_num))).symm

section
variable {a : Hy (Song e.θ)}

lemma field (h : b.Rides β a) {x : V 4} (hx : x ∈ b.heart)
    {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    AllJetAt β 1 (b.ripple a) y :=
  let c := via (s.pod.hut.u_sm x hx).self_of_nhds (cd_decode _)
  ((AllJetAt.of_near c hy).clm_apply ((h.field hx).self_of_nhds hy)).mono (by ugrow [])

lemma jump_day (h : b.Rides β a) (hz : z ∈ b.recv) (ht : t ≤ z.t)
    {p : Hy (ℝ × Phase)} (hp : Near (𝓝 (t, pass b.g b.τ.rates b.τ.frame z t)) p) :
    AllJetAt β 1 (b.jump a) p := by
  have i := Spot.id (β := β) ((Near.const (0:ℝ)).prodMk hp)
  have u := i.snd.fst
  have r := i.fst.jet
  have q := h.slot u.near
  have f := (u.post s.frame.contDiffAt).vary r (.of_forall rfl) (u.jet.comp_left q)
  have d := (u.post (s.frame.contDiffAt.derivWithin (by simp))).vary r (.of_forall rfl)
    (u.jet.comp_left (jet_deriv q))
  have v := (Spot.const b.τ.rates).prod (f.prod (d.prod i.snd))
  have x := v.post cd_target
  rw [target_pass s.motion] at x
  have hx := s.pod.past_heart hz ht
  have cd := ((s.pod.hut.sm _ hx).self_of_nhds).congr_of_eventuallyEq (s.west hx)
  have g := (x.post cd).vary r (.of_forall rfl) (x.jet.comp_left (s.field h hx x.near))
  rw [(s.west hx).self_of_nhds] at g
  have l := recv_lives hz ht
  have c := cd_price (s.pod.hut.slot_ok t) (pass_ne s.motion l) l.finish.1.sliced
    (r := b.τ.rates) (v := deriv b.τ.frame t) (t := t)
  refine jet_delta (f := fun y => b.brew a y.1 y.2) (near_cost hp)
    (((v.prod g).post c).jet.congr (h.varies.mono fun w =>
      .of_forall fun y => ?_))
  unfold brew
  dsimp only
  rw [d_shift s.df w]
  rfl

omit s [Cal.SiteCore] [Tracks] [Cusp.Engine] in
lemma jet_tau {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E}
    {f : Hy (E → ℝ)} (hx : ‖x‖ ≲[β] 1)
    (h : AllJetAt β 1 (fun y => y.1 * f y.2) (0, x)) : AllJetAt β 1 f x :=
  (jet_delta hx h).congr (.of_forall (.of_forall (fun z => by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (f z)).deriv.symm)))

lemma corner_day (h : b.Rides β a) {w : Hy Sky} (hw : Near (𝓝 z) w) :
    AllJetAt β 1 (Sky.corner b.τ.frame (tilt a)) w := by
  let F (p : Sky × Slot e.θ.a) := p.1.2 ⬝ᵥ p.2.X ((b.τ.frame p.1.t).inv (sp p.1.1))
  have c : ContDiffAt ℝ ∞ F (z, 0) := by
    have l : ContDiffAt ℝ ∞ Prod.fst (z, (0 : Slot e.θ.a)) := contDiffAt_fst
    exact l.snd.dotProduct (Slot.cd_X contDiffAt_snd (Slot.cd_inv
      (via (via l cd_t) s.frame.contDiffAt :) l.fst.sp (s.pod.hut.slot_ok _)))
  have i := Spot.id (β := β) ((Near.const (0:ℝ)).prodMk hw)
  have u := i.snd.post cd_t
  have e := (Spot.const 0).vary i.fst.jet (.of_forall rfl) (u.jet.comp_left (h.slot u.near))
  refine jet_tau (near_cost hw) (((i.snd.prod e).post c).jet.congr
    (.of_forall (.of_forall fun y => ?_)))
  simp only [F, Function.comp_apply, id_eq, zero_add]
  rw [(Slot.lin_X _).map_smul, dotProduct_smul]
  rfl

lemma glow (h : b.Rises β a 0) (hz : z ∈ b.recv) (lt : z.t < T)
    {u} (hu : u ∈ Icc 0 (tick T z.t)) {p : Hy (ℝ × Phase)}
    (hp : Near (𝓝 (u, b.loop T z u)) p) :
    AllJetAt β 1 (fold T (b.jump a)) p := by
  obtain ⟨arc, re⟩ := s.arc hz lt
  rcases either hu with rfl | ⟨t, ht, rfl⟩
  · exact fun k => Decays.jet
      ⟨0.4*b.glowRate, mul_pos (by norm_num) s.pod.rate_pos, fun v hv l hl =>
        (s.tail h re T v hv (hv.ev (eventually_le_atBot _)) l hl k).mono (by ugrow [])⟩ T hp
  have i := Spot.id (β := β) hp
  have pos := tick_pos (ht.trans_lt lt)
  have d := (i.fst.post (cd_time (T := T) pos.ne')).prod i.snd
  have near := d.near
  dsimp only [loop] at near
  rw [time_tick, arc.eq ht] at near
  have m := (i.fst.post ((contDiffAt_id.inv pos.ne').pow 2)).jet
  refine (((m.smul (d.jet.comp_left (s.jump_day (s.rides h) hz ht near))).mono
    (by ugrow [])).congr ?_)
  filter_upwards [i.fst.near.ev (lt_mem_nhds pos)] with _ hp
  exact (continuousAt_fst.eventually (lt_mem_nhds hp)).mono fun _ he => ite_eq_left he

end

variable [Sky.ReadAPI]

lemma marks (hz : z ∈ b.recv) (lt : z.t < T)
    {a} (v : b.Varies a)
    (cd : ∀ u ∈ Icc 0 (tick T z.t),
      ContDiffAt ℝ 0 (fun w => fold T (b.jump a) (w, b.loop T z w)) u) :
    Registers T b.g b.τ.frame (b.s.portVary a) z (b.jump a) (b.loop T z) where
  lt := lt
  lives := recv_lives hz
  cd := cd _
  cont {t} ht := by
    have l := recv_lives hz ht
    have c := l.deriv.continuousAt
    have hx := s.pod.past_heart hz ht
    have h := Sky.cd_src (z := z.atTime b.g t) l.finish.1.sliced l.finish.2
      (s.pod.hut.sm _ hx).self_of_nhds
    exact (((h.continuousAt.dotProduct
      (ten.continuous.continuousAt.comp ((v.diff hx).continuousAt.comp continuousAt_fst))).neg).comp c :)
  corner {t} ht := by
    have hx := s.pod.past_heart hz ht
    unfold loop
    rw [(s.arc hz lt).1.eq ht]
    refine Sky.corner_deriv (U := fun σ => deriv (b.τ.frame + σ • tilt a) t) _
      (recv_lives hz ht) (s.pod.hut.slot_ok _) ?_ ((v.tilt t).hasDerivAt) ?_
      (s.west hx) (v.diff hx) (b.symm_ripple _) (mat_ten_of_isSymm (b.symm_ripple _ _))
    · simpa using! (s.df t).hasDerivAt
    · simp_rw [d_shift s.df v]
      simpa only [one_smul] using
        ((hasDerivAt_id' (0:ℝ)).smul_const (deriv (tilt a) t)).const_add (deriv b.τ.frame t)

omit s [Cal.SiteCore] [Tracks] [Cusp.Engine] [Sky.ReadAPI] in
lemma unit_near {x y : Hy ℝ} {t : ℝ} (hx : Near (𝓝 t) x)
    (hy : Ev (y ∈ Icc 0 x)) : ∃ u ∈ Icc 0 t, Near (𝓝 u) y := by
  obtain ⟨v, hv⟩ := exists_gt t
  obtain ⟨u, hu, h⟩ := (isCompact_Icc (a := 0) (b := v)).exists_near
    ((hy.and (hx.ev (ge_mem_nhds hv))).mono fun h => ⟨h.1.1, h.1.2.trans h.2⟩)
  exact ⟨u, ⟨hu.1, le_of_tendsto_of_tendsto h.tendsto hx.tendsto (hy.mono fun h => h.2)⟩, h⟩

variable {a : Hy (Song e.θ)}

omit [Sky.ReadAPI] in
lemma spark (h : b.Rises β a 0) (hz : z ∈ b.recv) (lt : z.t < T)
    {w : Hy Sky} (hw : Near (𝓝 z) w)
    {u : Hy ℝ} (hu : Ev (u ∈ Icc 0 (tick T w.t))) :
    AllJetAt β 1 (fun y : Sky × ℝ => fold T (b.jump a) (y.2, b.loop T y.1 y.2)) (w, u) := by
  have ac := (s.arc hz lt).1
  obtain ⟨_, hm, hn⟩ := unit_near (hw.map ac.cd_tick.continuousAt) hu
  have i := Spot.id (β := β) (hw.prodMk hn)
  have d := i.snd.prod (i.post (ac.path hm))
  exact d.jet.comp_left (s.glow h hz lt hm d.near)

lemma registers (h : b.Rises β a 0) (hz : z ∈ b.recv) (lt : z.t < T)
    {w : Hy Sky} (hw : Near (𝓝 z) w) :
    Ev (Registers T b.g b.τ.frame (b.s.portVary a) w (b.jump a) (b.loop T w)) := by
  have c : Ev (∀ u ∈ Icc 0 (tick T w.t), ContDiffAt ℝ 0
      (fun v => fold T (b.jump a) (v, b.loop T w v)) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu =>
      (s.spark h hz lt hw hu 0).cd.mono fun c =>
        (via (contDiffAt_const.prodMk contDiffAt_id) c :)
  filter_upwards [c, hw.ev (s.pod.geom.recv.isOpen.eventually_mem hz),
    (hw.map cd_t.continuousAt).ev (gt_mem_nhds lt), (s.rides h).varies]
    with _ c hw l v using s.marks hw l v c

omit [Sky.ReadAPI] in
lemma fee (h : b.Rises β a 0) (hz : z ∈ b.recv) (lt : z.t < T)
    {w : Hy Sky} (hw : Near (𝓝 z) w) :
    AllJetAt β 1 (fun y => charge T (b.jump a) (b.loop T y) y.t) w := by
  have d := (Spot.id (β := β) hw).post (s.arc hz lt).1.cd_tick
  refine int_all (near_cost hw) .zero d.jet (fun u hu => s.spark h hz lt hw ?_)
  filter_upwards [hu, d.near.ev_pos (tick_pos lt)] with _ hu pos
  dsimp only [Function.comp, id] at pos
  rwa [uIcc_of_le pos.le] at hu

lemma receive (h : b.Rises β a 0) : b.Reception β 1 a where
  field := (s.rides h).field
  sky {z} hz w hw := by
    obtain ⟨T, lt⟩ := exists_gt z.t
    constructor
    · filter_upwards [s.registers h hz lt hw] with _ g
      have r := g.reads
      have e : b.read a w = _ := Sky.ReadAPI.read_eq r
      rw [Reads, e]
      exact r
    · obtain ⟨O, hO, d⟩ := exists_set_of_near
        (fun y => Registers T b.g b.τ.frame (b.s.portVary a) y (b.jump a) (b.loop T y))
        (fun _ => s.registers h hz lt)
      apply ((s.corner_day (s.rides h) hw).neg.sub (s.fee h hz lt hw)).congr
      filter_upwards [d, hw.ev (eventually_eventually_nhds.mpr hO)]
        with _ g hw
      filter_upwards [hw] with y hy using Sky.ReadAPI.read_eq (g y hy).reads

omit [Sky.ReadAPI] in
lemma fee_echo {D x : Hy ℝ} (h : b.Rises .base a D)
    (hz : z ∈ b.recv) (lt : z.t < T)
    {t₀ : ℝ} (hx : Near atBot x) (hx' : Ev (x ≤ t₀ - D)) :
    Ev (|charge T (b.jump a) (b.loop T z) x| < Real.exp (0.02 * b.glowRate * x)) := by
  have tick' := hx.map (tendsto_tick (T := T))
  have pos := (hx.ev (eventually_lt_atBot T)).mono (fun h => tick_pos h)
  suffices H : Ev (∀ u ∈ Ioc 0 (tick T x), ‖fold T (b.jump a) (u, b.loop T z u)‖ ≤
      Real.exp (0.02 * b.glowRate * x)) by
    filter_upwards [H, pos, tick'.ev (gt_mem_nhds zero_lt_one)] with i H p h
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (by rwa [uIoc_of_le p.le])).trans_lt ?_
    rw [sub_zero, abs_of_pos p]
    exact mul_lt_of_lt_one_right (Real.exp_pos _) h
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  have up := hu.mono fun h => h.1
  have un : Near (𝓝[>] 0) u := tendsto_nhdsWithin_iff.mpr ⟨
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tick'.tendsto
      (up.mono fun h => h.le) (hu.mono fun h => h.2), up⟩
  have tm := hu.mono fun h => time_le h.1 h.2
  obtain ⟨arc, re⟩ := s.arc hz lt
  have c := (arc.at_b (left_mem_Icc.mpr (tick_pos lt).le)).continuousAt
  have j := s.tail h re t₀ _ (un.map tendsto_time)
    ((tm.and hx').mono (fun h => h.1.trans h.2)) _
    (un.map (c.tendsto.mono_left nhdsWithin_le_nhds))
  have hi := un.map tendsto_inv_nhdsGT_zero
  let p := Budget.poly 0 u⁻¹
  have d : u⁻¹ ≐[p] 1 := by simpa only [Real.rpow_one] using (huge hi).same_poly_rpow (.const 1)
  have small := poly_decay hi (a := 0.38 * b.glowRate) (mul_pos (by norm_num) s.pod.rate_pos) T
  change Real.exp (0.38 * b.glowRate * time T u) ≺[p] 1 at small
  have e (v : ℝ) : Real.exp (0.4 * b.glowRate * v) =
      Real.exp (0.38 * b.glowRate * v) * Real.exp (0.02 * b.glowRate * v) := by
    rw [← Real.exp_add]; congr 1; ring
  have cost := j.val
  rw [Budget.bound_base] at cost
  simp only [e] at cost
  have hlt : u⁻¹^2 * ‖b.jump a (time T u, b.loop T z u)‖ ≺ Real.exp (0.02 * b.glowRate * time T u) := by
    have nz : Ev (Real.exp (0.02 * b.glowRate * time T u) ≠ 0) := .of_forall (Real.exp_ne_zero _)
    ugrow [d, small, cost, nz]
  filter_upwards [hlt.lt, up, tm] with _ lt up tm
  rw [fold, ite_eq_left up, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  refine ((le_abs_self _).trans lt.le).trans ?_
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left tm
    (mul_nonneg (by norm_num) s.pod.rate_pos.le))

variable [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]

lemma mode_reg (hz : z ∈ b.recv) (lt : z.t < T) (v) :
    Registers T b.g b.τ.frame (b.s.portVary (b.mode v)) z (b.jump (b.mode v)) (b.loop T z) :=
  ev_const.mp (s.registers (s.pod.rises_mode_zero (Budget.base.of_bound (.const ‖v‖))) hz lt (.const z))

lemma lights : b.Lights where
  receive := s.receive
  corner {z} hz v t₀ := by
    obtain ⟨T, lt⟩ := exists_gt z.t
    refine eventually_iff_near.mpr fun k hk => ?_
    have h := s.pod.rises_mode (k := show Hy ℤ from k) (.of_forall (Int.natCast_nonneg _))
      (Budget.base.of_bound (.const ‖v‖))
    simp only [Int.cast_natCast] at h
    have hx : Near atBot (t₀ - (k:ℝ) * b.P) := hk.map
      (tendsto_atBot_add_const_left _ t₀ (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const s.pod.pos)))
    filter_upwards [s.fee_echo h hz lt hx (.of_forall le_rfl),
      hx.ev (eventually_le_atBot z.t)] with i cost hx
    intro a t y c
    have g := s.mode_reg hz lt ((b.A ^ (k:ℤ)) v)
    have eq : b.read a y = -c - charge T (b.jump a) (b.loop T z) t :=
      Sky.ReadAPI.read_eq (g.reads_past hx)
    rw [eq, sub_add_eq_add_sub, neg_add_cancel, zero_sub, abs_neg]
    exact cost.trans_eq (congrArg Real.exp (show 0.02*b.glowRate*t = _ from by unfold glowRate; ring))

end Spire

/-! ## Building the light tower from wedge estimates -/

open Branching.Wedge SmoothBranching.Wedge SmoothBranching.Geometry

variable [Stage] [Gear.Climate] [StageAPI] [RegularityAPI] [StationTailAPI]
variable [Sheet.ZoomGentleAPI] [Sheet.LabelAPI] [Sheet.RayAPI] [ComoveAPI] [MoldAPI] [LawAPI]

lemma Pod.spire (p : b.Pod) (ok : b.OK) : b.Spire := by
  have r := ok.render
  obtain ⟨_, lo⟩ := r.exists_vocal.exists
  obtain ⟨_, v⟩ := lo.exists
  obtain ⟨_, vo, -⟩ := v 1 one_pos
  have fr : ContDiff ℝ ∞ b.τ.frame := vo.sounds.smooth_slots.fst
  let w := 0.44 * e.θ.α * b.τ.rates.κ
  have eq : w = 0.44 * b.glowRate := mul_assoc ..
  have pos : 0 < w := eq.symm ▸ mul_pos (by norm_num) p.rate_pos
  refine {
    pod := p
    frame := fr
    motion := p.hut.align.motion
    arc := p.arc fr fun _ rem _ => ⟨w, pos, fun _ ht _ hl => by
      simp only [one_mul]
      exact r.base_ham rem.1 rem.2 ht hl _⟩
    rides := p.rides vo
    tail := ?_
  }
  intro β a D h l₀ rem T t ht pay l hl
  obtain ⟨A, zero, wi, cost⟩ := h
  refine (r.ham (wi 0) zero rem.1 rem.2 ht hl).tan.mono ?_
  refine ((β.of_bound (cost T t pay)).mul (.refl (Real.exp (w*t)))).trans ?_
  simp only [← Real.exp_add, ← add_mul]
  have le : 0.4 * b.glowRate ≤ b.r + w := by
    have hr : -(0.01 * b.glowRate) < b.r := by rw [glowRate, ← mul_assoc]; exact p.slow
    linarith only [eq, p.rate_pos, hr]
  exact .of_le (.of_forall (Real.exp_pos _).le)
    ((ht.ev (eventually_le_atBot (0:ℝ))).mono fun ht =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right le ht))

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port
