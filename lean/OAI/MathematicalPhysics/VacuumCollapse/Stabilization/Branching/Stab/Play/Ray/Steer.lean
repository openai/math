module

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Local
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.SteerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Steer

open scoped Names

open_stabilization_methods

/-!
# Steering of ordinary ray jets

At a smooth model, realize an arbitrary smooth twisted forcing in
the slot equation by smooth twisted solutions to within a homogeneous
wave error flat on the ray, and optionally a constraint error flat
there. The hypothesis at the periodic multiplier is a **rate knob**:
all rates can be varied while retaining those flatness properties.
At the other possible exceptional multipliers we use a jet pulse
in the wave field.
The second part passes from a station to a smooth model. Only
one-sided smooth extension is needed. Use periodic plays from
the circle property as rate knobs, applying wedge regularity to
the play with a wedge fitted to the tape as well. At a strong
station these variations meet the constraint requirement.

Together this realizes the arbitrary jet specifications and
the repair theorem, at all not-too-light multipliers.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast
sb_fix_matrix

variable {θ : Turf}

local notation "F" => Ground (Ten ℝ)
local notation "Q" => ℝ → Slots θ

section Core

local notation "J" => ℝ → Frame.Slot θ.a
local notation "W" => ℝ → WaveSlots θ

structure Quiet (i : Input θ) (B : Prop) (h : F) : Prop where
  smooth : ContDiff ℝ ∞ h.uncurry
  op : Flat i (op i h.uncurry)
  cons : B → Flat i (cons i h.uncurry)

structure Knobs [Engine] (i : Input θ) (P : ℝ) (B : Prop) : Prop where
  valid : θ.Valid
  model : Model i P
  prep : i.Prepared P
  law : i.Law univ
  rich : B → Rich i
  turn (d : Frame.Rates) :
    ∃ (h : F) (q : Q), Quiet i B h ∧ Function.Periodic h P ∧ Function.Periodic q P ∧
      i.DLaw (d, 0, h, q) univ

variable {i : Input θ} {P : ℝ} {z : ℂ} {B : Prop}

/-! ## Linear structure -/

section
lemma un_add (h h' : F) : (h + h').uncurry = h.uncurry + h'.uncurry := rfl

lemma un_smul (r : ℝ) (h : F) : (r • h).uncurry = r • h.uncurry := rfl

variable (hi : Model i P) {h h' : F}

include hi

lemma Quiet.add (hh : Quiet i B h) (hh' : Quiet i B h') : Quiet i B (h + h') := by
  refine ⟨hh.smooth.add hh'.smooth, ?_, fun b => ?_⟩
  · rw [un_add, op_add i hh.smooth hh'.smooth]
    exact hh.op.add hh'.op (fun t => hi.cd_op t hh.smooth.contDiffAt)
      (fun t => hi.cd_op t hh'.smooth.contDiffAt)
  · rw [un_add, cons_add i hh.smooth hh'.smooth]
    exact (hh.cons b).add (hh'.cons b) (fun t => hi.cd_cons t hh.smooth.contDiffAt)
      (fun t => hi.cd_cons t hh'.smooth.contDiffAt)

lemma Quiet.smul (hh : Quiet i B h) (r : ℝ) : Quiet i B (r • h) := by
  refine ⟨(contDiff_const (c := r)).smul hh.smooth, ?_, fun b => ?_⟩
  · rw [un_smul, op_smul]
    exact hh.op.smul r (fun t => hi.cd_op t hh.smooth.contDiffAt)
  · rw [un_smul, cons_smul]
    exact (hh.cons b).smul r (fun t => hi.cd_cons t hh.smooth.contDiffAt)

end

lemma quiet_zero [Engine] (hi : Knobs i P B) : Quiet i B 0 := by
  obtain ⟨_, _, hh, _⟩ := hi.turn 0
  simpa only [zero_smul] using hh.smul hi.model 0

variable [Engine]

def step (i : Input θ) (d : Frame.Rates) (h : F) (q : Q) : Q :=
  i.dfield (d, 0, h, q)

lemma step_add (d d' : Frame.Rates) (h h' : F) (q q' : Q) :
    step i (d + d') (h + h') (q + q') = step i d h q + step i d' h' q' := by
  simp only [step, ← map_add, Prod.mk_add_mk, add_zero]

lemma step_smul (r : ℝ) (d : Frame.Rates) (h : F) (q : Q) :
    step i (r • d) (r • h) (r • q) = r • step i d h q := by
  simp only [step, ← map_smul, Prod.smul_mk, smul_zero]

lemma dv_add (h h' : F) (q q' : Q) :
    step i 0 (h + h') (q + q') = step i 0 h q + step i 0 h' q' := by
  rw [← step_add, add_zero]

lemma dv_smul (r : ℝ) (h : F) (q : Q) :
    step i 0 (r • h) (r • q) = r • step i 0 h q := by
  rw [← step_smul, smul_zero]

lemma dv_sub (h h' : F) (q q' : Q) :
    step i 0 (h - h') (q - q') = step i 0 h q - step i 0 h' q' := by
  rw [eq_sub_iff_add_eq, ← dv_add, sub_add_cancel, sub_add_cancel]

/-! ## Slot formulas -/

section CD

omit [Engine] in
lemma order (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

omit [Engine] in
lemma ground_class {h : F} (hh : ContDiff ℝ ∞ h.uncurry) {k : ℕ} :
    h.Class k univ :=
  fun _ _ _ => hh.contDiffAt.of_le (order k)

omit [Engine] in
lemma cd_pair {h : F} (hh : ContDiff ℝ ∞ h.uncurry)
    (d : Frame.Rates) (q : Q) :
    ContDiff ℝ ∞ (Input.g (d, 0, h, q)) :=
  (contDiff_const (c := 0)).prodMk hh

variable [LocatorAPI] (hi : Knobs i P B) {h : F}
include hi

lemma step_frame (hh : ContDiff ℝ ∞ h.uncurry)
    (d : Frame.Rates) (q : Q) (t : ℝ) :
    (step i d h q t).1 =
      Frame.lin i.met i.r t (i.frame t) (metric i h.uncurry) d (q t).1 :=
  LocatorAPI.dframe hi.valid hi.prep.toBase (v := (d, 0, h, q))
    ⟨.zero, ground_class hh⟩ (mem_univ t)

lemma step_shift (hh : ContDiff ℝ ∞ h.uncurry) (q : Q) (t : ℝ) :
    step i 0 (fun t => h (t + P)) (fun t => q (t + P)) t =
      step i 0 h q (t + P) := by
  have e := i.dfield_shift (0, 0, h, q) P t
    ((cd_pair hh _ _).contDiffAt.of_le (order _))
  rw [hi.model.per.shift_eq] at e
  exact e

lemma step_cd (hh : ContDiff ℝ ∞ h.uncurry) {k : ℕ} {q : Q}
    (hq : ContDiff ℝ k q) :
    ContDiff ℝ k (step i 0 h q) := by
  let v : Input θ := (0, 0, h, q)
  let n := depth θ
  have hv : ContDiff ℝ ∞ v.g := cd_pair hh 0 q
  have hi' : ContDiff ℝ ∞ i.g := hi.model.s.prodMk hi.model.u
  have e : step i 0 h q = fun t =>
      fderiv ℝ cook (i.lens n t) (i.dlens v n t) :=
    funext fun _ => LocatorAPI.dfield (hv.contDiffAt.of_le (order _))
  rw [e, contDiff_iff_contDiffAt]
  intro t
  have hq' : ContDiffAt ℝ k i.q t := hi.model.q.contDiffAt.of_le (order _)
  have ht : ContDiffAt ℝ k i.tip t :=
    Frame.Slot.cd_pt hq'.fst contDiffAt_id
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ cook) (i.lens n t) :=
    (LocatorAPI.smooth hi.valid (hi.model.fine.lens trivial)).fderiv_right le_rfl
  have hl : ContDiffAt ℝ k (i.lens n) t :=
    Input.cd_lens (hi'.contDiffAt.of_le (order _)) hq'
  have ha : ContDiffAt ℝ k (i.dlens v n) t :=
    contDiffAt_const.prodMk (hq.contDiffAt.prodMk
      (((Jar.cd (hv.contDiffAt.of_le (order _))).comp t ht).add
        (Jar.cd_step ((Jar.cd (hi'.contDiffAt.of_le (order _))).comp t ht)
          (Frame.Slot.cd_pt hq.contDiffAt.fst contDiffAt_const))))
  exact ((hd.of_le (order _)).comp t hl).clm_apply ha

lemma step_smooth (hh : ContDiff ℝ ∞ h.uncurry) {q : Q}
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (step i 0 h q) :=
  contDiff_infty.mpr fun _ => step_cd hi hh (hq.of_le (order _))

lemma step_cont (hh : ContDiff ℝ ∞ h.uncurry) {q : Q}
    (hq : Continuous q) : Continuous (step i 0 h q) := by
  apply (step_cd hi hh (k := 0) ?_).continuous
  rwa [Nat.cast_zero, contDiff_zero]

lemma upgrade (hh : ContDiff ℝ ∞ h.uncurry) {e q : Q}
    (he : ContDiff ℝ ∞ e)
    (hd : ∀ t, HasDerivAt q (step i 0 h q t + e t) t) :
    ContDiff ℝ ∞ q := by
  have hf : Differentiable ℝ q := fun t => (hd t).differentiableAt
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using hf.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext fun t => (hd t).deriv]
    exact ⟨hf, by simp, (step_cd hi hh ih).add (he.of_le (order _))⟩

end CD

/-! ## Steering the frame -/

def fuse (q : J) (r : W) : Q := fun t => (q t, r t)

def Drives (i : Input θ) (d : Frame.Rates) (h : F) (q : J) (e : J) : Prop :=
  ∀ t, HasDerivAt q ((step i d h (fuse q 0) t).1 + e t) t

section

variable {d d' : Frame.Rates} {h h' : F} {q q' e e' : ℝ → Frame.Slot θ.a}

lemma Drives.add (hd : Drives i d h q e) (hd' : Drives i d' h' q' e') :
    Drives i (d + d') (h + h') (q + q') (e + e') := by
  intro t
  have u : fuse (q + q') 0 = fuse q 0 + fuse q' 0 := by
    funext s
    exact Prod.ext rfl (add_zero _).symm
  rw [u, step_add, Pi.add_apply, Prod.fst_add, Pi.add_apply, add_add_add_comm]
  exact (hd t).add (hd' t)

lemma Drives.smul (hd : Drives i d h q e) (r : ℝ) :
    Drives i (r • d) (r • h) (r • q) (r • e) := by
  intro t
  have u : fuse (r • q) 0 = r • fuse q 0 := by
    funext s
    exact Prod.ext rfl (smul_zero r).symm
  rw [u, step_smul, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply, ← smul_add]
  exact (hd t).const_smul _

lemma Drives.cont (hd : Drives i d h q e) : Continuous q :=
  continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt

end

variable [LocatorAPI]

lemma drives_iff (hi : Knobs i P B) {h : F} (hh : ContDiff ℝ ∞ h.uncurry)
    (d : Frame.Rates) (q e : J) :
    Drives i d h q e ↔
      ∀ t, HasDerivAt q
        (Frame.lin i.met i.r t (i.frame t) (metric i h.uncurry) d (q t) + e t) t := by
  simp only [Drives, step_frame hi hh, fuse]

lemma drives_empty (hi : Knobs i P B) (d : Frame.Rates) (q e : J)
    (h : ∀ t, HasDerivAt q
      (Frame.lin i.met i.r t (i.frame t) 0 d (q t) + e t) t) :
    Drives i d 0 q e := by
  have hz : metric i (0 : F).uncurry = 0 :=
    funext fun x => map_zero (fderiv ℝ _ _)
  rwa [drives_iff hi (quiet_zero hi).smooth, hz]

/-! ### Periodic frame forcing -/

lemma periodic_real [Frame.FloquetAPI] (hi : Knobs i P B)
    {e : J} (hc : Continuous e) (hp : Function.Periodic e P) :
    ∃ (h : F) (q : J), Function.Periodic h P ∧ Function.Periodic q P ∧
      Quiet i B h ∧ Drives i 0 h q e := by
  obtain ⟨d, q, hqp, _, hqd⟩ := Frame.solve_periodic hi.model.aligned hc hp 0
  -- Cancel the rate change d by varying the wave field.
  obtain ⟨h, u, hh, hhp, hup, hd⟩ := hi.turn (-d)
  have hv : Drives i (-d) h (fun t => (u t).1) 0 := by
    rw [drives_iff hi hh.smooth]
    intro t
    rw [Pi.zero_apply, add_zero, ← step_frame hi hh.smooth]
    exact Frame.d_fst (hd t trivial)
  have hy := (drives_empty hi d q e hqd).add hv
  rw [add_neg_cancel, zero_add, add_zero] at hy
  exact ⟨_, _, hhp, hqp.add (fun t => congrArg Prod.fst (hup t)), hh, hy⟩

def Answer (i : Input θ) (P : ℝ) (B : Prop) (z : ℂ) (e : Cx J) : Prop :=
  ∃ (h : Cx F) (q : Cx J), h.Twist P z ∧ q.Twist P z ∧
    (∀ w, Quiet i B (h w)) ∧ ∀ w, Drives i 0 (h w) (q w) (e w)

omit [Engine] [LocatorAPI] in
lemma pair_periodic {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : ℝ → E}
    (hf : Function.Periodic f P) (hg : Function.Periodic g P) :
    (Cx.pair f g).Twist P 1 := by
  intro w t
  simp only [Cx.pair_apply, Pi.sub_apply, Pi.smul_apply, mul_one, hf _, hg _]

lemma periodic [Frame.FloquetAPI] (hi : Knobs i P B)
    {e : Cx J} (hc : ∀ w, Continuous (e w)) (ht : e.Twist P 1) :
    Answer i P B 1 e := by
  obtain ⟨h, q, hp, qp, hh, hd⟩ :=
    periodic_real hi (hc 1) (fun t => by rw [ht, mul_one])
  obtain ⟨h', q', hp', qp', hh', hd'⟩ :=
    periodic_real hi (hc (-Complex.I)) (fun t => by rw [ht, mul_one])
  refine ⟨_, _, pair_periodic hp hp', pair_periodic qp qp', fun w => ?_, fun w => ?_⟩
  · rw [Cx.pair_apply, sub_eq_add_neg, ← neg_smul]
    exact (hh.smul hi.model _).add hi.model (hh'.smul hi.model _)
  · rw [Cx.pair_apply, Cx.pair_apply, Cx.formula]
    simpa only [neg_smul, ← sub_eq_add_neg, smul_zero, add_zero, Cx.re, Cx.im] using
      (hd.smul w.re).add (hd'.smul (-w.im))

/-! ### Nonperiodic forcing -/

lemma nonresonant [Frame.TwistAPI] (hi : Knobs i P B)
    {e : Cx J} (hc : ∀ w, Continuous (e w)) (ht : e.Twist P z)
    (hn : ∀ j : Frame.Mode θ.a, z ≠ j.mult i.r P) :
    Answer i P B z e := by
  obtain ⟨q, hq, hd⟩ := Frame.solve_nonresonant hi.model.aligned hn hc ht
  exact ⟨0, q, fun _ _ => rfl, hq, fun _ => quiet_zero hi,
    fun w => drives_empty hi 0 _ _ (hd w)⟩

lemma resonant [PulseAPI] [Frame.TwistAPI] (hi : Knobs i P B)
    {e : Cx J} (hc : ∀ w, Continuous (e w)) (ht : e.Twist P z)
    {j : Frame.Mode θ.a} (hj : ¬ j.neutral) (he : z = j.mult i.r P) :
    Answer i P B z e := by
  obtain ⟨u, hu, ht', ho, hC, hk⟩ := PulseAPI.pulse hi.model hj
  obtain ⟨α, q, hq, hd⟩ := Frame.solve_resonant hi.model.aligned hj he hc ht hk
  let v := Ground.curry u
  have ev : v.uncurry = u := by simp [v]
  have hv : Quiet i B v :=
    ⟨ev.symm ▸ hu, ev.symm ▸ ho, fun b => ev.symm ▸ hC (hi.rich b)⟩
  let h := α • Cx.single v
  have eh (w : ℂ) : h w = (w * α).re • v := Cx.single_apply _ _
  have hh (w : ℂ) : Quiet i B (h w) := eh w ▸ hv.smul hi.model _
  refine ⟨h, q, Cx.Twist.smul ?_ α, hq, hh, fun w => ?_⟩
  · intro w t
    funext x
    have hv' : v (t + P) x = j.mult i.r P • v t x := by
      simpa only [← tx_add, add_zero, v, Ground.curry] using ht' (tx t x)
    simp only [Cx.single_apply, Pi.smul_apply, hv', smul_smul, he, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · have hm : metric i (h w).uncurry = (α • Cx.single (metric i u)) w := by
      rw [eh, un_smul, ev, Cx.smul_apply, Cx.single_apply]
      funext x
      rw [metric, Pi.smul_apply, map_smul]
      rfl
    rw [drives_iff hi (hh w).smooth, hm]
    exact hd w

lemma solve_frame [PulseAPI] [Frame.TwistAPI] [Frame.FloquetAPI]
    (hi : Knobs i P B) {e : Cx J} (hc : ∀ w, Continuous (e w)) (ht : e.Twist P z) :
    Answer i P B z e := by
  by_cases he : ∃ j : Frame.Mode θ.a, z = j.mult i.r P
  · obtain ⟨j, he⟩ := he
    by_cases hj : j.neutral
    · rw [(Frame.Mode.mult_eq_one hi.model.aligned.valid hi.prep.pos).mpr hj,
        Complex.ofReal_one] at he
      subst z
      exact periodic hi hc ht
    · exact resonant hi hc ht hj he
  · exact nonresonant hi hc ht (not_exists.mp he)

/-! ## Completing wave slots -/

def join (q : Cx J) (r : Cx W) : Cx Q := Cx.ofLinear
  { toFun := fun w => fuse (q w) (r w)
    map_add' := fun w v => by rw [map_add, map_add]; rfl
    map_smul' := fun x w => by rw [map_smul, map_smul]; rfl }

def front (e : Cx Q) : Cx J := Cx.ofLinear
  { toFun := fun w t => (e w t).1
    map_add' := fun w v => by rw [map_add]; rfl
    map_smul' := fun x w => by rw [map_smul]; rfl }

def tail (e : Cx Q) : Cx W := Cx.ofLinear
  { toFun := fun w t => (e w t).2
    map_add' := fun w v => by rw [map_add]; rfl
    map_smul' := fun x w => by rw [map_smul]; rfl }

def velo (i : Input θ) (h : Cx F) (q : Cx Q) : Cx Q := Cx.ofLinear
  { toFun := fun w => step i 0 (h w) (q w)
    map_add' := fun w v => by rw [map_add, map_add, dv_add]
    map_smul' := fun x w => by rw [map_smul, map_smul, dv_smul]; rfl }

omit [Engine] [LocatorAPI] in
lemma join_twist {q : Cx J} {r : Cx W} (hq : q.Twist P z) (hr : r.Twist P z) :
    (join q r).Twist P z :=
  fun w t => Prod.ext (hq w t) (hr w t)

lemma velo_twist (hi : Knobs i P B) {h : Cx F} {q : Cx Q}
    (hh : ∀ w, ContDiff ℝ ∞ (h w).uncurry)
    (ht : h.Twist P z) (hq : q.Twist P z) :
    (velo i h q).Twist P z := by
  intro w t
  have e := (step_shift hi (hh w) (q w) t).symm
  rw [funext (ht w), funext (hq w)] at e
  exact e

def Driven (i : Input θ) (h : F) (q e : Q) : Prop :=
  ∀ t, HasDerivAt q (step i 0 h q t + e t) t

lemma complete (hi : Knobs i P B)
    {h : F} (hh : ContDiff ℝ ∞ h.uncurry)
    {q : J} {e : Q} (hd : Drives i 0 h q (fun t => (e t).1))
    {r : W} (hr : ∀ t, HasDerivAt r
      ((step i 0 0 (fuse 0 r) t).2 + (step i 0 h (fuse q 0) t + e t).2) t) :
    Driven i h (fuse q r) e := by
  intro t
  have df : HasDerivAt q (step i 0 h (fuse q r) t + e t).1 t := by
    rw [drives_iff hi hh] at hd
    rw [Prod.fst_add, step_frame hi hh]
    exact hd t
  suffices dw : HasDerivAt r (step i 0 h (fuse q r) t + e t).2 t from df.prodMk dw
  have eq : fuse 0 r + fuse q 0 = fuse q r :=
    funext fun _ => Prod.ext (zero_add _) (add_zero _)
  have u := hr t
  rw [← Prod.snd_add, ← add_assoc, ← Pi.add_apply, ← dv_add, eq, zero_add] at u
  exact u

theorem solve [PulseAPI] [Frame.TwistAPI] [Frame.FloquetAPI] [CastAPI]
    (hi : Knobs i P B) (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
    {e : Cx Q} (hc : ∀ w, ContDiff ℝ ∞ (e w)) (ht : e.Twist P z) :
    ∃ (h : Cx F) (p : Cx Q), h.Twist P z ∧ p.Twist P z ∧
      (∀ w, Quiet i B (h w)) ∧ (∀ w, ContDiff ℝ ∞ (p w)) ∧
      ∀ w, Driven i (h w) (p w) (e w) := by
  obtain ⟨h, q, htw, qtw, hh, hd⟩ := solve_frame hi (e := front e)
    (fun w => (hc w).continuous.fst) (fun w t => congrArg Prod.fst (ht w t))
  -- Wave-slot residual at zero wave slots.
  let v := velo i h (join q 0) + e
  have vt : v.Twist P z :=
    (velo_twist hi (fun w => (hh w).smooth) htw (join_twist qtw (fun _ _ => rfl))).add ht
  have vc (w : ℂ) : Continuous (v w) :=
    (step_cont hi (hh w).smooth ((hd w).cont.prodMk continuous_const)).add
      (hc w).continuous
  obtain ⟨r, rtw, hr⟩ := CastAPI.wave_source hi.valid hi.prep hi.law hz (e := tail v)
    (fun w t => congrArg Prod.snd (vt w t)) (fun w => (vc w).snd)
  have hd' (w : ℂ) : Driven i (h w) (join q r w) (e w) :=
    complete hi (hh w).smooth (hd w) (hr w)
  exact ⟨h, _, htw, join_twist qtw rtw, hh,
    fun w => upgrade hi (hh w).smooth (hc w) (hd' w), hd'⟩

/-! ## Application with wave specification / repair -/

local notation "H" => V 4 → Ten ℝ

section
omit [Engine] [LocatorAPI]

def un (h : Cx F) : Cx H := Cx.ofLinear
  { toFun := fun w => (h w).uncurry
    map_add' := fun w v => by rw [map_add]; rfl
    map_smul' := fun r w => by rw [map_smul]; rfl }

def cur (u : Cx H) : Cx F := Cx.ofLinear
  { toFun := fun w => Ground.curry (u w)
    map_add' := fun w v => by rw [map_add]; rfl
    map_smul' := fun r w => by rw [map_smul]; rfl }

lemma shift (h : F) (x : V 4) :
    h.uncurry (x + tx P 0) = h (x 0 + P) (sp x) := by
  simp [Ground.uncurry, sp_add]

lemma un_twist {h : Cx F} (ht : h.Twist P z) : (un h).Twist (tx P 0) z := by
  intro w x
  exact (shift (h w) x).trans (congrFun (ht w _) _)

lemma un_defect (h : Cx F) (w : ℂ) :
    defect (tx P 0) z (un h) w = Ground.uncurry (defect P z h w) := by
  funext x
  exact congrArg (· - _) (shift (h w) x)

lemma un_cur (u : Cx H) (w : ℂ) : (cur u w).uncurry = u w :=
  Ground.uncurry_curry _

lemma cur_twist {u : Cx H} (ht : u.Twist (tx P 0) z) : (cur u).Twist P z := by
  intro w t
  funext x
  change u w (tx _ _) = u _ (tx t x)
  simpa only [← tx_add, add_zero] using ht w (tx t x)

lemma defect_add_twist {g : Cx F} (ht : g.Twist P z) (h : Cx F) (w : ℂ) :
    defect P z (h + g) w = defect P z h w := by
  funext t
  simp only [defect, Cx.add_apply, Pi.add_apply, ht w t, add_sub_add_right_eq_sub]

lemma defect_smooth {h : Cx F} (hh : ∀ w, ContDiff ℝ ∞ (h w).uncurry) (w : ℂ) :
    ContDiff ℝ ∞ (Ground.uncurry (defect P z h w)) := by
  rw [← un_defect]
  exact ((hh w).comp (contDiff_id.add contDiff_const)).sub (hh _)

end

omit [LocatorAPI] in
lemma Driven.offset {h g : F} {q e : Q}
    (hd : Driven i h q (step i 0 g 0 + e)) :
    Driven i (g + h) q e := by
  have e' := dv_add (i := i) g h 0 q
  rw [zero_add] at e'
  intro t
  rw [e', Pi.add_apply, add_comm (step i 0 g 0 t), add_assoc]
  exact hd t

omit [Engine] [LocatorAPI] in
lemma nz {r : ℝ} (hz : Real.exp r ≤ ‖z‖) : z ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)

theorem wave [PulseAPI] [Frame.TwistAPI] [Frame.FloquetAPI] [CastAPI]
    (hi : Knobs i P B) (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
    {f : Cx F} (hf : ∀ w, ContDiff ℝ ∞ (f w).uncurry) (hft : f.Twist P z)
    {e : Cx Q} (he : ∀ w, ContDiff ℝ ∞ (e w)) (het : e.Twist P z) :
    ∃ (h : Cx F) (q : Cx Q),
      (∀ w, ContDiff ℝ ∞ (h w).uncurry) ∧ h.Twist P z ∧
      (∀ w, ContDiff ℝ ∞ (q w)) ∧ q.Twist P z ∧
      (∀ w, Driven i (h w) (q w) (e w)) ∧
      ∀ w, Flat i (op i (h w).uncurry - (f w).uncurry) := by
  obtain ⟨u, hu, hut, hw⟩ := PulseAPI.wave hi.model (nz hz)
    (f := un f) hf (un_twist hft)
  have hg (w : ℂ) : ContDiff ℝ ∞ (cur u w).uncurry := by
    rw [un_cur]
    exact hu w
  have ht := cur_twist hut
  obtain ⟨h, q, ht', qt, hh, hq, hd⟩ :=
    solve hi hz (e := velo i (cur u) 0 + e)
      (fun w => (step_smooth hi (hg w) contDiff_const).add (he w))
      ((velo_twist hi hg ht (fun _ _ => rfl)).add het)
  refine ⟨cur u + h, q, fun w => (hg w).add (hh w).smooth,
    ht.add ht', hq, qt, fun w => Driven.offset (hd w), fun w => ?_⟩
  rw [Cx.add_apply, un_add, un_cur, op_add i (hu w) (hh w).smooth, add_sub_right_comm]
  exact (hw w).add (hh w).op
    (fun t => (hi.model.cd_op t (hu w).contDiffAt).sub (hf w).contDiffAt)
    (fun t => hi.model.cd_op t (hh w).smooth.contDiffAt)

def dt (q : Cx Q) (hq : ∀ w, ContDiff ℝ ∞ (q w)) : Cx Q := Cx.ofLinear
  { toFun := fun w => deriv (q w)
    map_add' := fun w v => by
      funext t
      rw [map_add, deriv_add
        ((hq w).contDiffAt.differentiableAt (by decide))
        ((hq v).contDiffAt.differentiableAt (by decide))]
      rfl
    map_smul' := fun r w => by
      funext t
      rw [map_smul, deriv_const_smul _ ((hq w).contDiffAt.differentiableAt (by decide))]
      rfl }

lemma error_twist (hi : Knobs i P B) {h : Cx F} {q : Cx Q}
    (hh : ∀ w, ContDiff ℝ ∞ (h w).uncurry)
    (hq : ∀ w, ContDiff ℝ ∞ (q w))
    (hd : ∀ w, i.DLaw (0, 0, defect P z h w, defect P z q w) univ) :
    (velo i h q - dt q hq).Twist P z := by
  intro w t
  have dq (u : ℂ) (s : ℝ) : HasDerivAt (q u) (dt q hq u s) s :=
    ((hq u).differentiable (by decide) s).hasDerivAt
  apply sub_eq_sub_iff_sub_eq_sub.mpr
  change step i 0 (h w) (q w) (t + P) - step i 0 (h _) (q _) t = _
  rw [← step_shift hi (hh w), ← Pi.sub_apply, ← dv_sub]
  exact (hd w t trivial).unique (((dq w _).comp_add_const t P).sub (dq _ _))

omit [LocatorAPI] in
lemma Driven.repair {g h : F} {q p : Q}
    (hd : Driven i h p (step i 0 g q - deriv q))
    (hq : ContDiff ℝ ∞ q) :
    i.DLaw (0, 0, g + h, q + p) univ := by
  intro t _
  have hv := ((hq.differentiable (by decide)) t).hasDerivAt.add (hd t)
  rw [Pi.sub_apply, ← add_sub_assoc, add_sub_cancel, add_comm (step i 0 h p t),
    ← Pi.add_apply, ← dv_add] at hv
  exact hv

theorem repair [PulseAPI] [Frame.TwistAPI] [Frame.FloquetAPI] [CastAPI]
    (hi : Knobs i P True) (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
    {h : Cx F} {q : Cx Q}
    (hh : ∀ w, ContDiff ℝ ∞ (h w).uncurry)
    (hq : ∀ w, ContDiff ℝ ∞ (q w))
    (hd : ∀ w, i.DLaw (0, 0, defect P z h w, defect P z q w) univ)
    (hb : ∀ w, Both i (Ground.uncurry (defect P z h w))) :
    ∃ (v : Cx F) (p : Cx Q),
      (∀ w, ContDiff ℝ ∞ (v w).uncurry) ∧ v.Twist P z ∧
      (∀ w, ContDiff ℝ ∞ (p w)) ∧ p.Twist P z ∧
      ∀ w, i.DLaw (0, 0, h w + v w, q w + p w) univ ∧ Both i (h w + v w).uncurry := by
  obtain ⟨u, hu, hut, hw⟩ := PulseAPI.repair hi.model (hi.rich trivial) (nz hz)
    (h := un h) hh (fun w => by rw [un_defect]; exact hb w)
  have ht := cur_twist hut
  have hc (w : ℂ) : ContDiff ℝ ∞ (cur u w).uncurry := by rw [un_cur]; exact hu w
  have hg (w : ℂ) : Quiet i True ((h + cur u) w) := by
    refine ⟨(hh w).add (hc w), ?_, fun _ => ?_⟩ <;>
      rw [Cx.add_apply, un_add, un_cur]
    exact (hw w).1
    exact (hw w).2
  have ht' := error_twist hi (fun w => (hg w).smooth) hq
    (z := z) (fun w => by rw [defect_add_twist ht]; exact hd w)
  have hc' (w : ℂ) : ContDiff ℝ ∞ (deriv (q w)) :=
    (contDiff_succ_iff_deriv.mp (hq w)).2.2
  obtain ⟨v, p, vt, pt, hv, hp, hd'⟩ := solve hi hz
    (e := velo i (h + cur u) q - dt q hq)
    (fun w => (step_smooth hi (hg w).smooth (hq w)).sub (hc' w)) ht'
  refine ⟨cur u + v, p, fun w => (hc w).add (hv w).smooth, ht.add vt, hp, pt, fun w => ?_⟩
  rw [Cx.add_apply, ← add_assoc, ← Cx.add_apply]
  have he := (hg w).add hi.model (hv w)
  exact ⟨Driven.repair (hd' w) (hq w), he.op, he.cons trivial⟩

end Core

/-! # From a station to a smooth model -/

open Branching.Wedge SmoothBranching.Wedge SmoothBranching.Ultra
variable {τ : Take θ}

/-! ## The negative axis -/

lemma tend_axis (τ : Take θ) (t : ℝ) :
    Tendsto (axis τ t) (𝓝[<] 0) (𝓝 (τ.tip.tip t)) := by
  have e (d : ℝ) : axis τ t d = tx t ((τ.frame t).X (tx d 0)) :=
    Frame.chart_tx ..
  have hc := (τ.frame t).contDiff_X (k := 0)
  rw [show τ.tip.tip t = axis τ t 0 from by rw [e, tx_zero_zero]; rfl]
  apply ContinuousAt.continuousWithinAt
  rw [funext e]
  exact continuousAt_const.tx (hc.continuous.continuousAt.comp
    (continuousAt_id.tx continuousAt_const))

lemma axis_lower [Engine] (h : τ.On) (S : Sector) (hs : S.Valid)
    (t : ℝ) (ht : t ∈ S.time) :
    ∀ᶠ d in 𝓝[<] (0 : ℝ), Frame.chart τ.frame '' S.lower ∈ 𝓝 (axis τ t d) := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.bot_neg)] with d hd hbot
  have hx : tx t (tx d 0) ∈ S.lower := by
    simp only [Sector.lower, Sector.lowerSpace, mem_ofPred, sp_tx, tx_zero,
      Sector.ρ, Frame.Rates.rho_zero, zero_mul]
    exact ⟨ht, hs.R.1, hbot, hd⟩
  have ho (t : ℝ) : (τ.frame t).OK := (h.aligned.good _).ok
  have hc : ContinuousAt (Frame.unchart τ.frame) (axis τ t d) :=
    (Frame.diff_unchart (h.aligned.hasDerivAt _).differentiableAt (ho _)).continuousAt
  have hm : Frame.unchart τ.frame (axis τ t d) ∈ S.lower := by
    rwa [axis, Frame.unchart_chart (ho _)]
  exact (hc.eventually (hs.isOpen_lower.eventually_mem hm)).mono
    fun _ hy => ⟨_, hy, Frame.chart_unchart (ho _)⟩

lemma jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} (h : Below τ f g) {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f (τ.tip.tip t)) (hg : ContDiffAt ℝ n g (τ.tip.tip t)) :
    EqJet n f g (τ.tip.tip t) := by
  refine ⟨hf, hg, fun j hj => ?_⟩
  apply tendsto_nhds_unique_of_frequently_eq
    (hf.continuousAt_iteratedFDeriv (by exact_mod_cast hj))
    (hg.continuousAt_iteratedFDeriv (by exact_mod_cast hj))
  apply (tend_axis τ t).frequently
  exact (h t).frequently.mono fun _ e =>
    (e.iteratedFDeriv ℝ j).eq_of_nhds

/-! ## Tip identities -/

section
variable [Engine] (h : τ.On)
include h

lemma center (t : ℝ) :
    rad (sp (τ.tip.tip t)) < 0.12 ∧ τ.tip.tip t ∉ τ.setup.locus := by
  have u := h.foot t trivial _ ⟨0, Metric.mem_closedBall_self h.reg.pos.le, rfl⟩
  rw [Input.tip, Frame.Slot.pt, sp_tx]
  exact ⟨u.1, u.2.1⟩

lemma chamber (t : ℝ) : ∀ᶠ x in 𝓝 (τ.tip.tip t),
    rad (sp x) < 0.12 ∧ x ∉ τ.setup.locus := by
  obtain ⟨_, _, ht⟩ := h.studio.timed
  exact ((continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds (center h t).1)).and
    (ht.setup.isClosed_locus.isOpen_compl.eventually_mem (center h t).2)

lemma act_zero {x : V 4} (hx : rad (sp x) < 0.12) (hl : x ∉ τ.setup.locus)
    (m : Ha.Signals ℝ) : (τ.scene.act m).uncurry x = 0 := by
  by_contra he
  have hc : sp x ∈ Ha.cube :=
    mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans (hx.le.trans (by norm_num)))
  have hu : x ∈ τ.scene.senders := τ.scene.footprint_act _ ⟨subset_tsupport _ he, hc⟩
  rw [h.shrink, Ha.Setup.shrink_senders] at hu
  exact hl (Or.inr hu)

omit [Engine] h in
lemma jet1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Ground E) (x : V 4) :
    u.j1 (x 0) (sp x) = j1 u.uncurry x := by
  rw [Ground.j1, tx_sp]
  rfl

omit [Engine] h in
lemma jet2 (u : F) (x : V 4) :
    u.j2 (x 0) (sp x) = j2 u.uncurry x := by
  rw [Ground.j2, tx_sp, jet1]
  rfl

lemma envBase (x : V 4) :
    τ.scene.envBase (x 0) (sp x) = τ.tip.env x := by
  rw [h.shrink, Ha.Scene.envBase, jet1, jet1]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change j1 (fun _ => (Pi.single 0 (2 * -1) : V 4)) x = (Pi.single 0 (-2), 0)
  rw [mul_neg_one]
  exact Prod.ext rfl (funext fun _ => pd_const _)

lemma tips (hk : τ.k = 0) (t : ℝ) : ∀ᶠ x in 𝓝 (τ.tip.tip t), Tips τ x := by
  filter_upwards [chamber h t] with x hx
  have hi : sp x ∈ Ha.ki := hx.1.le.trans (by norm_num)
  have hg : Reduced.Good (τ.u.uncurry x) := h.studio.good _ _ hi
  have he : τ.scene.env τ.u (x 0) (sp x) = τ.tip.env x :=
    (add_eq_left.mpr (act_zero h hx.1 hx.2 _)).trans (envBase h x)
  have hs : τ.scene.state τ.u (x 0) (sp x) = (τ.tip.env x, j2 τ.u.uncurry x) :=
    Prod.ext he (jet2 _ _)
  have hd (v : F) : τ.scene.denv τ.u v (x 0) (sp x) = 0 :=
    act_zero h hx.1 hx.2 _
  refine ⟨hi, hg, he, congrArg Reduced.form.lin hs, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · have u := h.zero (x 0) hi
    rw [Take.F, hk, He.Damp.op_off, add_zero] at u
    exact (congrArg Reduced.form.resid hs.symm).trans u
  · exact congrArg Reduced.C (Prod.ext he (jet1 _ _))
  · rw [Take.dF, hk, He.Damp.op_off, add_zero]
    change fderiv ℝ Reduced.form.resid (τ.scene.state τ.u _ _)
      (τ.scene.denv τ.u v _ _, v.j2 _ _) = _
    rw [hs, hd, jet2]
    exact ((Reduced.form_smoothAt hg).lin_resid _).symm
  · change fderiv ℝ Reduced.C (τ.scene.env τ.u _ _, τ.u.j1 _ _)
      (τ.scene.denv τ.u v _ _, v.j1 _ _) = _
    rw [he, jet1, hd, jet1]
    rfl

end

lemma depth_lt (h : θ.Valid) : depth θ < θ.xt / 100 := by
  unfold depth Cusp.N Turf.xt
  upar at h.tower

lemma at_tip {k : ℕ} {u : F} (hu : u.Class k univ) (t : ℝ) :
    ContDiffAt ℝ k u.uncurry (τ.tip.tip t) :=
  hu _ trivial _

lemma low_jet (hv : θ.Valid)
    {u v : F} (hu : u.Class (θ.xt / 100) univ) (hv' : v.Class (θ.xt / 100) univ)
    (he : Below τ u.uncurry v.uncurry) (t : ℝ) :
    EqJet (depth θ + 1) u.uncurry v.uncurry (τ.tip.tip t) :=
  (jets he (at_tip hu t) (at_tip hv' t)).of_le (depth_lt hv)

lemma interior_station [Engine] [LocatorAPI] [EmitAPI] (h : τ.On) (hk : τ.k = 0) :
    Interior τ := by
  refine ⟨tips h hk, tend_axis τ, axis_lower h, ?_, ?_⟩
  · intro u v hu hv he q r
    funext t
    have eg : EqJet (depth θ) (Input.g (r, 0, u, q)) (Input.g (r, 0, v, q)) (τ.tip.tip t) :=
      (EqJet.refl contDiffAt_const).prodMk
        ((low_jet h.valid hu hv he t).of_le (Nat.le_succ _))
    rw [LocatorAPI.dfield eg.left, LocatorAPI.dfield eg.right,
      Input.dlens, eg.jar_eq]
    rfl
  · intro u v hu hv he q r
    funext t x
    have eu := (low_jet h.valid hu hv he t).value
    have ed : τ.tip.dview (r, 0, u, q) t = τ.tip.dview (r, 0, v, q) t :=
      Prod.ext rfl (Prod.ext rfl (congrArg (· + _) eu))
    have hw := h.reg.toWell.view (mem_univ t)
    rw [EmitAPI.dplay h.valid h.pos _ _ hw, EmitAPI.dplay h.valid h.pos _ _ hw, ed]

/-! ## Smooth extension from below -/

def charted (τ : Take θ) (u : F) : Input θ :=
  (τ.rates, τ.tip.s, u, τ.slots)

variable [Engine]

structure Surface (τ : Take θ) (u : F) : Prop where
  on : τ.On
  int : Interior τ
  slots : ContDiff ℝ ∞ τ.slots
  low : Below τ u.uncurry τ.u.uncurry
  smooth : ContDiff ℝ ∞ u.uncurry
  periodic : Function.Periodic u τ.P

section

variable {M : Mold}

lemma extend [LowerAPI] (h : τ.On) (hi : Interior τ)
    (hs : ContDiff ℝ ∞ τ.slots)
    {u : F} {b : ℝ} (hp : Function.Periodic u τ.P)
    (hv : WValid (M.core τ.view 2))
    (hw : WField .base (M.core τ.view 2) 1 b (u.uncurry ∘ Frame.chart τ.frame)) :
    ∃ g : F, Below τ g.uncurry u.uncurry ∧ ContDiff ℝ ∞ g.uncurry ∧
      Function.Periodic g τ.P := by
  let S := M.core τ.view 2
  have ht : S.time = univ := rfl
  let f := u.uncurry ∘ Frame.chart τ.frame
  let k := S.extend f
  refine ⟨Ground.curry (k ∘ Frame.unchart τ.frame), ?_, ?_, ?_⟩
  · rw [Ground.uncurry_curry]
    refine hi.below_of_lower (ev_const.mp hv.valid) ht (fun _ =>
      eventually_nhdsWithin_of_forall ?_)
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, Frame.unchart_chart (h.aligned.good _).ok]
    exact S.extend_eqOn _ hx
  · have w := (hw.lower hv).extend hv (.of_forall continuousOn_const)
    have c : ContDiff ℝ ∞ k :=
      contDiff_iff_contDiffAt.mpr fun x => contDiffAt_infty.mpr fun n =>
        ev_const.mp (w x (.of_forall trivial) n).cd
    rw [Ground.uncurry_curry]
    exact c.comp (contDiff_iff_contDiffAt.mpr fun _ =>
      Frame.cd_unchart hs.fst.contDiffAt (h.aligned.good _).ok)
  · intro t
    have ep : f ∘ tx (t + τ.P) = f ∘ tx t := by
      funext y
      simp only [Function.comp_apply, f, Frame.chart_tx, Ground.uncurry, tx_zero, sp_tx,
        hp _, h.aligned.periodic _]
    funext y
    simp only [Ground.curry, Function.comp_apply, Frame.unchart_tx, h.aligned.periodic _,
      k, Sector.extend_tx, ep]

end

lemma surface [LocatorAPI] [EmitAPI] [Gear.Climate] [Tracks] [LowerAPI] [RegularityAPI]
    (hs : Seal τ) : ∃ u, Surface τ u := by
  obtain ⟨_, _, hv, _⟩ := hs.pool 0 (Page.built_zero θ)
  have h := ev_const.mp hv.on
  have hi := interior_station h (ev_const.mp hv.off)
  have w := hv.sounds
  obtain ⟨u, hu, hc, hp⟩ :=
    extend h hi w.smooth_slots h.period w.valid w.whole
  exact ⟨u, h, hi, w.smooth_slots, hu, hc, hp⟩

/-! ## Changing base to the smooth extension -/

namespace Surface

variable {u : F} (s : Surface τ u)
include s

lemma smooth_s : ContDiff ℝ ∞ τ.tip.s.uncurry :=
  s.on.studio.setup.smooth.localS.cd

lemma jet (t : ℝ) :
    EqJet (depth θ + 1) u.uncurry τ.u.uncurry (τ.tip.tip t) :=
  low_jet s.on.valid (ground_class s.smooth)
    (s.on.smooth.of_le (by omega)) s.low t

lemma jet_pair (t : ℝ) :
    EqJet (depth θ + 1) (charted τ u).g τ.tip.g (τ.tip.tip t) :=
  (EqJet.refl (s.smooth_s.contDiffAt.of_le (order _))).prodMk (s.jet t)

lemma lens (t : ℝ) : (charted τ u).lens (depth θ) t = τ.tip.lens (depth θ) t :=
  Prod.ext rfl (Prod.ext rfl ((s.jet_pair t).of_le (Nat.le_succ _)).jar_eq)

lemma constraint (t : ℝ) :
    (charted τ u).constraint (τ.tip.tip t) = τ.tip.constraint (τ.tip.tip t) :=
  congrArg Reduced.C (Prod.ext rfl (Prod.ext (s.jet t).value
    (funext fun j => (s.jet t).pds_eq (l := [j]) (by simp))))

lemma damped : (charted τ u).Damped τ.P := by
  obtain ⟨e, he, hd⟩ := s.on.damped
  refine ⟨e, he, fun t => ⟨(hd t).1, ?_⟩⟩
  change Reduced.Damped _ (Reduced.body (u.uncurry (τ.tip.tip t)))
    ((charted τ u).constraint (τ.tip.tip t)) _
  rw [(s.jet t).value, s.constraint]
  exact (hd t).2

lemma good (t : ℝ) : Reduced.Good (u.uncurry (τ.tip.tip t)) := by
  rw [(s.jet t).value]
  exact s.on.reg.good t trivial

lemma motion [LocatorAPI] : (charted τ u).Motion univ := by
  refine ⟨⟨⟨s.on.reg.bright, s.on.reg.ok, fun t _ => s.good t⟩,
    ⟨s.on.reg.base.s, ground_class s.smooth⟩⟩, ?_,
    fun _ _ => s.slots.contDiffAt.of_le (order _)⟩
  intro t ht
  rw [LocatorAPI.field, s.lens, ← LocatorAPI.field]
  exact s.on.law t ht

variable [LocatorAPI]

lemma prep : (charted τ u).Prepared τ.P :=
  ⟨s.motion.lamp s.on.valid, s.on.pos,
    ⟨s.on.periodic.s, s.periodic, s.on.periodic.q⟩, s.damped⟩

lemma model : Model (charted τ u) τ.P := by
  refine ⟨s.prep.toFine, s.prep.periodic, s.smooth_s, s.smooth, s.slots,
    s.on.pos, (fun x => congrArg Reduced.decode (periodic_uncurry s.periodic x)),
    s.on.aligned.valid, s.on.aligned.periodic, fun t => ?_,
    fun t => s.prep.framed t trivial⟩
  have hc : ContDiffAt ℝ ∞ (charted τ u).met (τ.tip.tip t) :=
    Reduced.decode_cd s.smooth.contDiffAt
  have hg := s.smooth.continuous.continuousAt.eventually
    (Reduced.isOpen_good.eventually_mem (s.good t))
  exact ⟨(s.on.aligned.good t).ok,
    ⟨hc.of_le (by decide), hg.mono fun _ h => (Reduced.sliced_decode _).mpr h⟩, hc.of_le (order _)⟩

lemma step_same (d : Frame.Rates) {g : F} (hg : ContDiff ℝ ∞ g.uncurry) (q : Q) :
    step (charted τ u) d g q = step τ.tip d g q := by
  funext t
  have c := (cd_pair hg d q).of_le (order (depth θ))
  have ed (v : Input θ) : (charted τ u).dlens v (depth θ) t =
      τ.tip.dlens v (depth θ) t :=
    Prod.ext rfl (Prod.ext rfl (congrArg (fun j => _ + Jar.step j _) (s.jet_pair t).jar_eq))
  rw [step, step, LocatorAPI.dfield c.contDiffAt, LocatorAPI.dfield c.contDiffAt,
    s.lens, ed]

lemma carry (d : Frame.Rates) {g v : F} (hg : ContDiff ℝ ∞ g.uncurry)
    (hv : v.Class (θ.xt / 100) univ) (he : Below τ g.uncurry v.uncurry) (q : Q) :
    step (charted τ u) d g q = τ.tip.dfield (d, 0, v, q) :=
  (s.step_same d hg q).trans (s.int.dfield (ground_class hg) hv he q d)

end Surface

/-! ## Surface equations -/

def Near (τ : Take θ) (p : V 4 → Prop) : Prop :=
  ∀ t, ∀ᶠ d in 𝓝[<] (0 : ℝ), ∀ᶠ x in 𝓝 (axis τ t d), p x

namespace Surface

variable {u : F} (s : Surface τ u)
include s

lemma near :
    Near τ (fun x => Tips τ x ∧ j1 u.uncurry x = j1 τ.u.uncurry x ∧
      j2 u.uncurry x = j2 τ.u.uncurry x) := by
  intro t
  filter_upwards [s.low t, (tend_axis τ t).eventually (s.int.tips t).eventually_nhds]
    with _ he ht
  filter_upwards [he.eventually_nhds, ht] with x he ht
  exact ⟨ht, j1_congr he, j2_congr he⟩

lemma lc_scene : Below τ (charted τ u).lc (τ.scene.lc τ.u).uncurry := by
  intro t
  refine (s.near t).mono fun _ hd => hd.mono fun _ hx => ?_
  rw [hx.1.lc]
  exact congrArg Reduced.form.lin (Prod.ext rfl hx.2.2)

lemma rich (hc : ∀ t, EqOn (τ.scene.C τ.u t) 0 Ha.ki) :
    Rich (charted τ u) := by
  intro t
  apply mem_closure_iff_frequently.mpr
  apply (tend_axis τ t).frequently
  refine (s.near t).frequently.mono fun _ hd =>
    mem_interior_iff_mem_nhds.mpr (hd.mono fun x hx => ?_)
  refine ⟨Eq.trans ?_ hx.1.wave,
    Eq.trans ?_ (hx.1.constraint.symm.trans (hc _ hx.1.chamber))⟩
  · exact congrArg Reduced.form.resid (Prod.ext rfl hx.2.2)
  · exact congrArg Reduced.C (Prod.ext rfl hx.2.1)

lemma op_low {g v : F} (he : Below τ g.uncurry v.uncurry) :
    Below τ (op (charted τ u) g.uncurry) (op τ.tip v.uncurry) := by
  intro t
  filter_upwards [s.near t, he t] with _ hd hv
  filter_upwards [hd, hv.eventually_nhds] with x hx hv
  have e : (charted τ u).lc x = τ.tip.lc x :=
    congrArg Reduced.form.lin (Prod.ext rfl hx.2.2)
  rw [op, op, e, j2_congr hv]

lemma cons_low {g v : F} (he : Below τ g.uncurry v.uncurry) :
    Below τ (cons (charted τ u) g.uncurry) (cons τ.tip v.uncurry) := by
  intro t
  filter_upwards [s.near t, he t] with _ hd hv
  filter_upwards [hd, hv.eventually_nhds] with x hx hv
  have e : j1 (charted τ u).u.uncurry x = j1 τ.tip.u.uncurry x := hx.2.1
  rw [cons, cons, e, j1_congr hv]
  rfl

variable [LocatorAPI] [Tracks] [LawAPI]

lemma voice {b : Song θ} (hb : τ.Plays b)
    (hz : b.force = 0) {B : Prop} (hc : B → ClearC τ b)
    {g : F} (hg : ContDiff ℝ ∞ g.uncurry) (he : Below τ g.uncurry b.u.uncurry) :
    Quiet (charted τ u) B g ∧
      (charted τ u).DLaw (b.rates, 0, g, b.slots) univ := by
  have ht := hb.1.tune s.on.toBasic
  refine ⟨⟨hg, ?_, fun bp => ?_⟩, ?_⟩
  · have e : Below τ (op τ.tip b.u.uncurry) (fun _ => 0) := by
      apply s.int.below
      intro t
      filter_upwards [s.int.tips t] with x hx
      have h := ht.eqn (x 0) trivial hx.chamber
      rw [hz] at h
      exact (hx.dF _).symm.trans h
    exact flat_of_frequently (fun t => s.model.cd_op t hg.contDiffAt)
      (s.int.frequently ((s.op_low he).trans e))
  · have e : Below τ (cons τ.tip b.u.uncurry) (fun _ => 0) :=
      s.int.below fun t => (s.int.tips t).mono fun _ hx =>
        (hx.dC _).symm.trans (hc bp _ hx.chamber)
    exact flat_of_frequently (fun t => s.model.cd_cons t hg.contDiffAt)
      (s.int.frequently ((s.cons_low he).trans e))
  · intro t ht'
    change HasDerivAt b.slots (step (charted τ u) _ _ _ t) t
    rw [s.carry _ hg ht.smooth he]
    exact ht.law t ht'

lemma knobs [Gear.Climate] [StateAPI] [RegularityAPI] [LowerAPI]
    {B : Prop} (hs : Seal τ) (hb : B → Strong τ) :
    Knobs (charted τ u) τ.P B := by
  refine ⟨s.on.valid, s.model, s.prep, s.motion.law,
    fun b => s.rich (hb b).constraint, fun d => ?_⟩
  obtain ⟨p, a, hp, hd, he, ha⟩ := hs.circle.rate hs.ready d
  have hf : a.force = 0 := by
    change Drive.force a.drive = _
    simp [hd]
  have hr : a.rates = d := by
    change Drive.rates a.drive = _
    simp [hd]
  have ht : a.tape 0 = p := by
    change Drive.tape a.drive 0 = _
    simp [hd]
  rw [← ht] at hp
  obtain ⟨_, _, hv, hc⟩ := hs.pool _ hp
  obtain ⟨_, hx, hy⟩ := hp.exists_box
  have hw := hv.sounds_song (WInput.of_periodic_play
    s.on.aligned.valid.κ_pos.le ha he hf hx hy hc)
  have hu : Function.Periodic a.u τ.P := by
    intro t; simpa using congrArg (fun g => g.u t) he
  have hq : Function.Periodic a.slots τ.P := by
    intro t; simpa using congrArg (fun g => g.slots t) he
  obtain ⟨g, hg, hd', hp'⟩ := extend s.on s.int s.slots hu hw.valid hw.whole
  obtain ⟨hv', hl⟩ := s.voice ha hf
    (fun b => (hb b).clear a ha he hf hp) hd' hg
  exact ⟨g, a.slots, hv', hp', hq, hr ▸ hl⟩

end Surface

/-! ## Canonicalizing -/

section

omit [Engine]
open SmoothBranching.PDE

lemma fits [Ha.PanelAPI] {g : F} (hp : g.Per univ)
    (hc : ∀ k, g.Class k univ)
    (hz : ∀ t, ∀ x ∈ Ha.cube, 0.132 < rad x → g t x = 0) (t : ℝ) :
    Ha.shopI.Fits t (g t) := by
  have hd : ContDiff ℝ ∞ (g t) := by
    refine contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => ?_
    have h := ((hc k t trivial x).comp (f := tx t) x (contDiffAt_const.tx contDiffAt_id))
    simpa only [Function.comp_def, Ground.uncurry, tx_zero, sp_tx] using h
  exact ⟨Ha.PanelAPI.fitsI (Micro.tor_mem_smooth (hp t trivial) hd _) (hz t),
    fun _ hx => False.elim hx⟩

lemma soft [Ha.PanelAPI] {g : F} (hp : g.Per univ)
    (hc : ContDiff ℝ ∞ g.uncurry)
    (hz : ∀ t, ∀ x ∈ Ha.cube, 0.132 < rad x → g t x = 0) :
    Soft g := by
  refine ⟨hc, hp, fun t _ => ⟨fits hp (fun _ => ground_class hc) hz t,
    fits ?_ (fun _ => (ground_class hc).dt) ?_ t⟩⟩
  · intro t _ x n
    unfold Ground.dt
    rw [funext fun t => hp t trivial x n]
  · intro t x hx hr
    unfold Ground.dt
    rw [funext fun t => hz t x hx hr, deriv_const]

def clip (χ : V 3 → ℝ) (f : Cx F) : Cx F := Cx.ofLinear
  { toFun := fun w t x => χ (reduce x) • f w t (reduce x)
    map_add' := fun _ _ => by
      funext t x
      rw [map_add, Pi.add_apply, Pi.add_apply, smul_add]; rfl
    map_smul' := fun r _ => by
      funext t x
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_comm _ r]; rfl }

lemma clip_un (χ : V 3 → ℝ) (f : Cx F) (w : ℂ) :
    (clip χ f w).uncurry = periodize4 (fun x => χ (sp x) • (f w).uncurry x) := by
  funext x
  rw [periodize4, sp_reduce4, Ground.uncurry, Ground.uncurry, sp_reduce4]
  rfl

lemma eq_cube {g v : F} (hc : Continuous g.uncurry) (hd : Continuous v.uncurry)
    (h : ∀ t x, ‖x‖ < (1:ℝ) / 2 → g t x = v t x) (t : ℝ) :
    EqOn (g t) (v t) Ha.cube := by
  have c {a : F} (ha : Continuous a.uncurry) : Continuous (a t) := by
    have d := ha.comp (show Continuous (tx t) from continuous_const.tx continuous_id)
    simpa only [Function.comp_def, Ground.uncurry, sp_tx, tx_zero] using d
  have e : EqOn (g t) (v t) (Metric.ball 0 (1 / 2)) :=
    fun x hx => h _ _ (mem_ball_zero_iff.mp hx)
  rw [Ha.cube, ← closure_ball _ (by norm_num)]
  exact e.closure (c hc) (c hd)

end

open SmoothBranching.PDE in
lemma canonicalize [Ha.PanelAPI] (h : τ.On) {f : Cx F} {z : ℂ}
    (hc : ∀ w, ContDiff ℝ ∞ (f w).uncurry) (ht : f.Twist τ.P z) :
    ∃ g : Cx F, (∀ w, Soft (g w)) ∧ g.Twist τ.P z ∧
      ∀ w, Below τ (f w).uncurry (g w).uncurry := by
  obtain ⟨χ, c, _, hi, ho⟩ := exists_contDiff_cutoff_of_isClosed (E := V 3)
    (isClosed_le continuous_rad (continuous_const (y := 0.12)))
    (isClosed_le (continuous_const (y := 0.132)) continuous_rad)
    (Set.disjoint_left.mpr fun _ h g =>
      (not_le_of_gt (by norm_num : (0.12:ℝ) < 0.132)) (le_trans g h))
  have hi' {x} (hx : rad x ≤ 0.12) : χ x = 1 := subset_of_mem_nhdsSet hi hx
  have ho' {x} (hx : 0.132 ≤ rad x) : χ x = 0 := subset_of_mem_nhdsSet ho hx
  refine ⟨clip χ f, fun w => ?_, ?_, ?_⟩
  · let u : F := fun t x => χ x • f w t x
    have cu : ContDiff ℝ ∞ u.uncurry := (c.comp contDiff_sp).smul (hc w)
    have d : ContDiff ℝ ∞ (clip χ f w).uncurry := by
      rw [clip_un]
      exact contDiff_periodize4 cu (by norm_num : (0.132:ℝ) < 1/2) (a := 0) fun x hx => by
        rw [ho' (hx.le.trans (norm_le_rad _)), zero_smul]
    have e := eq_cube d.continuous cu.continuous (fun t x hx => by
      change u t (reduce x) = u t x
      rw [reduce_eq hx])
    refine soft (fun t _ => isPeriodic_periodize (u t)) d ?_
    intro t x hx hr
    rw [e t hx]
    change χ x • _ = _
    rw [ho' hr.le, zero_smul]
  · intro w t
    funext x
    change χ _ • f w _ _ = χ _ • f _ _ _
    rw [ht w t]
  · intro w t
    filter_upwards [(tend_axis τ t).eventually (chamber h t).eventually_nhds]
      with _ hd
    refine hd.mono fun y hy => ?_
    have hs : ‖sp y‖ < 1 / 2 := (norm_le_rad _).trans_lt (hy.1.trans (by norm_num))
    rw [clip_un, periodize4_eq _ hs, hi' hy.1.le, one_smul]

/-! ## Passing the specifications between surface and actual base -/

namespace Surface

variable {u : F} (s : Surface τ u)
include s

lemma heavy {z} (hz : Heavy τ z) :
    Real.exp (-(charted τ u).margin * τ.P) ≤ ‖z‖ := by
  rw [Input.margin, ← neg_mul]
  have he : θ.α ^ 7 ≤ 0.001 * θ.α := by upar at s.on.valid.tower
  exact le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg he)
      s.on.aligned.valid.κ_pos.le) s.on.pos.le)) hz

variable [LocatorAPI]

lemma specification {h v f : F}
    (hh : ContDiff ℝ ∞ h.uncurry) (hv : ContDiff ℝ ∞ v.uncurry)
    (hf : ContDiff ℝ ∞ f.uncurry)
    (he : Below τ h.uncurry v.uncurry)
    (hw : Flat (charted τ u) (op (charted τ u) h.uncurry - f.uncurry))
    {l : V 4 → LC SymIx ℝ} (hl : ∀ t, ContDiffAt ℝ ∞ l (τ.tip.tip t))
    (hb : Below τ l (τ.scene.lc τ.u).uncurry) :
    Flat τ.tip (fun x => (l x).resid (j2 v.uncurry x) - f.uncurry x) := by
  intro t n
  refine Eq.trans ?_ (hw t n)
  have ha := LC.resid_cd.comp_contDiffAt (τ.tip.tip t)
    ((hl t).prodMk (j2_cd hv.contDiffAt le_rfl))
  refine (jets ?_ ((ha.sub hf.contDiffAt).of_le (order n))
    (((s.model.cd_op t hh.contDiffAt).sub hf.contDiffAt).of_le (order n))).eq n le_rfl
  intro r
  filter_upwards [(hb.trans s.lc_scene.symm) r, he r] with _ hl he
  filter_upwards [hl, he.eventually_nhds] with x hl he
  change (l x).resid _ - _ = op _ _ _ - _
  rw [op, hl, j2_congr he]

lemma fixed {h v : F}
    (hh : ContDiff ℝ ∞ h.uncurry)
    (he : Below τ h.uncurry v.uncurry)
    (hw : Both (charted τ u) h.uncurry) :
    LowFlat τ (op τ.tip v.uncurry) ∧ LowFlat τ (cons τ.tip v.uncurry) :=
  ⟨⟨_, (fun t => s.model.cd_op t hh.contDiffAt), (s.op_low he).symm, hw.1⟩,
    ⟨_, (fun t => s.model.cd_cons t hh.contDiffAt), (s.cons_low he).symm, hw.2⟩⟩

lemma homogeneous [Tracks] [LawAPI]
    {b : Song θ} (hb : τ.Plays b ∧ b.drive = 0 ∧ ClearC τ b)
    {g : F} (hg : ContDiff ℝ ∞ g.uncurry)
    (he : Below τ g.uncurry b.u.uncurry)
    {q : Q} (hq : q = b.slots) :
    (charted τ u).DLaw (0, 0, g, q) univ ∧ Both (charted τ u) g.uncurry := by
  have hf : b.force = 0 := congrArg Drive.force hb.2.1
  have hr : b.rates = 0 := congrArg Drive.rates hb.2.1
  obtain ⟨hv, hd⟩ := s.voice hb.1 hf (fun (_ : True) => hb.2.2) hg he
  exact ⟨hq ▸ hr ▸ hd, hv.op, hv.cons trivial⟩

end Surface

/-! ## Assembly -/

variable [Gear.Climate] [Tracks] [LawAPI] [StateAPI]
  [LowerAPI] [RegularityAPI] [Ha.PanelAPI]
  [LocatorAPI] [CastAPI] [EmitAPI]
  [PulseAPI] [Frame.TwistAPI] [Frame.FloquetAPI]

lemma steers (hs : Seal τ) : Steers τ := by
  obtain ⟨_, s⟩ := surface hs
  intro z hz f e hf ft he et
  obtain ⟨h, q, hh, ht, hq, qt, hd, hw⟩ :=
    wave (s.knobs (B := False) hs False.elim) (s.heavy hz) hf ft he et
  obtain ⟨v, hv, vt, he⟩ := canonicalize s.on hh ht
  refine ⟨v, q, hv, vt, hq, qt, fun w t => ?_, fun l hl hb w =>
    s.specification (hh w) (hv w).smooth (hf w) (he w) (hw w) hl hb⟩
  rw [← s.carry _ (hh w) (ground_class (hv w).smooth) (he w)]
  exact hd w t

lemma repairs (hs : Strong τ) : Repairs τ := by
  obtain ⟨_, s⟩ := surface hs.toSeal
  intro z hz h q b hh hq hb he hp
  have e (w) := s.homogeneous (hb w) (defect_smooth hh w) (he w) (hp w)
  obtain ⟨g, p, hg, gt, hc, pt, hr⟩ :=
    repair (s.knobs hs.toSeal (fun _ => hs)) (s.heavy hz) hh hq
      (fun w => (e w).1) (fun w => (e w).2)
  obtain ⟨v, hv, vt, he⟩ := canonicalize s.on hg gt
  refine ⟨v, p, hv, vt, hc, pt, fun w => ?_⟩
  have d : Below τ (h w + g w).uncurry (h w + v w).uncurry :=
    fun t => (he w t).mono fun _ ha => ha.mono fun _ hx => congrArg (_ + ·) hx
  have cu : ContDiff ℝ ∞ (h w + g w).uncurry := (hh w).add (hg w)
  have cv : ContDiff ℝ ∞ (h w + v w).uncurry := (hh w).add (hv w).smooth
  refine ⟨?_, s.fixed cu d (hr w).2⟩
  intro t ht
  rw [← s.carry _ cu (ground_class cv) d]
  exact (hr w).1 t ht

public theorem provide : SteerAPI where
  interior := interior_station
  wave := steers
  repair := repairs

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Play.Ray.Steer.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Steer
