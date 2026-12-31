module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Secure
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Damping
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Deep voice stability

Voice cascade in increasing word-tree depth [V] F3. First we show explicit
propagation for data with all lower levels vanishing. Then apply Cascade
level-by-level to bound the full propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl ER Set Ode Gauge Filter Kernel Cascade

variable {c : Config}

def voice (r : Conductor c) (t : ℝ) :=
  voiceLin r.f r.g r.v t (r.frame t)

/-- A Runs point with sufficient input regularity also for all voice commands. -/
structure Recorded (r : Conductor c) (t : ℝ) : Prop extends Runs r t where
  full : Usable c.arity r.f r.g r.v t (r.s t)

lemma voice_diff {r : Conductor c} {t : ℝ} {x : Voices c}
    (h : Usable c.arity r.f r.g r.v t (r.frame t, x)) :
    r.voice t x = voiceVel r.f r.g r.v t (r.frame t, x) -
      voiceVel r.f r.g r.v t (r.frame t, 0) := by
  rw [voiceVel_eq h, add_sub_cancel_left]
  rfl

namespace Recorded
open scoped Est
variable {r : Conductor c} {t : ℝ} (h : r.Recorded t)
include h

lemma diff_cont (x : Voices c) : CAt 0 (fun u => r.voice u x) t := by
  have hz := h.frame_reg
  have ht (w : Voices c) : CAt 0 (fun u => (r.v, u, r.frame u, w)) t := by est
  have reg (w : Voices c) : CAt 0 (fun u => voiceVel r.f r.g r.v u (r.frame u, w)) t := by
    have use := velocity_reg ((h.full.change w).of_le (l := 0+c.arity) (by simp))
    exact ((ht w).thenPost use).snd
  refine ((reg x).sub (reg 0)).congr_of_eventuallyEq ?_
  exact ((ht x).continuousAt.eventually ((h.full.change x).eventually (by simp))).mono
    (fun _ => voice_diff)

lemma cont : CAt 0 r.voice t := by
  apply (ContinuousLinearEquiv.piRing _).comp_contDiffAt_iff.mp
  exact contDiffAt_pi.mpr fun _ => h.diff_cont _

end Recorded

variable {r : Conductor c} {s t : ℝ}

lemma Runs.sound_lead (h : r.Runs t) (w : Voices c) (a : Fin 2) :
    r.read t (r.sound t w (root c) a) = w.lead a := by
  rw [sound_root]
  exact Frame.read_gauge h.valid h.temporal _

lemma sound_diff (w z : Voices c) (j : Node c) :
    (r.scene t).C (w+z) j - (r.scene t).C z j = r.sound t w j := by
  by_cases hr : j = root c
  · subst j
    funext i
    change r.base t (w+z) i - r.base t z i = _
    rw [base_sub, sound_root,
      show (w+z).lead i = w.lead i + z.lead i from rfl, add_sub_cancel_right]
  let a : Twig c := ⟨j, hr⟩
  change (r.scene t).C (w+z) a.1 - (r.scene t).C z a.1 = r.sound t w a.1
  rw [twig, twig, sound_twig]
  exact add_sub_cancel_right (w.high a) (z.high a)

lemma drift_sub (r : Conductor c) (t g : ℝ) (x y : Column) :
    r.drift t g (x-y) = r.drift t g x - r.drift t g y := by
  funext i
  simp only [drift, Pi.sub_apply, map_sub, LinearMap.sub_apply, smul_sub]
  abel

/-- Pure diagonal equation. Difference the actual columns of two affine
solutions: at this single time we just need two curves tangent to the
affine dynamics, so we fake the reference solution by an osculating line.
Parent terms cancel exactly because the lower rows vanish. -/
lemma Recorded.sound_deriv (h : r.Recorded t)
    {w : ℝ → Voices c} (d : HasDerivAt w (r.voice t (w t)) t)
    (j : Node c) (hw : Same (depth j) (w t) 0) :
    HasDerivAt (fun u => r.sound u (w u) j)
      (r.drift t (j.word.gain r.v) (r.sound t (w t) j)) t := by
  let V := Kernel.velocity (r.scene t)
  let z := fun u => (u-t) • V 0
  have zt : z t = 0 := by simp [z]
  have dz : HasDerivAt z (V (z t)) t := by
    simpa [z] using ((hasDerivAt_id' t).sub_const t).smul_const (V 0)
  have dw : HasDerivAt (fun u => w u + z u) (V (w t + z t)) t := by
    refine (d.add dz).congr_deriv ?_
    rw [voice_diff (h.full.change _), voice_eq, voice_eq, zt, add_zero]
    exact sub_add_cancel _ _
  have e := (h.column_deriv dw j).fun_sub (h.column_deriv dz j)
  rw [zt, add_zero, h.target_eq, h.target_eq,
    table_tri.parent _ hw _ le_rfl,
    sub_sub_sub_cancel_right, ← drift_sub] at e
  simp_rw [sound_diff] at e
  exact e

/-! ### Exact action on subquotients of the voice filtration -/

structure Record (r : Conductor c) (s t : ℝ) : Prop where
  full : ∀ u ∈ uIcc s t, r.Recorded u

namespace Record
variable (h : Record r s t)
include h

lemma cut {a b : ℝ} (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t) : Record r a b :=
  ⟨fun u hu => h.full u (uIcc_subset_uIcc ha hb hu)⟩

lemma runs : ∀ u ∈ uIcc s t, r.Runs u := fun _ hu => (h.full _ hu).toRuns

lemma coeff : Coeff r.voice s t := fun _ hu => (h.full _ hu).cont

/-- Explicit transport by a shifted tensor propagator: rotate back the
column-label vector using spin and take out the scalar exponential
indicated by this word. -/
lemma at_level (w : Voices c) (j : Node c)
    (hw : ∀ u ∈ uIcc s t, Same (depth j) (prop r.voice s u w) 0)
    (i : Fin 2) :
    r.sound t (prop r.voice s t w) j i =
      decay (r.v.κ * j.word.gain r.v) s t • prop r.shiftedE s t
        (col (r.sound s w j) (rot (2*r.v.ω*(s-t)) (Pi.single i 1))) := by
  let x := fun u => rot (2*r.v.ω*(u-t)) (Pi.single i 1)
  let S := fun u => r.sound u (prop r.voice s u w) j
  let y := fun u => col (S u) (x u)
  have xt : x t = Pi.single i 1 := by simp [x, rot_init]
  have ys : y s = col (r.sound s w j) (x s) := by simp [y, S]
  change S t i = _
  rw [← ys, ← col_single (S t) i, ← xt]
  refine prop_scale (coeffE h.runs) _ y ?_
  intro u hu
  have dS : HasDerivAt S (r.drift u _ (S u)) u :=
    (h.full _ hu).sound_deriv (prop_deriv h.coeff hu w) j (hw u hu)
  have dx : HasDerivAt x (tt r.v.ω (x u)) u := tt_deriv ..
  have d := run_col dS dx
  rw [drift_col, sub_add_cancel] at d
  rw [neg_smul, ← sub_eq_add_neg]
  exact d

lemma same (k : ℕ) {w : Voices c} (hw : Same k w 0) :
    Same k (prop r.voice s t w) 0 := by
  induction k generalizing t with
  | zero => intro i hi; omega
  | succ k ih =>
    have zero (j : Node c) (hj : depth j < k+1) (i : Fin 2) :
        r.sound t (prop r.voice s t w) j i = 0 := by
      rw [h.at_level, sound, hw.C _ j hj, sub_self, map_zero, LinearMap.zero_apply,
        map_zero, smul_zero]
      exact fun u hu => (ih (h.cut left_mem_uIcc hu) (hw.mono (by omega))).mono (by omega)
    intro i hi
    cases i with
    | high j a b =>
      have e := zero j.1 hi a
      rw [sound_twig] at e
      exact congrFun e b
    | lead a b =>
      have read := (h.runs _ right_mem_uIcc).sound_lead (prop r.voice s t w) a
      rw [zero (root c) hi, Conductor.read, (Frame.readGauge_linear ..).map_zero] at read
      exact congrFun read.symm b

end Record

/-! ### Bounds on Current intervals -/

/-- Secure plus runs to full depth, and Safe inputs for the deep system.
No safety assumption on voices. -/
structure Recording (G : Gauge) (r : ℋ (Conductor c)) (n : ℋ (X 4 → Norms))
    (s t : ℋ ℝ) : Prop where
  safe : Secure G r n s t
  rates : G.Safe {v | Good c v} r.v
  recd : Ev (Record r s t)
  g : ∀ x : ℋ ℝ, Ev (x ∈ Icc s t) → G.Safe univ (tape c.arity r.g (r.event x))
  d : ∀ x : ℋ ℝ, Ev (x ∈ Icc s t) → G.Safe univ (tape c.arity r.f.data (r.event x))

namespace Recording

variable {G : Gauge} {r : ℋ (Conductor c)} {n : ℋ (X 4 → Norms)}
    {s t : ℋ ℝ} (h : Recording G r n s t)
include h

lemma cut {a b : ℋ ℝ} (ha : Ev (s ≤ a)) (hb : Ev (b ≤ t)) (hab : Ev (a ≤ b)) :
    Recording G r n a b := by
  have sub : Ev (Icc a b ⊆ Icc s t) := by evt [ha, hb]; exact Icc_subset_Icc ha hb
  refine ⟨h.safe.mono ha hb hab, h.rates, ?_,
    fun u hu => h.g u (by evt [hu, sub]; exact sub hu),
    fun u hu => h.d u (by evt [hu, sub]; exact sub hu)⟩
  have recd := h.recd
  evt [recd, sub, hab]
  exact recd.cut (Icc_subset_uIcc (sub (left_mem_Icc.mpr hab)))
    (Icc_subset_uIcc (sub (right_mem_Icc.mpr hab)))

lemma first {a : ℋ ℝ} (ha : Ev (a ∈ Icc s t)) : Recording G r n s a :=
  h.cut (Ev.all le_rfl) (ha.mono And.right) (ha.mono And.left)

lemma coeff : Ev (Coeff r.voice s t) := h.recd.mono Record.coeff

lemma end_ok : Ev (r.Recorded t) := h.recd.mono fun hr => hr.full _ right_mem_uIcc

lemma eval (x : ℋ (Voices c)) (hx : G.Safe univ x) :
    G.Safe univ (r.voice t x) := by
  have ht := h.safe.le.mono right_mem_Icc.mpr
  have hb := (h.g t ht).preimage (f := Tape.value) (by unfold Tape.value; fun_prop)
    h.safe.at_t.metric
  have vel (w : ℋ (Voices c)) (hw : G.Safe univ w) :
      G.Safe univ (voiceVel r.f r.g r.v t (r.frame t, w)) := by
    refine (((h.d t ht).prod (hb.prod (h.rates.prod (h.safe.at_t.frame.prod hw)))).map
      (f := fun p => (velocityTape p.1 p.2.1 p.2.2.1 p.2.2.2).2)
      (fun p hp =>
        (smooth_velocityTape _ hp.2.2.1 hp.2.1 hp.2.2.2.1).continuousAt.snd.continuousWithinAt)
      (mapsTo_univ ..)).congr ?_
    exact h.end_ok.mono fun hr => congrArg Prod.snd (velocity_eq (hr.full.change w)).symm
  refine (((vel x hx).prod (vel 0 (Safe.const (mem_univ _)))).map continuous_sub.continuousOn
    (mapsTo_univ ..)).congr ?_
  exact h.end_ok.mono fun hr => (voice_diff (hr.full.change _)).symm

lemma short (len : Ev (t-s ≤ 1)) (x : ℋ (Voices c)) :
    G.Dom (prop r.voice s t x) ‖x‖ := by
  have e := short_path h.safe.le len (f := fun a => prop r.voice s a x) (fun a => r.voice a)
    (h.coeff.mono fun hc a ha => ⟨prop_deriv hc (Icc_subset_uIcc ha) _, (r.voice a).isLinear⟩)
    (fun a ha => (h.first ha).eval)
  exact e.congr_right (by evt []; simp)

def gap (r : Conductor c) := 0.01 * c.α * r.v.κ

lemma gap_safe : G.Safe (Ioi 0) (gap r) :=
  h.rates.map (f := fun v : Rates => 0.01 * c.α * v.κ)
    (by unfold Rates.κ; fun_prop)
    (fun _ hv => mul_pos (mul_pos (by norm_num) c.α_pos) hv.pos)

lemma gap_le : Ev (2 * gap r ≤ 90) :=
  h.rates.mem.mono fun hv => by
    unfold gap
    have := hv.pos
    nlinarith [hv.small, hv.α_small, c.α_pos]

omit h in
lemma root_zero {r : Conductor c} {t : ℝ} (hr : r.Runs t) (w : Voices c) (x : X 2) :
    let y := col (r.sound t w (root c)) x
    r.lorenz t y = 0 ∧ r.project t y = 0 := by
  let y := col (r.base t w - r.base t 0) x
  change r.lorenzL t y = 0 ∧ r.projectL t y = 0
  simp [y, hr.base_lorenz, hr.base_project]

/-- At least twice the requested gap on every layer: the root is pure gauge,
and higher layers have positive word gain. -/
lemma diagonal (j : Node c) (i : Fin 2) (w : ℋ (Voices c))
    (hw : Ev (Same (depth j) w 0)) :
    G.Dom (r.sound t (prop r.voice s t w) j i) (decay (2 * gap r) s t * ‖w‖) := by
  let x : ℋ (X 2) := rot (2*r.v.ω*(s-t)) (Pi.single i 1)
  let y : ℋ (Ten ℝ) := col (r.sound s w j) x
  have dx : G.Dom x 1 := (rot_dom _ _).trans (Dom.const _)
  have dy : G.Dom y ‖w‖ := (col_est (h.safe.at_s.sound w j) dx).congr_right (Ev.all (one_mul _))
  have eq : Ev (r.sound t (prop r.voice s t w) j i =
      decay (r.v.κ * j.word.gain r.v) s t • prop r.shiftedE s t y) := by
    have recd := h.recd
    evt [recd, hw]
    exact recd.at_level w j (fun u hu => (recd.cut left_mem_uIcc hu).same _ hw) i
  by_cases e : j = root c
  · subst j
    have eq0 : Ev (r.sound t (prop r.voice s t w) (root c) i = prop r.shiftedE s t y) := by
      evt [eq]; rw [eq, show (root c).word.gain r.v = 0 from rfl]; simp [decay]
    have zero : Ev (r.lorenz s y = 0 ∧ r.project s y = 0) :=
      h.safe.start.mono fun hr => root_zero hr _ _
    have d := h.safe.damp_shiftedE (zero.mono And.left) (zero.mono And.right)
    exact (d.congr (eq0.mono Eq.symm)).trans ((decay_dom h.safe.le h.gap_le).mul dy.norm)
  · have d := (Cascade.eval h.safe.dom_shiftedE y).congr_right (Ev.all (one_mul _))
    have rate : Ev (2 * gap r ≤ r.v.κ * j.word.gain r.v) := h.rates.mem.mono fun g => by
      rw [gap, mul_comm r.v.κ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [j.gain_pos g e, c.α_pos]) g.pos.le
    exact ((decay_dom h.safe.le rate).smul (d.trans dy.norm)).congr (eq.mono Eq.symm)

lemma row (i : Tone c) (w : ℋ (Voices c)) (hw : Ev (Same (level i) w 0)) :
    G.Dom ((prop r.voice s t w) i) (decay (2 * gap r) s t * ‖w‖) := by
  cases i with
  | high j a b =>
    exact (h.diagonal j.1 a w hw).mono_left (by
      evt []; rw [sound_twig]; exact norm_le_pi_norm ((prop r.voice s t w).high j a) b)
  | lead i a =>
    have d := h.diagonal (root c) i w hw
    refine ((h.safe.at_t.read _).trans d.norm).mono_left ?_
    have hr := h.safe.finish
    evt [hr]
    rw [hr.sound_lead]
    exact norm_le_pi_norm ((prop r.voice s t w).lead i) a

def trunc (k : ℕ) (w : Voices c) : Voices c := fun i => if level i < k then w i else 0

lemma low (k : ℕ) (w : ℋ (Voices c)) (hw : Ev (Same k w 0)) :
    G.Dom (trunc (k+1) (prop r.voice s t w)) (decay (2 * gap r) s t * ‖w‖) := by
  apply Dom.pi
  intro i
  by_cases e : level i < k+1
  · exact (h.row i w (hw.mono fun z => z.mono (by omega))).congr (by evt []; simp [trunc, e])
  · exact Dom.zero.congr (by evt []; simp [trunc, e])

omit h in
lemma impulse (k : ℕ) (w : Voices c) : Same k (w - trunc k w) 0 :=
  fun i hi => by simp [trunc, hi]

omit h in
lemma deep {w : Voices c} {k : ℕ} (hw : Same k w 0) (hk : c.D < k) : w = 0 := by
  funext i
  apply hw
  cases i with
  | high j => exact lt_of_le_of_lt j.1.length_le hk
  | lead => exact lt_of_le_of_lt (Nat.zero_le _) hk

lemma part {a b : ℋ ℝ} (hab : Ev (Tiny s t a b)) : Recording G r n a b :=
  h.cut (hab.mono Tiny.lo) (hab.mono Tiny.hi) (hab.mono Tiny.le)

/-- Descend on the number k of silent low levels. Shadow the evolution by
just its ≤k-truncation, estimated on the diagonal. -/
lemma decay_all : G.Dom (prop r.voice s t) (decay (gap r) s t) := by
  suffices ∀ k : ℕ, k ≤ c.D+1 → ∀ w : ℋ (Voices c), Ev (Same k w 0) →
      G.Dom (prop r.voice s t w) (decay (gap r) s t * ‖w‖) by
    exact Cascade.op (fun w => this 0 (Nat.zero_le _) w
      (Ev.all (fun _ hi => absurd hi (Nat.not_lt_zero _))))
  intro k le
  induction le using Nat.decreasingInduction generalizing s t with
  | self =>
    intro w hw
    exact Dom.zero.congr (hw.mono fun hw => by rw [deep hw (Nat.lt_succ_self _), map_zero])
  | of_succ k _ ih =>
    intro w hw
    have d : Gap G (gap r) (2 * gap r) (gap r) :=
      ⟨h.gap_safe.mono Ioi_subset_Ici_self,
        h.gap_safe.mem.mono (fun (j : 0 < gap r) => by linarith only [j]), Ev.all le_rfl,
        .inl (h.gap_safe.congr (by evt []; ring))⟩
    refine estimate d h.safe.le h.coeff
      (fun _ _ hab => (h.part hab).short (hab.mono Tiny.len))
      (fun a => trunc (k+1) (prop r.voice s a w))
      (fun _ ha => (h.first ha).low k w hw)
      (fun _ x => Same (k+1) x 0) (fun _ _ => Ev.all (impulse _ _)) ?_
      LinearMap.id (fun _ => Dom.self_norm) ?_
    · exact fun _ _ hab => (h.part hab).recd.mono fun hr _ _ hx hz i hi => by
        rw [Pi.sub_apply, hr.same _ hx i hi, hz i hi, sub_self]
        rfl
    · intro a ha
      exact ih (h.cut (ha.mono And.left) (Ev.all le_rfl) (ha.mono And.right))

end Recording

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
