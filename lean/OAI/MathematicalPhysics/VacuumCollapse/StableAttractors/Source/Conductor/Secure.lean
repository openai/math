module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Lead
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Damping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight

-- internal

/-!
# Indicial growth and damping [V] F3

Auxiliary C and X are exponentially damped by strict pointwise inequalities.
On E this controls the top (Lorenz deviation) and bottom (gauge) blocks.
For the middle (TT) perfect neutrality holds in amplitude units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Cyl ER Set Filter

-- begin internal

open Ode Cascade Gauge

-- end internal

variable {c : Config}

section
variable {r : Conductor c} {s t : ℝ} (h : ∀ u ∈ uIcc s t, r.Runs u)
include h

theorem gauge_prop (v : X 4) :
    Ode.prop r.shiftedE s t (r.gauge s v) =
      Real.exp (-r.v.κ*(t-s)) • r.gauge t (Ode.prop r.shiftedX s t v) := /-impl-/ by
  have e := prop_scale (coeffE h) (0+r.v.κ) (fun u => r.gauge u (prop r.shiftedX s u v))
    (fun u hu => (h u hu).gauge_deriv (μ := 0) (by simpa using prop_deriv (coeffX h) hu v))
  rw [e, prop_self, ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add,
    zero_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

theorem lorenz_prop (y : Ten ℝ) :
    r.lorenz t (Ode.prop r.shiftedE s t y) =
      Real.exp (r.v.κ*(t-s)) • Ode.prop r.shiftedC s t (r.lorenz s y) := /-impl-/ by
  simpa using prop_scale (coeffC h) (0+r.v.κ) (fun u => r.lorenz u (prop r.shiftedE s u y))
    (fun u hu => (h u hu).lorenz_deriv (μ := 0) (by simpa using prop_deriv (coeffE h) hu y))

-- begin internal

private lemma lorenz_null {y : Ten ℝ} (hy : r.lorenz s y = 0) :
    r.lorenz t (prop r.shiftedE s t y) = 0 := by
  rw [lorenz_prop h, hy, map_zero, smul_zero]

private lemma advance {y z : Ten ℝ} (hy : r.lorenzL s y = 0)
    (hz : r.lorenzL t z = 0) : r.lorenzL t (prop r.shiftedE s t y - z) = 0 := by
  rw [map_sub, hz, sub_zero]
  exact lorenz_null h hy

omit h in
private lemma residue (ht : r.Runs t) {y : Ten ℝ} (hy : r.lorenzL t y = 0) (w : Voices c) :
    let x := y - col (r.base t w) (r.projectL t y)
    r.lorenzL t x = 0 ∧ r.projectL t x = 0 := by
  simp [ht.base_lorenz, ht.base_project, hy]

-- end internal

theorem project_prop {y : Ten ℝ} (hy : r.lorenz s y = 0) :
    r.project t (Ode.prop r.shiftedE s t y) =
      rot (2*r.v.ω*(t-s)) (r.project s y) := /-impl-/ by
  let A : ℝ → (X 2 →L[ℝ] X 2) := fun _ => (tt r.v.ω).toContinuousLinearMap
  have hc : Coeff A s t := fun _ _ => contDiffAt_const
  let z := r.project s y
  have e := hc.eq_prop_apply (f := fun u => rot (2*r.v.ω*(u-s)) z)
    (fun _ _ => (tt_deriv ..).hasDerivWithinAt)
  rw [e, sub_self, mul_zero, rot_init]
  let v := fun u => prop r.shiftedE s u y
  have e2 : (fun u => r.project u (v u)) t = prop A s t (r.project s (v s)) := by
    refine hc.eq_prop_apply (f := fun u => r.project u (v u)) ?_
    intro u hu
    have hz : r.lorenz u (v u) = 0 :=
      lorenz_null (fun _ hw => h _ (uIcc_subset_uIcc left_mem_uIcc hu hw)) hy
    have dv : HasDerivAt v (r.shiftedE u (v u)+(0:ℝ) • v u) u := by
      simpa [v] using prop_deriv (coeffE h) hu y
    have d := (h u hu).project_deriv dv hz
    rw [zero_smul, add_zero] at d
    exact d.hasDerivWithinAt
  simpa [v, z] using e2
end

lemma rot_dom {G : Gauge} (a : ℋ ℝ) (x : ℋ (X 2)) : G.Dom (rot a x) ‖x‖ := /-impl-/ by
  apply Dom.of_const (C := 2)
  evt []
  rw [abs_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*‖x‖)).mpr ?_
  have b (y : ℝ) (i : Fin 2) (hy : |y| ≤ 1) : ‖y * x i‖ ≤ ‖x‖ :=
    (norm_mul_le ..).trans (by
      simpa using mul_le_mul hy (norm_le_pi_norm x i) (norm_nonneg _) (by norm_num))
  intro i
  rw [two_mul]
  fin_cases i
  · exact (norm_sub_le ..).trans
      (add_le_add (b _ 0 (Real.abs_cos_le_one _)) (b _ 1 (Real.abs_sin_le_one _)))
  · exact (norm_add_le ..).trans
      (add_le_add (b _ 0 (Real.abs_sin_le_one _)) (b _ 1 (Real.abs_cos_le_one _)))

namespace Secure

variable {G : Gauge} {r : ℋ (Conductor c)} {n : ℋ (X 4 → Norms)}
    {s t : ℋ ℝ} (h : Secure G r n s t)
include h

theorem mono {a b : ℋ ℝ} (ha : Ev (s ≤ a)) (hb : Ev (b ≤ t)) (hab : Ev (a ≤ b)) :
    Secure G r n a b := /-impl-/ by
  refine ⟨hab, ?_, ?_, fun u hu => h.safe u ?_⟩
  · have run := h.runs
    evt [run, ha, hb]
    exact fun u hu => run u (Icc_subset_Icc ha hb hu)
  · have d := h.damped
    evt [d, ha, hb]
    exact fun u hu => d u (Icc_subset_Icc ha hb hu)
  · evt [ha, hb, hu]; exact Icc_subset_Icc ha hb hu

theorem dom_shiftedX :
    G.Dom (Ode.prop r.shiftedX s t) (Real.exp (-90*(t-s))) := /-impl-/ by
  exact (Cascade.op h.decayX).trans (decay_dom h.le (Ev.all (by norm_num)))

theorem dom_shiftedC :
    G.Dom (Ode.prop r.shiftedC s t) (Real.exp (-90*(t-s))) := /-impl-/ by
  exact (Cascade.op h.decayC).trans (decay_dom h.le (Ev.all (by norm_num)))

lemma start : Ev (r.Runs s) := /-impl-/ h.segment.mono fun g => g _ left_mem_uIcc

lemma finish : Ev (r.Runs t) := /-impl-/ h.segment.mono fun g => g _ right_mem_uIcc

lemma first {a : ℋ ℝ} (ha : Ev (a ∈ Icc s t)) : Secure G r n s a := /-impl-/
  h.mono (Ev.all le_rfl) (ha.mono And.right) (ha.mono And.left)

lemma suffix {a : ℋ ℝ} (ha : Ev (a ∈ Icc s t)) : Secure G r n a t := /-impl-/
  h.mono (ha.mono And.left) (Ev.all le_rfl) (ha.mono And.right)

-- begin internal

omit h in
private lemma scale_decay {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p q k z : ℋ ℝ} {x : ℋ E} (hst : Ev (s ≤ t)) (yp : G.Dom x (decay p s t * z))
    (hl : Ev (k+q ≤ p)) :
    G.Dom (Real.exp (k*(t-s)) • x) (decay q s t * z) := by
  refine (Dom.refl.smul yp).mono ?_
  evt [hst, hl]
  unfold decay
  rw [← mul_assoc, ← Real.exp_add, ← add_mul, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  gcongr
  linarith

-- end internal

/-- Bottom block: pure gauge. -/
theorem damp_shiftedE {y : ℋ (Ten ℝ)}
    (hl : Ev (r.lorenz s y = 0)) (hp : Ev (r.project s y = 0)) :
    G.Dom (Ode.prop r.shiftedE s t y) (Real.exp (-90*(t-s)) * ‖y‖) := /-impl-/ by
  let v : ℋ (X 4) := r.read s y
  let z : ℋ (X 4) := prop r.shiftedX s t v
  have eq : Ev (prop r.shiftedE s t y =
      Real.exp (-r.v.κ * (t-s)) • r.gaugeL t z) := by
    have hr := h.start
    have seg := h.segment
    evt [hr, hl, hp, seg]
    exact (congrArg _ (Frame.is_gauge hr.valid hr.temporal hl hp)).trans (gauge_prop seg _)
  have dx := Cascade.eval h.dom_shiftedX v
  have e : G.Dom (r.gaugeL t z) (Real.exp (-90*(t-s)) * ‖y‖) :=
    (h.at_t.gauge z).trans (dx.norm.trans ((h.at_s.read y).norm.mul_left _))
  exact (scale_decay h.le (p := 90) e
    (h.start.mono fun hr => by linarith only [hr.usable.good.pos])).congr (eq.mono Eq.symm)

-- begin internal

private lemma tiny {a b : ℋ ℝ} (hab : Ev (Tiny s t a b)) : Secure G r n a b :=
  h.mono (hab.mono Tiny.lo) (hab.mono Tiny.hi) (hab.mono Tiny.le)

private lemma short (a b : ℋ ℝ) (hab : Ev (Tiny s t a b)) (y : ℋ (Ten ℝ)) :
    G.Dom (prop r.shiftedE a b y) ‖y‖ :=
  (h.tiny hab).shortE (hab.mono Tiny.len) y

private lemma coeff : Ev (Coeff r.shiftedE s t) := h.segment.mono coeffE

/-- Middle + bottom blocks: shadow by lifting the neutral quotient trajectory;
the residual is pure gauge. Use the algebraic zero-voices lift: no assumption
on conductor voices needed for this estimate. -/
private lemma middle (y : ℋ (Ten ℝ)) (hy : Ev (r.lorenz s y = 0)) :
    G.Dom (prop r.shiftedE s t y) (decay 0 s t * ‖y‖) := by
  let m : ℋ (ℝ → Ten ℝ) := fun a => col (r.base a 0) (r.projectL a (prop r.shiftedE s a y))
  have gap : Gap G 0 0 90 :=
    ⟨Safe.const self_mem_Ici, Ev.all le_rfl, Ev.all (by norm_num),
      .inr (Safe.const (by norm_num))⟩
  refine estimate gap h.le h.coeff h.short m ?_
    (fun a x => r.lorenzL a x = 0 ∧ r.projectL a x = 0) ?_ ?_
    LinearMap.id (fun _ => Dom.self_norm)
    (fun _ ha _ e => (h.suffix ha).damp_shiftedE (e.mono And.left) (e.mono And.right))
  · intro a ha
    have eq : Ev (r.projectL a (prop r.shiftedE s a y) =
        rot (2*r.v.ω*(a-s)) (r.projectL s y)) := by
      have hr := (h.first ha).segment
      evt [hr, hy]; exact project_prop hr hy
    refine (((h.safe _ ha).lift Dom.zero _).trans
      (((rot_dom _ _).congr (eq.mono Eq.symm)).trans (h.at_s.project _).norm).norm
      ).congr_right ?_
    evt []; simp [decay]
  · intro a ha
    have seg := (h.first ha).segment
    evt [seg, hy]
    exact residue (seg a right_mem_uIcc) (lorenz_null seg hy) 0
  · intro a b hab
    have seg := (h.tiny hab).segment
    evt [seg]
    intro x z hx hz
    refine ⟨advance seg hx.1 hz.1, ?_⟩
    rw [map_sub, hz.2, sub_zero]
    have p : r.project a x = 0 := hx.2
    change r.project _ _ = _
    rw [project_prop seg hx.1, p]
    funext i; fin_cases i <;> simp [rot]

private lemma upper (y : ℋ (Ten ℝ)) :
    G.Dom (r.lorenzL t (prop r.shiftedE s t y)) (decay 90 s t * ‖y‖) := by
  have eq : Ev (r.lorenzL t (prop r.shiftedE s t y) =
      Real.exp (r.v.κ*(t-s)) • prop r.shiftedC s t (r.lorenzL s y)) :=
    h.segment.mono fun g => lorenz_prop g _
  exact (scale_decay h.le
    ((h.decayC _).trans ((h.at_s.lorenz y).norm.mul_left _))
    (h.start.mono fun hr => by linarith only [hr.usable.good.small])).congr (eq.mono Eq.symm)

/-- All blocks: shadow by lifting the Lorenz trajectory; residual has
zero Lorenz. Allow a final projection to also cover the case where we damp
modulo a propagated TT lift. -/
private lemma top {d q : ℋ ℝ} (gap : Gap G d 90 q)
    (P : ℋ (Ten ℝ →ₗ[ℝ] Ten ℝ)) (hP : ∀ x : ℋ (Ten ℝ), G.Dom (P x) ‖x‖)
    (tail : ∀ a : ℋ ℝ, Ev (a ∈ Icc s t) →
      ∀ x : ℋ (Ten ℝ), Ev (r.lorenzL a x = 0) →
        G.Dom (P (prop r.shiftedE a t x)) (decay q a t * ‖x‖))
    (y : ℋ (Ten ℝ)) :
    G.Dom (P (prop r.shiftedE s t y)) (decay d s t * ‖y‖) := by
  refine estimate gap h.le h.coeff h.short
    (fun a => r.liftC a (r.lorenzL a (prop r.shiftedE s a y)))
    (fun _ ha => ((h.safe _ ha).liftC _).trans ((h.first ha).upper y).norm)
    (fun a x => r.lorenzL a x = 0) ?_ ?_ P hP tail
  · exact fun a ha => (h.first ha).finish.mono fun hr => by rw [map_sub, hr.liftC, sub_self]
  · exact fun _ _ hab => (h.tiny hab).segment.mono fun g _ _ => advance g

-- end internal

theorem dom_shiftedE :
    G.Dom (Ode.prop r.shiftedE s t) 1 := /-impl-/ by
  refine Dom.congr_right (Cascade.op (k := decay 0 s t) (fun y => ?_))
    (by evt []; simp [decay])
  have gap : Gap G 0 90 0 :=
    ⟨Safe.const self_mem_Ici, Ev.all (by norm_num), Ev.all le_rfl,
      .inl (Safe.const (by norm_num))⟩
  exact h.top gap LinearMap.id (fun _ => Dom.self_norm) (fun _ ha => (h.suffix ha).middle) y

-- begin internal

private def liftLin (r : Conductor c) (t : ℝ) := col (r.base t (r.voices t))

omit h in
private lemma liftEq (r : Conductor c) (t : ℝ) (x : X 2) : liftLin r t x = r.liftTT t x := by
  rw [liftLin, base_eq]
  rfl

private def Q (r : Conductor c) (t : ℝ) := LinearMap.id - (liftLin r t).comp (r.projectL t)

omit h in
private lemma Q_dom (a : ℋ ℝ) (ha : Safety G r n a) (hs : G.Dom (r.s a) 1) (x : ℋ (Ten ℝ)) :
    G.Dom (Q r a x) ‖x‖ :=
  have hw : G.Dom (r.voices a) 1 := hs.mono_left (Ev.all (norm_snd_le ..))
  Dom.self_norm.sub ((ha.lift hw _).trans (ha.project x).norm)

/-- In the Plays regime the conductor supplies a propagated TT lift.
On zero-Lorenz data, Q exactly commutes with propagation and has pure gauge
image. Thus without any short-interval estimate, Q achieves the bottom-block rate. -/
private lemma Q_low
    (hp : Ev (∀ u ∈ uIcc s t, ∀ᶠ a in nhds u, r.Plays a))
    (hs : G.Dom (r.s s) 1) (x : ℋ (Ten ℝ))
    (hx : Ev (r.lorenzL s x = 0)) :
    G.Dom (Q r t (prop r.shiftedE s t x)) (decay 90 s t * ‖x‖) := by
  have run := h.segment
  have hr := h.start
  have eq : Ev (prop r.shiftedE s t (Q r s x) = Q r t (prop r.shiftedE s t x)) := by
    evt [hp, hx, run]
    change prop _ _ _ (x - liftLin _ _ (r.project s x)) =
      _ - liftLin _ _ (r.project t _)
    rw [map_sub, project_prop run hx, liftEq, liftEq, liftTT_prop hp]
    rfl
  have low : Ev (r.lorenz s (Q r s x) = 0 ∧ r.project s (Q r s x) = 0) := by
    evt [hr, hx]
    exact residue hr hx _
  have d := h.damp_shiftedE (low.mono And.left) (low.mono And.right)
  exact (d.congr eq).trans ((Q_dom s h.at_s hs x).norm.mul_left _)

private lemma plain (x : ℋ (Ten ℝ)) : G.Dom (prop r.shiftedE s t x) ‖x‖ :=
  (Cascade.eval h.dom_shiftedE x).congr_right (Ev.all (one_mul _))

-- end internal

/-- Damping modulo the transported lift. -/
theorem damp_quotient (hp : Ev (∀ u ∈ Icc s t, ∀ᶠ a in nhds u, r.Plays a))
    (hs : ∀ u : ℋ ℝ, Ev (u ∈ Icc s t) → G.Dom (r.s u) 1) (y : ℋ (Ten ℝ)) :
    let v : ℋ (Ten ℝ) := Ode.prop r.shiftedE s t y
    G.Dom (v - r.liftTT t (r.project t v)) (Real.exp (-40*(t-s)) * ‖y‖) := /-impl-/ by
  have gap : Gap G 40 90 90 :=
    ⟨Safe.const (by norm_num), Ev.all (by norm_num), Ev.all (by norm_num),
      .inl (Safe.const (by norm_num))⟩
  refine (h.top gap (Q r t)
    (Q_dom t h.at_t (hs _ (h.le.mono right_mem_Icc.mpr))) ?_ y).congr
      (Ev.all (congrArg (_ - ·) (liftEq ..)))
  intro a ha
  refine (h.suffix ha).Q_low ?_ (hs _ ha)
  evt [hp, ha]
  rw [uIcc_of_le ha.2]
  exact fun u hu => hp u ⟨ha.1.trans hu.1, hu.2⟩

/-! ### Unshifted rates on a zero-mu segment -/

variable (hz : Ev (∀ u ∈ Icc s t, r.mu u = 0))
include hz

-- begin internal

omit hz in
private lemma rate : Ev (r.v.κ*m r.v + 80 ≤ 90) :=
  h.start.mono fun hr => by
    have g := hr.usable.good
    have e := mul_le_mul_of_nonneg_left g.m_bounds.2 g.pos.le
    linarith only [e, g.κs]

private lemma scaled {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Conductor c → ℝ → E →L[ℝ] E)
    (ha : ∀ {r : Conductor c} {u}, r.Runs u → CAt 0 (A r) u)
    (hb : ∀ {r : Conductor c} {u}, r.Runs u →
      CAt 0 (fun v => A r v - r.shift v • ContinuousLinearMap.id ℝ E) u)
    (x : ℋ E) :
    Ev (Real.exp (r.v.κ*m r.v*(t-s)) •
      prop (fun v => A r v - r.shift v • ContinuousLinearMap.id ℝ E) s t x =
      prop (A r) s t x) := by
  have seg := h.segment
  evt [seg, hz, h.le]
  rw [← uIcc_of_le ‹_›] at hz
  symm
  simpa using prop_scale (fun u hu => hb (seg u hu)) (r.v.κ*m r.v)
    (fun u => prop (A r) s u x) (fun u hu => by
      rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, shift, hz u hu, add_zero,
        sub_add_cancel]
      exact prop_deriv (fun v hv => ha (seg v hv)) hu x)

-- end internal

theorem dom_axialX :
    G.Dom (Ode.prop r.axialX s t) (Real.exp (-80*(t-s))) := /-impl-/
  Cascade.op fun y => (scale_decay h.le (p := 90) (Cascade.eval h.dom_shiftedX y) h.rate).congr
    (h.scaled hz axialX Runs.cont_axialX Runs.cont_shiftedX _)

theorem dom_axialC :
    G.Dom (Ode.prop r.axialC s t) (Real.exp (-80*(t-s))) := /-impl-/
  Cascade.op fun y => (scale_decay h.le (p := 90) (Cascade.eval h.dom_shiftedC y) h.rate).congr
    (h.scaled hz axialC Runs.cont_axialC Runs.cont_shiftedC _)

theorem dom_axialE :
    G.Dom (Ode.prop r.axialE s t) (Real.exp (r.v.κ*m r.v*(t-s))) := /-impl-/ by
  exact Cascade.op fun y => (Dom.refl.smul (h.plain y)).congr
    (h.scaled hz axialE Runs.cont_axialE Runs.cont_shiftedE _)

theorem damp_axialE {y : ℋ (Ten ℝ)}
    (hl : Ev (r.lorenz s y = 0)) (hp : Ev (r.project s y = 0)) :
    G.Dom (Ode.prop r.axialE s t y) (Real.exp (-80*(t-s)) * ‖y‖) := /-impl-/ by
  exact (scale_decay h.le (p := 90) (h.damp_shiftedE hl hp) h.rate).congr
    (h.scaled hz axialE Runs.cont_axialE Runs.cont_shiftedE _)

end Secure

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
