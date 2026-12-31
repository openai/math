module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.View
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Target
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.EastDevice
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPolicyLicense
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-! # Reading at a periodic chamber -/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {j : Job} {c : Card} {g g' : Met} {u u' : Knob → ℝ} {m n : ℕ}

structure Scene (j : Job) (n : ℕ) (g g' : Met) : Prop where
  depth : 6 + j.loss ≤ n
  form : MR.Form n eastWindow j.P g
  sliced : ∀ x ∈ eastWindow, Sliced (g x)
  rev : revMet g = g'
  metric : MetricOn n enclosure g'

namespace Scene
open SmoothBranching.Extensions

variable (h : Scene j n g g') {p : Program}
include h

lemma two : 2 ≤ n := by have := h.depth; omega

lemma view : viewed j g = g' := (viewed_of_periodic h.form.periodic).trans h.rev

lemma reg (l) (hl : l ≤ 6 + j.loss) : MetricOn l enclosure g' :=
  fun x hx => ⟨(h.metric x hx).1, (h.metric x hx).2.of_le
    (Nat.cast_le.mpr (hl.trans h.depth))⟩

lemma reg' (l) (hl : l ≤ 6 + j.loss) : MetricOn l (interior enclosure) g' :=
  fun _ hx => h.reg l hl _ (interior_subset hx)

lemma live (ha : c.kit.Accepts j enclosure g' (c.knob j u) 0) :
    (c.device j).Live g u :=
  ⟨h.view.symm ▸ ha, h.view.symm ▸ h.reg _ (by omega)⟩

variable {v : Met}

lemma variation (hv : MR.Form n eastWindow j.P v) :
    Variation j enclosure (revMet v) where
  cd x hx := by
    have hy := interior_subset (revT_interior (interior_subset hx))
    have hl : 1 + j.loss ≤ n := by have := h.depth; omega
    exact (revCL.contDiff.contDiffAt.comp _ ((hv.cd _ hy).comp _
      (contDiff_revT.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))).of_le
      (Nat.cast_le.mpr hl)
  symm x hx :=
    symm_revMet (hv.symm _ (interior_subset (revT_interior (interior_subset hx)))).self_of_nhds
  periodic := periodic_revMet hv.periodic

lemma view_line (hv : MR.Form n eastWindow j.P v) (t : ℝ) :
    viewed j (g + t • v) = g' + t • revMet v := by
  rw [viewed_of_periodic (h.form.periodic.add (hv.periodic.smul t)), ← h.rev]
  funext y
  rw [revMet, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]
  rfl

lemma zero_iff (hl : (c.device j).Live g u) :
    (c.device j).Zero g u ↔ score j c.kit c.target g' (c.knob j u) = 0 := by
  unfold EastDevice.Zero
  rw [c.val_of_live _ hl, h.view]
  exact (sends_iff _ _ 0).trans (by rw [parse_zero])

lemma zero (hi : c.Installed j g' u p) : (c.device j).Zero g u :=
  (h.zero_iff (h.live hi.mounted.accepts)).mpr (Prod.ext
    (funext fun a => hi.mounted.calibrated.zero _ a.property)
    (Prod.ext (funext fun a => hi.mounted.calibrated.rows _ a.property)
      (sub_eq_zero.mpr hi.target.symm)))

variable [MarkAPI]

lemma update (hi : c.Installed j g' u p) : (c.device j).update g u p = p := by
  rw [c.update_of_live _ (h.live hi.mounted.accepts), h.view]
  exact MarkAPI.update hi.mounted.represents

lemma solve (hw : c.kit.Works j m) (hl : (c.device j).Live g u)
    (hz : (c.device j).Zero g u) (p) :
    c.Installed j g' u ((c.device j).update g u p) := by
  rw [c.update_of_live _ hl, h.view]
  have hs := (h.zero_iff hl).mp hz
  change c.Live .. at hl
  have ha := hl.reads
  rw [h.view] at ha
  refine ⟨MarkAPI.solve hw ha ?_ ?_ _, (sub_eq_zero.mp (congrArg (fun x => x.2.2) hs)).symm⟩
  · exact fun a ha => congrFun (congrArg Prod.fst hs) ⟨a,ha⟩
  · exact fun a ha => congrFun (congrArg (fun x => x.2.1) hs) ⟨a,ha⟩

lemma live_line (hw : c.kit.Works j 6) (hl : (c.device j).Live g u)
    (hv : MR.Form n eastWindow j.P v) (du) :
    ∀ᶠ t : ℝ in 𝓝 0, (c.device j).Live (g + t • v) (u + t • du) := by
  apply (Card.works hw h.depth).persists (P := j.P) h.two hl _ h.sliced
  · intro a _
    simpa using (tendsto_const_nhds (x := u a)).add
      ((tendsto_id (x := 𝓝 (0:ℝ))).smul (tendsto_const_nhds (x := du a)))
  · refine ⟨h.form, fun x hx => ?_, fun x hx => ?_, .of_forall fun t =>
      h.form.periodic.add (hv.periodic.smul t)⟩
    · simpa only [zero_smul, add_zero] using!
        (h.form.cd _ hx).tendsCAt.add ((tendsCAt_const (tendsto_id (x := 𝓝 (0:ℝ)))).smul
          (hv.cd _ hx).tendsCAt)
    · filter_upwards [tendsto_snd.eventually ((h.form.symm _ hx).and (hv.symm _ hx))]
        with z hz
      exact hz.1.add (hz.2.smul z.1)

variable [TransitionAPI]

lemma dval_iff (hw : c.kit.Works j 6) (hi : c.Installed j g' u p)
    (hv : MR.Form n eastWindow j.P v) (du b) :
    EqOn ((c.device j).dval g u v du) b ↑(c.device j).rows ↔
    diff j c.kit g' (c.knob j u) (revMet v) (step j du) = parse j b := by
  let z := c.knob j u
  let dz := step j du
  have hd := TransitionAPI.straight
    ⟨hw.of_le (by decide), hi.mounted.accepts, h.reg' _ (by omega)⟩ (h.variation hv) dz
  have hs : HasDerivAt (fun t : ℝ => score j c.kit c.target (g' + t • revMet v) (z + t • dz))
      (diff j c.kit g' z (revMet v) dz) 0 :=
    .prodMk (hasDerivAt_pi.mpr fun a => hd.detune a.property)
      (.prodMk (hasDerivAt_pi.mpr fun a => hd.eval a.property) (hd.red.sub_const _))
  have hx : (c.device j).dval g u v du = send j (diff j c.kit g' z (revMet v) dz) := by
    funext a
    refine (((wire j a).hasFDerivAt.comp_hasDerivAt _ hs).congr_of_eventuallyEq ?_).deriv
    filter_upwards [h.live_line hw (h.live hi.mounted.accepts) hv du] with t ht
    rw [c.val_of_live _ ht, h.view_line hv, c.knob_line]
    rfl
  rw [hx, ← sends_iff]
  exact ⟨fun h _ ha => h ha, fun h _ ha => h _ ha⟩

end Scene

private lemma form_repeatP {v} (hv : MR.Form n eastWindow j.P v) (m : ℕ) :
    MR.Form n eastWindow (j.repeatP m).P v :=
  ⟨hv.cd, hv.symm, by
    change Function.Periodic _ (tx (m * j.P) 0)
    have hp := hv.periodic.nsmul m
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero] at hp
    exact hp⟩

lemma Scene.repeatP (h : Scene j n g g') (m : ℕ) :
    Scene (j.repeatP m) n g g' :=
  ⟨h.depth, form_repeatP h.form _, h.sliced, h.rev, h.metric⟩

lemma Scene.transition [MarkAPI] [TransitionAPI] {c' : Card} {p}
    (h : Scene j n g g') (hm : 0 < m)
    (hw : c.kit.Works j 6) (hw' : c'.kit.Works (j.repeatP m) 6)
    (hi : c.Installed j g' u p) (hi' : c'.Installed (j.repeatP m) g' u' p)
    (hs : (c.device j).Submersive n j.P g u) :
    (c.device j).CanTarget n j.P g u (c'.device (j.repeatP m)) u' := by
  have a : ∀ b, ∃ v dz, Variation j enclosure v ∧ diff j c.kit g' (c.knob j u) v dz = b := by
    intro b
    obtain ⟨v,du,hv,he⟩ := hs (send j b)
    exact ⟨_, _, h.variation hv, ((h.dval_iff hw hi hv _ _).mp he).trans (parse_send _ _)⟩

  intro b'
  obtain ⟨b, hb⟩ := target_repeatP hm (hw.of_le (by decide)) (hw'.of_le (by decide))
    hi.mounted hi'.mounted (h.reg' _ (by omega)) a (parse _ b')
  refine ⟨send j b, fun {v du} hv he => ?_⟩
  obtain ⟨dz',ha',he'⟩ := hb (h.variation hv) (allowed_step j du)
    (((h.dval_iff hw hi hv _ _).mp he).trans (parse_send _ _))
  refine ⟨programSlots (j.repeatP m) dz',
    ((h.repeatP m).dval_iff hw' hi' (form_repeatP hv _) _ _).mpr ?_⟩
  rw [step_programSlots _ _ ha']
  exact he'

/-! ## Gauge -/

open scoped Matrix

lemma rev_gauge {x} {X : V 4 → V 4} {v : Met}
    (hg : DifferentiableAt ℝ g (revT x))
    (hc : DifferentiableAt ℝ X (revT x))
    (he : v (revT x) = Coord.lieDeriv X g (revT x) + (2 * X (revT x) 0) • g (revT x)) :
    let X' := revT ∘ X ∘ revT
    revMet v x = Coord.lieDeriv X' (revMet g) x - (2 * X' x 0) • revMet g x := by
  let X' := revT ∘ X ∘ revT
  have dr := contDiff_revT.differentiable (by simp)
  have e : fderiv ℝ (revMet g) x (X' x) = pull (fderiv ℝ g (revT x) (X (revT x))) revM := by
    rw [show revMet g = revCL ∘ g ∘ revT from rfl, fderiv_comp _ revCL.differentiableAt
      (hg.comp _ (dr x)), revCL.fderiv, fderiv_comp _ hg (dr x)]
    simp only [ContinuousLinearMap.comp_apply, fderiv_revT, X', Function.comp_apply, revT_revT]
    rfl
  have J : jacmat X' x = revM * (jacmat X (revT x) * revM) := by
    rw [jacmat_comp (dr _) (hc.comp _ (dr x)), jacmat_comp hc (dr x), jac_revT, jac_revT]
  dsimp only
  rw [Coord.lieDeriv, e, J, revMet, he, Coord.lieDeriv]
  have a (A : Mat 4 4) : revM * (revM * A) = A := by rw [← mul_assoc, mul_revM_sq, one_mul]
  simp only [add_pull, smul_pull]
  simp [revMet, pull, transpose_revM, mul_assoc, a]

lemma Scene.gauge [MarkAPI] [TransitionAPI] (h : Scene j n g g')
    (ht : j.tier = .top) (hw : c.kit.Works j 6) {p} (hi : c.Installed j g' u p)
    (hm : n ≤ m) : (c.device j).Gauge m j.P g u := by
  intro v X hv hp hc he
  have hv' : MR.Form n eastWindow j.P v :=
    ⟨fun x _ => (hv.cd x trivial).of_le (Nat.cast_le.mpr hm),
      fun x _ => hv.symm x trivial, hv.periodic⟩
  let X' := revT ∘ X ∘ revT
  have hx : Function.Periodic X' (tx j.P 0) := by
    intro x
    simp only [X', Function.comp_apply, revT_add, revT_tx,
      show tx (-j.P) (0 : V 3) = -tx j.P 0 by simp [← tx_neg],
      ← sub_eq_add_neg, hp.sub_eq]
  have d := h.depth
  have dr : ContDiff ℝ m revT := contDiff_revT.of_le (WithTop.coe_le_coe.mpr le_top)
  have dx : ContDiff ℝ (3 + j.loss : ℕ) X' :=
    (dr.comp (hc.comp dr)).of_le (Nat.cast_le.mpr (by omega))
  have exc (x) (hx : x ∈ interior enclosure) :
      revMet v x = Coord.lieDeriv X' g' x - (2 * X' x 0) • g' x := by
    rw [← h.rev]
    have hy := revT_interior (interior_subset hx)
    exact rev_gauge ((h.form.cd _ (interior_subset hy)).differentiableAt (by simp; omega))
      (hc.differentiable (by simp; omega) _) (he _ hy)
  obtain ⟨-,det,red,dz,ha,rows⟩ := TransitionAPI.gauge ht (hw.of_le (by decide))
    hi.mounted (h.reg' _ (by omega)) hx (fun _ _ => dx.contDiffAt)
    (periodic_revMet hv.periodic) exc
  have eq := h.dval_iff hw hi hv' (programSlots j dz) 0
  rw [parse_zero, step_programSlots _ _ ha] at eq
  exact ⟨programSlots j dz, fun _ ha =>
    eq.mpr (Prod.ext (funext fun a => det _ a.property)
      (Prod.ext (funext fun a => rows _ a.property) red)) ha⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
