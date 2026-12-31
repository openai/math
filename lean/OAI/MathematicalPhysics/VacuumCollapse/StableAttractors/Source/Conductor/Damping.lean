module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cascade
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Songline
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEnergy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Leading transport bounds from strict damping [V] F3

The strict norm inequality gives a direct decay estimate on C and X
after multiplying by density. Regardless of the rate of change of the
norm, only endpoint costs appear. For E we get a short-interval bound
by safety of all inputs into the polynomial drift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance ER.PolyRel.Tactic

open Cyl ER Set Gauge Ode

variable {c : Config}

/-! ### Propagator helpers -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {s t u : ℝ}

lemma prop_deriv (hc : Coeff A s t) (hu : u ∈ uIcc s t) (x : E) :
    HasDerivAt (fun w => prop A s w x) (A u (prop A s u x)) u := by
  simpa using (hc.mono left_mem_uIcc hu).hasDerivAt.clm_apply (hasDerivAt_const u x)

/-- Remove the density rate. -/
lemma weight {r : Conductor c} (hc : Coeff A s t) (hu : u ∈ Icc s t)
    (h : r.Runs u) (x : E) (b : E → E)
    (flux : ∀ z, A u z = b z - (deriv r.density u / r.density u) • z) :
    let f := fun w => r.density w • prop A s w x
    HasDerivAt f (b (f u)) u := by
  refine (h.density_reg.diff1.hasDerivAt.smul
    (prop_deriv hc (Icc_subset_uIcc hu) x)).congr_deriv ?_
  rw [← map_smul, flux, smul_smul, div_mul_cancel₀ _ h.density_pos.ne', sub_add_cancel]

lemma prop_scale (hc : Coeff A s t) (k : ℝ) (y : ℝ → E)
    (d : ∀ a ∈ uIcc s t, HasDerivAt y (A a (y a) + k • y a) a) :
    y t = Real.exp (k*(t-s)) • prop A s t (y s) := by
  let f := fun a => Real.exp (k*(t-a)) • y a
  have he : f t = prop A s t (f s) := by
    refine hc.eq_prop_apply (fun a ha => HasDerivAt.hasDerivWithinAt ?_)
    have hd := (((hasDerivAt_id' a).const_sub t).const_mul k).exp.smul (d a ha)
    rw [smul_add, mul_neg_one, smul_smul, mul_neg, neg_smul, add_assoc, add_neg_cancel, add_zero,
      ← map_smul] at hd
    exact hd
  simpa [f] using he
end

section
variable {r : Conductor c} {s t : ℝ} (h : ∀ w ∈ uIcc s t, r.Runs w)
include h

lemma coeffX : Coeff r.shiftedX s t := fun w hw => (h w hw).cont_shiftedX

lemma coeffC : Coeff r.shiftedC s t := fun w hw => (h w hw).cont_shiftedC

lemma coeffE : Coeff r.shiftedE s t := fun w hw => (h w hw).cont_shiftedE
end

/-! ### X and C: decay in the prescribed norm -/

def speedInv (r : Conductor c) (t : ℝ) :=
  (Raw.mv (invTen (r.metric t)) (r.cov t) 0)⁻¹

section
variable {r : Conductor c} {n : X 4 → Norms} (π : Norms →L[ℝ] Ten ℝ)

/-- This (density-weighted) path satisfies the transport ODE, and the norm
pointwise damps solutions. -/
def Follows (r : Conductor c) (n : X 4 → Norms) (π : Norms →L[ℝ] Ten ℝ)
    (v : ℝ → X 4) (t : ℝ) :=
  ∃ D, StrictOne (invTen (r.metric t)) (π (n (r.event t)))
    (fun i => π (grad4 n (r.event t) i)) D ∧
    HasDerivAt v (r.speedInv t • D (r.cov t) (v t)) t

lemma decay_quad {s t : ℝ} (hst : s ≤ t) (v : ℝ → X 4)
    (h : ∀ u ∈ Icc s t, r.Runs u) (hn : ∀ u ∈ Icc s t, r.Damped n u)
    (hv : ∀ u ∈ Icc s t, Follows r n π v u) :
    let q u := Raw.quad (π (n (r.event u))) (v u)
    q t ≤ Cascade.decay 200 s t * q s := by
  intro q
  refine energy_integrate hst (fun u hu => ?_)
  obtain ⟨D, st, dv⟩ := hv u hu
  have hr := h u hu
  have ap : 0 < Raw.mv (invTen (r.metric u)) (r.cov u) 0 := Frame.speed_pos hr.valid hr.temporal
  obtain ⟨d, hd, le⟩ := st.decay (x := r.event) hr.deriv_event (hn u hu).2.diff1
    dv hr.ham.null ap (inv_nonneg.mpr ap.le)
  refine ⟨d, hd.hasDerivWithinAt, ?_⟩
  rwa [inv_mul_cancel₀ ap.ne', mul_one] at le
end

variable {G : Gauge}

lemma quad_two {N : ℋ (Ten ℝ)} (hn : G.Safe {x | Mat.PosDef (unpack x)} N)
    (v : ℋ (X 4)) :
    Ev (0 ≤ Raw.quad N v) ∧ G.Dom (Raw.quad N v) (‖v‖^2) ∧
      G.Dom (‖v‖^2) (Raw.quad N v) := by
  have hs : G.Safe {x | Mat.PosDef x} (unpack N) :=
    hn.map continuous_unpack.continuousOn (fun _ hx => hx)
  have pos : Ev (Mat.PosDef (unpack N)) := hs.mem
  refine ⟨pos.mono fun p => p.nonneg v, ?_, ?_⟩
  · have hv : G.Dom v ‖v‖ := Dom.self_norm
    simpa only [one_mul, sq] using! hs.dom.bil hv hv
  · have hi : G.Dom (Mat.inv (unpack N)) 1 := hs.dom_of_continuousOn
      (fun _ hp => (Mat.continuousAt_inv hp.det).continuousWithinAt)
    have le : Ev (‖v‖^2 ≤ ‖Mat.inv (unpack N)‖ * Raw.quad N v) :=
      pos.mono fun p => p.norm_sq_le v
    dominance only [hi, le]

variable {r : ℋ (Conductor c)} {n : ℋ (X 4 → Norms)} {s t : ℋ ℝ}

def safeSet (c : Config) : Set (Frame c × Ten ℝ) :=
  {z | Frame.Valid z} ×ˢ {g | Temporal (unpack g)}

lemma Safety.safe (h : Safety G r n t) : G.Safe (safeSet c) (r.frame t, r.metric t) :=
  h.frame.prod h.metric

lemma Safety.density (h : Safety G r n t) :
    G.Safe (Ioi 0) (r.density t) :=
  h.safe.map (f := Function.uncurry Frame.density)
    (fun _ hx => (Frame.smooth_density hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun _ hx => Frame.density_pos hx.1 hx.2)

lemma Secure.at_s (h : Secure G r n s t) : Safety G r n s :=
  h.safe s (h.le.mono left_mem_Icc.mpr)

lemma Secure.at_t (h : Secure G r n s t) : Safety G r n t :=
  h.safe t (h.le.mono right_mem_Icc.mpr)

lemma Secure.segment (h : Secure G r n s t) :
    Ev (∀ u ∈ uIcc s t, r.Runs u) := by
  evt [h.le, h.runs]
  rw [uIcc_of_le ‹_›]; assumption

lemma Secure.unweight (h : Secure G r n s t) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℋ E} {k : ℋ ℝ}
    (hxy : G.Dom (r.density t • y) (k * ‖r.density s • x‖)) :
    G.Dom y (k * ‖x‖) := by
  have normEq (a : ℋ ℝ) (z : ℋ E) : Ev (‖a • z‖ = |a| * ‖z‖) := by evt []; rw [norm_smul]; rfl
  dominance only [hxy, normEq (r.density s) x, normEq (r.density t) y,
    h.at_t.density.dom_one_left, h.at_s.density.dom]

/-- Decay on density-weighted quantities in the damping norms; then unweight
using safety. The condition on B is tested on-line against Runs/Damped. -/
lemma Secure.damping (h : Secure G r n s t) (π : Norms →L[ℝ] Ten ℝ)
    (hπ : ∀ z : Norms, Mat.PosDef (unpack z.1) → Mat.PosDef (unpack z.2) →
      Mat.PosDef (unpack (π z)))
    (B : ℋ (ℝ → X 4 →L[ℝ] X 4)) (y : ℋ (X 4))
    (hv : Ev ((∀ w ∈ uIcc s t, r.Runs w) →
      ∀ u ∈ Icc s t, r.Runs u → r.Damped n u →
        Follows r n π (fun a => r.density a • prop B s a y) u)) :
    G.Dom (prop B s t y) (Cascade.decay 100 s t * ‖y‖) := by
  let v : ℋ (ℝ → X 4) := fun a => prop B s a y
  refine h.unweight (y := v t) ?_
  refine Dom.congr_right (a := Cascade.decay 100 s t * ‖r.density s • v s‖) ?_ (by evt []; simp [v])
  let q : ℋ (ℝ → ℝ) := fun a =>
    Raw.quad (π (n (r.event a))) (r.density a • v a)
  have le : Ev (q t ≤ Cascade.decay 100 s t ^ 2 * q s) := by
    have he := h.le
    have hr := h.runs
    have hd := h.damped
    have seg := h.segment
    evt [he, hr, hd, hv, seg]
    rw [show Cascade.decay 100 s t ^ 2 = Cascade.decay 200 s t by
      unfold Cascade.decay; rw [sq, ← Real.exp_add]; congr 1; ring]
    exact decay_quad π he (fun a => r.density a • v a) hr hd
      (fun _ ha => hv seg _ ha (hr _ ha) (hd _ ha))
  have cmp (a : ℋ ℝ) (ha : Safety G r n a) :
      Ev (0 ≤ q a) ∧ G.Dom (q a) (‖r.density a • v a‖^2) ∧ G.Dom (‖r.density a • v a‖^2) (q a) :=
    quad_two (ha.norms.map π.continuous.continuousOn (fun _ h => hπ _ h.1 h.2)) _
  obtain ⟨_, hs, _⟩ := cmp s h.at_s
  obtain ⟨p, _, ht⟩ := cmp t h.at_t
  dominance only [p, le, hs, ht]

lemma Secure.decayX (h : Secure G r n s t) (y : ℋ (X 4)) :
    G.Dom (prop r.shiftedX s t y) (Cascade.decay 100 s t * ‖y‖) := by
  exact h.damping (ContinuousLinearMap.fst ..) (fun _ hx hc => hx) _ y
    (Ev.all (fun hs _ hu hr hd =>
      ⟨_, hd.1.dampX, weight (coeffX hs) hu hr y _ hr.fluxX⟩))

lemma Secure.decayC (h : Secure G r n s t) (y : ℋ (X 4)) :
    G.Dom (prop r.shiftedC s t y) (Cascade.decay 100 s t * ‖y‖) := by
  exact h.damping (ContinuousLinearMap.snd ..) (fun _ hx hc => hc) _ y
    (Ev.all (fun hs _ hu hr hd =>
      ⟨_, hd.1.dampC, weight (coeffC hs) hu hr y _ hr.fluxC⟩))

/-! ### E: short interval -/

def driftE (r : Conductor c) (t : ℝ) (v : Ten ℝ) : Ten ℝ :=
  r.speedInv t • Raw.eDrift (r.metric t) (invTen (r.metric t)) (grad4 r.g (r.event t))
    (r.f.a (r.event t)) (r.cov t) v

lemma driftE_lin (r : Conductor c) (t : ℝ) : IsLinearMap ℝ (r.driftE t) := by
  unfold driftE
  polylinear

lemma Safety.cov (h : Safety G r n t) : G.Safe univ (r.cov t) :=
  h.safe.map (f := Function.uncurry Frame.cov)
    (fun _ hx => (Frame.smooth_cov hx.1 hx.2).continuousAt.continuousWithinAt) (mapsTo_univ ..)

lemma Safety.inverse (h : Safety G r n t) : G.Safe univ (invTen (r.metric t)) :=
  h.metric.map (f := invTen)
    (fun _ hx => (RootCalc.inv (k := 0) contDiffAt_id hx).continuousAt.continuousWithinAt)
    (mapsTo_univ ..)

lemma Safety.speedInv (h : Safety G r n t) : G.Safe univ (r.speedInv t) := by
  unfold Conductor.speedInv Conductor.cov
  refine h.safe.map (f := fun p : Frame c × Ten ℝ => (Raw.mv (invTen p.2) (Frame.cov p.1 p.2) 0)⁻¹)
    (fun p hp => ?_) (mapsTo_univ ..)
  have hc : CAt ⊤ (fun p => Raw.mv (invTen p.2) (Frame.cov p.1 p.2)) p :=
    RootCalc.mv (RootCalc.inv contDiffAt_snd hp.2) (Frame.smooth_cov hp.1 hp.2)
  exact (((continuous_apply _).continuousAt.comp hc.continuousAt).inv₀
    (Frame.speed_pos hp.1 hp.2).ne').continuousWithinAt

lemma Safety.driftE (h : Safety G r n t) {x : ℋ (Ten ℝ)} (hx : G.Safe univ x) :
    G.Safe univ (r.driftE t x) := by
  let B := ((ℝ × Ten ℝ) × (Ten ℝ × Four (Ten ℝ))) × (Aux ℝ × X 4) × Ten ℝ
  let f : B → Ten ℝ := fun p =>
    p.1.1.1 • Raw.eDrift p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2
  have hc (p : B) : CAt 0 f p := by unfold f; polysmooth
  unfold Conductor.driftE
  exact (((h.speedInv.prod h.metric).prod (h.inverse.prod h.grad))
    |>.prod ((h.aux.prod h.cov).prod hx)).map
    (f := f) (fun p _ => (hc p).continuousAt.continuousWithinAt) (mapsTo_univ ..)

lemma Secure.shortE (h : Secure G r n s t) (len : Ev (t-s ≤ 1)) (y : ℋ (Ten ℝ)) :
    G.Dom (prop r.shiftedE s t y) ‖y‖ := by
  have b := Cascade.short_path h.le len (f := fun a => r.density a • prop r.shiftedE s a y)
    r.driftE
    (h.segment.mono fun hs a ha =>
      have hr := hs a (Icc_subset_uIcc ha)
      ⟨weight (coeffE hs) ha hr y _ hr.fluxE, driftE_lin ..⟩)
    (fun u hu _ hx => (h.safe u hu).driftE hx)
  exact (h.unweight (k := 1) (x := y) (b.congr_right (by evt []; simp))).congr_right
    (by evt []; rw [one_mul])

/-! ### Control of the algebraic projections and lifts -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Safety.action (h : Safety G r n t)
    (f : Frame c → Ten ℝ → E → F)
    (lin : ∀ z g, IsLinearMap ℝ (f z g))
    (sm : ∀ z g x, z.Valid → Temporal (unpack g) →
      CAt ⊤ (fun p => f p.1 p.2.1 p.2.2) (z, g, x))
    (x : ℋ E) : G.Dom (f (r.frame t) (r.metric t) x) ‖x‖ :=
  Cascade.linear_est (Ev.all (lin _ _))
    (fun _ hy => (h.frame.prod (h.metric.prod hy)).dom_of_continuousOn
      (f := fun p => f p.1 p.2.1 p.2.2)
      (fun _ hp => (sm _ _ _ hp.1 hp.2.1).continuousAt.continuousWithinAt))
    x
end

def read (r : Conductor c) (t : ℝ) := (r.frame t).readGauge (r.metric t)
def sectionAt (z : Frame c) (g : Ten ℝ) :=
  Raw.liftC g (invTen g) (z.cov g) (timePartner (invTen g) (z.cov g))
def liftC (r : Conductor c) (t : ℝ) := sectionAt (r.frame t) (r.metric t)

lemma Runs.liftC {r : Conductor c} {t : ℝ} (h : r.Runs t) (y : X 4) :
    r.lorenzL t (r.liftC t y) = y :=
  Raw.liftC_right (invTen_isInv_temporal h.temporal) (Frame.pair h.valid h.temporal) _

/-- Linear part of the column, the tensor literally transported modulo lower layers. -/
def sound (r : Conductor c) (t : ℝ) (w : Voices c) (j : Node c) :=
  (r.scene t).C w j - (r.scene t).C 0 j

lemma sound_root {r : Conductor c} {t : ℝ} (w : Voices c) (i : Fin 2) :
    r.sound t w (root c) i = r.gaugeL t (w.lead i) := by
  change r.base t w i - r.base t 0 i = _
  rw [base_sub, show (0 : Voices c).lead i = 0 from rfl, sub_zero]

lemma twig {r : Conductor c} {t : ℝ} (w : Voices c) (j : Twig c) :
    (r.scene t).C w j.1 = w.high j := by
  rw [Kernel.Scene.C, Kernel.column, dite_eq_right j.2]

lemma sound_twig {r : Conductor c} {t : ℝ} (w : Voices c) (j : Twig c) :
    r.sound t w j.1 = w.high j := by
  rw [sound, twig, twig, show (0 : Voices c).high j = 0 from rfl, sub_zero]

namespace Safety
open scoped Est

variable (h : Safety G r n t)
include h

lemma project (y : ℋ (Ten ℝ)) : G.Dom (r.projectL t y) ‖y‖ :=
  h.action Frame.project Frame.project_linear
    (fun _ _ _ hz hg => Frame.smooth_project hz hg _) y

lemma read (y : ℋ (Ten ℝ)) : G.Dom (r.read t y) ‖y‖ :=
  h.action Frame.readGauge Frame.readGauge_linear
    (fun _ _ _ hz hg => Frame.smooth_readGauge hz hg _) y

omit h in
private lemma cov_sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Frame c} {g : Ten ℝ} {x : E} (hz : z.Valid) (hg : Temporal (unpack g)) :
    CAt ⊤ (fun p => Frame.cov p.1 p.2.1) (z, g, x) :=
  (show CAt ⊤ (fun p => (p.1, p.2.1)) (z, g, x) from by est).thenPost (Frame.smooth_cov hz hg)

lemma lorenz (y : ℋ (Ten ℝ)) : G.Dom (r.lorenzL t y) ‖y‖ :=
  h.action (fun z g => Raw.symC (invTen g) (z.cov g))
    (fun _ _ => Raw.symC_linear ..)
    (fun _ _ _ hz hg => RootCalc.symC (RootCalc.inv (by est) hg) (cov_sm hz hg) (by est)) y

lemma gauge (y : ℋ (X 4)) : G.Dom (r.gaugeL t y) ‖y‖ :=
  h.action (fun z g => Raw.symJ g (z.cov g))
    (fun _ _ => Raw.symJ_linear ..)
    (fun _ _ _ hz hg => RootCalc.symJ (by est) (cov_sm hz hg) (by est)) y

lemma liftC (y : ℋ (X 4)) : G.Dom (r.liftC t y) ‖y‖ := by
  refine h.action sectionAt (fun _ _ => Raw.liftC_linear ..) ?_ y
  intro z g x hz hg
  have i : CAt ⊤ (fun p => invTen p.2.1) (z, g, x) := RootCalc.inv (by est) hg
  exact RootCalc.liftC (by est) i (cov_sm hz hg)
    (RootCalc.tp i (cov_sm hz hg) (Frame.speed_pos hz hg).ne') (by est)

lemma base_zero (i : Fin 2) : G.Dom (r.base t 0 i) 1 := by
  refine h.safe.dom_of_continuousOn
    (f := fun p => Kernel.column p.2 (p.1, 0) (root c) i) ?_
  intro p hp
  have dc := (show CAt ⊤ (fun q => (q.2, q.1, (0 : Voices c))) p from by est).thenPost
    (Kernel.smooth_col hp.2 hp.1)
  have : CAt ⊤ (fun q => Kernel.column q.2 (q.1, 0) (root c) i) p := by est
  exact this.continuousAt.continuousWithinAt

lemma sound (w : ℋ (Voices c)) (j : Node c) (i : Fin 2) :
    G.Dom (r.sound t w j i) ‖w‖ := by
  have sample {ι : Type} [Fintype ι] (f : ι → Tone c) : G.Dom (w ∘ f) ‖w‖ :=
    Dom.self_norm.mono_left (Ev.all ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      (fun _ => norm_le_pi_norm w _)))
  by_cases e : j = root c
  · subst j
    exact ((h.gauge (w.lead i)).trans (sample (.lead i)).norm).congr
      (Ev.all (sound_root w i).symm)
  · let a : Twig c := ⟨j, e⟩
    exact (sample (.high a i)).congr (Ev.all (congrFun (sound_twig w a) i).symm)

lemma base {w : ℋ (Voices c)} (hw : G.Dom w 1) (i : Fin 2) :
    G.Dom (r.base t w i) 1 := by
  exact (((h.sound w (root c) i).trans hw.norm).add (h.base_zero i)).congr
    (Ev.all (sub_add_cancel _ _))
end Safety

lemma col_est {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℋ ℝ} {p : ℋ (Fin 2 → E)} (hp : ∀ i, G.Dom (p i) a)
    {x : ℋ (X 2)} (hx : G.Dom x b) :
    G.Dom (col p x) (b*a) :=
  Dom.sum (f := fun i => x i • p i) Finset.univ (fun i _ =>
    (hx.mono_left (Ev.all (norm_le_pi_norm x i))).smul (hp i))

lemma Safety.lift {w : ℋ (Voices c)} (h : Safety G r n t)
    (hw : G.Dom w 1) (x : ℋ (X 2)) :
    G.Dom (col (r.base t w) x) ‖x‖ :=
  (col_est (h.base hw) Dom.self_norm).congr_right (by evt []; rw [mul_one])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
