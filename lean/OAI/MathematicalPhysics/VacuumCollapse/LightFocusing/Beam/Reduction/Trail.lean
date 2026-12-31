module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.ReductionTrail
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Field
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Physical
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialMask
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.OutputReg
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionAuxDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionOverlap
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn.TurnPhase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Residual equations, initial slice and readback

Local geometric side of propagation: computing the residuals T, H
along a solution trail; initial vanishing and vacuum readback;
auxiliary subsidiary equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Trail

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro Pack _root_.Filter

variable {Y : Mfd 3} [Pack Y]

/-!
## Trailing the constraints

Recovering the geometry of a smooth solution of the reduction.
We compute torsion and curvature in auxiliary components and
their coordinate interpretations. The mixed components of torsion,
and Maxwell extraction of H, are given in terms of charges by the
feedback operators.
-/

section

section
variable {E F : Type}

def cut (u : V 4 → E) (t : ℝ) (x : V 3) := u (tx t x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Turns F]

/-- Smooth coherent spacetime fields. -/
structure Sound (b : Auxiliary Y) (u : V 4 → E) : Prop where
  cd : ContDiff ℝ ∞ u
  per (t) : TPer (cut u t)
  coh (t) : b.Coh 0.52 (cut u t)

namespace Sound

variable {b : Auxiliary Y} {u : V 4 → E} (h : Sound b u)
include h

lemma diff : Differentiable ℝ u := h.cd.differentiable (by simp)

lemma slice (t) : SectionAt b 0.52 (cut u t) :=
  ⟨smoothPer_slice h.cd h.per t, h.coh t⟩

lemma prod {v : V 4 → F} (g : Sound b v) : Sound b (fun z => (u z, v z)) :=
  ⟨h.cd.prodMk g.cd, fun t x k => Prod.ext (h.per t x k) (g.per t x k),
    fun t => (h.coh t).prod (g.coh t)⟩

lemma add {v : V 4 → E} (g : Sound b v) : Sound b (fun z => u z + v z) :=
  ⟨h.cd.add g.cd,
    fun t => ((h.slice t).add (g.slice t)).per,
    fun t => ((h.slice t).add (g.slice t)).coh⟩

lemma comp {f : E → F} (c : ContDiff ℝ ∞ f)
    (t : ∀ {R}, IsTurn R → ∀ y, rotate R (f y) = f (rotate R y)) :
    Sound b (fun z => f (u z)) where
  cd := c.comp h.cd
  per s x k := congrArg f (h.per s x k)
  coh s _ _ _ hx := (t (b.rot_overlap (hx.mono (by norm_num))) _).trans
    (congrArg f (h.coh s hx))

lemma dt : Sound b (pd 0 u) :=
  ⟨h.cd.pd _ (by simp), time_per h.diff h.per, time_coh h.diff h.coh⟩

lemma eval {D : FirstOrder E F} (g : D.Good b) :
    Sound b (fun z => D.eval (z 0) (cut u (z 0)) (sp z)) where
  per t := (g.section_eval t (by norm_num) (h.slice t)).per
  coh t := (g.section_eval t (by norm_num) (h.slice t)).coh
  cd := by
    have p (z : V 4) : parts3 (cut u (z 0)) (sp z) = fun i => pd i.succ u z := by
      funext i
      unfold parts3 cut
      rw [pd_tx_right (h.diff _), tx_sp]
    simp only [FirstOrder.eval, p, cut, tx_sp]
    exact (g.cd_K.comp (contDiff_id.prodMk h.cd)).add
      (g.cd_L.comp (contDiff_id.prodMk (contDiff_pi.mpr fun _ => h.cd.pd _ (by simp))))

end Sound

def complete (D : FirstOrder (Frm E) (Two E)) (u : V 4 → Frm E) (z : V 4) :=
  D.eval (z 0) (cut u (z 0)) (sp z) + (tail (pd 0 u z),0)

lemma Sound.restrict {b : Auxiliary Y} {u : V 4 → Frm E} (h : Sound b u) :
    Sound b (fun z => tail (u z)) :=
  h.comp (contDiff_pi.mpr fun _ => contDiff_apply ..)
    (fun _ _ => (tail_rotate ..).symm)

lemma Sound.finish {b : Auxiliary Y} {u : V 4 → Frm E}
    (h : Sound b u) {D : FirstOrder (Frm E) (Two E)} (g : D.Good b) :
    Sound b (complete D u) := by
  have z : Sound b (fun _ => (0 : Sp3 E)) :=
    ⟨contDiff_const, fun _ _ _ => rfl, fun _ _ _ _ _ => map_zero _⟩
  exact (h.eval g).add (h.dt.restrict.prod z)

end

variable (q : Trail) (b : Auxiliary Y)

/-- Torsion. -/
def T (z) := tors (q.mm b z) (q.a z, complete b.dLeg q.e z)

/-- Curvature. -/
def R (z) := b.r z + complete b.dSpin q.a z + sqSpin (q.a z) (q.a z)

/-- Einstein envelope. -/
def H (z) := hWedge (colegs (q.mm b z)) (q.R b z)

abbrev Load := LegSp × HP

def load (z : V 4) : Load := ((q.T b z).2, q.H b z 0)

def EAfield (z) := EA (q.mm b z) (q.H b z)

def spinStep (z) := pull₁ (b.P (sp z)) (q.a z)

def spin (z) := b.γ z + q.spinStep b z

def legStep (z) := pull₁ (b.P (sp z)) (q.e z)

def legs (z) := colegs (q.coframe b z)

lemma pull_legs (z) : pull₁ (b.P (sp z)) (colegs (q.mm b z)) = q.legs b z :=
  (colegs_mul ..).symm

lemma legs_sum :
    q.legs b = fun z => colegs (b.e z) + q.legStep b z := by
  funext z
  rw [legs, coframe, mm, Auxiliary.mNew, add_mul, b.m_decomp, legStep,
    show q.e z = colegs (legsMat (q.e z)) from rfl, ← colegs_mul]
  rfl

abbrev slab := Set.Icc (0 : ℝ) 1

structure Ready (X : Vel) (A : Amp) (ε : ℝ) : Prop extends q.Good b X A ε where
  frame {t} : t ∈ slab → ∀ x, TimeFrame (q.mm b (tx t x))

private lemma pull_complete {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]
    {act d} (s : b.DSpec (E := E) act d) {z u} (h : DifferentiableAt ℝ u z) :
    pull₂ (b.P (sp z)) (complete d u z) =
      cov₁ act b.γ (fun z => pull₁ (b.P (sp z)) (u z)) z := by
  unfold complete cut cov₁
  simpa only [tx_sp] using
    s.eval_dt (z 0) (sp z) (u := u) (by rwa [tx_sp])

private lemma pull_sqSpin (P a b) :
    pull₂ P (sqSpin a b) = sqSpin (pull₁ P a) (pull₁ P b) := by
  rw [sqSpin, sqSpin, (Cov.lin_pull₂ _).map_smul, w11_pull _ br_bil]

namespace Ready

variable {q b} {X : Vel} {A : Amp} {ε : ℝ} (g : q.Ready b X A ε)
include g

lemma sound_e : Sound b q.e := ⟨g.e_cd, g.e_per, g.e_coh⟩
lemma sound_a : Sound b q.a := ⟨g.a_cd, g.a_per, g.a_coh⟩

lemma sound_mm : Sound b (q.mm b) := by
  have h : Sound b b.m := ⟨b.m_cd, b.m_per, fun t _ _ _ k =>
    b.m_coh t (k.mono (by norm_num))⟩
  exact h.add (g.sound_e.comp (f := legsMat) (by poly_fam) (fun _ => rotate_legsMat _))

lemma cd_coframe : ContDiff ℝ ∞ (q.coframe b) :=
  g.sound_mm.cd.matrix_mul (b.P_cd.comp contDiff_sp)

lemma cd_legs : ContDiff ℝ ∞ (q.legs b) := g.cd_coframe.matrix_transpose

lemma cd_legStep : ContDiff ℝ ∞ (q.legStep b) := by
  unfold legStep
  poly_fam [Auxiliary.P, Trail.e]
  · exact (b.P_cd.comp contDiff_sp).contDiffAt
  · exact g.e_cd.contDiffAt

lemma cd_spinStep : ContDiff ℝ ∞ (q.spinStep b) := by
  unfold spinStep
  poly_fam [Auxiliary.P, Trail.a]
  · exact (b.P_cd.comp contDiff_sp).contDiffAt
  · exact g.a_cd.contDiffAt

lemma cd_spin : ContDiff ℝ ∞ (q.spin b) := b.γ_cd.add g.cd_spinStep

variable [GeoAPI]

lemma sound_T : Sound b (q.T b) :=
  (g.sound_mm.prod (g.sound_a.prod (g.sound_e.finish b.facts.dLeg_spec.good))).comp
    (f := fun p => tors p.1 p.2) (by poly_fam)
    (fun h p => h.rotate_tors p.1 p.2)

lemma sound_R : Sound b (q.R b) := by
  have r : Sound b b.r := ⟨b.r_cd, b.r_per, fun t _ _ _ k =>
    b.r_coh t (k.mono (by norm_num))⟩
  exact (r.add (g.sound_a.finish b.facts.dSpin_spec.good)).add
    (g.sound_a.comp (f := fun a => sqSpin a a) (by poly_fam)
      (fun h a => h.rotate_sqSpin a a))

lemma sound_H : Sound b (q.H b) :=
  (g.sound_mm.prod g.sound_R).comp
    (f := fun p => hWedge (colegs p.1) p.2)
    (by poly_fam) (fun h p => by rw [h.rotate_hWedge, rotate_colegs]; rfl)

lemma sound_load : Sound b (q.load b) :=
  (g.sound_T.comp contDiff_snd (fun _ _ => rfl)).prod
    (g.sound_H.comp (contDiff_apply _ _ 0) (fun _ _ => (rotate_four_zero ..).symm))

lemma pull_T (z) : pull₂ (b.P (sp z)) (q.T b z) =
    cov₁ LorAlg.act (q.spin b) (q.legs b) z := by
  have de : DifferentiableAt ℝ (fun z => colegs (b.e z)) z :=
    (b.e_cd.differentiable (by simp) _).matrix_transpose
  have dt : cov₁ LorAlg.act b.γ (fun z => colegs (b.e z)) z = 0 :=
    b.facts.torsion _
  have d : pull₂ (b.P (sp z)) (complete b.dLeg q.e z) =
      cov₁ LorAlg.act b.γ (q.legStep b) z :=
    pull_complete b b.facts.dLeg_spec (g.sound_e.diff _)
  unfold spin
  rw [legs_sum, torsion_add de (g.cd_legStep.differentiable (by simp) _), dt, zero_add]
  rw [T, tors]
  dsimp only
  rw [(Cov.lin_pull₂ _).map_add, ← w11_pull _ act_bil, pull_legs, legs_sum, d]
  rfl

lemma pull_R (z) : pull₂ (b.P (sp z)) (q.R b z) = curvAt (q.spin b) z := by
  have d : pull₂ (b.P (sp z)) (complete b.dSpin q.a z) =
      cov₁ LorAlg.br b.γ (q.spinStep b) z :=
    pull_complete b b.facts.dSpin_spec (g.sound_a.diff _)
  unfold spin
  rw [curv_add (b.γ_cd.differentiable (by simp) _) (g.cd_spinStep.differentiable (by simp) _)]
  rw [R, (Cov.lin_pull₂ _).map_add, (Cov.lin_pull₂ _).map_add,
    b.pull_r, pull_sqSpin, sqSpin_diag, d]
  rfl

lemma pull_H (z) : pull₃ (b.P (sp z)) (q.H b z) = fieldH (q.spin b) (q.legs b) z := by
  rw [H, ← hWedge_pull, pull_legs, g.pull_R]
  rfl

end Ready

lemma restore_T (t x) :
    q.T b (tx t x) = q.Tres b t x + (tail (pd 0 q.e (tx t x)),0) :=
  add_right_comm ..

lemma restore_H [MaxwellAPI] {t x} (h : TimeFrame (q.mm b (tx t x))) :
    (q.EAfield b (tx t x), q.H b (tx t x) 0) =
      q.Hres b t x + (tail (pd 0 q.a (tx t x)),0) := by
  change hout _ (q.R b (tx t x)) = _
  rw [R, complete, ← add_assoc, add_right_comm _ (_, 0) _, (lin_hout _).map_add,
    hout_mixed h, Hres, sp_tx, tx_zero]
  unfold cut
  with_reducible_and_instances exact Eq.refl _

namespace Ready
variable {q b} {X : Vel} {A : Amp} {ε : ℝ} (g : q.Ready b X A ε) {t : ℝ}
include g

lemma T_mix (ht : t ∈ slab) :
    store Y (fun x => (cut (q.T b) t x).1) =
      X t (store Y (fun x => (cut (q.T b) t x).2)) := by
  simp only [cut, restore_T, Prod.fst_add, Prod.snd_add, add_zero]
  rw [show (fun x => (q.Tres b t x).1 + tail (pd 0 q.e (tx t x))) =
      (fun x => (q.Tres b t x).1) + (fun x => tail (pd 0 q.e (tx t x))) from rfl,
    map_add, g.leg_eq ht, add_sub_cancel]

lemma H_mix [MaxwellAPI] (ht : t ∈ slab) :
    store Y (cut (q.EAfield b) t) =
      A t (store Y (fun x => cut (q.H b) t x 0)) := by
  have u : cut (q.EAfield b) t =
      (fun x => (q.Hres b t x).1) + (fun x => tail (pd 0 q.a (tx t x))) :=
    funext fun x => congrArg Prod.fst (restore_H q b (g.frame ht x))
  have v : (fun x => cut (q.H b) t x 0) = (fun x => (q.Hres b t x).2) :=
    funext fun x => (congrArg Prod.snd (restore_H q b (g.frame ht x))).trans (add_zero _)
  rw [u, v, map_add, g.spin_eq ht, add_sub_cancel]

lemma H_decode [MaxwellAPI] (ht : t ∈ slab) (x) :
    EAinv (q.mm b (tx t x)) (q.EAfield b (tx t x)) (q.H b (tx t x) 0) =
      q.H b (tx t x) :=
  EA_left (g.frame ht x) (lowSlot_hWedge ..)

lemma smooth_EA [FeedbackAPI] [GeoAPI] (ht : t ∈ slab) :
    SmoothPer (cut (q.EAfield b) t) := by
  have m := g.sound_mm.slice t
  have h := g.sound_H.slice t
  unfold cut EAfield
  unfold cut at m h
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun x k => ?_⟩
  · have c := (FeedbackAPI.cd_EA _ _ (g.frame ht x)).comp x (m.cd.prodMk h.cd).contDiffAt
    simp only [Function.comp_def] at c
    exact c
  · simp only [m.per x k, h.per x k]

end Ready

end

/-!
## Metric readback and initial constraints

Initial matching in packed variables yields certified slice
values on disks, in particular horizontality and vanishing initial
charges. If the full residuals stay zero in packed variables,
the read-back metric solves the vacuum Einstein equation on disks
and has the prescribed slice data off the localization region.
-/

section

def clean (b : Auxiliary Y) (q : Trail) : Prop :=
  ∀ t ∈ slab, store Y (cut (q.T b) t) = 0 ∧ store Y (cut (q.H b) t) = 0

def Germinates (b : Auxiliary Y) (q : Trail) (D : Set Y) : Prop :=
  Certified b D (sap (q.coframe b) (q.spin b) 0)

private lemma close_slab {E : Type} [TopologicalSpace E] [T2Space E]
    {f : V 4 → E} {z} (c : ContinuousAt f z) (ht : z 0 ∈ slab)
    {e} (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, f (tx t (sp z)) = e) : f z = e := by
  have cl : z 0 ∈ closure (Set.Ioo 0 1) := by rwa [closure_Ioo zero_ne_one]
  have g : ContinuousAt (fun t => f (tx t (sp z))) (z 0) :=
    ContinuousAt.comp (g := f) (by simpa only [tx_sp]) (continuousAt_id.tx continuousAt_const)
  simpa only [tx_sp] using g.continuousWithinAt.eq_const_of_mem_closure cl h

namespace Ready
variable {b : Auxiliary Y} {q : Trail} {D : Set Y} {X : Vel} {A : Amp} {ε : ℝ}
  (g : q.Ready b X A ε) {i j : Disk Y} {x : V 3} {t : ℝ} {z : V 4}
include g

lemma germinates {d : Bud} (r : d.Reg b) (c : Certified b D (sample b d.e d.a))
    (s : q.Start Y d) :
    Germinates b q D := by
  intro i x hx
  obtain ⟨hk,p,k⟩ := c hx
  refine ⟨hk,p.congr ?_,k⟩
  have ue : SectionAt b 0.52 d.e := ⟨⟨r.e_cd, r.e_per⟩, r.e_coh⟩
  have ua : SectionAt b 0.52 d.a := ⟨⟨r.a_cd, r.a_per⟩, r.a_coh⟩
  filter_upwards [(disk_open i _).mem_nhds hx] with y hy
  have e : tail (q.e (tx 0 y)) = d.e y :=
    (g.sound_e.restrict.slice 0).eq_of_store_eq ue (by norm_num) (by norm_num)
      s.1 (disk_orbit hy)
  have a : tail (q.a (tx 0 y)) = d.a y :=
    (g.sound_a.restrict.slice 0).eq_of_store_eq ua (by norm_num) (by norm_num)
      s.2 (disk_orbit hy)
  change (tail (q.legs b (tx 0 y)), tail (q.spin b (tx 0 y))) = _
  rw [legs_sum, spin, sample]
  rw [← e, ← a, ← tail_pull₁_block, ← tail_pull₁_block]
  rfl

lemma pull_coframe (h : Overlap i j 0.52 (sp z)) :
    block (b.rot i j (sp z)) * q.coframe b (trip i j z) *
      block (jmat i j (sp z)) = q.coframe b z := by
  have e : rotate (b.rot i j (sp z)) (q.mm b (trip i j z)) = q.mm b z := by
    simpa only [trip, cut, tx_sp] using g.sound_mm.coh (z 0) h
  rw [coframe, coframe, sp_trip, mul_assoc, mul_assoc, ← b.P_move (h.mono (by norm_num)),
    ← e, rotate_mat4]
  simp only [mul_assoc]

lemma cross_metric (h : Overlap i j 0.52 (sp z)) :
    pull (q.metric b (trip i j z)) (block (jmat i j (sp z))) = q.metric b z := by
  rw [metric, metric, ← g.pull_coframe h, pull_mul, pull_mul,
    (b.rot_overlap (h.mono (by norm_num))).pull_block_eta]

lemma framed (ht : z 0 ∈ slab) : TimeFrame (q.coframe b z) :=
  frame_mul_block (by simpa only [tx_sp] using g.frame ht (sp z)) (b.F_pos _).ne'

lemma smooth (ht : z 0 ∈ slab) : Coord.IsMetricAt ∞ (q.metric b) z :=
  coMetric_good g.cd_coframe.contDiffAt (g.framed ht).det

lemma adapted (hg : Germinates b q D) (hx : x ∈ disk i 0.52) :
    Adapt (q.coframe b (tx 0 x)) where
  toTimeFrame := g.framed (by rw [tx_zero]; exact ⟨le_rfl, zero_le_one⟩)
  hor := funext (hg hx).choose_spec.1.hor

variable [GeoAPI]

lemma germ_zero (hg : Germinates b q D) (hx : x ∈ disk i 0.52) :
    q.load b (tx 0 x) = 0 := by
  obtain ⟨hk,p,-⟩ := hg hx
  have ht : (pull₂ (b.P x) (q.T b (tx 0 x))).2 = 0 := by
    have e := p.tors
    rw [sapT_eq (g.cd_coframe.differentiable (by simp) _)] at e
    exact (congrArg Prod.snd (g.pull_T (tx 0 x))).trans e
  have hh : pull₃ (b.P x) (q.H b (tx 0 x)) 0 = 0 := by
    have e := p.charge
    rw [sapH_eq (g.cd_spin.differentiable (by simp) _)] at e
    exact (congrFun (g.pull_H (tx 0 x)) 0).trans e
  rw [Auxiliary.P, pull₃_block_zero _ (b.F_pos _).ne'] at hh
  apply Prod.ext
  · change (q.T b (tx 0 x)).2 = 0
    rw [← pull₂_cancel' (b.P_pos x).ne' (q.T b (tx 0 x)), b.P_inv, pull₂_block_sp, ht]
    funext j
    simp [spPull]
  · exact (smul_eq_zero.mp hh).resolve_left (b.F_pos _).ne'

lemma initial_zero (hg : Germinates b q D) : store Y (cut (q.load b) 0) = 0 := by
  rw [store_eq]
  have e (x) : joined (pcut Y) x • enc (cut (q.load b) 0 x) = 0 := by
    by_cases k : joined (pcut Y) x = 0
    · rw [k, zero_smul]
    obtain ⟨i,n,h⟩ := (pmask_pcut Y).joined_mem k
    have d := g.germ_zero hg (disk_mono (by norm_num) h)
    rw [← g.sound_load.per 0 x n, cut, d, map_zero, smul_zero]
  rw [show (fun x => joined (pcut Y) x • enc (cut (q.load b) 0 x)) = 0 from funext e]
  exact map_zero _

variable (hc : clean b q)
include hc

lemma zero_at (hx : sp z ∈ disk i 0.52) (ht : z 0 ∈ slab) :
    torsionAt (q.coframe b) z (q.spin b z) = 0 ∧
      hWedge (colegs (q.coframe b z)) (curvAt (q.spin b) z) = 0 := by
  have t := (g.sound_T.slice _).eq_zero_of_store_eq_zero
    (by norm_num) (by norm_num) (hc _ ht).1 (disk_orbit hx)
  have h := (g.sound_H.slice _).eq_zero_of_store_eq_zero
    (by norm_num) (by norm_num) (hc _ ht).2 (disk_orbit hx)
  simp only [cut, tx_sp] at t h
  constructor
  · change cov₁ _ (q.spin b) (q.legs b) z = _
    rw [← g.pull_T, t]
    exact (Cov.lin_pull₂ _).map_zero
  · change fieldH _ (q.legs b) z = _
    rw [← g.pull_H, h]
    exact (Cov.lin_pull₃ _).map_zero

lemma slice [SecondAPI] (hg : Germinates b q D) (hx : x ∈ disk i 0.52)
    (hoff : (patch i).symm x ∉ D) :
    Coord.sliceData (q.metric b) 0 x = Coord.sliceData b.G 0 x := by
  obtain ⟨hk,p,k⟩ := hg hx
  rw [← k hoff]
  apply Prod.ext
  · exact (legGram_colegs _).symm.trans p.gram
  · have t := (g.zero_at hc (z := tx 0 x) hx ⟨le_rfl, zero_le_one⟩).1
    exact (boost_slice (g.cd_coframe.differentiable (by simp) _)
      (Eventually.mono ((disk_open i _).mem_nhds hx) fun _ => g.adapted hg) t).trans p.boost

variable [CurvatureAPI] [CoreAPI]

lemma vacuum_interior (hx : sp z ∈ disk i 0.52) (ht : z 0 ∈ Set.Ioo 0 1) :
    Coord.ricci (q.metric b) z = 0 := by
  have k := Set.Ioo_subset_Icc_self ht
  refine Physical.vacuum g.cd_coframe.contDiffAt g.cd_spin.contDiffAt
    (g.framed k).det ?_ (g.zero_at hc hx k).2
  filter_upwards [continuous_sp.continuousAt.eventually ((disk_open i _).mem_nhds hx),
    (continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds ht)]
    with w hw ht
  exact (g.zero_at hc hw (Set.Ioo_subset_Icc_self ht)).1

lemma vacuum (hx : sp z ∈ disk i 0.52) (ht : z 0 ∈ slab) :
    Coord.ricci (q.metric b) z = 0 :=
  close_slab (((g.smooth ht).ricci_contDiffAt (s := ∞) (by decide)).continuousAt)
    ht fun _ k => g.vacuum_interior hc hx k

lemma result [SecondAPI] (hg : Germinates b q D) : LocalResult b D (q.metric b) where
  cd := contDiff_const.pull g.cd_coframe
  symm _ := (isSymm_eta 4).pull _
  sliced h := Stat.Rf.F.sliced (g.framed h.1)
  cross h k := g.cross_metric ((overlap_disk h k).mono (by norm_num))
  zero h := g.vacuum hc (disk_mono (by norm_num) h.2) h.1
  initial h := g.slice hc hg (disk_mono (by norm_num) h)

end Ready

end

/-!
## Subsidiary equations in auxiliary components

The torsion and H residuals of a trail obey Bianchi identities.
Write these using packed spatial exterior differentiation and time
derivatives of the charges. Lower terms are linear in residuals,
with curvature and spin allowed as coefficients.

Here the equations are local identities on the full packed torus
(because we include background curvature in residuals). We make no
assumption on the charges or subsidiary evolution. In particular,
we can infer coherence of the spatial differentiation outputs for
these actual fields from the equations.
-/

section
open scoped SmoothBranching.VRing

open SmoothBranching.CEFE.FormCalc

abbrev Tors := Two (V 4)
abbrev Envelope := Tri HP
abbrev Source := Tri (V 4)

def pull₄ (M : Mat 4 4) (v : HP) := M.det • v

lemma pull₄_linear (M) : IsLinearMap ℝ (pull₄ M) := by poly_fam

lemma pull₄_inj {M : Mat 4 4} (h : M.det ≠ 0) : Function.Injective (pull₄ M) :=
  smul_right_injective _ h

section

private lemma long₂ (k) (u : Tors) :
    d₂ (long4 k u) = w12 (· • ·) k u := by vring

private lemma long₃ (k) (u : Envelope) :
    d₃ (long4 k u) = contract4 k u := rfl

lemma time₂ (u : Tors) : d₂ (long4 (join 1 0) u) = -join 0 u.2 := by vring

lemma time₃ (u : Envelope) : d₃ (long4 (join 1 0) u) = u 0 := by vring

private lemma extT : Exterior d₂ (w12 LorAlg.act) pull₂ pull₃ where
  alt_lin := by poly_fam
  w_bil := bil12 act_bil
  p_lin := Cov.lin_pull₂
  q_lin := Cov.lin_pull₃
  p_cd := by poly_fam
  q_cd := by poly_fam
  cancel := pull₃_cancel
  cancel' := pull₃_cancel'
  symbol M k u := by
    rw [long₂, long₂, w12_pull]
    poly_fam

private lemma extH : Exterior d₃ (w13 hAction) pull₃ pull₄ where
  alt_lin := by poly_fam
  w_bil := bil13 hAction_bil
  p_lin := Cov.lin_pull₃
  q_lin := pull₄_linear
  p_cd := by poly_fam
  q_cd := contDiff_fst.matrix_det.fun_smul contDiff_snd
  cancel h v := by
    rw [pull₄, pull₄, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, smul_inv_smul₀ h]
  cancel' h v := by
    rw [pull₄, pull₄, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_smul_smul₀ h]
  symbol M k u := (w13_pull M (b := (· • ·)) (by poly_fam) k u).symm

end

variable (b : Auxiliary Y)

def DT : FirstOrder Tors Source := b.auxDeriv d₂ (w12 LorAlg.act) pull₂ pull₃
def DH : FirstOrder Envelope HP := b.auxDeriv d₃ (w13 hAction) pull₃ pull₄

lemma symbolic_T : (DT b).Symbolic b where
  toRegular := extT.regular b
  top_rotate t _ _ _ h η u := by
    have k := h.mono (by norm_num : (0.9 : ℝ) ≤ 1)
    rw [DT, extT.top, extT.top, long₂, long₂,
      (b.rot_overlap k).rotate_w12 (b := fun (r : ℝ) (x : V 4) => r • x)
        (by poly_fam) (fun _ _ => map_smul ..),
      rotate_join, map_zero, b.ξ_move k]

lemma symbolic_H : (DH b).Symbolic b where
  toRegular := extH.regular b
  top_rotate t _ _ _ h η u := by
    have k := h.mono (by norm_num : (0.9 : ℝ) ≤ 1)
    rw [DH, extH.top, extH.top, long₃, long₃, (b.rot_overlap k).rotate_contract4,
      rotate_join, map_zero, b.ξ_move k]

def curlDiv (ξ : V 3) (u : Tors) : Source := join (contract3 ξ u.2) (cross3 ξ u.1)
def divergence (ξ : V 3) (u : Envelope) : HP := contract3 ξ (tail u)

lemma top_T (t x η u) : (DT b).top t x η u = curlDiv (b.ξ x η) u := by
  rw [DT, extT.top]
  generalize b.ξ x η = ξ
  vring

lemma top_H (t x η u) : (DH b).top t x η u = divergence (b.ξ x η) u := by
  rw [DH, extH.top]
  generalize b.ξ x η = ξ
  vring

abbrev Both := Tors × Envelope

def lowerT (a : Spin) (u : Both) : Source :=
  w12 LorAlg.act a u.1 - halfH u.2

def lowerH (a : Spin) (r : Two LorAlg) (u : Both) : HP :=
  w13 hAction a u.2 - w22 hProduct u.1 r

lemma lin_lowerT (a) : IsLinearMap ℝ (lowerT a) := by poly_fam
lemma lin_lowerH (a r) : IsLinearMap ℝ (lowerH a r) := by poly_fam

lemma cd_lowerT : ContDiff ℝ ∞ (Function.uncurry lowerT) := by poly_fam
lemma cd_lowerH : ContDiff ℝ ∞ (fun p : (Spin × Two LorAlg) × Both =>
    lowerH p.1.1 p.1.2 p.2) := by poly_fam

lemma turn_lowerT {R} (h : IsTurn R) (a u) :
    rotate R (lowerT a u) = lowerT (rotate R a) (rotate R u) := by
  rw [lowerT, map_sub, h.rotate_w12 act_bil h.rotate_act]
  have e := rotate_map (f := Prod.fst) (g := Prod.fst) R (by poly_fam) (fun _ => rfl) u.2
  exact congrArg (_ - ·) e

lemma turn_lowerH {R} (h : IsTurn R) (a r u) :
    rotate R (lowerH a r u) = lowerH (rotate R a) (rotate R r) (rotate R u) := by
  rw [lowerH, map_sub, h.rotate_w13 hAction_bil, h.rotate_w22 hProduct_bil]
  · rfl
  · intro x y; simp only [hProduct, rotate_prod, h.rotate_act, rotate_dual]
  · intro x y; simp only [hAction, rotate_prod, h.rotate_act]

lemma mark_dt {z} {u : V 4 → Tors} {v : V 4 → Envelope}
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z) :
    pd 0 (fun z => ((u z).2, v z 0)) z = ((pd 0 u z).2, pd 0 v z 0) := by
  rw [pd_prodMk du.snd (differentiableAt_pi.mp dv _), pd_snd du, pd_apply dv]

namespace Ready

variable {q : Trail} {b} {X : Vel} {A : Amp} {ε : ℝ} (g : q.Ready b X A ε) [GeoAPI]
include g

lemma load_dt (z) : pd 0 (q.load b) z = ((pd 0 (q.T b) z).2, pd 0 (q.H b) z 0) :=
  mark_dt (g.sound_T.diff z) (g.sound_H.diff z)

lemma flow_T (t x) :
    (DT b).eval t (cut (q.T b) t) x +
      lowerT (cut q.a t x) (cut (q.T b) t x, cut (q.H b) t x) =
    join 0 (pd 0 (q.load b) (tx t x)).1 := by
  rw [g.load_dt]
  let z := tx t x
  apply sub_eq_zero.mp
  rw [add_sub_right_comm, sub_eq_add_neg]
  apply pull₃_inj (b.P_pos x).ne'
  have d := extT.eval b t x (g.sound_T.diff _)
  simp only [g.pull_T, time₂] at d
  unfold DT cut lowerT
  dsimp only
  rw [(Cov.lin_pull₃ _).map_zero, (Cov.lin_pull₃ _).map_add, d,
    (Cov.lin_pull₃ (E := V 4) _).map_sub, ← w12_pull _ act_bil]
  have e : pull₃ (b.P x) (halfH (q.H b z)) = halfH (fieldH (q.spin b) (q.legs b) z) := by
    rw [← g.pull_H]
    exact (Cov.pull₃_map (b.P x) (LinearMap.fst ℝ (V 4) (V 4)).isLinear (q.H b z)).symm
  have k := g.pull_T (tx t x)
  rw [sp_tx] at k
  rw [k, e, ← add_sub_assoc, sub_eq_zero, add_assoc, ← (bil12 act_bil).add_left]
  exact bianchi_t (g.cd_spin.differentiable (by simp) z)
    (g.cd_legs.contDiffAt.of_le (by decide))

lemma flow_H (t x) :
    (DH b).eval t (cut (q.H b) t) x +
      lowerH (cut q.a t x) (cut (q.R b) t x) (cut (q.T b) t x, cut (q.H b) t x) =
    -(pd 0 (q.load b) (tx t x)).2 := by
  rw [g.load_dt, ← add_eq_zero_iff_eq_neg, add_right_comm]
  apply pull₄_inj (b.P_pos x).ne'
  have d := extH.eval b t x (g.sound_H.diff _)
  simp only [g.pull_H, time₃] at d
  unfold DH cut lowerH
  dsimp only
  rw [(pull₄_linear _).map_zero, (pull₄_linear _).map_add, d,
    (pull₄_linear _).map_sub, pull₄, pull₄,
    ← w13_pull _ hAction_bil, ← w22_pull _ hProduct_bil]
  have h := g.pull_H (tx t x)
  rw [sp_tx] at h
  have r := g.pull_R (tx t x)
  rw [sp_tx] at r
  have k := g.pull_T (tx t x)
  rw [sp_tx] at k
  rw [h, k, r, ← add_sub_assoc, sub_eq_zero, add_assoc, ← (bil13 hAction_bil).add_left]
  exact bianchi_h (g.cd_spin.contDiffAt.of_le (by decide))
    (g.cd_legs.differentiable (by simp) _)

lemma coh_T (t) : b.Coh 0.52 ((DT b).eval t (cut (q.T b) t)) := by
  intro i j x h
  have r := b.rot_overlap (h.mono (by norm_num))
  rw [eq_sub_iff_add_eq.mpr (g.flow_T ..), eq_sub_iff_add_eq.mpr (g.flow_T _ x),
    map_sub, turn_lowerT r, g.sound_a.coh _ h, rotate_prod]
  simp only [g.sound_T.coh _ h, g.sound_H.coh _ h, rotate_join, map_zero]
  rw [← show cut (pd 0 (q.load b)) t x = pd 0 (q.load b) (tx t x) from rfl, ← g.sound_load.dt.coh t h]
  rfl

lemma coh_H (t) : b.Coh 0.52 ((DH b).eval t (cut (q.H b) t)) := by
  intro i j x h
  have r := b.rot_overlap (h.mono (by norm_num))
  rw [eq_sub_iff_add_eq.mpr (g.flow_H ..), eq_sub_iff_add_eq.mpr (g.flow_H _ x),
    map_sub, turn_lowerH r, g.sound_a.coh _ h, g.sound_R.coh _ h,
    rotate_prod _ (E := Tors)]
  simp only [g.sound_T.coh _ h, g.sound_H.coh _ h, map_neg]
  rw [← show cut (pd 0 (q.load b)) t x = pd 0 (q.load b) (tx t x) from rfl, ← g.sound_load.dt.coh t h]
  rfl

end Ready

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Trail
