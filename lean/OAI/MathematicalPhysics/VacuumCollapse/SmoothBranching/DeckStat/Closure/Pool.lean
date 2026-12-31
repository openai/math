module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Draft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Readback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Guard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStepDomain

/-!
# Periodic effective backgrounds

Next part of Rg. We periodize the draft. We choose the robust
dependence set (guard) and transport brightness on the torus,
giving global effective fields (not yet CEFE). In particular the
margin properties depend on robustness. The periodized geometry
itself is by extension, not by solving evolution equations.

Pipeline:
* `pool`: get a `Pool` (periodic models with guard) for each side,
  with `Origin` (identification with the draft family). First make
  a `Harbor` by choosing the guard sufficiently tight that the quiet
  properties hold; it still gives a margin (`Width`) to end the
  slab after the final triangle time with the zeros still protected.
  This is all done with world units and zero offset. Then periodize
  by linear scaling; all models agree with scaled world geometry
  throughout a box containing the guard.
* `Pool.flowing`: get `Flowing` (also a `Pool`, now with brightness
  satisfying transport everywhere).
* `Flowing.tune`: uniform margins also for auxiliary stress and
  divided curvature, defined canonically. In fact near the guard no
  auxiliary stress is needed, and near scale zeros we still have
  the very same geometry including divided curvature (unchanged
  from zero offset).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Closure

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

@[expose] public section
noncomputable section

open Model.Extensions SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed
open Model Cartan Bichar Render.Gas PDE

/-! ## Requirements for periodic models -/

abbrev Reps := slabReps (Icc 0 1)

def Stable (g : Met) (L : Set (V 4)) :=
  ∃ δ > 0, ∀ g' : Met, ∀ z ∈ L, 0 < z 0 → dist (g' z) (g z) ≤ δ → PastStep g' L z

/-- A cap describes the model geometry at `z`, working jointly
throughout (in offset near zero and in spacetime). -/
def Fits (n : ℕ) (v : ℝ → Model) (z : V 4) :=
  ∃ c : Cap, c.Regular n 0 z ∧
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z),
      (v q.1).g q.2 = c.g q.2 ∧ (v q.1).Ω q.2 = c.Ω q.2

structure Layer (n : ℕ) (v : ℝ → Model) (ℓ : ℝ) : Prop where
  reg (z) : Model.Regular n (Function.uncurry v) (ℓ, z)
  per : PerOn univ (v ℓ)

/-- A family on the torus, with a stable guard.
See also `Pool.flowing` for transported brightness. -/
structure Pool (n : ℕ) (v : ℝ → Model) (L : Set (V 4)) : Prop where
  layers : ∀ᶠ ℓ in 𝓝 0, Layer n v ℓ
  compact : IsCompact L
  sub : L ⊆ Slab.slab
  stable : Stable (v 0).g L
  safe {z : V 4} : z ∈ L → ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), (v q.1).Law q.2
  zeros {z : V 4} : z ∈ Reps → (v 0).Ω z = 0 →
    (∀ᶠ y in 𝓝 z, y ∈ Slab.slab → y ∈ L) ∧ Fits n v z

structure Flowing (n : ℕ) (v : ℝ → Model) (L : Set (V 4)) : Prop extends Pool n v L where
  radiant : ∀ᶠ ℓ in 𝓝 0, ∀ z, Radiant n (v ℓ).g (v ℓ).f z

/-- How a pool is identified with the draft. -/
structure Origin (P : Plan) (sh : Side → Side) (i : Side) (zone : Set (V 4)) (w : ℝ → Model)
    (U : Ruler) (v : ℝ → Model) (L : Set (V 4)) : Prop where
  width : U.W = P.W
  /-- The central box. -/
  box : ∀ᶠ ℓ in 𝓝 0, ∀ ⦃z⦄, ‖sp z‖ < 0.7 → Match (v ℓ) U.world 1 (w ℓ) z
  covers {z : V 4} : z ∈ P.K (sh i) → ∀ᶠ y in 𝓝 z, 0 ≤ y 0 → U.scale y ∈ L
  center {z : V 4} : z ∈ L → ‖sp z‖ < 0.6
  visits : ∀ᶠ ℓ in 𝓝 0, ∀ ⦃x⦄, tx 0 x ∈ L → P.ρ x ≤ 4*P.D →
    P.cut ℓ i (tx 0 x) ∈ interior zone

variable {sh : Side → Side}
variable {P : Plan} {i : Side} {ℓ : ℝ} {n : ℕ} {z : V 4}
variable {g : Met} {b : Glow} {zone : Set (V 4)}
variable {U : Ruler} {w v : ℝ → Model} {L : Set (V 4)}

lemma Layer.fixed (h : Layer n v ℓ) (z) : Model.Regular n (v ℓ) z :=
  (h.reg z).fixed

lemma Pool.zero (h : Pool n v L) : Layer n v 0 := h.layers.self_of_nhds

/-! ## Transported brightness

We use rays on the complete periodic background to evolve
brightness everywhere. We prove smoothness with parameters.
Through the dependence set, all rays read the original pool
brightness; we show this on a joint margin there.
-/

variable {m : Model} {s t : ℝ} {e : Phase} {p : V 3}

def read (b : Glow) (t : ℝ) (e : Phase) := b (tx t e.1) e.2

lemma along (h : Lives g s e t)
    (hd : DifferentiableAt ℝ (Function.uncurry b)
      (tx t (ray g s e t).1, (ray g s e t).2)) :
    HasDerivAt (fun u => read b u (ray g s e u))
      (read (liouville g b) t (ray g s e t)) t :=
  liouville_path hd h.base_deriv h.deriv.snd

/-- Update brightness by transport (globally). -/
def flow (m : Model) : Model := fun z =>
  ⟨m.g z, m.Ω z, fun p => read m.f 0 (ray m.g (z 0) (sp z, p) 0)⟩

@[simp] lemma flow_g (m : Model) : (flow m).g = m.g := rfl

@[simp] lemma flow_Ω (m : Model) : (flow m).Ω = m.Ω := rfl

lemma flow_read (m : Model) (t e) :
    read (flow m).f t e = read m.f 0 (ray m.g t e 0) := by
  simp [read, Model.f, flow]

lemma flow_bottom (m : Model) (x) : (flow m).f (tx 0 x) = m.f (tx 0 x) :=
  funext fun p => (flow_read m 0 (x,p)).trans (by rw [ray_self]; rfl)

lemma ray_zero (g : Met) (s t x) : (ray g s (x,0) t).2 = 0 := by
  have h := congrArg Prod.snd (ray_rescale (g := g) (s := s) (t := t) (e := (x,0)) zero_lt_two)
  simpa [rescale, two_smul] using h
namespace Layer

private lemma family (h : ∀ᶠ l in 𝓝 ℓ, Layer n v l) (z) :
    FamilyAt n (fun l => (v l).g) (ℓ, z) :=
  ⟨(h.self_of_nhds.reg z).cdg,
    (continuousAt_fst.eventually h).mono fun q h => (h.reg q.2).sliced⟩

variable (h : Layer n v ℓ)
include h

lemma flow_zero (z) : (flow (v ℓ)).f z 0 = 0 := by
  simp only [Model.f, flow, read, ray_zero]
  exact (h.fixed _).zero

variable (hn : 2 ≤ n)
include hn

lemma torus : Torus univ (v ℓ).g :=
  ⟨ordConnected_univ, fun _ =>
    ⟨(h.fixed _).cdg.of_le (by exact_mod_cast hn), .of_forall fun z => (h.fixed z).sliced⟩,
    h.per.comp State.g⟩

lemma lives (he : e.2 ≠ 0) : Lives (v ℓ).g s e t :=
  (h.torus hn).lives trivial trivial he

lemma flow_homo (z) : Homo (-4) ((flow (v ℓ)).f z) := by
  intro r p hr hp
  change read (v ℓ).f 0 (ray (v ℓ).g (z 0) (rescale r (sp z, p)) 0) = _
  rw [ray_rescale hr]
  exact (h.fixed _).homo hr (h.lives hn hp).finish.2

lemma perFlow : PerOn univ (flow (v ℓ)) := by
  refine .mk fun z hz k => ?_
  have a := congrArg State.g (h.per.add_latt4 hz k)
  have b := congrArg State.Ω (h.per.add_latt4 hz k)
  refine State.ext a b (funext fun p => ?_)
  rcases eq_or_ne p 0 with rfl|hp
  · exact (h.flow_zero _).trans (h.flow_zero _).symm
  simp only [flow, read, time_add_latt4, sp_add_latt4]
  rw [(h.torus hn).ray_add trivial trivial _ hp, tx_add_latt]
  simp only [Model.f, h.per.add_latt4 (by trivial)]

lemma liouvilleFlow (he : e.2 ≠ 0)
    (hd : DifferentiableAt ℝ (Function.uncurry (flow (v ℓ)).f) (tx s e.1, e.2)) :
    read (liouville (v ℓ).g (flow (v ℓ)).f) s e = 0 := by
  let g := (v ℓ).g
  have hl (t) : Lives g s e t := h.lives hn he
  have eq u : read (flow (v ℓ)).f u (ray g s e u) = read (v ℓ).f 0 (ray g s e 0) := by
    rw [flow_read, (hl u).comp (hl 0)]
  have d := along (b := (flow (v ℓ)).f) (hl s) (by rwa [ray_self])
  rw [funext eq, ray_self] at d
  exact d.unique (hasDerivAt_const ..)

end Layer

namespace Layer

variable (h : ∀ᶠ l in 𝓝 ℓ, Layer (n+1) v l) (hn : 1 ≤ n)
include h hn

lemma cdRay (hp : p ≠ 0) (t) :
    ContDiffAt ℝ n (fun q : ((ℝ × V 4) × V 3) × ℝ =>
      ray (v q.1.1.1).g (q.1.1.2 0) (sp q.1.1.2, q.1.2) q.2) (((ℓ, z), p), t) := by
  have hl : Lives (v ℓ).g (z 0) (sp z, p) t := h.self_of_nhds.lives (by omega) hp
  have d := hl.cd_param (G := fun l => (v l).g) (k := n) (by exact_mod_cast hn) (by simp)
    (fun u hu => by exact_mod_cast family h _)
  exact d.sb_chain _ (contDiffAt_fst.fst.fst.prodMk
    (((contDiff_apply ..).contDiffAt.comp _ contDiffAt_fst.fst.snd).prodMk
      ((contDiffAt_fst.fst.snd.sp.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)))

lemma postFlow : Layer n (fun l => flow (v l)) ℓ := by
  have h' := h.self_of_nhds
  refine ⟨fun z => ?_, h'.perFlow (by omega)⟩
  have r := (h'.reg z).of_le (Nat.le_succ _)
  refine ⟨r.cdg, r.cdo, fun {p} hp => ?_, r.sliced, h'.flow_homo (by omega) z, h'.flow_zero z⟩
  have d := (cdRay (z := z) h hn hp 0).sb_chain ((ℓ, z), p) (contDiffAt_id.prodMk
    (contDiffAt_const (c := 0)))
  have hl : Lives (v ℓ).g (z 0) (sp z, p) 0 := h'.lives (by omega) hp
  exact (((h'.reg _).of_le (Nat.le_succ _)).cdf hl.finish.2).sb_chain _
    ((contDiffAt_fst.fst.prodMk ((contDiffAt_const (c := 0)).tx d.fst)).prodMk d.snd)

lemma radiant (z : V 4) : Radiant n (v ℓ).g (flow (v ℓ)).f z := by
  obtain ⟨s,x,rfl⟩ : ∃ s x, tx s x = z := ⟨_, _, tx_sp z⟩
  have r := (postFlow h hn).fixed (tx s x)
  exact ⟨r.homo, r.zero, fun hp => r.cdf hp, fun {p} hp =>
    h.self_of_nhds.liouvilleFlow (e := (x,p)) (by omega) hp
      ((r.cdf hp).differentiableAt (by simp; omega))⟩

end Layer

lemma stretch {f : ℝ → ℝ} (h : ∀ t ∈ uIcc s 0, HasDerivAt f 0 t) : f 0 = f s := by
  have c := constant_of_has_deriv_right_zero
    (fun _ ht => (h _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (h _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  exact (c _ right_mem_uIcc).trans (c _ left_mem_uIcc).symm

def foot (m : Model) (z : V 4) (p : V 3) (t : ℝ) :=
  tx t (ray m.g (z 0) (sp z, p) t).1

lemma Layer.flow_eq (h : Layer n v ℓ) (hn : 2 ≤ n) (hp : p ≠ 0)
    (hl : ∀ t ∈ uIcc (z 0) 0, (v ℓ).Law (foot (v ℓ) z p t)) :
    (flow (v ℓ)).f z p = (v ℓ).f z p := by
  let f t := read (v ℓ).f t (ray (v ℓ).g (z 0) (sp z, p) t)
  have eq : f 0 = f (z 0) := by
    refine stretch fun t ht => ?_
    have hr : Lives (v ℓ).g (z 0) (sp z, p) t := h.lives hn hp
    have d := along hr (b := (v ℓ).f)
      (((h.fixed _).cdf hr.finish.2).differentiableAt (by simp; omega))
    exact d.congr_deriv ((hl t ht).liouville hr.finish.2)
  exact eq.trans (by simp [f, read])

lemma near_time {X : Type*} [TopologicalSpace X] {x : X} {s : X → ℝ}
    (hs : ContinuousAt s x) {p : X → ℝ → Prop}
    (h : ∀ t ∈ uIcc (s x) 0, ∀ᶠ y : X × ℝ in 𝓝 (x, t), p y.1 y.2) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc (s y) 0, p y t := by
  simp only [← segment_eq_uIcc, segment_eq_image_lineMap, forall_mem_image] at h ⊢
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
  exact (continuousAt_fst.prodMk ((hs.comp (x := (x,u)) continuousAt_fst).lineMap
    continuousAt_const continuousAt_snd)).eventually (h hu)

namespace Pool

variable (h : Pool (n+1) v L) (hn : 1 ≤ n)
include h hn

lemma foot_mem (hz : z ∈ L) (hp : p ≠ 0) (ht : t ∈ uIcc (z 0) 0) :
    foot (v 0) z p t ∈ L := by
  have hl : Lives (v 0).g (z 0) (sp z, p) 0 := h.zero.lives (by omega) hp
  obtain ⟨δ,hd,step⟩ := h.stable
  exact (through_of_pastStep hl (h.sub hz).1 h.compact.isClosed (by simpa using hz) hd
    (fun z hz ht _ _ he => step _ z hz ht ((dist_comm ..).trans_le he.le))).mem t ht

lemma confined (hz : z ∈ L) (hp : p ≠ 0) :
    ∀ᶠ q : (ℝ × V 4) × V 3 in 𝓝 ((0,z), p),
      (flow (v q.1.1)).f q.1.2 q.2 = (v q.1.1).f q.1.2 q.2 := by
  have r : ∀ᶠ q : (ℝ × V 4) × V 3 in 𝓝 ((0,z), p), ∀ t ∈ uIcc (q.1.2 0) 0,
      (v q.1.1).Law (foot (v q.1.1) q.1.2 q.2 t) := by
    refine near_time (((continuous_apply _).comp (continuous_snd.comp continuous_fst))
      |>.continuousAt) fun t ht => ?_
    exact (continuousAt_fst.fst.fst.prodMk (continuousAt_snd.tx
      (Layer.cdRay h.layers hn hp t).fst.continuousAt)).eventually
      (h.safe (h.foot_mem hn hz hp ht))
  filter_upwards [r, continuousAt_snd.eventually_ne hp, continuousAt_fst.fst.eventually h.layers]
    with q hl hp hh using hh.flow_eq (by omega) hp hl

lemma agrees (hz : z ∈ L) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), (flow (v q.1)).f q.2 = (v q.1).f q.2 := by
  have r : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), ∀ p ∈ Metric.sphere (0 : V 3) 1,
      (flow (v q.1)).f q.2 p = (v q.1).f q.2 p :=
    (isCompact_sphere ..).eventually_forall_of_forall_eventually fun p hp =>
      h.confined hn hz (by rintro rfl; simp at hp)
  filter_upwards [r, continuousAt_fst.eventually h.layers] with q h' hh
  funext p
  rcases eq_or_ne p 0 with rfl|hp
  · rw [hh.flow_zero]; exact (hh.fixed _).zero.symm
  have hn' := inv_pos.mpr (norm_pos_iff.mpr hp)
  have eq := h' (‖p‖⁻¹ • p)
    (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)])
  have ho : Homo (-4) ((v q.1).f q.2) := (hh.fixed _).homo
  rw [hh.flow_homo (by omega) q.2 hn' hp, ho hn' hp] at eq
  exact mul_left_cancel₀ (zpow_ne_zero _ hn'.ne') eq

lemma flowing : Flowing n (fun ℓ => flow (v ℓ)) L := by
  have r := h.layers.eventually_nhds.mono fun ℓ hh => Layer.radiant hh hn
  refine ⟨⟨h.layers.eventually_nhds.mono fun _ hh => Layer.postFlow hh hn,
    h.compact, h.sub, h.stable, fun hz => ?_, fun hz ho => ?_⟩, r⟩
  · filter_upwards [h.safe hz, h.agrees hn hz, continuousAt_fst.eventually r] with q hl eq hr
    refine ⟨fun hp => (hr _).liouville hp, fun ho => ?_⟩
    rw [Model.stress, eq]
    exact hl.einstein ho
  · obtain ⟨hl,c,hc,eq⟩ := h.zeros hz ho
    exact ⟨hl,c,hc.of_le (by exact_mod_cast Nat.le_succ _),eq⟩

end Pool

/-! ## Periodization -/

def tiled (U : Ruler) (m : Model) : Model :=
  m.back U.world 1 ∘ reduce4

lemma perTiled : PerOn univ (tiled U m) := perOn_reduce4.comp _

lemma world_norm (U : Ruler) (z) : ‖sp (U.world z)‖ = U.W * ‖sp z‖ := by
  simp [norm_smul, abs_of_pos U.w_pos]

lemma scale_small (h : ‖sp z‖ < U.W / 4) : ‖sp (U.scale z)‖ < 0.6 := by
  rw [← U.world_scale z, world_norm] at h
  have := U.w_pos
  nlinarith

lemma world_jac (U : Ruler) (z y) : jacmat U.world z = jacmat U.world y := by
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [jacmat_mulVec, ContinuousLinearMap.fderiv]

lemma world_lift {G : Mat 4 4} (hs : Sliced G) :
    Lift G (jacmat U.world z) 1 :=
  Lift.of_transfer (Resize.transfer (g := fun _ => G) U.t_pos U.w_pos.ne' hs)

abbrev Center (z : V 4) := ‖sp z‖ < 0.7

lemma near_center (h : Center z) : ∀ᶠ y in 𝓝 z, Center y :=
  continuous_sp.norm.continuousAt.eventually (gt_mem_nhds h)

lemma center_reps (hz : z ∈ Reps) : Center z :=
  hz.2.trans_lt (by norm_num)

lemma shift_center (z) : ∃ k, Center (z + latt4 k) := by
  obtain ⟨k,e⟩ := exists_reduce4 z
  use k
  rw [← e, Center, reduce4, sp_tx]
  exact (norm_reduce_le _).trans_lt (by norm_num)

namespace Sheet

lemma tiled_eq (h : Sheet P sh i g b n w ℓ) (hu : U.W = P.W) (hz : Center z) :
    tiled U (w ℓ) z = (w ℓ).back U.world 1 z := by
  by_cases hz' : ‖sp z‖ + ‖reduce (sp z)‖ < 1
  · simp [tiled, reduce4, Compile.no_shift hz']
  obtain ⟨G,e⟩ := h.plateau
  have eq {y} (hy : 1/4 ≤ ‖sp y‖) : w ℓ (U.world y) = far G :=
    e (by rw [world_norm, ← hu]; nlinarith only [U.w_pos, hy])
  have hl : 1/4 ≤ ‖reduce (sp z)‖ := by unfold Center at hz; linarith only [hz,hz']
  rw [tiled, Function.comp_apply, back, back, eq (hl.trans (norm_reduce_le_norm _)),
    eq (by rw [reduce4, sp_tx]; exact hl), world_jac U _ z]

lemma box (h : Sheet P sh i g b n w ℓ) (hu : U.W = P.W) (hz : Center z) :
    Match (tiled U (w ℓ)) U.world 1 (w ℓ) z :=
  (Match.of_lift U.world.contDiff.contDiffAt (.of_forall fun _ =>
    world_lift (h.reg _).sliced)).congr_left ((near_center hz).mono fun _ => h.tiled_eq hu)

abbrev tiles (U : Ruler) (w : ℝ → Model) : ℝ → Model := fun ℓ => tiled U (w ℓ)

lemma layer (h : ∀ᶠ l in 𝓝 ℓ, Sheet P sh i g b n w l) (hu : U.W = P.W) :
    Layer n (tiles U w) ℓ := by
  refine ⟨fun z => ?_, perTiled⟩
  obtain ⟨k,hz⟩ := shift_center z
  let f (p : ℝ × V 4) := (p.1, U.world (p.2 + latt4 k))
  have d : ContDiffAt ℝ n f (ℓ,z) :=
    contDiffAt_fst.prodMk (U.world.contDiff.contDiffAt.comp _ (contDiffAt_snd.add contDiffAt_const))
  have r : Model.Regular n (Function.uncurry w) (f (ℓ,z)) := h.self_of_nhds.reg _
  have r' := (r.comp d).send (contDiffAt_const (c := jacmat U.world z)) (world_lift r.sliced)
  apply r'.congr
  filter_upwards [continuousAt_fst.eventually h, (continuousAt_snd.add
    continuousAt_const).eventually (near_center hz)] with q hh hc
  change tiled U (w q.1) q.2 = _
  change Center (q.2 + latt4 k) at hc
  rw [← perTiled.add_latt4 (by trivial) k, hh.tiled_eq hu hc, back, world_jac U _ z]
  rfl

end Sheet

open Sheet

/-! ## World guard -/

structure Home (P : Plan) (i : Side) (zone : Set (V 4)) (n : ℕ) (w : ℝ → Model) (z : V 4) :
    Prop where
  small : ‖sp z‖ < P.W / 4
  cap : (P.c i).Regular n 0 z
  carries : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), Carries P i (w q.1) q.1 q.2
  visits : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), q.2 0 = 0 → rad (sp q.2) ≤ 5*P.D →
    i.chart (P.pat q.1) q.2 ∈ interior zone

variable {m' : Side → ℝ → Model} {root : ℝ × V 3 × V 3 → ℝ}

lemma world_small (hr : P.Kit sh n zone g b) (hz : z ∈ P.K (sh i)) : ‖sp z‖ < P.W / 4 := by
  unfold Plan.W
  linarith only [norm_le_rad (sp z), P.rad_le hz, hr.R_pos]

lemma home (hr : P.Kit sh n zone g b) (hd : Draft P sh g b n m' root)
    (hz : z ∈ P.K (sh i)) :
    ∀ᶠ y in 𝓝 z, Home P i zone n (m' i) y := by
  have c := (continuousAt_const (x := z) (y := (0 : ℝ))).prodMk continuousAt_id
  filter_upwards [continuous_sp.norm.continuousAt.eventually (gt_mem_nhds (world_small hr hz)),
    (hr.works i).effective hz, c.eventually (hd.quiet i hz).eventually_nhds,
    c.eventually (Offset.visits hr hz).eventually_nhds]
    with y h1 h2 h3 h4 using ⟨h1,h2.1,h3,h4⟩

/-- `L` is the guard in world coordinates here. -/
structure Harbor (P : Plan) (sh : Side → Side) (i : Side) (zone : Set (V 4))
    (g : Met) (b : Glow) (n : ℕ) (w : ℝ → Model) (L : Set (V 4)) : Prop where
  sheets : ∀ᶠ ℓ in 𝓝 0, Sheet P sh i g b n w ℓ
  compact : IsCompact L
  covers {z : V 4} : z ∈ P.K (sh i) → ∀ᶠ y in 𝓝 z, 0 ≤ y 0 → y ∈ L
  home {z : V 4} : z ∈ L → Home P i zone n w z
  stable : Stable (P.c i).g L

lemma harbor (hr : P.Kit sh n zone g b) (hd : Draft P sh g b n m' root)
    (hn : 2 ≤ n) (i : Side) :
    ∃ L, Harbor P sh i zone g b n (m' i) L := by
  have u : {z | Home P i zone n (m' i) z} ∈ 𝓝ˢ (P.K (sh i)) :=
    mem_nhdsSet_iff_forall.mpr fun _ => home hr hd
  have cap {z} (hz : z ∈ P.K (sh i)) : (P.c i).Regular 2 0 z :=
    ((hr.works i).effective hz).self_of_nhds.1.of_le (by exact_mod_cast hn)
  have reg {z} (hz : z ∈ P.K (sh i)) := (cap hz).cd_g.of_le (by decide : (1:ℕ∞ω) ≤ 2)
  have sliced {z} (hz : z ∈ P.K (sh i)) := (cap hz).sliced.self_of_nhds
  have step z (hz : z ∈ P.K (sh i)) (ht : 0 < z 0) : PastStep (P.c i).g (P.K (sh i)) z := by
    cases e : sh i
    · exact (hr.past i e).step (e ▸ hz) ht (sliced hz) (reg hz) (cap hz).cd_Ω
    · exact (hr.future i e).step (by decide) (e ▸ hz) ht (sliced hz)
        ((cap hz).cd_Ω.differentiableAt (by decide))
  obtain ⟨L,hc,hs,-,hk,stable⟩ := Quiet.guard (P.compact_K (sh i))
    (fun _ hz => ⟨reg hz,sliced hz⟩) step u
  exact ⟨L,hd.sheet i,hc,hk _,fun hz => hs hz,stable⟩

/-- A little extra time for the zeros through the world guard. -/
structure Width (P : Plan) (sh : Side → Side) (i : Side) (m : Model)
    (L : Set (V 4)) (U : Ruler) : Prop where
  width : U.W = P.W
  through : P.finish (sh i) < U.T
  cover {z : V 4} : z 0 ∈ Icc 0 U.T → m.Ω z = 0 →
    ∀ᶠ y in 𝓝 z, 0 ≤ y 0 → y ∈ L

namespace Harbor

variable (h : Harbor P sh i zone g b n w L)
include h

lemma zero : Sheet P sh i g b n w 0 := h.sheets.self_of_nhds

abbrev Shelter (L : Set (V 4)) (z : V 4) :=
  ∀ᶠ y in 𝓝 z, 0 ≤ y 0 → y ∈ L

lemma top (ht : 0 < P.finish (sh i)) :
    ∀ᶠ t in 𝓝 (P.finish (sh i)), ∀ y, (w 0).Ω (tx t y) = 0 → Shelter L (tx t y) := by
  have c : Continuous (w 0).Ω := continuous_iff_continuousAt.mpr fun z =>
    (h.zero.reg z).fixed.cdo.continuousAt
  have g {z} (hz : z 0 = P.finish (sh i)) :
      ∀ᶠ y in 𝓝 z, (w 0).Ω y = 0 → Shelter L y :=
    near_if (isClosed_eq c continuous_const) fun ho =>
      (h.covers (h.zero.zeros (by rw [hz]; exact ⟨ht.le,le_rfl⟩) ho)).eventually_nhds
  have e : ∀ᶠ t in 𝓝 (P.finish (sh i)), ∀ y ∈ Metric.closedBall 0 (P.W/4),
      (w 0).Ω (tx t y) = 0 → Shelter L (tx t y) :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually fun _ _ =>
      (continuousAt_fst.tx continuousAt_snd).eventually (g (by simp))
  obtain ⟨G,hG⟩ := h.zero.plateau
  filter_upwards [e] with t h' y ho
  rcases le_total ‖y‖ (P.W/4) with hy|hy
  · exact h' y (by simpa using hy) ho
  · unfold Model.Ω at ho
    rw [hG (by simpa using hy)] at ho
    simp [far] at ho

lemma width (hr : P.Kit sh n zone g b) :
    ∃ U, Width P sh i (w 0) L U := by
  have large : 100 < P.R := by linarith only [hr.room, hr.D_pos, hr.mass]
  have window : 4*P.R ≤ P.finish (sh i) ∧ P.finish (sh i) < P.W := by
    cases sh i <;> simp only [Plan.finish, Plan.W] <;> constructor <;>
      linarith only [large, hr.a_lt, hr.D_lt, hr.radius.1]
  obtain ⟨δ,hd,e⟩ := Metric.eventually_nhds_iff.mp ((h.top (hr.finish_pos (sh i))).and
    (eventually_lt_nhds window.2))
  let T := P.finish (sh i) + δ/2
  have hT : P.finish (sh i) < T := lt_add_of_pos_right _ (by positivity)
  have dist {t} (ht : t ∈ Icc (P.finish (sh i)) T) : dist t (P.finish (sh i)) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    unfold T at ht
    linarith only [ht.2,hd]
  have room : 4*P.W ≤ T^2 := by
    unfold Plan.W
    nlinarith only [large, window.1.trans hT.le]
  refine ⟨⟨T, P.W, by linarith only [hT, window.1,large],
    (e (dist ⟨hT.le,le_rfl⟩)).2.le, room⟩, rfl, hT, ?_⟩
  intro z hz ho
  rcases le_total (z 0) (P.finish (sh i)) with ht|ht
  · exact h.covers (h.zero.zeros ⟨hz.1,ht⟩ ho)
  · have := (e (dist ⟨ht,hz.2⟩)).1 (sp z)
    rw [tx_sp] at this
    exact this ho

end Harbor

/-! ## Bringing the guard into the torus -/

def inset (U : Ruler) (L : Set (V 4)) := U.world ⁻¹' L ∩ Slab.slab

lemma slab_scale : U.scale z ∈ Slab.slab ↔ z 0 ∈ Icc 0 U.T := by
  simp only [Slab.slab, mem_ofPred_eq, mem_Icc, U.scale_time,
    mul_nonneg_iff_of_pos_left U.it_pos, inv_mul_le_iff₀ U.t_pos, mul_one]

lemma world_slab (U : Ruler) (hz : z ∈ Slab.slab) : U.world z 0 ∈ Icc 0 U.T :=
  slab_scale.mp (by simpa)

lemma compact_inset (h : IsCompact L) : IsCompact (inset U L) := by
  have e : U.world ⁻¹' L = U.scale '' L := by
    ext z
    constructor
    · exact fun hz => ⟨_,hz,U.scale_world _⟩
    · rintro ⟨_,hy,rfl⟩; simpa
  rw [inset,e]
  exact (h.image U.scale.continuous).inter_right (isClosed_Icc.preimage (continuous_apply _))

lemma tensor_eq (U : Ruler) (G z) : U.tensor G = pull G (jacmat U.scale z) :=
  (congrFun (U.pullback (fun _ => G)) z).symm

lemma tensor_pull (U : Ruler) (G z) : U.tensor (pull G (jacmat U.world z)) = G := by
  rw [tensor_eq U _ (U.world z), ← pull_mul,
    world_jac U z (U.scale (U.world z)),
    ← jacmat_comp U.world.differentiableAt U.scale.differentiableAt,
    show U.world ∘ U.scale = id from funext U.world_scale,
    jacmat_id, pull_one]

lemma Stable.inset {g' : Met} (h : Stable g L)
    (e : ∀ z ∈ inset U L, U.tensor (g' z) = g (U.world z)) :
    Stable g' (inset U L) := by
  obtain ⟨δ, hd, step⟩ := h
  refine ⟨δ, hd, fun g'' z hz ht hdist => PastStep.inter ?_ (.times ht hz.2.2)⟩
  have pos {v : V 4} (h : 0 < v 0) : 0 < U.world v 0 := by
    rw [U.world_time]; exact mul_pos U.t_pos h
  have d : dist (U.tensor (g'' z)) (g (U.world z)) ≤ δ := by
    rw [← e z hz, dist_eq_norm, ← map_sub]
    exact (U.tensor_le _).trans (by rwa [← dist_eq_norm])
  intro v hv hneg
  have neg : bil (U.tensor (g'' z)) (U.world v) (U.world v) < 0 := by
    rwa [tensor_eq U _ z, bil_pull, jacmat_mulVec, ContinuousLinearMap.fderiv, U.scale_world]
  exact (step (fun _ => _) _ hz.1 (pos ht) d _ (pos hv) neg).mono fun r hr => by
    rwa [mem_preimage, map_sub, map_smul]

namespace Harbor

variable (h : Harbor P sh i zone g b n w L) (hu : Width P sh i (w 0) L U)
include h hu

lemma center (hz : z ∈ inset U L) : ‖sp z‖ < 0.6 := by
  rw [← U.scale_world z]
  exact scale_small (by rw [hu.width]; exact (h.home hz.1).small)

lemma centered (hz : z ∈ inset U L) : Center z := (h.center hu hz).trans (by norm_num)

lemma stable' : Stable (tiles U w 0).g (inset U L) := by
  refine h.stable.inset fun z hz => ?_
  have e := (h.zero.box hu.width (h.centered hu hz)).here.metric
  have e' : w 0 (U.world z) = quiet P i (U.world z) :=
    (h.home hz.1).carries.self_of_nhds.agrees (.inl rfl)
  rw [e'] at e
  exact (congrArg U.tensor e).trans (tensor_pull U _ z)

lemma covers' (hz : z ∈ P.K (sh i)) :
    ∀ᶠ y in 𝓝 z, 0 ≤ y 0 → U.scale y ∈ inset U L := by
  filter_upwards [h.covers hz, ((continuous_apply 0).tendsto z).eventually
    (ge_mem_nhds ((P.time_mem hz).2.trans_lt hu.through))]
    with y hy ht ht'
  exact ⟨by rw [mem_preimage,U.world_scale]; exact hy ht', slab_scale.mpr ⟨ht',ht⟩⟩

lemma origin (hD : 0 ≤ P.D) : Origin P sh i zone w U (tiles U w) (inset U L) := by
  refine ⟨hu.width, h.sheets.mono (fun _ hh _ => hh.box hu.width),
    h.covers' hu, h.center hu, ?_⟩
  have e : ∀ᶠ ℓ in 𝓝 0, ∀ z ∈ L, z 0 = 0 → rad (sp z) ≤ 5*P.D →
      i.chart (P.pat ℓ) z ∈ interior zone :=
    h.compact.eventually_forall_of_forall_eventually fun z hz => (h.home hz).visits
  filter_upwards [e] with ℓ he x hx hr
  have := he _ hx.1
  rw [U.world_tx, mul_zero, hu.width] at this
  rw [P.cut_tx]
  exact this rfl (by rw [sp_tx]; exact hr.trans (by linarith only [hD]))

lemma protect (hz : z ∈ inset U L) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z),
      Sheet P sh i g b n w q.1 ∧ Match (tiles U w q.1) U.world 1 (w q.1) q.2 ∧
        Carries P i (w q.1) q.1 (U.world q.2) := by
  filter_upwards [continuousAt_fst.eventually h.sheets, continuousAt_snd.eventually
    (near_center (h.centered hu hz)), (continuousAt_fst.prodMk
      ((U.world.continuous.comp continuous_snd).continuousAt)).eventually (h.home hz.1).carries]
    with q hh hc hq using ⟨hh,hh.box hu.width hc,hq⟩

lemma zeros (hz : z ∈ Reps) (ho : (tiles U w 0).Ω z = 0) :
    ∀ᶠ y in 𝓝 z, y ∈ Slab.slab → y ∈ inset U L := by
  have ho' := (h.zero.box hu.width (center_reps hz)).here.omega.symm.trans ho
  exact ((U.world.continuous.tendsto z).eventually (hu.cover (world_slab U hz.1) ho')).mono
    fun _ hy hs => ⟨hy (world_slab U hs).1,hs⟩

variable [CurvatureAPI] (hn : 2 ≤ n)
include hn

lemma fits (hz : z ∈ inset U L) (ho : (tiles U w 0).Ω z = 0) : Fits n (tiles U w) z := by
  let c := (P.c i).pull U.world (fun _ => 1)
  have hc := (h.home hz.1).cap
  have hs : Sliced (c.g z) := by
    simp only [c, Cap.pull, one_pow, one_smul]
    exact Resize.sliced U.t_pos.ne' U.w_pos.ne' hc.sliced.self_of_nhds
  refine ⟨c, hc.pull (by exact_mod_cast hn) U.world.contDiff.contDiffAt
    (U.world_det z) contDiffAt_const one_ne_zero hs, ?_⟩
  have d := ((layer h.sheets hu.width).reg z).cdo.continuousAt
  filter_upwards [h.protect hu hz, d.eventually_ne (ho ▸ zero_ne_one)]
    with q hq hne
  have hm := hq.2.1.here
  have e := hm.metric
  have hne' : (w q.1 (U.world q.2)).Ω ≠ 1 := hm.omega ▸ hne
  rw [hq.2.2.agrees (.inr (.inl hne'))] at e
  simp only [c, Cap.pull, one_pow, one_smul, one_mul]
  exact ⟨e,hm.omega.trans hq.2.2.omega⟩

lemma pool : Pool n (tiles U w) (inset U L) where
  layers := h.sheets.eventually_nhds.mono fun _ hh => layer hh hu.width
  compact := compact_inset h.compact
  sub := inter_subset_right
  stable := h.stable' hu
  safe hz := (h.protect hu hz).mono fun _ ⟨hs,hm,hc⟩ =>
    hm.law hn (.of_forall fun z => (hs.reg z).fixed) hc.law
  zeros hz ho :=
    ⟨h.zeros hu hz ho, h.fits hu hn ((h.zeros hu hz ho).self_of_nhds hz.1) ho⟩

end Harbor

lemma pool [CurvatureAPI] (hr : P.Kit sh n zone g b) (hd : Draft P sh g b n m' root)
    (hn : 2 ≤ n) (i : Side) :
    ∃ U v L, Pool n v L ∧ Origin P sh i zone (m' i) U v L := by
  obtain ⟨_,h⟩ := harbor hr hd hn i
  obtain ⟨_,hu⟩ := h.width hr
  exact ⟨_,_,_, h.pool hu hn, h.origin hu hr.D_pos.le⟩

/-! ## Divided curvature and auxiliary matter

Add fields canonically. We are extending from both scale signs.
Divided curvature is extended by a limit. For auxiliary matter
it's simpler: define it to be zero on scale zeros, as we're going
to work on a slab where they're guarded.
-/

namespace Model

def aux (m : Model) (z : V 4) : Mat 4 4 :=
  if m.Ω z = 0 then 0 else (m.Ω z)⁻¹ ^ 2 • Coord.einstein m.physical z - m.stress z

def total (m : Model) := m.aux + m.stress

def target (m : Model) (z : V 4) := m.Ω z • defect 0 m.physical z

def bulk (m : Model) : Set (V 4) := {z | m.Ω z ≠ 0}

def divided (m : Model) (z : V 4) :=
  if m.Ω z = 0 then limUnder (𝓝[m.bulk] z) m.target else m.target z

def cap (m : Model) : Cap := ⟨m.g, m.Ω, m.divided⟩

lemma einstein (ho : m.Ω z ≠ 0) :
    Coord.einstein m.physical z = m.Ω z ^ 2 • m.total z := by
  rw [total, Pi.add_apply, aux, ite_eq_right ho, sub_add_cancel, inv_pow, smul_inv_smul₀ (pow_ne_zero _ ho)]

lemma Law.aux (hl : m.Law z) : m.aux z = 0 := by
  unfold Model.aux
  split
  · rfl
  · rename_i ho
    rw [hl.einstein ho, inv_pow, inv_smul_smul₀ (pow_ne_zero _ ho), sub_self]

lemma defect_zero (g : Met) : defect 0 g = Coord.riemann g := by
  funext z l k i j
  simp [Cartan.defect]

lemma of_cap {c : Cap} (hc : c.Regular n 0 z)
    (h : ∀ᶠ y in 𝓝 z, m.g y = c.g y ∧ m.Ω y = c.Ω y) :
    z ∈ closure m.bulk ∧ m.divided z = c.d z := by
  have hz : z ∈ closure m.bulk := by
    apply mem_closure_iff_frequently.mpr
    exact ((mem_closure_iff_frequently.mp hc.dense.self_of_nhds).and_eventually h).mono
      fun y hy => hy.2.2.trans_ne hy.1
  have phys : m.physical =ᶠ[𝓝 z] c.physical := by
    filter_upwards [h] with y e
    rw [physical, e.1, e.2]
    rfl
  have eq : ∀ᶠ y in 𝓝 z, m.Ω y ≠ 0 → m.target y = c.d y := by
    filter_upwards [phys.eventually_nhds, h, hc.divided] with y ep e hd ho
    rw [target, hd (by rwa [← e.2]), e.2, defect_zero, defect_zero, Coord.riemann_congr ep]
  refine ⟨hz, ?_⟩
  unfold divided
  split
  · have := mem_closure_iff_nhdsWithin_neBot.mp hz
    have eq' : m.target =ᶠ[𝓝[m.bulk] z] c.d := eventually_nhdsWithin_iff.mpr eq
    exact (hc.cd_d.continuousAt.continuousWithinAt.congr' eq'.symm).limUnder_eq
  · exact eq.self_of_nhds ‹_›

end Model

/-! ## Periodicity -/

abbrev Per {E : Type*} := @PerOn E univ

namespace Per

lemma add {E : Type*} {f : V 4 → E} (h : Per f) (z k) :
    f (z + latt4 k) = f z :=
  h.add_latt4 trivial k

lemma shift {E : Type*} {f : V 4 → E} (h : Per f) (k) :
    (fun z => f (z + latt4 k)) = f :=
  funext fun z => h.add z k

lemma pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (h : Per f) (j) : Per (pd j f) := PerOn.pd h isOpen_univ j

lemma christ (h : Per g) : Per (Coord.christ g) := by
  refine .mk fun _ _ _ => ?_
  rw [← Coord.christ_comp_add_right, h.shift]

lemma schouten (h : Per g) : Per (Coord.schouten g) := by
  refine .mk fun _ _ _ => ?_
  rw [Coord.schouten, ← Coord.ricci_comp_add_right, ← Coord.scalar_comp_add_right, h.add, h.shift]
  rfl

lemma hessian {o} (h : Per g) (ho : Per o) : Per (Coord.hessian g o) :=
  .mk fun _ _ _ => by simp_rw [Coord.hessian, ((ho.pd _).pd _).add, h.christ.add, (ho.pd _).add]

lemma gradUp {o} (h : Per g) (ho : Per o) : Per (Coord.gradUp g o) :=
  .mk fun _ _ _ => by simp_rw [Coord.gradUp, h.add, (ho.pd _).add]

lemma slab {E : Type*} {f : V 4 → E} (h : Per f) : Slab.periodic f :=
  fun _ => h _ trivial

variable (h : Per m)
include h

lemma metric : Per m.g := h.comp State.g

lemma omega : Per m.Ω := h.comp State.Ω

lemma gas : Per m.f := h.comp State.f

lemma phys : Per m.physical := h.comp (fun p => p.Ω⁻¹ ^ 2 • p.g)

lemma stress : Per m.stress := h.comp (fun p => tensor p.g p.f)

lemma aux : Per m.aux := by
  refine .mk fun _ _ _ => ?_
  simp_rw [Model.aux, h.omega.add, h.stress.add]
  rw [← Coord.einstein_comp_add_right, h.phys.shift]

lemma total : Per m.total := PerOn.add h.aux h.stress

lemma target : Per m.target := by
  refine .mk fun _ _ _ => ?_
  simp_rw [Model.target, h.omega.add, defect_zero]
  rw [← Coord.riemann_comp_add_right, h.phys.shift]

lemma bulk (k) : (· + latt4 k) ⁻¹' m.bulk = m.bulk := by
  ext; simp [Model.bulk, h.omega.add]

lemma within (z k) : 𝓝[m.bulk] (z + latt4 k) = map (· + latt4 k) (𝓝[m.bulk] z) := by
  unfold nhdsWithin
  rw [← map_add_right_nhds, ← map_inf_principal_preimage, h.bulk]

lemma divided : Per m.divided :=
  .mk fun _ _ _ => by
    unfold Model.divided limUnder
    rw [h.omega.add, h.target.add, h.within, map_map, Function.comp_def, h.target.shift]

end Per

/-! ## Joint regularity -/

abbrev Joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → V 4 → E) (ℓ : ℝ) (z : V 4) :=
  ContDiffAt ℝ n (Function.uncurry f) (ℓ,z)

namespace Joint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → V 4 → E}

lemma fixed (h : Joint n f ℓ z) : ContDiffAt ℝ n (f ℓ) z :=
  h.sb_chain _ ((contDiffAt_const (c := ℓ)).prodMk contDiffAt_id)

lemma lower (h : Joint n f ℓ z) {k} (hk : k ≤ n) : Joint k f ℓ z :=
  h.of_le (by exact_mod_cast hk)

lemma shift {k} (h : Joint n f ℓ (z + latt4 k)) (hp : ∀ᶠ l in 𝓝 ℓ, Per (f l)) :
    Joint n f ℓ z :=
  (h.sb_chain _ (contDiffAt_fst.prodMk
    (contDiffAt_snd.add (contDiffAt_const (c := latt4 k))))).congr_of_eventuallyEq
    ((continuousAt_fst.eventually hp).mono fun _ hv => (hv.add _ k).symm)

private lemma swap (h : Joint n f ℓ z) :
    TendsCAt n (pure ()) (fun _ p => f p.2 p.1) (fun p => f p.2 p.1) (z,ℓ) :=
  (h.sb_chain _ (contDiffAt_snd.prodMk contDiffAt_fst)).tendsCAt

private lemma unswap
    (h : TendsCAt n (pure ()) (fun _ p => f p.2 p.1) (fun p => f p.2 p.1) (z,ℓ)) :
    Joint n f ℓ z :=
  h.contDiffAt.sb_chain _ (contDiffAt_snd.prodMk contDiffAt_fst)

lemma pd (h : Joint (n+1) f ℓ z) (j) :
    Joint n (fun l => pd j (f l)) ℓ z :=
  unswap (h.swap.pd_slice (k := n) j (by simp))

variable {g : ℝ → Met} {u : ℝ → V 4 → ℝ}

lemma christ (h : Joint (n+1) g ℓ z) (hd : (g ℓ z).det ≠ 0) :
    Joint n (fun l => Coord.christ (g l)) ℓ z :=
  unswap (h.swap.christ_slice (k := n) (by simp) hd)

lemma gradUp (h : Joint n g ℓ z) (hd : (g ℓ z).det ≠ 0) (hu : Joint (n+1) u ℓ z) :
    Joint n (fun l => Coord.gradUp (g l) (u l)) ℓ z :=
  (h.matrix_inv hd).matrix_mulVec (contDiffAt_pi.mpr hu.pd)

variable (h : Joint (n+2) g ℓ z) (hd : (g ℓ z).det ≠ 0)
include h hd

lemma riemann : Joint n (fun l => Coord.riemann (g l)) ℓ z :=
  unswap (h.swap.riemann_slice (k := n) (by simp) hd)

lemma ricci : Joint n (fun l => Coord.ricci (g l)) ℓ z := by
  have r : Joint n (fun l => Coord.riemannUp (g l)) ℓ z :=
    unswap (h.swap.riemannUp_slice (k := n) (by simp) hd)
  exact contDiffAt_matrix.mpr fun j l => ContDiffAt.sum (s := Finset.univ) fun i _ =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp r i) j) i) l

lemma scalar : Joint n (fun l => Coord.scalar (g l)) ℓ z :=
  ContDiffAt.sum (s := Finset.univ) fun i _ => ContDiffAt.sum (s := Finset.univ) fun j _ =>
    ((((h.lower (Nat.le_add_right ..)).matrix_inv hd).matrix_elem i j).mul
      ((h.ricci hd).matrix_elem i j))

lemma einstein : Joint n (fun l => Coord.einstein (g l)) ℓ z :=
  (h.ricci hd).sub ((contDiffAt_const.mul (h.scalar hd)).smul (h.lower (by omega)))

lemma schouten : Joint n (fun l => Coord.schouten (g l)) ℓ z :=
  (contDiffAt_const (c := (1/2 : ℝ))).smul
    ((h.ricci hd).sub (((h.scalar hd).div_const 6).smul (h.lower (by omega))))

lemma hessian (hu : Joint (n+2) u ℓ z) : Joint n (fun l => Coord.hessian (g l) (u l)) ℓ z := by
  have c := (h.christ hd).lower (Nat.le_succ _)
  exact contDiffAt_matrix.mpr fun i j =>
    ((hu.pd j).pd i).sub (ContDiffAt.sum (s := Finset.univ) fun k _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp c k) i) j).mul
        ((hu.pd k).lower (Nat.le_succ _)))

end Joint

/-! ## Uniform margins -/

structure Smooth (n : ℕ) (v : ℝ → Model) (ℓ : ℝ) (z : V 4) : Prop where
  divided : Joint n (fun l => (v l).divided) ℓ z
  aux : Joint n (fun l => (v l).aux) ℓ z
  closure : z ∈ closure (v ℓ).bulk

/-- Ready through the slab for this small offset and margin.
We include that regularity of the model holds on a neighborhood
in offset (handy to identify joint regularity of the lift). -/
structure Tuned (n : ℕ) (v : ℝ → Model) (L : Set (V 4)) (δ ℓ : ℝ) : Prop where
  layers : ∀ᶠ l in 𝓝 ℓ, Layer (n+2) v l
  radiant (z : V 4) : Radiant n (v ℓ).g (v ℓ).f z
  compact : IsCompact L
  sub : L ⊆ Slab.slab
  smooth {z : V 4} : z ∈ Slab.margin δ → ∀ᶠ y in 𝓝 z, Smooth n v ℓ y
  step {z : V 4} (g' : Met) : z ∈ L → 0 < z 0 → dist (g' z) ((v ℓ).g z) ≤ δ → PastStep g' L z
  safe {z : V 4} : z ∈ L → (v ℓ).aux =ᶠ[𝓝 z] 0
  low {z : V 4} : z ∈ Slab.margin δ → |(v ℓ).Ω z| ≤ δ →
    (v ℓ).aux z = 0 ∧ (z ∈ Slab.slab → ∃ k, z + latt4 k ∈ L)

namespace Smooth

lemma shift {k} (h : Smooth n v ℓ (z + latt4 k))
    (hp : ∀ᶠ l in 𝓝 ℓ, Per (v l)) : Smooth n v ℓ z where
  divided := h.divided.shift (hp.mono fun _ => Per.divided)
  aux := h.aux.shift (hp.mono fun _ => Per.aux)
  closure := by
    have := mem_closure_iff_nhdsWithin_neBot.mp h.closure
    rw [hp.self_of_nhds.within,map_neBot_iff] at this
    exact mem_closure_iff_nhdsWithin_neBot.mpr this

lemma bulk (h : Layer (n+2) v ℓ) (ho : (v ℓ).Ω z ≠ 0) : Smooth n v ℓ z := by
  have co : Joint (n+2) (fun l => (v l).Ω) ℓ z := (h.reg z).cdo
  have cp : Joint (n+2) (fun l => (v l).physical) ℓ z :=
    ((co.inv ho).pow 2).smul (h.reg z).cdg
  have hd := ((h.fixed z).phys_sliced ho).det_ne
  have c := co.lower (Nat.le_add_right ..)
  refine ⟨?_, ?_, subset_closure ho⟩
  · apply (c.smul (cp.riemann hd)).congr_of_eventuallyEq
    filter_upwards [co.continuousAt.eventually_ne ho] with q hq
    change (v q.1).Ω q.2 ≠ 0 at hq
    change (v q.1).divided q.2 = _
    rw [Model.divided, ite_eq_right hq, target, defect_zero]
    rfl
  · have cs : Joint n (fun l => (v l).stress) ℓ z :=
      ((h.reg z).of_le (Nat.le_add_right ..)).cd_stress
    apply ((((c.inv ho).pow 2).smul (cp.einstein hd)).sub cs).congr_of_eventuallyEq
    filter_upwards [co.continuousAt.eventually_ne ho] with q hq
    exact ite_eq_right hq

lemma fits (hf : Fits (n+2) v z)
    (hs : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), (v q.1).Law q.2) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), Smooth n v q.1 q.2 := by
  obtain ⟨c,r,e⟩ := hf
  have r' : c.Regular n 0 z := r.of_le (by exact_mod_cast Nat.le_add_right ..)
  have d : ∀ᶠ q : ℝ × V 4 in 𝓝 (0,z), c.Regular n 0 q.2 :=
    continuousAt_snd.eventually (r'.eventually (by simp))
  have a : ∀ᶠ q : ℝ × V 4 in 𝓝 (0,z), q.2 ∈ _root_.closure (v q.1).bulk ∧
      (v q.1).divided q.2 = c.d q.2 := by
    filter_upwards [d,e.eventually_nhds] with q hr eq
    exact of_cap hr ((continuousAt_const.prodMk continuousAt_id).eventually eq)
  filter_upwards [d,a.eventually_nhds,hs.eventually_nhds] with q hr eq safe
  exact ⟨(hr.cd_d.comp q contDiffAt_snd).congr_of_eventuallyEq (eq.mono fun _ => And.right),
    contDiffAt_const.congr_of_eventuallyEq (safe.mono fun _ => Law.aux),
    eq.self_of_nhds.1⟩

end Smooth

lemma uniform_reps {p : ℝ × ℝ → V 4 → Prop}
    (h : ∀ z ∈ Reps, ∀ᶠ q : (ℝ × ℝ) × V 4 in 𝓝 ((0,0),z), p q.1 q.2) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), ∀ z ∈ Slab.margin r.1, ‖sp z‖ ≤ 1/2 → p r z := by
  let K := slabReps (Icc (-1) 2)
  have e : ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), ∀ z ∈ K, z ∈ Slab.margin r.1 → p r z := by
    refine (isCompact_slabReps isCompact_Icc).eventually_forall_of_forall_eventually
      fun z hz => near_if (S := {q : (ℝ × ℝ) × V 4 | q.2 ∈ Slab.margin q.1.1}) ?_
        fun ht => h z ⟨show z ∈ Slab.slab from Slab.margin_zero ▸ ht,hz.2⟩
    have c : Continuous (fun q : (ℝ × ℝ) × V 4 => q.1.1) := continuous_fst.comp continuous_fst
    exact (isClosed_le c.neg ((continuous_apply _).comp continuous_snd)).inter
      (isClosed_le ((continuous_apply _).comp continuous_snd) (continuous_const.add c))
  filter_upwards [e, continuousAt_fst.eventually (ge_mem_nhds zero_lt_one)] with r hr hle z hz hs
  exact hr z ⟨show z 0 ∈ Icc (-1) 2 by
    rw [show (2:ℝ) = 1+1 from by norm_num]; exact Slab.margin_mono hle hz, hs⟩ hz

lemma shift_half {δ : ℝ} (hz : z ∈ Slab.margin δ) :
    ∃ k, z + latt4 k ∈ Slab.margin δ ∧ ‖sp (z + latt4 k)‖ ≤ 1/2 := by
  obtain ⟨k,e⟩ := exists_reduce4 z
  use k
  rw [← e]
  exact reduce4_mem_slabReps hz

namespace Pool

variable (h : Pool (n+2) v L)
include h

lemma away (ho : (v 0).Ω z ≠ 0) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0,z), (v q.1).Ω q.2 ≠ 0 :=
  (h.zero.reg z).cdo.continuousAt.eventually_ne ho

lemma guard (hz : z ∈ Reps) (ho : (v 0).Ω z = 0) : z ∈ L :=
  (h.zeros hz ho).1.self_of_nhds hz.1

lemma smooth_center (hz : z ∈ Reps) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0,z), Smooth n v q.1 q.2 := by
  rcases eq_or_ne ((v 0).Ω z) 0 with he|he
  · exact Smooth.fits (h.zeros hz he).2 (h.safe (h.guard hz he))
  · filter_upwards [continuousAt_fst.eventually h.layers, h.away he] with q hl ho
    exact .bulk hl ho

lemma smooth :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), ∀ z ∈ Slab.margin r.1,
      ∀ᶠ y in 𝓝 z, Smooth n v r.2 y := by
  have c := uniform_reps (p := fun r z => ∀ᶠ y in 𝓝 z, Smooth n v r.2 y) (by
    intro z hz
    filter_upwards [(continuousAt_fst.snd.prodMk continuousAt_snd).eventually
      (h.smooth_center hz).eventually_nhds] with q hq
    exact (continuousAt_const.prodMk continuousAt_id).eventually hq)
  filter_upwards [c, continuousAt_snd.eventually h.layers.eventually_nhds] with r hr hl z hz
  obtain ⟨k,ht,hs⟩ := shift_half hz
  exact ((continuousAt_id.add continuousAt_const).eventually (hr _ ht hs)).mono fun _ h =>
    h.shift (hl.mono fun _ hh => hh.per)

lemma low_center (hz : z ∈ Reps) :
    ∀ᶠ q : (ℝ × ℝ) × V 4 in 𝓝 ((0,0),z), |(v q.1.2).Ω q.2| ≤ q.1.1 →
      (v q.1.2).aux q.2 = 0 ∧ (q.2 ∈ Slab.slab → q.2 ∈ L) := by
  rcases eq_or_ne ((v 0).Ω z) 0 with he|he
  · filter_upwards [(continuousAt_fst.snd.prodMk continuousAt_snd).eventually
      (h.safe (h.guard hz he)), continuousAt_snd.eventually (h.zeros hz he).1]
      with q hq hg _ using ⟨hq.aux,hg⟩
  · have c : ContinuousAt (fun q : (ℝ × ℝ) × V 4 => |(v q.1.2).Ω q.2|) ((0,0),z) :=
      ((h.zero.reg z).cdo.continuousAt.abs).comp_of_eq
        (continuousAt_fst.snd.prodMk continuousAt_snd) rfl
    filter_upwards [continuousAt_fst.fst.eventually_lt c (abs_pos.mpr he)]
      with q hq hle using (hq.not_ge hle).elim

lemma low :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), ∀ z ∈ Slab.margin r.1, |(v r.2).Ω z| ≤ r.1 →
      (v r.2).aux z = 0 ∧ (z ∈ Slab.slab → ∃ k, z + latt4 k ∈ L) := by
  have c := uniform_reps (p := fun r z => |(v r.2).Ω z| ≤ r.1 →
      (v r.2).aux z = 0 ∧ (z ∈ Slab.slab → z ∈ L)) (fun _ hz => h.low_center hz)
  filter_upwards [c, continuousAt_snd.eventually h.layers] with r hr hl z hz ho
  obtain ⟨k,ht,hs⟩ := shift_half hz
  have hp : Per (v r.2) := hl.per
  obtain ⟨he,hg⟩ := hr _ ht hs (by rwa [hp.omega.add])
  exact ⟨by rwa [hp.aux.add] at he,
    fun hz => ⟨k,hg (by rwa [Slab.slab,mem_ofPred_eq,time_add_latt4])⟩⟩

lemma clear :
    ∀ᶠ ℓ in 𝓝 0, ∀ z ∈ L, (v ℓ).aux =ᶠ[𝓝 z] 0 :=
  h.compact.eventually_forall_of_forall_eventually fun _ hz =>
    (h.safe hz).eventually_nhds.mono fun _ hq =>
      ((continuousAt_const.prodMk continuousAt_id).eventually hq).mono fun _ => Law.aux

lemma step :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), ∀ z ∈ L, 0 < z 0 → ∀ g' : Met,
      dist (g' z) ((v r.2).g z) ≤ r.1 → PastStep g' L z := by
  obtain ⟨δ,hd,step⟩ := h.stable
  have a : ∀ᶠ ℓ in 𝓝 0, ∀ z ∈ L, dist ((v ℓ).g z) ((v 0).g z) ≤ δ/2 := by
    refine h.compact.eventually_forall_of_forall_eventually fun z _ => ?_
    have c := (h.zero.reg z).cdg.continuousAt.dist
      ((h.zero.fixed z).cdg.continuousAt.comp_of_eq continuousAt_snd rfl)
    exact c.eventually (ge_mem_nhds ((dist_self _).trans_lt (half_pos hd)))
  filter_upwards [continuousAt_snd.eventually a,
    continuousAt_fst.eventually (ge_mem_nhds (half_pos hd))]
    with r hr hle z hz ht g' hdist
  exact step g' z hz ht ((dist_triangle ..).trans
    ((add_le_add (hdist.trans hle) (hr z hz)).trans (add_halves δ).le))

end Pool

lemma Flowing.tune (h : Flowing (n+2) v L) :
    ∀ᶠ r : ℝ × ℝ in 𝓝 (0,0), Tuned n v L r.1 r.2 := by
  filter_upwards [continuousAt_snd.eventually h.layers.eventually_nhds,
    continuousAt_snd.eventually h.radiant, continuousAt_snd.eventually h.clear,
    h.smooth, h.low, h.step] with r hl hr hc hs hz ht
  exact ⟨hl, fun z => (hr z).of_le (by omega), h.compact, h.sub, hs _,
    fun g' h1 h2 => ht _ h1 h2 g', hc _, hz _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Closure
