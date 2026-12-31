module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Core.Shock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserCoreRellich
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWavePath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreRobustAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Fourier comparison and low-frequency bounds

A `Packet` is a wave in the actual medium, from a weak-null
finite-mode (internally) input. Express it as a forced solution in
the reference medium. The force is small in level zero, so weak-null
control persists. Then sign reduction gives a broadcast with a
microlocal propagation law, except for the work of that force.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

@[expose] public section
open SmoothBranching.Extensions

section
namespace Stab.Laser.Core
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Core
open _root_.Set _root_.Filter MeasureTheory Branching.WJ SmoothBranching.WJ SmoothBranching.Gauge Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ}
  {f : Hy (V 3 → E)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.ltor (h : GBound R (L2 tvol) f r)
    (p : Ev (TPer f)) (c : Ev (Continuous f)) :
    GBound R (torGauge (sob 0)) f r := by
  rw [sob_zero]
  apply h.map
  exact filter_all _ => fun _ hf => torBall_of_integral ¡p ¡c hf.1 hf.lintegral_sq

section

variable [FiniteDimensional ℝ E]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound.torL [GRel R B] (h : GBound R (torGauge (sob 0)) f r) :
    GBound R (L2 tvol) f r := by
  rw [sob_zero] at h
  obtain ⟨s,e,d⟩ := h
  refine ⟨frameCost E * s, ?_, GRel.pre (by ugrow []) d⟩
  filter_upwards [e] with _ a
  change TorBall 1 f s at a
  exact ⟨mul_nonneg (frameCost_nonneg _) a.nonneg,fun x => ‖f x‖ ^ 2,
    integrable_tvol (a.continuous.norm.pow _), .of_forall fun _ => le_rfl,a.l2⟩

theorem torOne [GRel R B] (c : Ev (ContDiff ℝ 1 f)) (p : Ev (TPer f)) :
    GBound R (torGauge (sob 1)) f r ↔
      GBound R (L2 tvol) f r ∧ ∀ i : Fin 3, GBound R (L2 tvol) (pd i f) r := by
  constructor
  · intro h
    refine ⟨.torL (h.map (.of_forall fun _ a => TorBall.wmono a (sob_mono zero_le_one))),fun i => ?_⟩
    exact .torL (by simpa only [sub_self] using h.tor_pd_down c i)
  · rintro ⟨h,d⟩
    rw [← zero_add (1:ℝ)]
    exact (h.ltor p (c.mono fun x => x.continuous)).tor_pd_up c fun i =>
      (d i).ltor (p.mono fun x => x.pd i)
        (c.mono fun x => (x.pd i (m := 0) (by decide)).continuous)

end

theorem energyComparison : EnergyComparison where
  equiv {E} _ _ _ _ {rln} _ {u a b t r} h := by
    simp only [j1_uncurry]
    unfold Ground.Phase.gauge
    rw [EvValid.prod_iff (.of_forall (torGauge_valid _)) (.of_forall (torGauge_valid _)),sub_self]
    change _ ↔ GBound _ _ (u t) _ ∧ GBound _ _ (u.dt t) _
    rw [torOne (h.mono fun ⟨c,_,_,ht⟩ => c.space ht) (h.mono fun ⟨_,p,_,ht⟩ => p _ ht)]
    have dx (i : Fin 3) : Ev (∀ y, (u.j1 t y).2 i.succ = pd i (u t) y) :=
      h.mono fun ⟨c,_,_,ht⟩ _ => c.grad ht _ _
    have dt : Ev ((fun y => (u.j1 t y).2 0) = u.dt t) :=
      h.mono fun ⟨c,_,_,ht⟩ => funext fun _ => c.grad ht _ _
    constructor
    · intro g
      have d (i : Fin 4) : GBound rln (L2 tvol) (fun y => (u.j1 t y).2 i) r :=
        g.lle (.of_forall fun _ => (norm_le_pi_norm _ i).trans (norm_snd_le _))
      refine ⟨⟨g.lle (.of_forall fun y => norm_fst_le (u.j1 t y)),
        fun i => (d i.succ).congr ((dx i).mono fun e => funext e)⟩,
        ((d 0).congr dt).ltor ?_ (h.mono fun ⟨c,_,_,ht⟩ => (c.dt.space ht).continuous)⟩
      filter_upwards [h,dt] with _ H e
      rw [← e]
      obtain ⟨c,p,l,ht⟩ := H
      exact ((TField.uncurry c p).partial' l (m := 0) (by decide) 0).per _ ht
    · rintro ⟨⟨g,d⟩,s⟩
      apply GBound.lprodMk
      · exact g
      apply GBound.lpi
      intro i
      cases i using Fin.cases with
      | zero => exact s.torL.congr (dt.mono Eq.symm)
      | succ i => exact (d i).congr ((dx i).mono fun e => (funext e).symm)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Core.energyComparison

theorem cellFTC : CellFTC := fun _ c p => p.integral_pd c

theorem WS0 {f : Hy (Ground E)} [GRel R B] {s : ℝ} {D : Set ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ D) → GBound R (torGauge (sob s)) (f t) r) :
    GBound R (Ground.WS s 0 D) f r :=
  let ⟨_,e,a,b⟩ := EvValid.uniform_const (.of_forall (torGauge_valid _)) (· ∈ D) f r h
  ⟨_,(filter_all _ => Ground.WS_zero_iff.mpr ⟨¡a,¡b⟩),e⟩

variable {T : ℝ} {P₀ : V 4 → LC I ℝ} {P : Hy (V 4 → LC I ℝ)}

theorem Calm.low (c : Calm T P₀ P) :
    Ground.curry P - Ground.curry P₀ ≺₀g[Ground.WS 0 0 (Icc 0 T)] 1 := by
  apply WS0
  intro t ht
  apply Ultra.GBound.ltor
  · exact (c.defect_L2 ht).lle (.of_forall fun _ =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _))
  · exact filter_all _ => ((¡c.actual').per t ¡ht).sub (c.limit.per t ¡ht)
  · exact filter_all _ => (((¡c.actual').nice.smooth.sub c.limit.nice.smooth).space ¡ht).continuous

theorem MildClose.calm (h : MildClose T P₀ P) (p : 0 < T) (l : Regular 1 T P₀)
    (a : Ev (Regular 100000 T P)) : Calm T P₀ P := by
  rcases h with ⟨_,s⟩|d
  · exact Calm.shock p l a s
  refine Calm.build p l a fun _ _ => .inl ⟨_,univ_mem,fun x _ hx => ?_⟩
  have ⟨m,g⟩ := d x hx
  refine ⟨?_,g,?_⟩
  · change ‖(P x - P₀ x).1‖ ≺ 1
    vgrow [m]
  · change ‖(P x - P₀ x).2‖ ≺ 1
    vgrow [m]

/-! ## The two equations of a packet -/

local notation "D" => Icc 0 T
local notation "Field" => I → ℂ
local notation "Y" => Arr (WaveIdx 3 I)
local notation "act" => WaveChoice.actual

/-- Change-of-medium source. -/
def leak (P₀ : V 4 → LC I ℝ) (u : Ground Field) : Ground Field :=
  Ground.curry (Core.residual P₀ u.uncurry)

structure Forecast (T : ℝ) (P₀ : V 4 → LC I ℝ) (P : Hy (V 4 → LC I ℝ)) : Prop where
  time : 1 ≤ T
  calm : Calm T P₀ P
  priced : Priced .base T P
  he : He.Regular T (medium P₀)

structure Packet (T : ℝ) (P₀ : V 4 → LC I ℝ) (P : Hy (V 4 → LC I ℝ))
    (u : Hy (Ground Field)) : Prop extends Forecast T P₀ P where
  finite : Ev (FinSupp (phasePath u 0))
  start : He.Bare (phasePath u 0)
  sol : Ev (TorSol (Icc 0 T) (medium P) 0 u)
  cd : Ev (u.Class 20 (Icc 0 T))

def Reliable (T : ℝ) (w : ℝ → WC 3 I) : Prop :=
  ∃ M : ℝ, WC.WaveReg (Icc 0 T) 99990 M w

theorem reliable [TorAPI] {w : Ground (LC I ℂ)} (p : 0 < T)
    (h : NiceLC 100000 D w) : Reliable T w := by
  have e : ((100000 : ℕ) : ℝ) - 10 = 99990 := by norm_num
  unfold Reliable
  exact e ▸ h.reg p (by decide)

namespace Reliable

variable {w : ℝ → WC 3 I}

theorem wp [WaveWPAPI] (h : Reliable T w) (s : ℝ) (l : 0 ≤ s) (r : s ≤ 4) :
    ∃ C, BiWP (wg (waveWt s)) 0 T (fun t => (w t).trueGen) C :=
  let ⟨M,a⟩ := h
  let ⟨_,_,b⟩ := true_biWP_uniform I ((by norm_num : -((99990:ℝ)/2) ≤ 0).trans l)
    (r.trans (by norm_num)) M (T-0)
  ⟨_,b le_rfl a⟩

theorem uwp [WaveWPAPI] (h : Reliable T w) (p : 0 < T) :
    UWP .base (waveQ 0) 0 T (trueL w) :=
  let ⟨_,g⟩ := h.wp 0 le_rfl (by norm_num)
  UWP.base_iff.mpr ⟨_,.of_forall (g.forward.wp p.le Subset.rfl)⟩

theorem high [WaveWPAPI] (h : Reliable T w) (p : 0 < T) {x : Y} {y : ℝ → Y}
    (s : TrajSol (waveQ 1) 0 T (trueL w) x 0 y) (f : FinSupp (y 0)) :
    FitsOn D (waveWt 4) y :=
  let ⟨_,l⟩ := h.wp 1 zero_le_one (by norm_num)
  let ⟨_,r⟩ := h.wp 4 (by norm_num) le_rfl
  wpg_fitsOn (l.upgrade_mem r (waveWt_mono (by norm_num)) s (left_mem_Icc.mpr p.le) (f.fits _)
    ⟨_,(wpg_valid ..).zero⟩).mem

theorem fits_gen [WaveGenAPI] (h : Reliable T w) {y : ℝ → Y} (f : FitsOn D (waveWt 4) y) :
    FitsOn D (waveWt 3) (trueL w y) := by
  rw [show (3:ℝ)=4-1 by norm_num]
  exact (h.choose_spec.gen_maps (by decide) (c := act)
    (WaveChoice.allows (s := 4) (by norm_num) (by norm_num))).ap f

theorem fits_source [WaveGenAPI] (h : Reliable T w) {v : ℝ → WC 3 I} (g : Reliable T v)
    (p : 0 < T) {x : Y} {y F : ℝ → Y} (f : FitsOn D (waveWt 4) y)
    (a : TrajSol (waveQ 1) 0 T (trueL w) x 0 y) (b : TrajSol (waveQ 1) 0 T (trueL v) x F y) :
    FitsOn D (waveWt 3) F := by
  obtain ⟨C,m⟩ := (h.fits_gen f).sub (g.fits_gen f)
  refine ⟨C,fun t ht => ?_⟩
  have e : trueL w y t = trueL v y t + F t := by
    rw [← add_zero (trueL w y)]
    exact funext fun i => (uniqueDiffOn_Icc p t ht).eq_deriv _ (a.deriv i t ht) (b.deriv i t ht)
  simpa only [Pi.sub_apply,e,add_sub_cancel_left] using m t ht

theorem facts [BasicTorAPI] (h : Reliable T w) (p : 0 < T) {F u : Ground Field}
    (a : TorSol D w F u) : TorFacts 0 T w F u :=
  a.facts p h.choose_spec

end Reliable

namespace Forecast

variable (h : Forecast T P₀ P)
include h

theorem pos : 0 < T := h.calm.positive

theorem nice : Ev (NiceLC 100000 D (medium P)) :=
  h.calm.actual.mono fun a => a.nice.complex

theorem ref_nice : NiceLC 100000 D (medium P₀) :=
  let ⟨_,d,e⟩ := h.he
  ⟨fun _ ht x => (e.cd (d ht) x).of_le (by decide), h.calm.limit.nice.complex.per,
    h.calm.limit.nice.complex.good⟩

theorem wp : UWP .base (waveQ 1) 0 T (trueL (medium P)) :=
  UWPOn.wp h.priced (.of_forall h.pos.le) (.of_forall id)

theorem packet [TorAPI] [PhaseAPI] (x : Hy Y) (f : Ev (FinSupp x)) (b : He.Bare x) :
    ∃ u : Hy (Ground Field), Packet T P₀ P u ∧ Ev (x = phasePath u 0) := by
  obtain ⟨u,sol⟩ := ev_exists.mp (filter_all _ =>
    TorAPI.solve ¡h.nice h.pos (by decide) (left_mem_Icc.mpr h.pos.le)
      (mem_synthPhase ((¡f).fits _) ((¡f).fits _)) .zero (fun _ _ => TPer.zero))
  simp only [ev_and] at sol
  obtain ⟨a,i,_,c⟩ := sol
  have e : Ev (x = phasePath u 0) := filter_all _ =>
    (PhaseAPI.analyze_synth ((¡f).fits _)).symm.trans (congrArg analyzePhase (¡i).symm)
  exact ⟨u,⟨h,(filter_all _ => by rw [← ¡e]; exact ¡f), ⟨b.bound.congr e,b.tiny.congr e⟩,a,
    c.mono fun d => d.of_le (by decide)⟩,e⟩

variable [TorAPI]

theorem actual : Ev (Reliable T (medium P)) :=
  h.nice.mono (reliable h.pos)

theorem ref : Reliable T (medium P₀) :=
  reliable h.pos h.ref_nice

end Forecast

variable {u : Hy (Ground (I → ℂ))} {t : Hy ℝ}
local notation "src" => leak P₀ u
local notation "path" => phasePath u

namespace Packet

variable (h : Packet T P₀ P u)
include h

theorem ref_sol : Ev (TorSol D (medium P₀) src u) := by
  filter_upwards [h.sol] with _ s
  refine ⟨s.smooth,s.per,fun t _ x => ?_⟩
  simp only [leak,Ground.curry_apply,Core.residual,wc,j2_uncurry,tx_zero,sp_tx]
  rfl

theorem field : Ev (TField 20 0 T u.uncurry) :=
  filter_all _ => TField.uncurry ¡h.cd (¡h.sol).per

theorem wave : Ev (∀ x ∈ slab T, Core.residual P u.uncurry x = 0) :=
  h.sol.mono fun a _ g => wc_tor (P := complexL I ∘ P) a g

theorem residual_field : Ev (TField 1 0 T (Core.residual P₀ u.uncurry)) := by
  have w : TField 1 0 T (complexL I ∘ P₀) :=
    TField.comp ⟨h.calm.limit.cd,h.calm.limit.per⟩ _
  filter_upwards [h.field] with _ f
  exact ⟨fun x hx => wc_cd (w.cd x hx) (f.cd x hx) (by decide),fun t ht =>
    (w.per t ht).map₂ ((f.jet2 h.pos (m := 1) (by decide)).per t ht) LC.resid⟩

variable [TorAPI] [BasicTorAPI]

theorem facts : Ev (TorFacts 0 T (medium P) 0 u) :=
  filter_all _ => (¡h.actual).facts h.pos ¡h.sol

theorem ref_facts : Ev (TorFacts 0 T (medium P₀) src u) :=
  h.ref_sol.mono (h.ref.facts h.pos)

theorem traj : Ev (TrajSol (waveQ 1) 0 T (trueL (medium P)) (path 0) 0 path) :=
  h.facts.mono fun a => by simpa only [forcePath_zero] using! a.traj

theorem model : Ev (TrajSol (waveQ 1) 0 T (trueL (medium P₀)) (path 0) (forcePath src) path) :=
  h.ref_facts.mono fun a => a.traj

theorem endpoint : Ev (onePeriod T P (path 0) = path T) :=
  filter_all _ => (¡h.wp.ev).choose_spec.flow_eq ¡h.traj

theorem bound (g : Ev (t ∈ D)) : OBall .base (waveWt 1) (path t) 1 :=
  wpg_gbound_eval (h.wp.bound_zero h.traj h.start.bound) g

theorem slices [PhaseAPI] : Slices 0 T u.uncurry 1 := by
  intro t g
  let := energyComparison
  exact (EnergyComparison.equiv (filter_all _ => ⟨(¡h.sol).class1,(¡h.sol).per,h.pos,¡g⟩)).mpr
    ((h.bound g).of_analyzePhase (filter_all _ => (¡h.facts).pair _ ¡g))

theorem test [PhaseAPI] :
    Work.Trial T P₀ P u.uncurry (Core.residual P₀ u.uncurry) :=
  h.calm.trial (h.field.mono fun a => a.of_le (by decide)) h.wave h.slices

theorem source_cont : Ev (ContinuousOn (forcePath src) D) :=
  h.ref_facts.mono fun a => (wpg_mem_iff.mp a.force).2

variable [WaveWPAPI]

theorem high : Ev (FitsOn D (waveWt 4) path) :=
  filter_all _ => (¡h.actual).high h.pos ¡h.traj ¡h.finite

theorem fits [WaveGenAPI] : Ev (FitsOn D (waveWt 3) (forcePath src)) :=
  filter_all _ => (¡h.actual).fits_source h.ref h.pos ¡h.high ¡h.traj ¡h.model

end Packet

/-! ## Parseval and duality -/

def bi {F G : Type} [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : E → F → G)
    (a : ∀ x y z, b (x+y) z = b x z + b y z)
    (d : ∀ (c : ℝ) x y, b (c • x) y = c • b x y)
    (v : ∀ x y z, b x (y+z) = b x y + b x z)
    (w : ∀ (c : ℝ) x y, b x (c • y) = c • b x y) :
    E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ b a d v w)

def matProd : Matrix I I ℂ →L[ℝ] Field →L[ℝ] Field :=
  bi Matrix.mulVec Matrix.add_mulVec (fun _ _ _ => Matrix.smul_mulVec ..) Matrix.mulVec_add
    (fun _ _ _ => Matrix.mulVec_smul ..)

def dotForm : Work.Form Field :=
  bi (fun u v => (star u ⬝ᵥ v).re)
        (by simp [add_dotProduct])
        (by intro a u v; rw [star_smul,star_trivial,smul_dotProduct]; simp)
        (by simp [dotProduct_add])
        (by intro a u v; rw [dotProduct_smul]; simp)

theorem dotForm_symm (u v : Field) : dotForm u v = dotForm v u := by
  change (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum, Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dotTest : Work.Test T (fun _ => dotForm (I := I)) :=
  ⟨⟨fun _ _ => contDiffAt_const,fun _ _ _ _ => rfl⟩,fun _ _ => dotForm_symm⟩

theorem parseval {f g : V 3 → Field} (h : Continuous f) (k : Continuous g) :
    (pair (vanalyze f) (vanalyze g)).re = ∫ x, dotForm (f x) (g x) ∂tvol := by
  rw [pair_vanalyze (memLp_tvol h _) (memLp_tvol k _)]
  exact (integral_re (integrable_tvol (h.star.dotProduct k))).symm

def readForm : Matrix I I ℂ →L[ℝ] Work.Form Field :=
  ((ContinuousLinearMap.compL ℝ Field Field ℝ).comp dotForm).flip.comp matProd

theorem readTest {B : V 4 → Matrix I I ℂ} (h : TField 1 0 T B)
    (m : ∀ x ∈ slab T, (B x)ᴴ = B x) :
    Work.Test T (readForm ∘ B) := by
  refine ⟨h.comp _,fun x hx u v => ?_⟩
  change dotForm u (B x *ᵥ v) = dotForm v (B x *ᵥ u)
  rw [dotForm_symm]
  change (star (B x *ᵥ v) ⬝ᵥ u).re = (star v ⬝ᵥ (B x *ᵥ u)).re
  rw [Matrix.star_mulVec,m x hx, ← Matrix.dotProduct_mulVec]

theorem real_dual {J : Type} [GRel R B] {x : Hy (Arr J)} {w : Wt J}
    (h : ∀ y : Hy (Arr J), Ev (FinSupp y) → Ev (Ball w⁻¹ y 1) → R (pair x y).re r) :
    RBall R w x r := by
  obtain ⟨c,hc,_,g⟩ := Testable.uniformOn_const
    (fun y => FinSupp y ∧ Ball w⁻¹ y 1) (fun y => (pair x y).re) r
    fun y a => h y a.left a.right
  exact ⟨c,g.mono (fun g => Ball.of_dual_re fun y a b => by
    rw [← conj_pair,Complex.conj_re]
    exact (le_abs_self _).trans (g y ⟨a,b⟩)), hc⟩

theorem oneSlice {y : Hy (FSeq 3 I)} (a : Ev (FinSupp y)) (b : Ev (Ball (vsob 1) y 1)) :
    OneSlice (vsynth y) := by
  have c : Ev (ContDiff ℝ 1 (vsynth y)) :=
    a.mono fun h => (h.fits (vsob 4)).contDiff_vsynth (k := 1) (by norm_num)
  have p : Ev (TPer (vsynth y)) := .of_forall (tper_vsynth _)
  have d : vsynth y ≲g[torGauge (sob 1)] 1 :=
    RBall.tor_vanalyze (RBall.congr (.of_ball b)
      (a.mono fun h => (vanalyze_vsynth' h.summable).symm)) p (c.mono fun h => h.continuous)
  have e := (torOne c p).mp d
  exact ⟨c,p,e.1,GBound.lpi e.2⟩

namespace Packet

variable [TorAPI] [BasicTorAPI] [PhaseAPI] (h : Packet T P₀ P u)
include h

theorem neg (g : Ev (t ∈ D)) :
    RBall Budget.base.Little (vsob (-1)) (vanalyze (src t)) 1 := by
  apply real_dual
  intro y a b
  rw [vsob_neg,inv_inv] at b
  have w := h.test.dual cellFTC g (oneSlice a b) dotTest
  have e : Ev ((pair (vanalyze (src t)) y).re = ∫ x, dotForm (src t x) (vsynth y x) ∂tvol) := by
    filter_upwards [a,h.residual_field,g] with _ f d gt
    exact (congrArg (fun z => (pair (vanalyze (src t)) z).re) (vanalyze_vsynth' f.summable).symm).trans
      (parseval (d.slice_cd gt).continuous (continuous_vsynth f.summable))
  change (∫ x, dotForm (src t x) (vsynth y x) ∂tvol) ≺ 1 at w
  ugrow [e,w]

theorem tiny (g : Ev (t ∈ D)) : RBall Budget.base.Little (waveWt 0) (forcePath src t) 1 :=
  let ⟨_,a,b⟩ := h.neg g
  ⟨_,a.mono (fun z => Ball.wave_binj_true (by rw [zero_sub]; exact z)), b⟩

theorem bare [WaveWPAPI] (g : Ev (t ∈ D)) : He.Bare (path t) :=
  ⟨h.bound g,wpg_gbound_eval ((h.ref.uwp h.pos).bound (by ugrow [])
    (h.model.mono fun a => a.wmono (waveWt_mono zero_le_one)) h.start.tiny
    (wpg_gbound_iff.mpr ⟨h.source_cont,fun _ => h.tiny⟩)) g⟩

end Packet

/-! ## Broadcasting into signs

The reference coefficients have high regularity, so we can replace their
true generator by a para-generator at small cost on weak-null profiles.
-/

def encoded (F : ℝ → SignFrame 3 I) (y : ℝ → Y) : ℝ → Y :=
  fun t => (F t).D (y t)

def Good (T : ℝ) (P₀ : V 4 → LC I ℝ) [DecidableEq I]
    (F : Hy (ℝ → SignFrame 3 I)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → GoodFrame .base 1 (medium P₀ t) (F t)

structure Broadcast [DecidableEq I] (T : ℝ) (P₀ : V 4 → LC I ℝ)
    (u : Hy (Ground Field)) (F : Hy (ℝ → SignFrame 3 I))
    (G : Hy (ℝ → Op (WaveIdx 3 I) (WaveIdx 3 I))) (f : Hy (ℝ → Y)) : Prop where
  good : Good T P₀ F
  trial : He.TrialSign T (medium P₀) G f (encoded F (phasePath u))
  err (t : Hy ℝ) (g : Ev (t ∈ Icc 0 T)) :
    RBall Budget.base.Little (vsob 0) (f t - encoded F (forcePath (leak P₀ u)) t) 1

namespace Studio

def stencil [ParaAPI] : ParaCfg 3 :=
  ⟨(Stencil.exists_narrow 3 zero_lt_one).choose,0,true⟩

def wave [ParaAPI] : WaveChoice 3 :=
  .para stencil stencil

def frame [SignChoice] (w : ℝ → WC 3 I) (t : ℝ) :=
  jetWaveFrame 3 1 (timeJet w t)

local notation "refm" => medium P₀
local notation "frm" => frame refm

section
variable (a : He.Regular T (medium P₀)) [SignStaticAPI]
include a

theorem jet : WaveJetOn .base 3 D (timeJet refm) :=
  let ⟨_,s,r⟩ := a
  (r.limited isCompact_Icc s .base).waveJetOn (.of_forall r) (.of_forall (fun h => s h))
    (.of_forall isPreconnected_Icc) 3 (by decide)

variable [SignChoice] [SignAPI]

theorem onAir : FrameOn .base 1 D frm :=
  (jet a).frameOn 1

variable [DecidableEq I]

theorem channel (g : Ev (t ∈ D)) :
    WaveModel .base 3 1 (refm t) (Ground.dt refm t) (frm t) :=
  ((jet a).ok g).model 1

theorem good : Good T P₀ frm := fun _ g => (channel a g).toGoodFrame

theorem signed [ParaAPI] [QuantBaseAPI] (g : Ev (t ∈ D)) :
    Signed .base 3 (refm t) ((refm t).rate (Ground.dt refm t) 1)
      ((frm t).signed (wave.gen (refm t))) :=
  (channel a g).paraGen (.standard stencil _) (.standard stencil _)
end

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.RBd.preserves_one {J K : Type} {w : Wt J} {z : Wt K}
    {L : Hy (Op J K)} {x : Hy (Arr J)}
    (h : OBd .base w z L 1) (a : RBall Budget.base.Little w x 1) :
    RBall Budget.base.Little z (L x) 1 := by simpa only [one_mul] using h.ap_right a

omit [Fintype I] in
theorem weak [QuantTestAPI] {F : Hy (SignFrame 3 I)} (z : FrameSize .base 1 F)
    {x : Hy Y} (a : He.Bare x) :
    WeakSeq .base 0 (F.D x) :=
  QuantTestAPI.weakSeq_of_lower ((z.d_le 1 0).ap_one a.bound)
    ((z.d_le 0 (-1)).preserves_one a.tiny)

variable [ParaAPI]

def extra (P₀ : V 4 → LC I ℝ) (u : Ground Field) : ℝ → Y :=
  forcePath (leak P₀ u) +
    (trueL (medium P₀) (phasePath u) - (fun t => wave.gen (medium P₀ t) (phasePath u t)))

section
variable {w : ℝ → WC 3 I} (z : Reliable T w) [WaveGenAPI]
include z

theorem cheap (g : Ev (t ∈ D)) :
    OBd .base (waveWt 0) (waveWt 1) ((w t).trueGen - wave.gen (w t)) 1 := by
  obtain ⟨M,b⟩ := z
  obtain ⟨_,_,e⟩ := WaveGenAPI.compare (by decide) I wave.stencils
    (r := 99990) (s := 1) (by norm_num) (WaveChoice.allows (by norm_num) (by norm_num)).guard
  rw [sub_self] at e
  exact ⟨_,g.mono (fun g => e rfl rfl (b.tor _ g)),by ugrow []⟩

omit [ParaAPI] in
theorem gen (c : WaveChoice 3) {x : ℝ → Y} (a : (wpg D (waveWt 4)).mem x) :
    (wpg D (waveWt 3)).mem (fun t => c.gen (w t) (x t)) := by
  obtain ⟨_,e⟩ := z
  have l : c.Allows 99990 4 := WaveChoice.allows (by norm_num) (by norm_num)
  rw [show (3:ℝ) = 4-1 by norm_num]
  exact ((e.gen_maps (by decide) l).ap (wpg_fitsOn a)).wpg_mem (e.gen_path_cont (by decide) l a)
end

local notation "more" => extra P₀ u

variable [TorAPI] [BasicTorAPI] (h : Packet T P₀ P u)
include h

theorem deriv : Ev (PathDerivOn D path (fun t => wave.gen (refm t) (path t) + more t)) := by
  have e (u : Ground Field) :
      (fun t => wave.gen (refm t) (phasePath u t) + extra P₀ u t) =
        trueL refm (phasePath u) + forcePath (leak P₀ u) :=
    funext fun _ => by simp only [extra,Pi.add_apply,Pi.sub_apply]; abel
  simp only [e]
  exact h.model.mono fun a => a.deriv

variable [WaveWPAPI] [WaveGenAPI]

theorem mem : Ev ((wpg D (waveWt 3)).mem more) := by
  filter_upwards [h.high,deriv h,h.fits,h.source_cont] with _ hi d f c
  have m := hi.wpg_mem d.continuousOn
  exact (wpg_valid ..).add_mem (f.wpg_mem c)
    ((wpg_valid ..).sub_mem (gen h.ref act m) (gen h.ref wave m))

variable [PhaseAPI] [SignStaticAPI] [SignChoice] [SignAPI]

theorem err (g : Ev (t ∈ D)) :
    RBall Budget.base.Little (vsob 0)
      (encoded frm more t - encoded frm (forcePath src) t) 1 := by
  simp only [encoded, ← map_sub,extra,Pi.add_apply,Pi.sub_apply,add_sub_cancel_left]
  exact (((onAir h.he).size g).d_le 1 0).preserves_one
    ((cheap h.ref g).preserves_one (h.bare g).tiny)

theorem broadcast [DecidableEq I] [QuantTestAPI] [QuantBaseAPI] :
    ∃ G f, Broadcast T P₀ u frm G f := by
  have z := onAir h.he
  have j := z.encode_mem (mem h) 2
  exact ⟨fun t => (frm t).signed (wave.gen (refm t)),encoded frm more,
    good h.he,
    ⟨fun g => (signed h.he g).multi (by decide),z.encode_fits h.high 2,j.mono wpg_fitsOn,
      j.mono (fun a => (wpg_mem_iff.mp a).2),
      z.encode_eqn (fun _ g => (signed h.he g).principal.ord) h.high ((mem h).mono wpg_fitsOn)
        (deriv h),
      fun g => weak (z.size g) (h.bare g)⟩,
    fun _ => err h⟩
end Studio

variable [DecidableEq I]

def Reception (T : ℝ) (P₀ : V 4 → LC I ℝ) (P : Hy (V 4 → LC I ℝ)) : Prop :=
  ∀ (u : Hy (Ground Field)) (F : Hy (ℝ → SignFrame 3 I)) G f, Packet T P₀ P u → Broadcast T P₀ u F G f →
    He.Sends T (medium P₀) (encoded F (phasePath u) 0) (encoded F (phasePath u) T)

variable [PhaseAPI] [TorAPI] [BasicTorAPI] [WaveWPAPI] [WaveGenAPI]
  [ParaAPI] [QuantTestAPI] [QuantBaseAPI] [SignStaticAPI] [choice : SignChoice] [sg : SignAPI]

include sg in
theorem Forecast.near (a : Forecast T P₀ P) (r : Reception T P₀ P) :
    He.NearWave T (medium P₀) (onePeriod T P) := by
  let L := Studio.frame (medium P₀)
  have t : Ev (T ∈ D) := .of_forall (right_mem_Icc.mpr a.pos.le)
  refine ⟨a.wp.flow_bd,L 0,L T, Studio.good a.he _ (.of_forall (left_mem_Icc.mpr a.pos.le)),
    Studio.good a.he _ t, fun x e b => ?_⟩
  obtain ⟨u,h,i⟩ := a.packet x e b
  have j : Ev (phasePath u T = onePeriod T P x) :=
    filter_all _ => by rw [¡i,¡h.endpoint]
  refine ⟨⟨(h.bare t).bound.congr j,(h.bare t).tiny.congr j⟩,fun H m => ?_⟩
  obtain ⟨_,_,bc⟩ := Studio.broadcast h
  have d := r _ _ _ _ h bc H m
  have k {A B : Hy ℝ} (h : A ≺ 1) (e : Ev (A=B)) : B ≺ 1 := by ugrow [h,e]
  exact k d (filter_all _ => by beta_reduce; rw [← ¡j,¡i]; rfl)

end Stab.Laser.Core
end

/-! ## Action of bounded Fourier multipliers in spacetime

For joint C² regularity we write the multiplier on smooth fields as
a convolution against the result of applying a differential operator.
-/

namespace Stab.Laser.Core
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Core

open _root_.Set _root_.Filter MeasureTheory Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

local notation "X" => V 4
local notation "Y" => V 3

variable {T : ℝ} {f : V 4 → ℂ} {t : ℝ} {n : ℕ∞ω}

section
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem TField.sub {g h : X → E} (a : TField n 0 T g) (b : TField n 0 T h) :
    TField n 0 T (g-h) :=
  ⟨fun x hx => (a.cd x hx).sub (b.cd x hx), fun t ht => (a.per t ht).sub (b.per t ht)⟩

theorem TField.sum {g : I → X → E} [Fintype I] (a : ∀ i, TField n 0 T (g i)) :
    TField n 0 T (∑ i, g i) :=
  ⟨fun x hx => by
    rw [show ∑ i, g i = fun x => ∑ i, g i x by ext; simp]
    exact ContDiffAt.sum (fun i _ => (a i).cd x hx), fun t ht y k => by
    simp only [slice,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (a i).per t ht y k⟩

theorem TField.pi {g : X → I → E} [Fintype I] (a : ∀ i, TField n 0 T (g · i)) :
    TField n 0 T g :=
  ⟨fun x hx => contDiffAt_pi.mpr fun i => (a i).cd x hx,
    fun t ht y k => funext fun i => (a i).per t ht y k⟩
end

def mode (t : ℝ) (k : Λ 3) : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun f := analyze (slice f t) k
  map_add' f g := congrFun (map_add analyze (slice f t) (slice g t)) k
  map_smul' c f := congrFun (map_smul analyze c (slice f t)) k

theorem TField.spatial (h : TField 1 0 T f) (g : t ∈ Icc 0 T) (k : Λ 3) (i : Fin 3) :
    mode t k (pd i.succ f) = Complex.I * freq k i * mode t k f := by
  have e : pd i (slice f t) = slice (pd i.succ f) t :=
    funext fun y => pd_tx_right ((h.cd _ (by simpa)).differentiableAt (by decide)) i
  exact (congrArg (fun u => analyze u k) e.symm).trans
    (congrFun (analyze_pd (h.per t g) (h.slice_cd g) i) _)

theorem TField.temporal (h : TField 1 0 T f) (p : 0 < T) (g : t ∈ Icc 0 T) (k : Λ 3) :
    HasDerivWithinAt (fun s => mode s k f) (mode t k (pd 0 f)) (Icc 0 T) t := by
  let F s y := osc (-k) y * f (tx s y)
  have hd (y : Y) : ContDiffAt ℝ 1 (fun p : ℝ × Y => F p.1 p.2) (t,y) :=
    ((contDiff_osc _).comp contDiff_snd).contDiffAt.mul
      ((h.cd _ (by simpa)).comp (t,y) (contDiff_fst.tx contDiff_snd).contDiffAt)
  have e (s) (gs : s ∈ Icc 0 T) : mode s k f = ∫ y, F s y ∂tvol :=
    analyze_eq (integrable_tvol (h.slice_cd gs).continuous) k
  have m := (h.partial' p (m := 0) (by decide) 0).slice_cd g
  have v : mode t k (pd 0 f) = ∫ y, deriv (F · y) t ∂tvol :=
    (analyze_eq (integrable_tvol m.continuous) k).trans
      (integral_congr_ae (.of_forall fun y => ((hasDerivAt_tx_left
        ((h.cd _ (by simpa)).differentiableAt (by decide))).const_mul _).deriv.symm))
  rw [v]
  exact (hasDerivAt_setIntegral_compact (f := F) (K := Icc 0 1) (μ := volume) isCompact_Icc
    (fun y _ => hd y)).hasDerivWithinAt.congr e (e _ g)

namespace Multiplier

def boost (f : X → ℂ) := f - ∑ i : Fin 3, pd i.succ (pd i.succ f)

theorem boosted (h : TField (n+2) 0 T f) (p : 0 < T) :
    TField n 0 T (boost f) :=
  (h.of_le le_self_add).sub (TField.sum fun i =>
    (h.partial' p (m := n+1) (by rw [add_assoc]; exact le_rfl) i.succ).partial' p le_rfl _)

theorem boost_eq (h : TField 2 0 T f) (p : 0 < T) (g : t ∈ Icc 0 T) (k : Λ 3) :
    mode t k (boost f) = (sob 2 k : ℂ) * mode t k f := by
  have a (i : Fin 3) : mode t k (pd i.succ (pd i.succ f)) =
      -((freq k i : ℂ) ^ 2 * mode t k f) := by
    rw [(h.partial' p (by decide) _).spatial g, (h.of_le (by decide)).spatial g]
    linear_combination (freq k i : ℂ) ^ 2 * mode t k f * Complex.I_sq
  rw [boost, map_sub,map_sum,sob_apply,Real.rpow_two,brk_sq]
  push_cast
  simp only [a, Finset.sum_neg_distrib, ← Finset.sum_mul,sub_neg_eq_add,add_mul,one_mul]

def con (c : Y → ℂ) (f : X → ℂ) (x : X) :=
  ∫ y, c y * f (tx (x 0) (sp x + -y)) ∂tvol

theorem con_sp (c : Y → ℂ) (f : X → ℂ) (t : ℝ) (z : Y) :
    slice (con c f) t z = ∫ y, c y * slice f t (z + -y) ∂tvol := by
  simp only [con,slice,tx_zero,sp_tx]

variable {c : V 3 → ℂ}

theorem con_field (h : TField 2 0 T f) (d : ContDiff ℝ 2 c) :
    TField 2 0 T (con c f) := by
  refine ⟨fun x hx => ?_,fun t g z k => ?_⟩
  · apply contDiffAt_setIntegral_compact isCompact_Icc _ (by decide)
    intro y _
    have cd : ContDiff ℝ 2 (fun p : X × Y => tx (p.1 0) (sp p.1 + -p.2)) :=
      ContDiff.tx (by fun_prop) ((((spCLM _).contDiff).comp contDiff_fst).add contDiff_snd.neg)
    exact (d.comp contDiff_snd).contDiffAt.mul ((h.cd _ (by simpa)).comp _ cd.contDiffAt)
  · rw [con_sp,con_sp]
    exact integral_congr_ae (.of_forall fun y => by beta_reduce; rw [add_right_comm,h.per t g])

theorem con_mode (h : TField 2 0 T f) (d : Continuous c) (g : t ∈ Icc 0 T) (k : Λ 3) :
    mode t k (con c f) = analyze c k * mode t k f := by
  have p := h.per t g
  have e := (h.slice_cd g).continuous
  let v (y : Y) := c y • fun z => slice f t (z + -y)
  have a : DomFields tvol v := by
    obtain ⟨M,b⟩ := p.exists_bound e
    exact ⟨fun _ => (d.mul (e.comp' (continuous_const.add continuous_id.neg))).aestronglyMeasurable,
      .of_forall fun _ => continuous_const.mul (e.comp' (continuous_id.add continuous_const)),
      _,integrable_tvol (d.norm.mul continuous_const),.of_forall fun y z =>
        (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))⟩
  change analyze _ _ = _ * analyze _ _
  rw [funext (con_sp c f t),analyze_eq (integrable_tvol d), ← integral_mul_const]
  apply (a.analyze_integral k).trans
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  rw [show v y = c y • _ from rfl,map_smul,Pi.smul_apply,p.analyze_comp_add (integrable_tvol e),
    osc_at_neg,smul_eq_mul, ← mul_assoc,mul_comm (c y)]

def kernel (m : Arr (Λ 3)) (k : Λ 3) :=
  (sob (-6) k : ℂ) * m k

def out (m : Arr (Λ 3)) (f : X → ℂ) :=
  con (synth (kernel m)) (boost (boost (boost f)))

def UnitBound (m : Arr (Λ 3)) := ∀ k, ‖m k‖ ≤ 1

variable {m : Arr (Λ 3)}

theorem sob_pair (k : Λ 3) (a b : ℝ) : sob a k * sob b k = sob (a+b) k := by
  rw [sob_add]; rfl

theorem kernel_fit (h : UnitBound m) : Fits (sob 4) (kernel m) := by
  rw [fits_iff]
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (summable_sob (s := -4) (by norm_num))
  intro k
  rw [kernel,norm_mul,Complex.norm_of_nonneg ((sob _).pos k).le, ← mul_assoc,sob_pair]
  have e := (sob (4 + -6)).pos k
  calc
    _ ≤ (sob (4 + -6) k * 1) ^ 2 := by gcongr; exact h k
    _ = _ := by rw [mul_one,sq,sob_pair]; norm_num

structure Action (T : ℝ) (m : Arr (Λ 3)) (f g : X → ℂ) : Prop where
  input : TField 2 0 T f
  output : TField 2 0 T g
  mul {t : ℝ} (ht : t ∈ Icc 0 T) (k : Λ 3) : mode t k g = m k * mode t k f

theorem action (d : UnitBound m) (h : TField 8 0 T f) (p : 0 < T) :
    Action T m f (out m f) := by
  have a := boosted (n := 6) h p
  have b := boosted (n := 4) a p
  have c := boosted (n := 2) b p
  have e := kernel_fit d
  have z := e.contDiff_synth (k := 2) (by norm_num)
  refine ⟨h.of_le (by decide),con_field c z,fun ht k => ?_⟩
  have w : (sob (-6) k : ℂ) * sob 2 k * sob 2 k * sob 2 k = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,Complex.ofReal_eq_one]
    rw [sob_pair,sob_pair,sob_pair,show (-6:ℝ)+2+2+2=0 by norm_num,sob_zero]; rfl
  rw [out,con_mode c z.continuous ht,analyze_synth (e.summable_sob (by norm_num)),kernel,
    boost_eq (b.of_le (by decide)) p ht,boost_eq (a.of_le (by decide)) p ht,
    boost_eq (h.of_le (by decide)) p ht]
  rw [mul_comm _ (m k),mul_assoc]
  rw [← mul_assoc (sob (-6) k : ℂ),← mul_assoc (_ * _),← mul_assoc (_ * _ * _),w,one_mul]

theorem Action.grad {g : X → ℂ} (a : Action T m f g) (p : 0 < T)
    (ht : t ∈ Icc 0 T) (k : Λ 3) (i : Fin 4) :
    mode t k (pd i g) = m k * mode t k (pd i f) := by
  have x := a.input.of_le (m := 1) (by decide)
  have y := a.output.of_le (m := 1) (by decide)
  cases i using Fin.cases with
  | zero =>
    exact (uniqueDiffOn_Icc p t ht).eq_deriv _ (y.temporal p ht k)
      (((x.temporal p ht k).const_mul (m k)).congr (fun _ hs => a.mul hs k) (a.mul ht k))
  | succ i =>
    rw [x.spatial ht,y.spatial ht,a.mul ht,mul_left_comm]

end Multiplier
end Stab.Laser.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
