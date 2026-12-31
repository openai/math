module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Radar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Taper
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserPhaseFoundation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Core

open scoped Names

open_stabilization_methods

/-!
# Proofs of the propagation estimates for shocks

A local parametrix (approximate solutions for compact tests on a
cylinder) implies an a priori estimate on smaller domains. The weight
is as in the parametrix and has polynomial size both ways; the
shrinking-domain energy method initially only supplies a *finite*
ratio in these norms.
-/

set_option autoImplicit false
noncomputable section
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
section
namespace Box
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Core SmoothBranching.Stab.Laser.Core.Box

open Set Filter MeasureTheory Branching.WJ SmoothBranching.WJ SmoothBranching.Gauge SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "X4" => V 4

variable {I : Type} [Fintype I]
local notation "U" => I → ℝ

structure Setup (B : Core.Box) (Q : X4 → LC I ℝ) (w : X4 → ℝ) : Prop extends Proper B Q where
  weight : ∀ x ∈ B.K, ContinuousAt w x ∧ w x ≠ 0

section

def cost (B : Core.Box) (u : X4 → U) := (L2 (volume.restrict B.D)).norm u

variable {B : Core.Box} {Q : V 4 → LC I ℝ} {w : V 4 → ℝ} {u v : V 4 → I → ℝ}
local notation "g" => L2 (volume.restrict B.D)

theorem Valid.closure (h : B.Valid) : closure B.interior = B.K := by
  unfold Box.interior K
  rw [closure_txProd, closure_Ioo h.lt.ne, closure_ball _ h.pos.ne']

theorem Test.smul (t : B.Test u) (c : ℝ) : B.Test (c • u) :=
  ⟨fun x hx => (t.cd x hx).const_smul c, fun x hx he => by rw [j1_const_smul,t.init x hx he,smul_zero]⟩

theorem Test.sub (t : B.Test u) (s : B.Test v) : B.Test (u-v) :=
  ⟨fun x hx => (t.cd x hx).sub (s.cd x hx), fun x hx he => by
    rw [j1_sub ((t.cd x hx).differentiableAt (by decide)) ((s.cd x hx).differentiableAt (by decide)),
      t.init x hx he, s.init x hx he, sub_self]⟩

theorem finite_cost (c : ContinuousOn u B.K) : (g).mem u :=
  let ⟨_,a⟩ := Phase.compact_mem (μ := volume) compact c
  ⟨_,a.lsubset small⟩

theorem Test.mem (t : B.Test u) : (g).mem u :=
  finite_cost (fun x hx => (t.cd x hx).continuousAt.continuousWithinAt)

theorem Test.bill (t : B.Test u) (s : B.Test v) :
    B.cost u ≤ B.cost (u-v) + B.cost v := by
  simpa only [sub_add_cancel] using! L_valid.norm_add_le (t.sub s).mem s.mem

namespace Setup

variable (h : Setup B Q w)
include h

theorem cont : ContinuousOn w B.K :=
  fun x hx => (h.weight x hx).1.continuousWithinAt

theorem continuous_wc (t : B.Test u) : ContinuousOn (wc Q u) B.K :=
  fun x hx => (wc_cd ((h.cdQ x hx).of_le (show (0:ℕ∞ω) ≤ 1 by decide)) (t.cd x hx)
    le_rfl).continuousAt.continuousWithinAt

theorem mem_wc (t : B.Test u) : (g).mem (w • wc Q u) :=
  finite_cost (h.cont.smul (h.continuous_wc t))

theorem scale (t : B.Test u) (c : ℝ) :
    B.cost (c • u) = |c| * B.cost u ∧
    B.cost (w • wc Q (c • u)) = |c| * B.cost (w • wc Q u) := by
  refine ⟨L_valid.norm_smul c t.mem, ?_⟩
  rw [show w • wc Q (c • u) = c • (w • wc Q u) from
    funext fun x => by rw [Pi.smul_apply', Pi.smul_apply, Pi.smul_apply', wc_const_smul, smul_comm]]
  exact L_valid.norm_smul c (h.mem_wc t)

theorem rough [Gate.StressAPI] :
    ∃ M, ∀ u, B.Test u → B.cost u ≤ M * B.cost (w • wc Q u) :=
  let ⟨M,_,e⟩ := h.toProper.finite h.weight
  ⟨M,fun u t => L_valid.norm_le (e u t _ (L_valid.self (h.mem_wc t)))⟩

theorem dense (t : B.Test u) {δ : ℝ} (pos : 0 < δ) :
    ∃ f, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ B.D ∧
      (g) (w • (wc Q u - f)) δ := by
  obtain ⟨C,b⟩ := compact.exists_bound_of_continuousOn h.cont
  have p : 0 < |C|+1 := by positivity
  have m : MemLp (wc Q u) 2 (volume.restrict B.D) :=
    (Phase.compact_lp compact (h.continuous_wc t)).mono_measure (Measure.restrict_mono small le_rfl)
  have a := ae_restrict_mem (μ := volume) h.open_D.measurableSet
  obtain ⟨f,k,c,s,d⟩ := Phase.test_dense h.open_D m
    (a.mono fun _ hx n => (n hx).elim) (div_pos pos p)
  refine ⟨f,c,k,s,?_⟩
  rw [← mul_div_cancel₀ δ p.ne']
  apply d.lscale_ae p.le
  filter_upwards [a] with x hx
  rw [Pi.smul_apply', norm_smul]
  exact mul_le_mul_of_nonneg_right ((b x (small hx)).trans ((le_abs_self C).trans
    (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)

end Setup
end

variable {s : Scale} {Q : Hy (V 4 → LC I ℝ)} {w : Hy (V 4 → ℝ)} {B : Hy Core.Box}
local notation "g" => L2 (volume.restrict B.D)

structure Solves (s : Scale) (B : Hy Core.Box) (Q : Hy (X4 → LC I ℝ)) (w : Hy (X4 → ℝ)) : Prop where
  set : Ev (Setup B Q w)
  solve : ∀ f : Hy (X4 → U), ParaTest.Test w B.interior f →
    ∃ v : Hy (X4 → U), ParaTest.Approx s Q w B.interior B.start f v

namespace Solves

variable (h : Solves s B Q w)
include h

theorem test (u : Hy (X4 → U)) (tu : Ev (B.Test u))
    (r : B.cost (w • wc Q u) ≲ 1) :
    ∃ f : Hy (X4 → U), ParaTest.Test w B.interior f ∧
      w • (wc Q u - f) ≺₀g[g] 1 := by
  obtain ⟨f,hf⟩ := ev_exists.mp (filter_all _ =>
    (¡h.set).dense ¡tu (inv_pos.mpr ¡s.K_pos))
  simp only [ev_and] at hf
  obtain ⟨c,k,supp,d⟩ := hf
  have tiny : w • (wc Q u - f) ≺₀g[g] 1 :=
    ⟨_,d,by ugrow [s.K_sub]⟩
  have a : w • wc Q u ≲g[g] 1 :=
    Phase.evL₂.iff.mpr ⟨(filter_all _ => (¡h.set).mem_wc ¡tu),Budget.bound_base.mpr r⟩
  refine ⟨f,⟨c,k,supp.mono (fun s _ hx => (s hx).1.1), ?_⟩,tiny⟩
  apply GBound.lofSupport (h.set.mono fun h => h.open_D.measurableSet)
  · filter_upwards [supp] with _ s x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@s x) hx), smul_zero]
  · exact (a.lsub tiny.bound).congr (.of_forall (funext fun x => by
      simp only [Pi.sub_apply,Pi.smul_apply',smul_sub,sub_sub_cancel]))

theorem step (u : Hy (X4 → U)) (tu : Ev (B.Test u))
    (r : B.cost (w • wc Q u) ≲ 1) (large : 1 ≺[s.poly] B.cost u) :
    ∃ y : Hy (X4 → U), Ev (B.Test y) ∧ B.cost (w • wc Q y) ≺ 1 ∧ B.cost u ≲ B.cost y := by
  obtain ⟨f,test,tiny⟩ := h.test u tu r
  obtain ⟨v,app⟩ := h.solve f test
  have d : Ev (B.D ⊆ B.interior) := .of_forall fun hx => hx.1.1
  have tv : Ev (B.Test v) := by
    filter_upwards [app.cd,app.init,h.set] with _ c i h
    rw [h.closure] at c i
    exact ⟨c,i⟩
  refine ⟨u-v,(filter_all _ => (¡tu).sub ¡tv),?_,?_⟩
  · have e : w • wc Q (u-v) ≺₀g[g] 1 := by
      apply (tiny.lsub (app.err.lsubset d)).lcongr
      filter_upwards [tu,tv,h.set] with _ tu tv h
      filter_upwards [ae_restrict_mem h.open_D.measurableSet] with x hx
      simp only [Pi.sub_apply,Pi.smul_apply', ← smul_sub,sub_sub_sub_cancel_right,
        wc_sub Q (tu.cd x (small hx)) (tv.cd x (small hx))]
    have s : B.cost (w • wc Q (u-v)) ≺₀ 1 :=
      Budget.little_base.mp (Phase.evL₂.norm e)
    ugrow [s]
  · have poly : B.cost v ≲[s.poly] 1 := Phase.evL₂.norm (app.poly.lsubset d)
    have nn : Ev (0 ≤ B.cost u) := .of_forall (L_valid.norm_nonneg _)
    ugrow [poly,nn,large,(show Ev _ from filter_all _ => (¡tu).bill ¡tv)]

theorem estimate [Gate.StressAPI] (u : Hy (X4 → U)) (tu : Ev (B.Test u)) :
    B.cost u ≲[s.poly] 1 * B.cost (w • wc Q u) := by
  obtain ⟨M,d⟩ := ev_exists.mp (h.set.mono fun h => Setup.rough h)
  refine Phase.bootstrap _ B.cost (fun u => B.cost (w • wc Q u)) s.poly M 1 ?_ ?_ h.step u tu
  · intro u t
    have nn : Ev (0 ≤ B.cost u) := .of_forall (L_valid.norm_nonneg _)
    ugrow [nn,(show Ev _ from filter_all _ => (¡d) u ¡t)]
  · intro u t c pos
    exact ⟨c • u,t.mono (fun t => t.smul c), by ugrow [(show Ev _ from filter_all _ => (¡h.set).scale ¡t c)]⟩

end Solves

public theorem ratioPrinciple [Gate.StressAPI] : RatioPrinciple I s := by
  intro p Q a b r ρ u B μ para smallBox prop t tiny
  obtain ⟨w,H⟩ := para
  have set : Ev (Setup B Q w) := by
    have k : Ev (∀ x ∈ B.K, ContinuousAt w x ∧ w x ≠ 0) :=
      ev_forall.mpr (fun x => ev_imp.mpr fun hx =>
        let n := halo smallBox hx
        ev_and.mpr ⟨H.cont x n, by ugrow [H.poly x n]⟩)
    exact filter_all _ => ⟨¡prop,¡k⟩
  have solves : Solves s B Q w := ⟨set,by
    unfold B
    simp only [Box.start,window, ↓reduceIte]
    exact H.solve a b r smallBox⟩
  have s₁ : w • wc Q u ≺₀g[s.poly,L2 μ] 1 := by
    apply tiny.ldomOn _ (prop.mono fun h => ae_restrict_mem h.open_D.measurableSet)
    intro x hx
    simp only [Pi.smul_apply',norm_smul,Real.norm_eq_abs]
    ugrow [H.poly x (halo smallBox (hx.mono fun h => small h))]
  have s₂ : B.cost (w • wc Q u) ≺₀[s.poly] 1 := Phase.evL₂.norm s₁
  apply Phase.evL₂.iff.mpr
  exact ⟨t.mono Test.mem, show B.cost u ≺₀[s.poly] 1 by ugrow [solves.estimate u t,s₂]⟩

end Box
end

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Core

open Set Filter MeasureTheory Branching.WJ SmoothBranching.WJ SmoothBranching.Gauge Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

local notation "X4" => V 4

variable {I E K : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike K]

/-! ## Physical fields and radar -/

section

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem slice_uncurry (u : Ground E) (t : ℝ) : slice u.uncurry t = u t :=
  funext (u.uncurry_tx t)

theorem j1_uncurry (u : Ground E) (t : ℝ) :
    slice (j1 u.uncurry) t = u.j1 t :=
  funext fun y => Prod.ext (u.uncurry_tx t y) rfl

theorem j2_uncurry (u : Ground E) (x : X4) :
    j2 u.uncurry x = u.j2 (x 0) (sp x) := by
  simp only [j2,Ground.j2,j1,Ground.j1,tx_sp,Ground.uncurry_apply]

theorem wc_tor {T : Set ℝ} {P : X4 → LC I K} {u f : Ground (I → K)}
    (sol : TorSol T (Ground.curry P) f u) {x} (hx : x ∈ slab4 T) :
    wc P u.uncurry x = f.uncurry x := by
  rw [wc,j2_uncurry]
  simpa only [Ground.curry_apply, tx_sp] using! sol.eqn _ hx (sp x)

variable {a b t : ℝ} {u v : Ground E} {n : ℕ}

theorem TField.uncurry (c : u.Class n (Icc a b)) (p : u.Per (Icc a b)) :
    TField n a b u.uncurry :=
  ⟨fun x hx => tx_sp x ▸ c _ hx (sp x),
    fun t ht => by rw [slice_uncurry]; exact p _ ht⟩

theorem gradient_slice {T : Set ℝ} (c : u.Class 1 T) (ht : t ∈ T) (y : V 3) :
    (u.j1 t y).2 = Fin.cons (u.dt t y) (grad (u t) y) := by
  funext i
  rw [c.grad ht]
  cases i using Fin.cases <;> simp [Ground.derivSlice]
  rfl

theorem slice_eq {T : Set ℝ} (c : u.Class 1 T) (d : v.Class 1 T) (ht : t ∈ T)
    (e : u.pair t = v.pair t) :
    slice (j1 u.uncurry) t = slice (j1 v.uncurry) t := by
  rw [j1_uncurry,j1_uncurry]
  have p : u t = v t := congrArg Prod.fst e
  have q : u.dt t = v.dt t := congrArg Prod.snd e
  exact funext fun y => Prod.ext (congrFun p _) (by
    rw [gradient_slice c ht, gradient_slice d ht,p,q])

theorem Free.uncurry {u : Ground (I → ℝ)} {P : X4 → LC I ℝ}
    (s : TorSol (Icc a b) (Ground.curry P) 0 u) (c : u.Class 3 (Icc a b)) :
    Free a b P u.uncurry :=
  ⟨TField.uncurry c s.per,fun _ hx => wc_tor s hx⟩

theorem Regular.nice {T : ℝ} {P : X4 → LC I ℝ} (h : Regular n T P) :
    NiceLC n (Icc 0 T) (Ground.curry P) :=
  ⟨fun t ht y => by rw [Ground.uncurry_curry]; exact h.cd _ (by simpa [slab]),
    h.per,fun t ht y => h.good _ (by simpa [slab])⟩

end

theorem makeRadar [Gate.StressAPI] [TorAPI] : RadarAPI := by
  apply Radar.api
  intro I _ τ t Q f pos ht cq cf pq pf good
  let T := Icc (-τ-1) (τ+1)
  have nice k : NiceLC k T (Ground.curry Q) :=
    ⟨fun _ _ _ => by rw [Ground.uncurry_curry]; exact (cq.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
      fun _ _ => pq _ trivial,fun _ _ _ => good _⟩
  obtain ⟨u,s,e,_,c⟩ := TorAPI.solve_top nice (by linarith) (by linarith) (by linarith) ht
    (fun _ => ⟨_,Ground.Phase.gauge_valid.zero⟩)
    (f := Ground.curry f)
    (fun _ _ _ _ => by rw [Ground.uncurry_curry]; exact (cf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (fun _ _ => pf _ trivial)
  refine ⟨u.uncurry,c,?_,fun x hx => by rw [wc_tor s hx,Ground.uncurry_curry]⟩
  rw [slice_eq s.class1 .zero ht (e.trans (Ground.pair_zero _).symm)]
  exact funext fun _ => j1_zero

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Core.makeRadar

/-! ## Energy comparison -/

class EnergyComparison : Prop where
  equiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B]
    {u : Hy (Ground E)} {a b t r : Hy ℝ}
    (h : Ev (u.Class 1 (Icc a b) ∧ u.Per (Icc a b) ∧ a < b ∧ t ∈ Icc a b)) :
    GBound R (L2 tvol) (slice (j1 u.uncurry) t) r ↔
    GBound R (Ground.Phase.gauge 1) (u.pair t) r

/-! ## Amplifier tests -/

variable {T : ℝ} {P₀ : V 4 → LC I ℝ} {P : Hy (V 4 → LC I ℝ)}
  {a b : Hy ℝ} {u : Hy (Ground (I → ℝ))} {B : Budget} {s : Scale}

abbrev Amp (B : Budget) (T : ℝ) (P : Hy (V 4 → LC I ℝ)) (a b : Hy ℝ)
    (u : Hy (Ground (I → ℝ))) :=
  LCAmplifies B 100000 (Ground.curry P) (Icc 0 T) a b u

theorem Interval.right (h : Interval T a b) : Ev (b ∈ Icc a b) :=
  h.le.mono right_mem_Icc.mpr

namespace Amp

variable (h : Amp B T P a b u)
include h

theorem interval : Interval T a b := ⟨h.amp.lt,h.amp.sub⟩

theorem wave : Ev (Free a b P u.uncurry) :=
  filter_all _ => Free.uncurry ¡h.sol ((¡h.smooth).of_le (by decide))

theorem baseline [TorAPI] (act : Ev (Regular 100000 T P)) :
    ∃ v : Hy (X4 → I → ℝ),
      Ev (Free a b (background P) v) ∧ Ev (slice (j1 u.uncurry) a = slice (j1 v) a) := by
  simp only [← ev_and]
  apply (ev_exists (P := fun v => Free a b (background P) v ∧
    slice (j1 u.uncurry) a = slice (j1 v) a)).mp
  filter_upwards [act, h.amp.lt,h.amp.sub,h.initial,h.sol] with i p lt sub ini sol
  have left := left_mem_Icc.mpr lt.le
  obtain ⟨v,vs,e,_,vd⟩ := (p.background'.nice.mono sub).solve lt (by decide) left (ini _)
    Ground.Class.zero (fun _ _ => TPer.zero)
  exact ⟨v.uncurry,Free.uncurry vs (vd.of_le (by decide)),slice_eq sol.class1 vs.class1 left e.symm⟩

variable [PhaseAPI] [EnergyComparison]

theorem compare {C : Budget} {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R C]
    {t : Hy ℝ} (ht : Ev (t ∈ Icc a b)) :
    GBound R (L2 tvol) (slice (j1 u.uncurry) t) 1 ↔
      RBall R (waveWt 1) (phasePath u t) 1 :=
  (EnergyComparison.equiv (filter_all _ => ⟨(¡h.sol).class1,(¡h.sol).per,¡h.amp.lt,¡ht⟩)).trans
    ⟨r_analyzePhase, fun g => RBall.of_analyzePhase g (filter_all _ => (¡h.cp) t ¡ht)⟩

theorem slices : Slices a b u.uncurry 1 :=
  fun _ ht => (h.compare ht).mpr (wpg_gbound_eval h.amp.path ht)

theorem tiny : slice (j1 u.uncurry) a ≺₀g[B,L2 tvol] 1 :=
  (h.compare h.interval.left).mpr h.amp.tiny

theorem large : ¬slice (j1 u.uncurry) b ≺₀g[L2 tvol] 1 := by
  intro e
  ugrow [((h.compare h.interval.right).mp e).norm,h.amp.endpoint]

end Amp

variable [TorAPI] [BasicTorAPI] [PhaseAPI] [WaveWPAPI] [WaveGenAPI]

theorem amplifier (p : 0 < T) (act : Ev (Regular 100000 T P))
    (ladder : CostLadder B) (bad : ¬Priced B T P) :
    ∃ (a b : Hy ℝ) (u : Hy (Ground (I → ℝ))), Amp B T P a b u :=
  lc_amplifier ladder (.of_forall p) (by ugrow []) (by decide) (act.mono Regular.nice) bad

variable [Gate.StressAPI] [EnergyComparison]

theorem Calm.priced (h : Calm T P₀ P) : Priced .base T P := by
  by_contra bad
  obtain ⟨a,b,u,g⟩ := amplifier h.positive h.actual CostLadder.base bad
  exact g.large (mild_preserves h g.interval g.short g.wave g.tiny g.interval.right)

theorem Full.priced (h : Full s T P₀ P) : Priced s.poly T P := by
  by_contra bad
  obtain ⟨a,b,u,g⟩ := amplifier h.positive h.actual (CostLadder.poly s.K) bad
  obtain ⟨v,w,e⟩ := g.baseline h.actual
  have pair : Pair s T P₀ P a b u.uncurry v :=
    ⟨h,g.interval,g.short,g.wave,g.slices,g.tiny,w,e⟩
  exact g.large (pair.endpoint (pair.prepared.potency Box.ratioPrinciple))

theorem makeShock : ShockAPI where
  mild p l a h := (Calm.shock p l a h).priced
  giant p l a y h c := Full.priced ⟨p,l,a,y,h,c⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Core.makeShock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Core
