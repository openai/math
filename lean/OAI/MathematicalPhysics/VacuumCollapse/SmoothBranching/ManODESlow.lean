module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Subexponential growth estimates for all derivatives of ODE flows

This is the high-order growth counterpart to `TendsCAt` path space and ODE
results. We assume low-order convergence is available, and transfer slow
bounds via `SlowCAt.implicit` applied to the trajectory as a function of
initial time, initial data and final time.

To handle the path-space operators, the first lemma transfers growth bounds
from pointwise evaluations to paths in the uniform norm, by compactness.
Then postcomposition in path space preserves slow bounds at all orders:
its derivative can itself be written as such a postcomposition, followed
by a fixed bounded linear map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Extensions

open _root_.Filter
open scoped _root_.ContDiff Topology

variable {ι : Type*} {l : Filter ι} {τ : ι → ℝ}

section Paths

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup F]

public theorem slow_continuousMap_iff {f : ι → C(K, F)} :
    Slow l τ f ↔ ∀ t : K, Slow (l ×ˢ 𝓝 t) (fun z => τ z.1) (fun z => f z.1 z.2) := by
  constructor
  · exact fun hf t => (hf.comp tendsto_fst).of_le
      (.of_forall fun z => (f z.1).norm_coe_le_norm z.2)
  · intro h ε he
    have hc := Slow.compact isCompact_univ (fun t _ => h t)
    obtain ⟨C, hC, hb⟩ := (hc ε he).exists_pos
    rw [nhdsSet_univ] at hb
    obtain ⟨s, hs, u, hu, hsu⟩ := mem_prod_iff.mp hb.bound
    have : u = Set.univ := by simpa using hu
    subst u
    refine .of_bound C ?_
    filter_upwards [hs] with i hi
    exact ((f i).norm_le (mul_nonneg hC.le (norm_nonneg _))).mpr
      fun t => hsu (a := (i, t)) ⟨hi, trivial⟩

variable [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → E → F} {γ : C(K, E)}

private theorem nem_smooth (h : ∀ t, SlowCAt l τ f (γ t)) :
    ∀ᶠ z in l ×ˢ 𝓝 γ, ContDiffAt ℝ ∞ (nem (f z.1)) z.2 :=
  (eventually_all_path (fun t => (h t).smooth)).mono fun _ hz => contDiffAt_nem hz (by simp)

private theorem slow_nem (h : ∀ t, SlowCAt l τ f (γ t)) :
    Slow (l ×ˢ 𝓝 γ) (fun z => τ z.1) (fun z => nem (f z.1) z.2) := by
  refine slow_continuousMap_iff.mpr fun t => ?_
  have ht : Tendsto (fun z => (z.1.1, z.1.2 z.2)) ((l ×ˢ 𝓝 γ) ×ˢ 𝓝 t)
      (l ×ˢ 𝓝 (γ t)) :=
    (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).eval tendsto_snd)
  refine ((h t).slow.comp ht).congr ?_
  filter_upwards [tendsto_fst.eventually (eventually_all_path (fun t => (h t).smooth))] with z hz
  exact (nem_apply_of_continuousAt (fun t => (hz t).continuousAt) z.2).symm

private theorem slowJet_nem (j : ℕ) (h : ∀ t, SlowCAt l τ f (γ t)) :
    SlowJet j (l ×ˢ 𝓝 γ) (fun z => τ z.1) (fun z => nem (f z.1)) Prod.snd := by
  induction j generalizing F with
  | zero =>
    rw [Nat.cast_zero]
    refine ⟨(nem_smooth h).mono (fun _ hz => hz.of_le bot_le), fun k hk => ?_⟩
    obtain rfl : k = 0 := by simpa using hk
    exact (slow_nem h).of_le (.of_forall fun _ => norm_iteratedFDeriv_zero.le)
  | succ j ih =>
    have hj : j ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
    rw [Nat.cast_succ]
    refine SlowJet.succ ((nem_smooth h).mono fun _ hz => hz.of_le (add_le_add_left hj 1))
      (slow_nem h) ?_
    refine ((ih (fun t => (h t).fderiv_right)).clm nemCLM).congr ?_
    filter_upwards [(eventually_all_path (fun t => (h t).smooth)).eventually_snd] with z hz
    exact hz.mono fun _ hη => (hasFDerivAt_nem (fun t => (hη t).of_le (by simp))).fderiv.symm

public theorem SlowCAt.nem (h : ∀ t, SlowCAt l τ f (γ t)) :
    SlowCAt l τ (fun i => nem (f i)) γ :=
  ⟨nem_smooth h, fun j => (slowJet_nem j h).jet _ le_rfl⟩

end Paths

open Set
open scoped unitInterval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℝ × E → E} {w : ι → ℝ × E → E}

private theorem slow_pathResidual {p : (ℝ × E × ℝ) × C(I, E)}
    (hv : ∀ u, TendsCAt 1 l w v (pathTrack p u))
    (hs : ∀ u, SlowCAt l τ w (pathTrack p u)) :
    SlowCAt l τ (fun i => pathResidual (w i)) p := by
  have i := tendsCAt_id (n := 1) (l := l) (x := p)
  have j := slowCAt_id (l := l) (t := τ) (x := p)
  have tn := (i.clm pathTrack).andThen (TendsCAt.nem hv (by simp))
  have sn := (j.clm pathTrack).andThen (i.clm pathTrack).tendsto (SlowCAt.nem hs)
  have td := i.fst.snd.snd.sub i.fst.fst
  have sd := j.fst.snd.snd.sub j.fst.fst
  have m : ContDiff ℝ ∞ (fun z : ℝ × C(I, E) => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  have sm := (sd.prodMk sn).andThen (td.prodMk tn).tendsto m.slowCAt
  exact (j.snd.sub (sm.clm pathPrimitive)).sub (j.fst.snd.fst.clm (pathConstL I))

variable {D : Set (ℝ × E)} {D' : ι → Set (ℝ × E)} {s t : ℝ} {x : E}

public theorem Evolution.Good.slowCAt_flowMap (h : (ode D v).Good)
    (hl : (ode D v).Lives s x t)
    (hi : ∀ᶠ i in l, (ode (D' i) (w i)).Good)
    (hd : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (u, (ode D v).flow s x u), z.2 ∈ D' z.1)
    (hv : ∀ u ∈ uIcc s t, TendsCAt 1 l w v (u, (ode D v).flow s x u))
    (hs : ∀ u ∈ uIcc s t, SlowCAt l τ w (u, (ode D v).flow s x u)) :
    SlowCAt l τ (fun i => (ode (D' i) (w i)).flowMap) (s, x, t) := by
  let p := (s, x, t)
  let γ := (ode D v).flowPath p
  have ht (u : I) : TendsCAt 1 l w v (pathTrack (p, γ) u) := h.along_pathTrack hl hv u
  have sr := slow_pathResidual ht (h.along_pathTrack hl hs)
  obtain ⟨tg, life⟩ := h.tendsCAt_flowPath hl hi le_rfl (by simp) hd hv
  have sg : SlowCAt l τ (fun i => (ode (D' i) (w i)).flowPath) p := by
    refine sr.implicit (tendsCAt_pathResidual (by simp) ht)
      (isInvertible_pathResidual (fun u => (ht u).contDiffAt))
      tg.tendsto tg.eventually_continuousAt ?_
    have ttrack := ((tendsCAt_id.prodMk tg).clm pathTrack).tendsto
    have ev := (tendsto_fst.prodMk ttrack).eventually
      (eventually_all_path fun u => (ht u).eventually_continuousAt)
    filter_upwards [ev, tendsto_fst.eventually hi, life] with z cv g zl
    exact (pathResidual_eq_zero cv).mpr ⟨g.pathDeriv zl, g.flowPath_zero zl⟩
  refine (sg.clm (ContinuousMap.evalCLM ℝ 1)).congr ?_
  filter_upwards [tendsto_fst.eventually hi, life] with z g zl using g.flowPath_one zl

public theorem slowCAt_odeC (hl : (odeC v).Lives s x t)
    (hv : ∀ u ∈ uIcc s t, TendsCAt 1 l w v (u, (odeC v).flow s x u))
    (hs : ∀ u ∈ uIcc s t, SlowCAt l τ w (u, (odeC v).flow s x u)) :
    SlowCAt l τ (fun i => (odeC (w i)).flowMap) (s, x, t) :=
  (odeC_good v).slowCAt_flowMap hl (.of_forall fun i => odeC_good (w i))
    (fun u hu => (hv u hu).eventually_contDiffAt le_rfl (by simp)) hv hs

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
