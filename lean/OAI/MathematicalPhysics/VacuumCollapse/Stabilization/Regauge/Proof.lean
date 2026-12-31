module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Mechanism
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Basic
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Square
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Linearization
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Physical
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Exhaustion by gauge fixing

Provides `API`.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "D" => Ground (V 4)

/-!
## Gauge fixing

Use exponential stability to invert the hybrid linear operator
(principal speed of the competitor, lower order part frozen at
the reference station) and solve the residual equation.
-/

section Solve

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

variable [Mechanism] [RegAPI] [IsoAPI] [ClipAPI] [Wiring.API] [Micro.MoserAPI]
  [Taylor.API] [WardAPI] [Reduced.ReducedAPI]
  {m γ k j : ℕ} {P r : ℝ}
  {e₀ : Setup} {u₀ : U} {e : Hy Setup} {u q : Hy U}

theorem Perturb.solve (hp : Perturb m γ P r e₀ u₀ e u q)
    (n : Counts m k j) {θ : Turf} (hi : m ≤ θ.S)
    (a : Armor θ P r e₀ u₀) :
    ∃ v : Hy D, Ev (v ∈ space P) ∧ v ≺₀g[Tri k (j+2) univ] 1 ∧
      Ev ((e.expand 0).C (shove q v) = 0 ∧ ((e.expand 0).C q = 0 → shove q v = q)) := by
  by_cases already : Ev ((e.expand 0).C q = 0)
  · refine ⟨0, .of_forall (space P).zero_mem, Tri_valid.evValid.zero, ?_⟩
    filter_upwards [already, hp.candidate] with _ h g
    rw [shove_zero (fun _ => g.good _ _)]
    exact ⟨h, fun _ => rfl⟩
  obtain ⟨-, B, stable, base⟩ := Mechanism.stable n hi hp.base a
  obtain ⟨H, hH⟩ := hp.invertible n stable
  have hk : (j : ℝ) + 60 ≤ k := by exact_mod_cast n.2.2.ge
  have slope := hp.base.slope hp.pos n base
  have est : Estimates (Tri k (j+2) univ) (Tri (k-1) (j+1) univ) (space P)
      B (force e₀ u₀) (force e q) :=
    { source := Tri_valid
      target := Tri_valid
      closed := closed_tri (by push_cast; linarith)
      zero := force_zero hp.base.good hp.base.gauge
      slope := fun w hw hm => (slope w hw hm).1
      base := fun _ hh => hp.base.box_base n hp.pos hh
      mixed := hp.box_mixed n }
  have supp (v : Hy D) (hv : Ev (v ∈ space P)) (hb : v ≺₀g[Tri k (j+2) univ] 1) :
      Ev (B v - force e q v ∈ space P) := by
    filter_upwards [hv, hb.mem, hp.force_mem n hv hb] with _ hv hm he
    exact (space P).sub_mem (slope v hv hm).2 he
  obtain ⟨v, hv, hb, he⟩ := est.solve
    (space_cage (by push_cast; linarith)) supp _ H hH
  refine ⟨v,hv,hb,?_⟩
  filter_upwards [hp.compatible n hv hb, he,
    (hp.shove_converges n hv hb).ev_cd hp.pos,
    (displacement n hv hb).ev_cd hp.pos,
    hp.candidate, ev_not.mpr already] with _ hc he hd hv hq no
  refine ⟨?_, fun h => (no h).elim⟩
  unfold Counts at n
  have hzero : principal (coeff q) v + force e q v = 0 := by
    unfold wave at he
    rw [sub_eq_add_neg, add_comm (B v)] at he
    rw [add_right_cancel he, neg_add_cancel]
  refine hc.gauge (fun z => ?_)
  rw [hc.decomposition (hq.cd.of_le ?_) (hv.of_le ?_) (hd.of_le ?_)]
  · exact congrArg (fun f : D => f.uncurry z) hzero
  · exact_mod_cast (show 1 ≤ m by omega)
  · exact_mod_cast (show 2 ≤ j by omega)
  · exact_mod_cast (show 1 ≤ m - 2000 by omega)

end Solve

/-!
## From gauge fixing to exhaustion

Uniformity follows by the ultrapower argument. Two derivative
budgets appear: we solve for the displacement with room below m,
but then *bootstrap the isometry*, once the lower-regularity
fixed-gauge result puts the new solution in the list. This way no
regularity is lost in the classification modulo isometries.
-/

section Proof

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

variable {m n γ : ℕ} {P r : ℝ}

section Metric

variable {u q q' : U}

private theorem Candidate.metric (h : Candidate n P u q)
    (hp : Profile m q) (z) :
    Coord.IsMetricAt m (physical q) z :=
  physical_isMetric (by simpa using hp.cd.contDiffAt (x := z)) (h.good _ _)

private theorem Matching.boot [CurvatureAPI]
    {f} (h : Matching 3 P q q' f) (hm : 2 ≤ m)
    (hq : Candidate m P u q) (hq' : Candidate n P u q') (hp : Profile m q') :
    Matching (m+1) P q q' f :=
  { h with
    cd := IsoChamber.boot hm (hq.metric hq.profile)
      (hq'.metric hp) (h.cd.of_le (by decide)) h.pullback }

private theorem Compatible.matching {v : D} (h : Compatible q v)
    (hv : v ∈ space P) (hc : ContDiff ℝ 3 v.uncurry)
    (he : BijOn (move v) exterior exterior) :
    Matching 3 P q (shove q v) (move v) where
  bijective := h.bij
  cd := by norm_cast; exact contDiff_id.add hc
  det := h.det_ne
  inner := hv.2.move_eq
  exterior := he
  echo := hv.1.move_add (.time P)
  pullback := h.pullback

private theorem Compatible.candidate [CurvatureAPI]
    {v : D} (h : Compatible q v)
    (hv : v ∈ space P) (hq : Candidate m P u q)
    (hf : Matching 3 P q (shove q v) (move v))
    (hc : ContDiff ℝ n (shove q v).uncurry) (hn : 2 ≤ n) :
    Candidate n P u (shove q v) := by
  have he := hq.echo.shove hv.1 h.bij
  refine ⟨⟨by simpa, fun t => he.per t trivial⟩, he.periodic,
    fun t x => by simpa using h.good (tx t x),
    InnerEq.shove hq.inner h hv.2, hf.vacuum hq.vacuum ?_⟩
  exact fun z => physical_isMetric
    ((hc.of_le (by exact_mod_cast hn)).contDiffAt) (h.good z)

private theorem Candidate.cls (h : Candidate m P u q) (hm : 3 ≤ m) :
    q.Class 2 univ := fun _ _ _ =>
  (h.cd.of_le (by exact_mod_cast (show 2 ≤ m by omega))).contDiffAt

private theorem Candidate.zero (h : Candidate m P u q) {e : Setup}
    (hs : Station m γ P r e u) (hm : 3 ≤ m) (hg : InGauge e q) :
    (e.expand 0).C q = 0 := by
  have hw := hs.wired (by omega)
  have he := InnerEq.C h.inner hw
  rw [hs.gauge] at he
  refine eq_of_inner_exterior ?_ (fun _ _ _ _ => rfl) he (fun _ hz => hg _ hz)
  intro t ht x k
  exact congrArg orthodox.C (Prod.ext (hw.env_per q t ht x k)
    (h.echo.per.j1 ((h.cls hm).of_le (by decide)) .univ t ht x k))

variable [WardAPI] [GeometryAPI]
    {e : Setup}

private theorem Candidate.outside (h : Candidate m P u q)
    (hm : 3 ≤ m) (hs : Shape 4 (e.expand 0)) (ha : e.na = 0)
    (hg : (e.expand 0).C q = 0) {z} (hz : z ∈ exterior) :
    ((e.expand 0).F q).uncurry z = 0 := by
  have d : (e.expand 0).Desk .e q z :=
    ⟨hs, rfl, (h.cd.of_le (by exact_mod_cast hm)).contDiffAt, h.good _ _⟩
  rw [← NE_eq_zero d.good, d.ward,
    (weft_ricci (d.cd.of_le (by decide)) d.good).mpr (h.vacuum z hz),
    hg, Scene.B_zero, Scene.alloc_eq_zero (s := e.expand 0) ha, zero_add, sub_self]

private theorem Candidate.eqn [ClipAPI]
    (h : Candidate n P u q) (hn : 3 ≤ n)
    (hs : Station m γ P r e u) (hm : 4 ≤ m)
    (hg : (e.expand 0).C q = 0) :
    (e.expand 0).F q = (e.expand 0).F u := by
  have hw := hs.wired (by omega)
  refine eq_of_inner_exterior (hw.F_per h.echo.per (h.cls hn))
    (hw.F_per hs.echo.per (hs.candidate.cls (by omega))) (InnerEq.F h.inner hw) ?_
  have h4 := (hs.hall.studio.setup.shape 0).of_le (j := 4) (by exact_mod_cast hm)
  exact fun _ hz => (h.outside hn h4 hs.na hg hz).trans
    (hs.candidate.outside (by omega) h4 hs.na hs.gauge hz).symm

end Metric

private def Returns (m γ : ℕ) (P : ℝ) (e : Setup) (u q : U) (ε : ℝ) : Prop :=
  ∃ v, Fixed (m - 2000) γ P e u ε v ∧ (InGauge e q → v = q) ∧ ∃ f, Matching 3 P q v f

variable {e₀ : Setup} {u₀ : U} {θ : Turf} {ε : ℝ} {k j : ℕ}

namespace Perturb

variable {e : Hy Setup} {u q : Hy U}
  (hp : Perturb m γ P r e₀ u₀ e u q)
include hp

private lemma ready [ClipAPI]
    {w : Hy U} (hw : Converges P n uf @w u₀) :
    Ev (Ready γ univ w) := by
  have he := hw.ev_range hp.pos (fun z =>
    (ClipAPI.isOpen_safe γ).mem_nhds (hp.base.ready _ _ trivial))
  exact he.mono fun _ h t x _ => by simpa using h (tx t x)

private lemma size
    {w : Hy U} (hw : Converges P n uf @w u₀)
    (hn : n ≤ m) (hε : 0 < ε) :
    Ev (Iso n univ (w - u) ε) := by
  simpa using Iso_valid.evValid.little_iff.mp (Iso_valid.evValid.sub
    (hw.small_iso hp.pos) (hp.field.iso_of_le hn)) ε hε

end Perturb

variable [RegAPI] [IsoAPI] [ClipAPI] [Wiring.API] [Micro.MoserAPI]
  [Taylor.API] [WardAPI] [Reduced.ReducedAPI] [GeometryAPI] [CurvatureAPI]
  [Mechanism]

private lemma Perturb.returns {e : Hy Setup} {u q : Hy U}
    (hp : Perturb m γ P r e₀ u₀ e u q)
    (c : Counts m k j) (hi : m ≤ θ.S) (a : Armor θ P r e₀ u₀)
    (hε : 0 < ε) :
    Ev (Returns m γ P e u q ε) := by
  obtain ⟨v, hv, hb, hg⟩ := hp.solve c hi a
  have hc := hp.compatible c hv hb
  have hd := displacement c hv hb
  have hw := hp.shove_converges c hv hb
  unfold Counts at c
  have he := (hd.of_le (by omega)).bijExterior hp.pos (hv.mono fun h => h.2)
  filter_upwards [hp.station, hp.candidate, hv, hg, hc, he, hd.ev_cd hp.pos,
    hw.ev_cd hp.pos, hp.ready hw, hp.size hw (by omega) hε]
    with _ hs hq hv hg hc he hd hw hr hb
  have hf := hc.matching hv (hd.of_le (by exact_mod_cast (show 3 ≤ j by omega))) he
  have hk := hc.candidate hv hq hf hw (by omega)
  exact ⟨_, ⟨hk, hr, hg.1, hk.eqn (by omega) hs (by omega) hg.1, hb⟩,
    fun h => hg.2 (hq.zero hs (by omega) h), _, hf⟩

set_option synthInstance.maxSize 2048 in
private lemma uniform (lo : 500000 ≤ m) (hi : m ≤ θ.S)
    (station : Station m γ P r e₀ u₀)
    (armor : Armor θ P r e₀ u₀) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ e u q,
      Station m γ P r e u → Close m e₀ u₀ δ e u → Candidate m P u q →
      Iso m univ (q - u₀) δ → Returns m γ P e u q ε := by
  have c : Counts m (m - 500) (m - 560) := by unfold Counts; omega
  have period := (Mechanism.stable c hi station armor).1
  obtain ⟨δ, hδ⟩ := tiny_shrink.exists
  have hsmall := Budget.little_base.mpr hδ.small.little
  have h : Ev (∀ e u q, Station m γ P r e u → Close m e₀ u₀ δ e u →
      Candidate m P u q → Iso m univ (q - u₀) δ → Returns m γ P e u q ε) := by
    simp only [ev_forall, ev_imp]
    intro e u q hs hc hq hd
    have hp : Perturb m γ P r e₀ u₀ e u q :=
      ⟨period, station, hs, hq, hc.mono (fun h => h.keys),
        (GBound.of_ball (hc.mono (fun h => h.sheet))).trans_rel hsmall,
        (GBound.of_ball (hc.mono (fun h => h.field))).trans_rel hsmall,
        (GBound.of_ball hd).trans_rel hsmall⟩
    exact hp.returns c hi armor hε
  obtain ⟨i, hi⟩ := Eventually.exists (hδ.pos.and h)
  exact ⟨_, hi⟩

public theorem makeAPI : API where
  exhausts lo hi station armor _ hε := by
    obtain ⟨δ,hδ,h⟩ := uniform lo hi station armor hε
    refine ⟨δ,hδ,?_⟩
    intro e u hs hc R hr q hq hd
    obtain ⟨v,hv,hfix,f,hf⟩ := h e u q hs hc hq hd
    obtain ⟨hmem,hm⟩ := hr v hv
    exact ⟨v,hmem,hfix,f,hf.boot (by omega) hq hv.candidate hm⟩

end Proof

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Regauge.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
