module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Nominal
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.ODE.ExistUnique
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight

/-!
# Flows and gauge transformations

Part of the infrastructure for §§CG, CH, CK.2:
tracking transformations on phase space.

* Trajectories of complete germ flows.
* Covariance through changes of units and symmetries.
* The phase tensor equation on ordinary leaves.
* The group of gauges respects the parameters and symmetries.

`Displacement` develops further properties of the gauges.

## Tracking points on complete germ flows

* `GComplete.twin_path`: covariance of paths for twin points.
* `GComplete.exp_affine`: an observable with vanishing second derivative.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Set Topology

variable {ι E F : Type} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} {T : Set F} {X : LGerm l S E} {Y : LGerm l T F}

namespace GComplete

theorem along (h : GComplete X) {P} (hp : h.path.Rep P)
    {K : Set ℝ} (hK : IsCompact K)
    {R : ι × E → Prop} (hr : ∀ᶠ z in (ADom.local l S).filter, R z) :
    ∀ᶠ z in (ADom.local l S).filter, ∀ t ∈ K, R (z.1, P z.1 (t, z.2)) :=
  ADom.eventually_time hK (hp.tendsto.eventually hr)

/-- A trajectory on the specified time set. -/
structure Traj (v : E → E) (x : E) (K : Set ℝ) (p : ℝ → E) : Prop where
  init : p 0 = x
  analytic : AnalyticOnNhd ℝ p K
  deriv {t} : t ∈ K → HasDerivAt p (v (p t)) t

theorem traj (h : GComplete X) {P v} (hp : h.path.Rep P) (hv : X.Rep v)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ z in (ADom.local l S).filter,
      Traj (v z.1) z.2 K (fun t => P z.1 (t, z.2)) := by
  filter_upwards [h.path_zero hp, ADom.eventually_time hK hp.analytic,
    ADom.eventually_time hK (h.path_deriv hp hv)] with z hz ha hd
  exact ⟨hz, fun _ ht => AnalyticAt.comp (f := fun t => (t, z.2)) (ha _ ht)
    (analyticAt_id.prod analyticAt_const), hd _⟩

omit [CompleteSpace E] in
/-- Local field covariance propagates along analytic trajectories:
uniqueness near time zero, then identity theorem. -/
theorem Traj.cov {x : E} {y : F} {v w} {p q} {K}
    (hp : Traj v x K p) (hq : Traj w y K q) (hk : IsPreconnected K) (h0 : K ∈ 𝓝 0)
    (hw : AnalyticAt ℝ w y)
    (g : E →L[ℝ] F) (he : y = g x)
    (hc : ∀ᶠ z in 𝓝 (x, y), z.2 = g z.1 → w z.2 = g (v z.1)) :
    EqOn q (g ∘ p) K := by
  have hz := mem_of_mem_nhds h0
  have cp := (hp.deriv hz).continuousAt.tendsto
  have cq := (hq.deriv hz).continuousAt.tendsto
  rw [hp.init] at cp
  rw [hq.init] at cq
  have cg : Tendsto (g ∘ p) (𝓝 0) (𝓝 y) := he.symm ▸ (g.continuous.tendsto _).comp cp
  refine hq.analytic.eqOn_of_preconnected_of_eventuallyEq
    (fun _ ht => (g.analyticAt _).comp (hp.analytic _ ht)) hk hz ?_
  obtain ⟨L, s, hs, h⟩ := hw.contDiffAt.exists_lipschitzOnWith
  refine ODE_solution_unique_of_eventually (Eventually.of_forall fun _ => h)
    (((show ∀ᶠ t in 𝓝 0, t ∈ K from h0).mono fun _ ht => hq.deriv ht).and (cq.eventually hs))
    (Eventually.and ?_ (cg.eventually hs)) ?_
  · filter_upwards [h0, (cp.prodMk_nhds cg).eventually hc] with t ht e
    rw [e rfl]
    exact g.hasFDerivAt.comp_hasDerivAt _ (hp.deriv ht)
  · rw [hq.init, Function.comp_apply, hp.init, he]

variable {Γ : Type*}

/-- Covariance of complete germ flows. The test can choose any symmetry
matched at the start, even unbounded, with no uniformity of that choice. -/
theorem twin_path (h : GComplete X) (k : GComplete Y)
    (g : ι → Γ → E →L[ℝ] F) (R : ι → Γ → Prop)
    (hc : ∀ᶠ z in (ADom.local l (S ×ˢ T)).filter, ∀ a, R z.1 a →
      z.2.2 = g z.1 a z.2.1 → Y.rep z.1 z.2.2 = g z.1 a (X.rep z.1 z.2.1))
    {P Q} (hp : h.path.Rep P) (hq : k.path.Rep Q) (r : ℝ) :
    ∀ᶠ z in (ADom.local l (S ×ˢ T)).filter, ∀ a, R z.1 a →
      z.2.2 = g z.1 a z.2.1 →
      ∀ t, |t| ≤ r → Q z.1 (t, z.2.2) = g z.1 a (P z.1 (t, z.2.1)) := by
  let s := max r 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have hk : IsCompact (Icc (-s) s) := isCompact_Icc
  filter_upwards [ADom.tendsto_left.eventually (h.traj hp X.rep_ok hk),
    ADom.tendsto_right.eventually ((k.traj hq Y.rep_ok hk).and Y.analytic_rep),
    ADom.thick _ hc] with z hp hq hc a ha he t ht
  exact hp.cov hq.1 isPreconnected_Icc (Icc_mem_nhds (neg_lt_zero.mpr hs) hs)
    hq.2 _ he (hc.mono fun _ hg => hg a ha)
    (abs_le.mp (ht.trans (le_max_left ..)))

omit [CompleteSpace E] [CompleteSpace F] in
theorem Traj.const {v x p} (hp : Traj (E := E) v x (Icc 0 1) p)
    (f : E → F) (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => f (p s)) 0 t) :
    ∀ t ∈ Icc (0 : ℝ) 1, f (p t) = f x := by
  rw [← hp.init]
  exact constant_of_has_deriv_right_zero
    (fun _ ht => (h _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (h _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)

/-- Affine observable: constant speed along each trajectory. -/
theorem exp_affine (h : GComplete X) {f g : LGerm l S F}
    (hf : f.dir X = g) (hg : g.dir X = 0) :
    f.pre (flowExp X).val = f + g := by
  have he : GEst 0 (iterDir X f (1 + 1)) := by
    rw [iterDir, iterDir, iterDir, hf, hg]
    exact GEst.zero
  simpa [gest_zero_iff, sub_eq_zero, Finset.sum_range_succ, iterDir, hf] using h.taylor he

end GComplete
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Covariance through phase space units

We use principally the fact that `phaseTensor` was itself pushed
from base × canonical pairs. This yields a covariance rule
under maps between phase spaces which are product maps when
viewed in canonical units.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Symp Filter Topology ContinuousLinearMap
open scoped FastCore FastNormed

variable {E F G J : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

namespace Mech

theorem push_comp (P : Bivec E) (A : E →L[ℝ] F) (B : F →L[ℝ] G) :
    Sharp.push P (B.comp A) = Sharp.push (Sharp.push P A) B := rfl

theorem push_id (P : Bivec E) : Sharp.push P (.id ℝ E) = P := rfl

theorem push_smul (P : Bivec E) (c : ℝ) (A : E →L[ℝ] F) :
    Sharp.push (c • P) A = c • Sharp.push P A :=
  ContinuousLinearMap.ext fun _ => map_smul A _ _

theorem prod_smul (P : Bivec E) (Q : Bivec F) (c : ℝ) :
    Sharp.prod (c • P) (c • Q) = c • Sharp.prod P Q := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [Sharp.prod_apply, smul_apply]
  rfl

theorem push_prod (P : Bivec E) (Q : Bivec F) (A : E →L[ℝ] G) (B : F →L[ℝ] J) :
    Sharp.push (Sharp.prod P Q) (A.prodMap B) =
      Sharp.prod (Sharp.push P A) (Sharp.push Q B) := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [Sharp.prod_apply, Sharp.push_apply]
  have hl : (a.comp (A.prodMap B)).comp (inl ℝ E F) = (a.comp (inl ℝ G J)).comp A := by
    refine ContinuousLinearMap.ext fun x => ?_
    change a (A x, B 0) = a (A x, 0)
    rw [map_zero]
  have hr : (a.comp (A.prodMap B)).comp (inr ℝ E F) = (a.comp (inr ℝ G J)).comp B := by
    refine ContinuousLinearMap.ext fun x => ?_
    change a (A 0, B x) = a (0, B x)
    rw [map_zero]
  rw [hl, hr]
  rfl

theorem push_scale (P : Bivec E) (c : ℝ) :
    Sharp.push P (c • ContinuousLinearMap.id ℝ E) = c ^ 2 • P := by
  apply ContinuousLinearMap.ext
  intro a
  rw [Sharp.push_apply, comp_smul, comp_id, map_smul,
    smul_apply, id_apply, smul_apply, sq, mul_smul]

theorem ham_cov {P : E → Bivec E} {Q : F → Bivec F}
    {x : E} {y : F} {H : E → ℝ} {K : F → ℝ} {f : E → F} {A} {c : ℝ}
    (hh : DifferentiableAt ℝ H x) (hk : DifferentiableAt ℝ K y)
    (hf : HasFDerivAt f A x) (hy : y = f x)
    (hc : c ≠ 0)
    (hp : Sharp.push (P x) A = c • Q y)
    (he : K ∘ f =ᶠ[𝓝 x] c • H) :
    Sharp.ham Q K y = A (Sharp.ham P H x) := by
  subst y
  have hd := (hk.hasFDerivAt.comp _ hf).fderiv.symm.trans (he.fderiv_eq.trans
    (hh.hasFDerivAt.const_smul c).fderiv)
  have ha := DFunLike.congr_fun hp (fderiv ℝ K (f x))
  rw [Sharp.push_apply, hd, map_smul, map_smul, smul_apply] at ha
  exact smul_right_injective F hc ha.symm

open UnitsChart

variable {d : ℕ}
local notation "Z" => Pairs d ℝ

/-- Push rule when `f` is `g × L` in canonical (`toX`) coordinates. -/
theorem phase_push {P : E → Bivec E} {Q : F → Bivec F}
    {s : E → ℝ} {t : F → ℝ} {f : E × Z → F × Z} {A}
    {x : E × Z} {y : F × Z} {c : ℝ}
    (hs : AnalyticAt ℝ s x.1) (hs0 : s x.1 ≠ 0)
    (ht : AnalyticAt ℝ t y.1) (ht0 : t y.1 ≠ 0)
    (hf : HasFDerivAt f A x) (hy : y = f x)
    (g : E →L[ℝ] F) (L : Z →L[ℝ] Z)
    (hp : Sharp.push (P x.1) g = c • Q y.1)
    (hL : Sharp.push (pairsTensor d) L = c • pairsTensor d)
    (he : f ∘ toZ s =ᶠ[𝓝 (toX s x)] toZ t ∘ (g.prodMap L)) :
    Sharp.push (phaseTensor P d s x) A = c • phaseTensor Q d t y := by
  have ex := toZ_toX (y := x) hs0
  have ey : toZ t ((g.prodMap L) (toX s x)) = y :=
    he.self_of_nhds.symm.trans (show f (toZ s (toX s x)) = y by rw [ex, hy])
  have eg : (g.prodMap L) (toX s x) = toX t y := by
    rw [← ey] at ht0 ⊢
    exact (toX_toZ (y := (g.prodMap L) (toX s x)) ht0).symm
  have d₁ := (analyticAt_toZ (y := toX s x) hs hs0).differentiableAt.hasFDerivAt
  have d₂ := (analyticAt_toZ (y := toX t y) ht ht0).differentiableAt.hasFDerivAt
  rw [← eg] at d₂
  rw [← ex] at hf
  have hd := (hf.comp _ d₁).fderiv.symm.trans
    (he.fderiv_eq.trans (d₂.comp _ (g.prodMap L).hasFDerivAt).fderiv)
  rw [eg] at hd
  rw [phaseTensor, ← push_comp, hd, push_comp, push_prod, hp, hL, prod_smul, push_smul]
  rfl

end Mech
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Covariance through flows

The infinitesimal relation may be assumed only on *twin points*
in neighborhoods of interest. In particular we can allow a symmetry
to depend on the test points. We use this criterion for the whole
diagonal symmetry group (including scaling).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter
open scoped FastCore

variable {ι : Type} {l : Filter ι}

namespace Mech

variable {D : Dim}

/-- Homogeneity of a phase Hamiltonian, in normalized dimensionless coordinates. -/
@[expose] def Symmetric (H : LGerm l D.phaseDom ℝ) : Prop :=
  ∀ᶠ z in (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter, ∀ g : D.Symmetry,
    g.Diag → z.2.2 = g.nPhase z.2.1 →
      H.rep z.1 z.2.2 = g.action * H.rep z.1 z.2.1

variable {s : ι → NBScale D} {u : (NGerm D l ℝ)ˣ} {H : LGerm l D.phaseDom ℝ}

theorem symmetric_iff {φ} (hp : H.Rep φ) :
    Symmetric H ↔
      ∀ᶠ z in (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter, ∀ g : D.Symmetry,
        g.Diag → z.2.2 = g.nPhase z.2.1 →
          φ z.1 z.2.2 = g.action * φ z.1 z.2.1 := by
  refine eventually_congr ?_
  filter_upwards [ADom.tendsto_left.eventually hp.rep_eq,
    ADom.tendsto_right.eventually hp.rep_eq] with z he₁ he₂
  rw [he₁, he₂]

open Symp Topology UnitsChart

theorem thick_graph {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {d : ADom ι (E × F)} {P : ι × E × F → Prop}
    (h : ∀ᶠ z in d.filter, P z) :
    ∀ᶠ z in d.filter, ∀ g : E → F, Continuous g → z.2.2 = g z.2.1 →
      ∀ᶠ x in 𝓝 z.2.1, P (z.1, x, g x) := by
  filter_upwards [d.thick h] with z h g hg he
  have ht := tendsto_id.prodMk_nhds (hg.tendsto z.2.1)
  rw [← he] at ht
  exact ht.eventually h

theorem tendsto_phase_pair :
    Tendsto (fun z => (z.1, z.2.1.1, z.2.2.1))
      (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter
      (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter := by
  refine ADom.tendsto_local_map (g := fun z : D.NPhase × D.NPhase => (z.1.1, z.2.1))
    (S := D.phaseDom ×ˢ D.phaseDom) (T := D.nbDom ×ˢ D.nbDom) (u := l) (l := l)
    (ρ := id) tendsto_id ?_ ?_
  · exact fun _ _ => (continuous_fst.fst.prodMk continuous_snd.fst).continuousAt
  · exact fun _ h => ⟨h.1.1, h.2.1⟩

theorem Symmetric.ham (hH : Symmetric H) (hs : NBScale.Valid s l)
    (hu : NB.Invariant 1 (u : NGerm D l ℝ)) :
    let X := (hs.tensor.phase D.d u).ham H
    ∀ᶠ z in (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter, ∀ g : D.Symmetry,
      g.Diag → z.2.2 = g.nPhase z.2.1 →
        X.rep z.1 z.2.2 = g.nPhase (X.rep z.1 z.2.1) := by
  have heq := ((hs.tensor_rep.phase D.d u.val.rep_ok).ham H.rep_ok).rep_eq.and H.analytic_rep
  have h := (ph_tendsto D.d).eventually (hs.good.and (u.val.analytic_rep.and u.val.rep_ok.unitOK))
  filter_upwards [ADom.tendsto_left.eventually heq, ADom.tendsto_right.eventually heq,
    ADom.tendsto_left.eventually h, ADom.tendsto_right.eventually h,
    tendsto_phase_pair.eventually (thick_graph hu), thick_graph hH]
    with z hx hy hx' hy' hu hh g hg he
  rw [hx.1, hy.1]
  refine ham_cov hx.2.differentiableAt hy.2.differentiableAt g.nPhase.hasFDerivAt he
    (pow_ne_zero 2 g.pos.ne') ?_
    ((hh _ g.nPhase.continuous he).mono fun _ h => h g hg rfl)
  have hb : z.2.2.1 = g.nb z.2.1.1 := congrArg Prod.fst he
  have ht := hx'.1.tensor_nb hg
  rw [← hb] at ht
  refine phase_push hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1 g.nPhase.hasFDerivAt he g.nb
    _ ht (push_scale _ g.factor) ?_
  filter_upwards [(continuous_fst.tendsto _).eventually
    (hu g.nb g.nb.continuous hb)] with w hu
  have hv := hu g hg rfl
  rw [zpow_one, smul_eq_mul] at hv
  refine Prod.ext rfl ?_
  change _ = (u.val.rep z.1 (g.nb w.1))⁻¹ • g.factor • w.2
  rw [hv, mul_inv_rev, mul_smul, inv_smul_smul₀ g.pos.ne']
  rfl

theorem Symmetric.twin_path (hH : Symmetric H) (hs : NBScale.Valid s l)
    (hu : NB.Invariant 1 (u : NGerm D l ℝ))
    (hc : GComplete ((hs.tensor.phase D.d u).ham H))
    {P} (hp : hc.path.Rep P) (T : ℝ) :
    ∀ᶠ z in (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter, ∀ g : D.Symmetry,
      g.Diag → z.2.2 = g.nPhase z.2.1 →
        ∀ t, |t| ≤ T → P z.1 (t, z.2.2) = g.nPhase (P z.1 (t, z.2.1)) :=
  hc.twin_path (Γ := D.Symmetry) hc (fun _ g => g.nPhase) (fun _ g => g.Diag) (hH.ham hs hu) hp hp T

end Mech

theorem NB.Invariant.twin_path {D : Dim} {s : ι → NBScale D} {H : NGerm D l ℝ}
    (hH : NB.Invariant 2 H) (hs : NBScale.Valid s l)
    (hc : GComplete (hs.tensor.ham H))
    {P} (hp : hc.path.Rep P) (T : ℝ) :
    ∀ᶠ z in (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter, ∀ g : D.Symmetry,
      g.Diag → z.2.2 = g.nb z.2.1 →
        ∀ t, |t| ≤ T → P z.1 (t, z.2.2) = g.nb (P z.1 (t, z.2.1)) := by
  refine hc.twin_path (Γ := D.Symmetry) hc (fun _ g => g.nb) (fun _ g => g.Diag) ?_ hp hp T
  simpa only [sub_self, zpow_zero, one_smul] using hH.ham_cov hs

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Normalized phase and ordinary leaves

`D.NPhase` is an extended space with parameters, on which the
bivector for normalized calculations is analytic locally even with
zero coupling. It is pushed from ordinary phase on each leaf of
constant parameters. With nonzero coupling this is the inverse
of the ordinary symplectic form there.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Symp
open scoped Topology FastNormed FastBox FastCore

set_option maxSynthPendingDepth 3

variable {D : Dim}

theorem Dim.boxTensor_eq {lam : ℝ} (hlam : lam ≠ 0) :
    D.boxTensor lam = (D.boxForm lam).inverse := by
  rw [boxTensor, boxForm, baseTensor_eq hlam]
  apply ContinuousLinearMap.ext
  intro a
  rw [inverse_prodForm (D.baseForm_isSymp hlam) (pairsForm_isSymp _), Sharp.prod_apply]
  rfl

namespace NBScale

/-- Conditions for changing from normalized to ordinary coordinates locally. -/
structure PhaseGood (s : NBScale D) (u : D.NB → ℝ) (x : D.NPhase) : Prop where
  pos : s.Pos
  good : s.Good x.1
  analytic : AnalyticAt ℝ u x.1
  ne : u x.1 ≠ 0

variable {s : NBScale D} {u : D.NB → ℝ} {r : D.NBPar} {b : D.Box} {x : D.NPhase}

theorem PhaseGood.eventually (h : PhaseGood s u x) :
    ∀ᶠ y in 𝓝 x, PhaseGood s u y := by
  filter_upwards [(continuous_fst.tendsto x).eventually
    (h.good.eventually.and (h.analytic.eventually_analyticAt.and
       (h.analytic.continuousAt.eventually_ne h.ne)))]
    with y hy
  exact ⟨h.pos, hy.1, hy.2.1, hy.2.2⟩

theorem PhaseGood.analytic_box (h : PhaseGood s u x) :
    AnalyticAt ℝ (s.box u) x := by
  exact (h.good.analytic_base.comp analyticAt_fst).prod
    ((h.analytic.comp analyticAt_fst).smul analyticAt_snd)

theorem PhaseGood.boxPack_box (h : PhaseGood s u x) :
    s.boxPack u (s.par x.1) (s.box u x) = x := by
  simp only [box, boxPack, h.good.pack_base h.pos, inv_smul_smul₀ h.ne]

theorem Pos.box_boxPack (hs : s.Pos) (hb : (s.phys r).Good s.idx b.1)
    (hu : u (s.pack r b.1) ≠ 0) :
    s.box u (s.boxPack u r b) = b := by
  exact Prod.ext (hs.base_pack hb) (smul_inv_smul₀ hu _)

theorem analytic_boxPack (hb : (s.phys r).Good s.idx b.1)
    (ha : AnalyticAt ℝ u (s.pack r b.1)) (hu : u (s.pack r b.1) ≠ 0) :
    AnalyticAt ℝ (s.boxPack u r) b := by
  have h := (analytic_pack hb).comp (analyticAt_fst (p := b))
  exact h.prod (((AnalyticAt.comp (f := s.pack r ∘ Prod.fst) ha h).inv hu).smul analyticAt_snd)

theorem PhaseGood.analytic_boxPack (h : PhaseGood s u x) :
    AnalyticAt ℝ (s.boxPack u (s.par x.1)) (s.box u x) := by
  have he : s.pack (s.par x.1) (s.box u x).1 = x.1 := h.good.pack_base h.pos
  exact NBScale.analytic_boxPack h.good.inputs (he.symm ▸ h.analytic) (he.symm ▸ h.ne)

theorem PhaseGood.pack_nhds (h : PhaseGood s u x) :
    ∀ᶠ b in 𝓝 (s.box u x),
      s.par (s.boxPack u (s.par x.1) b).1 = s.par x.1 ∧
      s.box u (s.boxPack u (s.par x.1) b) = b := by
  have ht := h.analytic_boxPack.continuousAt.fst.tendsto
  rw [h.boxPack_box] at ht
  filter_upwards [(continuous_fst.tendsto _).eventually (fiber_eventually h.good.inputs),
    ht.eventually (h.analytic.continuousAt.eventually_ne h.ne)] with b hb hu
  exact ⟨h.pos.par_pack hb, h.pos.box_boxPack hb hu⟩

private theorem chain {E F G : Type} [FastBox E] [FastBox F] [FastBox G]
    {f : E → F} {g : F → G} {x y f' g'}
    (hf : HasFDerivAt f f' x) (he : f x = y) (hg : HasFDerivAt g g' y) :
    fderiv ℝ (g ∘ f) x = g'.comp f' := by subst y; exact (hg.comp x hf).fderiv

open UnitsChart

theorem PhaseGood.box_tensor (h : PhaseGood s u x) :
    phaseTensor s.tensor D.d u x =
      Sharp.push (D.boxTensor (s.lam x.1))
        (fderiv ℝ (s.boxPack u (s.par x.1)) (s.box u x)) := by
  have db := HasFDerivAt.prodMap (s.box u x)
    (analytic_pack h.good.inputs).differentiableAt.hasFDerivAt (hasFDerivAt_id _)
  have dz := (analyticAt_toZ (y := toX u x) h.analytic h.ne).differentiableAt.hasFDerivAt
  have he : Prod.map (s.pack (s.par x.1)) id (s.box u x) = toX u x :=
    Prod.ext (h.good.pack_base h.pos) rfl
  rw [show s.boxPack u _ = UnitsChart.toZ u ∘ Prod.map (s.pack (s.par x.1)) id from rfl,
    chain db he dz, Dim.boxTensor, Mech.push_comp, Mech.push_prod, Mech.push_id]
  rfl

theorem PhaseGood.ham (h : PhaseGood s u x) (hlam : s.lam x.1 ≠ 0)
    {H : D.NPhase → ℝ} (hf : DifferentiableAt ℝ H x) :
    Sharp.ham (phaseTensor s.tensor D.d u) H x =
      fderiv ℝ (s.boxPack u (s.par x.1)) (s.box u x)
        (Symp.ham (fun _ => D.boxForm (s.lam x.1))
          (H ∘ s.boxPack u (s.par x.1)) (s.box u x)) := by
  rw [Sharp.ham, Symp.ham, h.box_tensor, Dim.boxTensor_eq hlam, Sharp.push_apply,
    chain h.analytic_boxPack.differentiableAt.hasFDerivAt h.boxPack_box hf.hasFDerivAt]

theorem PhaseGood.ham_par (h : PhaseGood s u x) (H : D.NPhase → ℝ) :
    fderiv ℝ (fun y : D.NPhase => s.par y.1) x
      (Sharp.ham (phaseTensor s.tensor D.d u) H x) = 0 := by
  have hd := chain h.analytic_boxPack.differentiableAt.hasFDerivAt h.boxPack_box
    (h.good.analytic_par.comp analyticAt_fst).differentiableAt.hasFDerivAt
  have he : (s.par ∘ Prod.fst) ∘ s.boxPack u (s.par x.1) =ᶠ[𝓝 (s.box u x)] fun _ => s.par x.1 :=
    h.pack_nhds.mono fun _ h => h.1
  change fderiv ℝ (s.par ∘ Prod.fst) _ _ = _
  rw [Sharp.ham, h.box_tensor, Sharp.push_apply, ← ContinuousLinearMap.comp_apply, ← hd,
    he.fderiv_eq, fderiv_fun_const]
  rfl

theorem PhaseGood.ham_box (h : PhaseGood s u x) (hlam : s.lam x.1 ≠ 0)
    {H : D.NPhase → ℝ} (hf : DifferentiableAt ℝ H x) :
    fderiv ℝ (s.box u) x (Sharp.ham (phaseTensor s.tensor D.d u) H x) =
      Symp.ham (fun _ => D.boxForm (s.lam x.1))
        (H ∘ s.boxPack u (s.par x.1)) (s.box u x) := by
  have hd := chain h.analytic_boxPack.differentiableAt.hasFDerivAt h.boxPack_box
    h.analytic_box.differentiableAt.hasFDerivAt
  have he : s.box u ∘ s.boxPack u (s.par x.1) =ᶠ[𝓝 (s.box u x)] id :=
    h.pack_nhds.mono fun _ h => h.2
  rw [h.ham hlam hf, ← ContinuousLinearMap.comp_apply, ← hd,
    he.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]

variable {g : D.Symmetry}

theorem PhaseGood.box_symm (h : PhaseGood s u x) (hg : g.Diag)
    (hu : u (g.nb x.1) = g.factor * u x.1) :
    s.box u (g.nPhase x) = g.box (s.box u x) := by
  rw [Dim.Symmetry.nPhase_apply]
  simp only [box, h.good.base_nb hg, hu, mul_smul]
  rfl

theorem boxPack_symm (hb : (s.phys r).Good s.idx b.1) (hg : g.Diag)
    (hu : u (g.nb (s.pack r b.1)) = g.factor * u (s.pack r b.1)) :
    s.boxPack u (g.nbPar r) (g.box b) = g.nPhase (s.boxPack u r b) := by
  have he : s.pack (g.nbPar r) (g.box b).1 = g.nb (s.pack r b.1) := pack_nb hb hg
  refine Prod.ext he ?_
  change (u (s.pack (g.nbPar r) (g.box b).1))⁻¹ • g.factor • b.2 =
    (u (s.pack r b.1))⁻¹ • b.2
  rw [he, hu, mul_inv_rev, mul_smul, inv_smul_smul₀ g.pos.ne']

end NBScale
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Gauge group properties and naturality at a processing bench
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model

open Filter Mech
open scoped FastCore

variable {D : Dim} {ι κ : Type} {l : Filter ι} {M : Model D l}
    {f : (LGEnd l D.phaseDom)ˣ} {u : Filter κ} {ρ : κ → ι} {H : NHam D l}

theorem Weight.complete_gauge (h : M.Weight (-0.0002) H) : GComplete (M.field H) :=
  h.complete (by norm_num)

theorem Gauge.inv (hf : M.Gauge f) : M.Gauge f⁻¹ := by
  induction hf with
  | one => rw [inv_one]; exact .one
  | mul _ _ ih ik => rw [mul_inv_rev]; exact ik.mul ih
  | exp h => rw [← exp_neg h.complete_gauge]; exact .exp h.neg

theorem Gauge.reindex (hf : M.Gauge f) (h : Tendsto ρ u l) :
    (M.reindex h).Gauge (Units.map (LMap.reidxHom h) f) := by
  induction hf with
  | one => rw [map_one]; exact .one
  | mul _ _ ih ik => rw [map_mul]; exact ih.mul ik
  | @exp H hH =>
    have e : Units.map (LMap.reidxHom h) (M.exp H) = (M.reindex h).exp (H.reidx h) :=
      Units.ext (reidx_exp hH.complete_gauge h)
    rw [e]
    exact .exp (hH.reidx h)

open PolyHam

variable {a : LGerm l D.phaseDom ℝ}

private theorem symmetric_sum {A : Type} {s : Finset A} {f : A → LGerm l D.phaseDom ℝ}
    (h : ∀ i ∈ s, Mech.Symmetric (f i)) : Mech.Symmetric (∑ i ∈ s, f i) := by
  refine Finset.sum_induction _ Mech.Symmetric ?_ ?_ h
  · intro x y hx hy
    apply (symmetric_iff (x.rep_ok.add y.rep_ok)).mpr
    filter_upwards [hx, hy] with z hx hy g hg he
    rw [hx g hg he, hy g hg he, mul_add]
  · exact (symmetric_iff AGerm.zero_rep).mpr
      (Eventually.of_forall fun _ _ _ _ => (mul_zero _).symm)

private theorem symmetric_poly (h : Mech.Symmetric a) (m : Index D.d) (s : Finset (Axis D.d)) :
    Mech.Symmetric (a * ∏ i ∈ s, (zpos i) ^ (m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [Finset.prod_empty, mul_one]
  | @insert i _ hi ih =>
    rw [Finset.prod_insert hi, mul_left_comm]
    apply (symmetric_iff (((zpos_rep i).pow (m i)).mul (AGerm.rep_ok _))).mpr
    filter_upwards [ih] with z ih g hg he
    have he₂ : z.2.2.2 = z.2.1.2 := by rw [he]; rfl
    rw [ih g hg he, he₂, mul_left_comm]

private theorem pure_symmetric {f} {p} (h : M.Pure p f) :
    Mech.Symmetric (f.onPh D.d) := by
  refine (symmetric_iff (f.rep_ok.onPh D.d)).mpr ?_
  filter_upwards [tendsto_phase_pair.eventually h.invariant] with z h g hg he
  have hb : z.2.2.1 = g.nb z.2.1.1 := congrArg Prod.fst he
  exact h g hg hb

theorem Weight.symmetric {p : ℝ} (h : M.Weight p H) :
    Mech.Symmetric (PolyHam.evalPh M.s H) := by
  rw [as_sum_nmono M.s H, map_sum]
  apply symmetric_sum
  intro m _
  by_cases hm : m = 0
  · subst m
    rw [nmono_def, factor_ncoeff, MvPolynomial.monomial_zero', evalPh_C]
    exact pure_symmetric h.base
  · rw [evalPh_nmono]
    apply symmetric_poly
    simp only [← AGerm.onPhAlg_apply, ← map_pow, ← map_mul]
    exact pure_symmetric (h.offsets m hm).to_pure

open Symp Set

theorem phaseGood (M : Model D l) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter, (M.nb z.1).PhaseGood (M.sFun z.1) z.2 := by
  filter_upwards [ADom.tendsto_local_fst.eventually M.valid.pos,
    (ph_tendsto D.d).eventually (M.valid.good.and
      (M.s_rep.analytic.and M.s_rep.unitOK))] with z hz hg
  exact ⟨hz, hg.1, hg.2.1, hg.2.2.1⟩

theorem sharp_rep {H : NHam D l} :
    (M.field H).Rep (fun i => Sharp.ham (phaseTensor (M.nb i).tensor D.d (M.sFun i))
      ((evalPh M.s H).rep i)) :=
  (M.valid.tensor_rep.phase D.d M.s_rep).ham (evalPh M.s H).rep_ok

/-- A trajectory on times [0,1], satisfying the ordinary phase conditions. -/
structure PhasePath (s : NBScale D) (σ : D.NB → ℝ) (H : D.NPhase → ℝ)
    (x : D.NPhase) (p : ℝ → D.NPhase) : Prop
    extends GComplete.Traj (Sharp.ham (phaseTensor s.tensor D.d σ) H) x (Icc 0 1) p where
  good {t} : t ∈ Icc (0 : ℝ) 1 → s.PhaseGood σ (p t)
  ham {t} : t ∈ Icc (0 : ℝ) 1 → AnalyticAt ℝ H (p t)

theorem PhasePath.par {s : NBScale D} {σ H x p} (h : PhasePath s σ H x p) :
    ∀ t ∈ Icc (0 : ℝ) 1, s.par (p t).1 = s.par x.1 := by
  refine h.toTraj.const (fun y => s.par y.1) fun t ht => ?_
  have hg := h.good ht
  rw [← hg.ham_par H]
  exact (hg.good.analytic_par.comp analyticAt_fst).differentiableAt.hasFDerivAt.comp_hasDerivAt _
    (h.deriv ht)

theorem phasePath (h : GComplete (M.field H)) {P} (hp : h.path.Rep P) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      PhasePath (M.nb z.1) (M.sFun z.1) ((evalPh M.s H).rep z.1) z.2
        (fun t => P z.1 (t, z.2)) := by
  have hk : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  filter_upwards [h.traj hp sharp_rep hk, h.along hp hk M.phaseGood,
    h.along hp hk (evalPh M.s H).analytic_rep] with z ht hg hh
  exact ⟨ht, hg _, hh _⟩

theorem Gauge.par (hf : M.Gauge f) {φ} (hr : f.val.Rep φ) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter,
      (M.nb z.1).par (φ z.1 z.2).1 = (M.nb z.1).par z.2.1 := by
  induction hf generalizing φ with
  | one =>
    filter_upwards [hr.eventually LMap.one_rep] with z e
    rw [e]
    rfl
  | @mul f g _ _ ih ik =>
    filter_upwards [hr.eventually (f.val.rep_ok.mul g.val.rep_ok), ik g.val.rep_ok,
      g.val.rep_ok.tendsto.eventually (ih f.val.rep_ok)] with z e h k
    rw [e]
    exact k.trans h
  | exp h =>
    have hc := h.complete_gauge
    have hp := hc.path.rep_ok
    filter_upwards [hr.eventually (hc.path_one hp), phasePath hc hp] with z e h
    rw [e]
    exact h.par 1 (right_mem_Icc.mpr zero_le_one)

theorem Gauge.equivariant (hf : M.Gauge f) {φ} (hr : f.val.Rep φ) :
    ∀ᶠ z in (ADom.local l (D.phaseDom ×ˢ D.phaseDom)).filter, ∀ g : D.Symmetry,
      g.Diag → z.2.2 = g.nPhase z.2.1 → φ z.1 z.2.2 = g.nPhase (φ z.1 z.2.1) := by
  induction hf generalizing φ with
  | one =>
    have e := hr.eventually LMap.one_rep
    filter_upwards [ADom.tendsto_left.eventually e, ADom.tendsto_right.eventually e]
      with z e₁ e₂ g hg he
    rw [e₁, e₂]
    exact he
  | @mul f g _ _ ih ik =>
    have e := hr.eventually (f.val.rep_ok.mul g.val.rep_ok)
    filter_upwards [ADom.tendsto_left.eventually e, ADom.tendsto_right.eventually e,
      ik g.val.rep_ok, g.val.rep_ok.tendsto_pair.eventually (ih f.val.rep_ok)]
      with z e₁ e₂ h k g hg he
    rw [e₁, e₂]
    exact k g hg (h g hg he)
  | exp h =>
    have hc := h.complete_gauge
    have hp := hc.path.rep_ok
    have e := hr.eventually (hc.path_one hp)
    have ht := h.symmetric.twin_path M.valid M.invariant_s hc hp 1
    filter_upwards [ADom.tendsto_left.eventually e, ADom.tendsto_right.eventually e, ht]
      with z e₁ e₂ h g hg he
    rw [e₁, e₂]
    exact h g hg he 1 (abs_one (α := ℝ)).le

theorem Gauge.natural (hf : M.Gauge f) (qPhys : ι → ℝ) :
    Natural (M.bench qPhys) f.val := by
  have h := hf.par f.val.rep_ok
  filter_upwards [ADom.tendsto_left.eventually h, ADom.tendsto_right.eventually h,
    hf.equivariant f.val.rep_ok] with z h k he a b
  exact ⟨(congrArg Prod.fst h).trans a, (congrArg Prod.fst k).trans b,
    congrArg (M.nb z.1).phys h, congrArg (M.nb z.1).phys k, he⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
