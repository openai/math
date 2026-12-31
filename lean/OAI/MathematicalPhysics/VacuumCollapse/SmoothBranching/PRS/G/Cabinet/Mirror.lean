module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.LocalUnq
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Constructing the compatible seam coordinates

Seam coordinates in `Cabinet.Ribbon`. Once we
have caps with matching seam data, local vacuum uniqueness gives
isometry germs across the seam. To get a *family* of coordinates, it
suffices to reflect chosen coordinates in the seam using this isometry.

For this we need control of the isometry (smooth dependence).
We don't have to show the germ itself admits *isometric* extensions
of uniform size; all we need is ordinary smooth extensions which we
get by integrating the isometry equations just along one axis.
This is only used at intermediate radii, as in the two special
coordinate regions (core and static tail) we use explicit coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet

set_option autoImplicit false

noncomputable section

section
namespace Mirror
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter TopologicalSpace
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Coord CapWing

variable {X : Type} [TopologicalSpace X]

/-! ## Reflecting through the seam

We work with metric fields g (plus/in) and h (minus/out).
The germ `mirror` is defined by ODE. Show it recovers any
isometry germ fixing the seam and reversing sides. We only use it
over a horizontal part of the seam. -/

/-- Isometry fixing horizontal seam and reversing time. -/
structure Reflection (g h : V 4 → Mat 4 4) (f : V 4 → V 4) (y : V 3) : Prop where
  fixes : f ∘ tx 0 =ᶠ[𝓝 y] tx 0
  smooth : ∀ᶠ p in 𝓝 (tx 0 y), ContDiffAt ℝ ∞ f p
  pull : g =ᶠ[𝓝 (tx 0 y)] pullback f h
  neg : jacmat f (tx 0 y) 0 0 < 0

open _root_.Matrix

lemma lip_cd : ContDiff ℝ ∞ (tx 0 : V 3 → V 4) :=
  contDiff_const.tx contDiff_id

lemma block {f : V 4 → V 4} {y : V 3} (hf : DifferentiableAt ℝ f (tx 0 y))
    (he : f ∘ tx 0 =ᶠ[𝓝 y] tx 0) :
    SliceJac (jacmat f (tx 0 y)) (1 : Mat 3 3) := by
  simpa only [jacmat_id] using sliceJac (ψ := id) hf he

abbrev e (j : Fin 4) : V 4 := Pi.single j 1

def cols (c : Fin 4 → V 4) : Mat 4 4 := of fun i j => c j i

lemma eq_cols {A : Mat 4 4} {c} (h : ∀ j, A *ᵥ e j = c j) : A = cols c :=
  ext fun i j => by
    have hj := h j; rw [e, mulVec_single_one] at hj; exact congrFun hj i

lemma cols_cd : ContDiff ℝ ∞ cols := by
  rw [contDiff_iff_contDiffAt]; intro C
  exact contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_id j) i

/-- Candidate Jacobian from knowledge of the map on the seam
and the action on the future normal. -/
def initial (G H : Mat 4 4) : Mat 4 4 :=
  cols fun j =>
    let a := e j 0 / sliceNormal G 0
    (e j - a • sliceNormal G) + a • (-sliceNormal H)

lemma initial_cd {G H : Mat 4 4} (hg : Sliced G) (hh : Sliced H) :
    ContDiffAt ℝ ∞ (fun z => initial z.1 z.2) (G, H) := by
  have hu := (contDiffAt_fst (p := (G, H)) (n := ∞)).sliceNormal hg
  have hv := (contDiffAt_snd (p := (G, H)) (n := ∞)).sliceNormal hh
  unfold initial
  apply cols_cd.contDiffAt.comp (f := fun z : Mat 4 4 × Mat 4 4 => fun j =>
    let a := e j 0 / sliceNormal z.1 0
    (e j - a • sliceNormal z.1) + a • (-sliceNormal z.2))
  apply contDiffAt_pi.mpr; intro j
  have ha := (contDiffAt_const (c := e j 0)).div (contDiffAt_pi.mp hu 0)
    hg.sliceNormal_time.2.ne'
  exact (contDiffAt_const.sub (ha.smul hu)).add (ha.smul hv.neg)

namespace Reflection

variable {g h : V 4 → Mat 4 4} {f : V 4 → V 4} {y : V 3} (hf : Reflection g h f y)
include hf

lemma cd : ContDiffAt ℝ ∞ f (tx 0 y) := hf.smooth.self_of_nhds

lemma fix : f (tx 0 y) = tx 0 y := hf.fixes.eq_of_nhds

lemma eventually : ∀ᶠ z in 𝓝 y, Reflection g h f z := by
  have hc := lip_cd.continuous.continuousAt (x := y)
  have hj := ((hf.cd.jacmat (r := ∞) (by simp)).continuousAt.matrix_elem 0 0).comp hc
  filter_upwards [hf.fixes.eventuallyEq_nhds,
    hc.eventually (eventually_eventually_nhds.mpr hf.smooth),
    hc.eventually hf.pull.eventuallyEq_nhds, hj.eventually (gt_mem_nhds hf.neg)]
    with _ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

lemma jac_eq (hh : Sliced (h (tx 0 y))) :
    jacmat f (tx 0 y) = initial (g (tx 0 y)) (h (tx 0 y)) := by
  have eq := hf.pull.eq_of_nhds
  rw [pullback, hf.fix] at eq
  have hb := block (hf.cd.differentiableAt (by simp)) hf.fixes
  have hd : (jacmat f (tx 0 y)).det ≠ 0 := by rw [hb.det, det_one, mul_one]; exact hf.neg.ne
  have hs : Sliced (g (tx 0 y)) := eq.symm ▸ hb.sliced hh hd
  have hu := hb.sliceNormal_pull_neg hh hd hf.neg
  rw [← eq] at hu
  have horiz (v : V 4) (hv : v 0 = 0) : jacmat f (tx 0 y) *ᵥ v = v := by
    rw [← tx_sp v, hv, ← sliceIncl_mulVec (sp v), mulVec_mulVec, hb, Matrix.mul_one]
  refine eq_cols fun j => ?_
  set a := e j 0 / sliceNormal (g (tx 0 y)) 0
  let u := a • sliceNormal (g (tx 0 y))
  have hv : (e j - u) 0 = 0 := by
    unfold u a
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hs.sliceNormal_time.2.ne', sub_self]
  conv_lhs => rw [← sub_add_cancel (e j) u, mulVec_add, horiz _ hv]
  rw [show u = _ from rfl, mulVec_smul, hu]

end Reflection

abbrev State := V 4 × V 4 × Mat 4 4

/-- Transport of the isometry's one-jet along vertical lines. -/
def rhs (g h : V 4 → Mat 4 4) (z : ℝ × State) : State :=
  let p := z.2.1
  let q := z.2.2.1
  let J := z.2.2.2
  let u := e 0
  (u, J *ᵥ u, cols fun j =>
    J *ᵥ christApply g p u (e j) - christApply h q (J *ᵥ u) (J *ᵥ e j))

lemma rhs_tends {ι : Type} {l : Filter ι} {g h : V 4 → Mat 4 4} {g' h' : ι → V 4 → Mat 4 4}
    {z : ℝ × State}
    (hg : TendsCAt ∞ l g' g z.2.1) (hh : TendsCAt ∞ l h' h z.2.2.1)
    (dg : (g z.2.1).det ≠ 0) (dh : (h z.2.2.1).det ≠ 0) :
    TendsCAt ∞ l (fun i => rhs (g' i) (h' i)) (rhs g h) z := by
  have hb j : ContDiffAt ℝ ∞ (fun z => z.2.2.2 *ᵥ e j) z :=
    contDiffAt_snd.snd.snd.matrix_mulVec contDiffAt_const
  refine tendsCAt_fixed.prodMk ((hb 0).tendsCAt.prodMk ?_)
  let C (g h : V 4 → Mat 4 4) (z : ℝ × State) :=
    fun j => z.2.2.2 *ᵥ christApply g z.2.1 (e 0) (e j) -
      christApply h z.2.2.1 (z.2.2.2 *ᵥ e 0) (z.2.2.2 *ᵥ e j)
  suffices hc : TendsCAt ∞ l (fun i => C (g' i) (h' i)) (C g h) z from
    hc.post cols_cd.contDiffAt
  apply TendsCAt.pi; intro j
  have h1 := ((tendsCAt_snd (p := z)).fst.prodMk
    (tendsCAt_fixed.prodMk tendsCAt_fixed)).andThen
      (hg.christApply (k := ∞) (by simp) dg (e 0) (e j))
  have h2 := (tendsCAt_snd.snd.fst.prodMk
    ((hb 0).tendsCAt.prodMk (hb j).tendsCAt)).andThen
      (hh.christApply (k := ∞) (by simp) dh _ _)
  exact ((tendsCAt_snd.snd.snd.prodMk h1).post
    (contDiffAt_fst.matrix_mulVec contDiffAt_snd)).sub h2

lemma vert_hd (t : ℝ) (y : V 3) : HasDerivAt (fun u => tx u y) (e 0) t := by
  rw [show e 0 = tx 1 0 by ext j; cases j using Fin.cases <;> simp [e]]
  exact (hasDerivAt_id' t).tx (hasDerivAt_const t y)

section

variable (g h : V 4 → Mat 4 4)

def start (p : V 4) : ℝ × State × ℝ :=
  let q := tx 0 (sp p)
  (0, (q, q, initial (g q) (h q)), p 0)

def mirror (p : V 4) :=
  ((odeC (rhs g h)).flowMap (start g h p)).2.1

def graph (f : V 4 → V 4) (y : V 3) (u : ℝ) : State :=
  let p := tx u y
  (p, f p, jacmat f p)

variable [CurvatureAPI] {g h} {f : V 4 → V 4} {y : V 3}

lemma graph_hd {u : ℝ}
    (hf : ContDiffAt ℝ ∞ f (tx u y)) (he : g =ᶠ[𝓝 (tx u y)] pullback f h)
    (hg : IsMetricAt ∞ g (tx u y)) (hh : IsMetricAt ∞ h (f (tx u y))) :
    ContDiffAt ℝ 1 (rhs g h) (u, graph f y u) ∧
    HasDerivAt (graph f y) (rhs g h (u, graph f y u)) u := by
  refine ⟨(rhs_tends (l := 𝓝 y) (z := (u, graph f y u)) (g := g) (h := h)
    hg.contDiffAt.tendsCAt hh.contDiffAt.tendsCAt
    hg.det_ne hh.det_ne).contDiffAt.of_le (by simp), ?_⟩
  have hd := hg.det_ne
  rw [he.eq_of_nhds, pullback, pull_det_ne_iff] at hd
  have dv := vert_hd u y
  have df := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u dv
  have hj := ((hf.jacmat (r := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt u dv
  rw [← jacmat_mulVec] at df
  refine dv.prodMk (df.prodMk (hj.congr_deriv (eq_cols ?_)))
  intro j
  simp only [graph]
  rw [christApply_congr he,
    (hh.of_le (by simp)).christApply_pullback (hf.of_le (by decide)) hd.2]
  exact (add_sub_cancel_left ..).symm

omit [CurvatureAPI] in
lemma lip_tends (y : V 3) : Tendsto sp (𝓝 (tx 0 y)) (𝓝 y) :=
  sp_tx 0 y ▸ continuous_sp.continuousAt

/-- ODE recovers a given cross-seam isometry. -/
lemma Reflection.mirror_eq (hf : Reflection g h f y)
    (hg : ∀ᶠ p in 𝓝 (tx 0 y), IsMetricAt ∞ g p)
    (hh : ∀ᶠ p in 𝓝 (tx 0 y), IsMetricAt ∞ h p ∧ Sliced (h p)) :
    mirror g h =ᶠ[𝓝 (tx 0 y)] f := by
  have hs : ∀ᶠ p in 𝓝 (tx 0 y), (odeC (rhs g h)).Sol (graph f (sp p)) (uIcc 0 (p 0)) := by
    apply Evolution.eventually_uIcc tendsto_const_nhds t_cd.continuous.continuousAt
    intro u hu
    simp only [tx_zero, uIcc_self, mem_singleton_iff] at hu; subst u
    rw [← nhds_prod_eq]
    have ht := (continuous_snd.tx continuous_fst.sp).continuousAt (x := (tx 0 y, 0))
    simp only [ContinuousAt, sp_tx] at ht
    have hc := hf.cd.continuousAt
    rw [ContinuousAt, hf.fix] at hc
    filter_upwards [ht.eventually hf.smooth, ht.eventually hf.pull.eventuallyEq_nhds,
      ht.eventually hg, (hc.comp ht).eventually hh]
      with _ h1 h2 h3 h4
    have hd := graph_hd h1 h2 h3 h4.1
    exact ⟨hd.1, hd.2.hasDerivWithinAt⟩
  filter_upwards [hs, (lip_tends y).eventually hf.eventually,
    (lip_cd.continuous.continuousAt.tendsto.comp (lip_tends y)).eventually hh]
    with p hs hr hh
  have h := congrArg (fun z => z.2.1)
    ((odeC_good _).eq_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc)
  simpa only [graph, hr.fix, hr.jac_eq hh.2, tx_sp] using! h

end

/-- Smooth dependence of the local ODE through the initial time. -/
lemma through_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : X → ℝ × E → E} {x : X} {s : ℝ} {p : E} (hv : Through v x (s, p)) :
    Through (fun y => (odeC (v y)).flowMap) x (s, p, s) := by
  let F y := odeC (v y)
  have rule {y s p t} (hl : (F y).Lives s p t) (h : ∀ u ∈ uIcc s t,
      Through v y (u, (F y).flow s p u)) :
      TendsCAt ∞ (𝓝 y) (fun y => (F y).flowMap) (F y).flowMap (s, p, t) ∧
      ∀ᶠ z in 𝓝 (y, s, p, t), z.2 ∈ (F z.1).flowSet := by
    rw [nhds_prod_eq]
    refine (odeC_good _).tendsCAt_flowMap hl (.of_forall fun y => odeC_good _)
      (by simp) (by simp) ?_ fun u hu => (h u hu).tends
    intro u hu
    rw [← nhds_prod_eq]
    exact (h u hu).eventually.mono fun z hz => hz.cd.of_le (show 1 ≤ ∞ by simp)
  obtain ⟨h, h'⟩ := rule (s := s) (p := p)
    ((odeC_good (v x)).lives_refl (hv.cd.of_le (show 1 ≤ ∞ by simp)))
    (by simpa [Evolution.flow_self] using hv)
  have ht := h.tendsto
  simp only [Evolution.flowMap, Evolution.flow_self, ← nhds_prod_eq] at ht
  have hu : ∀ᶠ z in 𝓝 (x, s, p, s), ∀ u ∈ uIcc z.2.1 z.2.2.2,
      Through v z.1 (u, (F z.1).flow z.2.1 z.2.2.1 u) := by
    apply Evolution.eventually_uIcc continuous_snd.fst.continuousAt
      continuous_snd.snd.snd.continuousAt
    intro u hu
    rw [uIcc_self, mem_singleton_iff] at hu; subst u
    rw [← nhds_prod_eq]
    have hs := (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.fst.prodMk continuous_snd))).continuousAt
      (x := ((x, s, p, s), s))
    exact (continuous_fst.fst.continuousAt.prodMk_nhds
      (continuous_snd.continuousAt.prodMk_nhds (ht.comp hs))).eventually hv.eventually
  filter_upwards [h', hu] with ⟨y, s, p, t⟩ hl hu using (rule hl hu).1

/-- The ODE solution itself is smooth in families. -/
lemma through_mirror {g h : X → V 4 → Mat 4 4} {x : X} {y : V 3}
    (tg : Through g x (tx 0 y)) (th : Through h x (tx 0 y))
    (hg : ∀ᶠ z in 𝓝 (x, tx 0 y), Sliced (g z.1 z.2))
    (hh : ∀ᶠ z in 𝓝 (x, tx 0 y), Sliced (h z.1 z.2)) :
    Through (fun x => mirror (g x) (h x)) x (tx 0 y) := by
  have hr J : Through (fun x => rhs (g x) (h x)) x (0, tx 0 y, tx 0 y, J) := by
    filter_upwards [
      (continuous_fst.prodMk continuous_snd.snd.fst).continuousAt.eventually (hg.and tg),
      (continuous_fst.prodMk continuous_snd.snd.snd.fst).continuousAt.eventually (hh.and th)]
      with _ ⟨g1, g2⟩ ⟨h1, h2⟩ using rhs_tends g2 h2 g1.det_ne h1.det_ne
  have hc := lip_cd.comp contDiff_sp
  have ht := hc.continuous.continuousAt (x := tx 0 y)
  simp only [ContinuousAt, Function.comp_apply, sp_tx] at ht
  have hs : Through (fun x => start (g x) (h x)) x (tx 0 y) := by
    filter_upwards [(continuous_fst.continuousAt.prodMk_nhds
      (ht.comp (continuous_snd.continuousAt (x := (x, tx 0 y))))).eventually
        ((hg.and tg).and (hh.and th))]
      with z ⟨⟨g1, g2⟩, h1, h2⟩
    have tc := (hc.contDiffAt (x := z.2)).tendsCAt (l := 𝓝 z.1)
    exact tendsCAt_fixed.prodMk ((tc.prodMk (tc.prodMk (tc.andThen
      ((g2.prodMk h2).post (initial_cd g1 h1))))).prodMk t_cd.contDiffAt.tendsCAt)
  have hf := through_flow (hr (initial (g x (tx 0 y)) (h x (tx 0 y))))
  rw [show (_, (_, _, _), _) = start (g x) (h x) (tx 0 y) by simp [start]] at hf
  filter_upwards [hs.andThen hf] with _ h using h.snd.fst

/-! ## Local uniqueness gives the isometry -/

lemma ricci_of_solution {g : V 4 → Mat 4 4} {D : Set (V 4)} (ho : IsOpen D)
    (h : ∀ z ∈ D, Solution g z) : (Lor.ofSlice g).RicciFlat ∞ D :=
  Lor.ricciFlat_flat.mpr ⟨regular_of_solution ho h, fun z hz => (h z hz).ricci⟩

lemma first_eq [SurfaceAPI] [SecondAPI] (g : V 4 → Mat 4 4) (z : V 3) :
    (Lor.ofSlice g).first (flat 3) (tx 0) z = (sliceData g 0 z).1 := by
  rw [Lor.flat_first, slice_pullback]; rfl

lemma dataK_eq [SurfaceAPI] {g : V 4 → Mat 4 4} {z : V 3} (hs : Sliced (g (tx 0 z))) :
    (Lor.ofSlice g).dataK (flat 3) (tx 0) z = (sliceData g 0 z).2 := by
  rw [Lor.dataK, Lor.ofSlice_normal_tx _ _ _ hs, Lor.flat_second]; rfl

/-- Isometry germ exists by local uniqueness. -/
lemma from_slice [PDE.LocalUnq] [SurfaceAPI] [SecondAPI]
    {g h : V 4 → Mat 4 4} {y : V 3}
    (hg : ∀ᶠ q in 𝓝 (tx 0 y), Solution g q)
    (hh : ∀ᶠ q in 𝓝 (tx 0 y), Solution h q)
    (he : sliceData g 0 =ᶠ[𝓝 y] (sliceData h 0).flipK) :
    ∃ f, Reflection g h f y := by
  obtain ⟨D, hd, ho, hy⟩ := mem_nhds_iff.mp (hg.and hh)
  have rg := ricci_of_solution ho fun _ hz => (hd hz).1
  have rh := ricci_of_solution ho fun _ hz => (hd hz).2
  obtain ⟨S, hs, hs', hy'⟩ := mem_nhds_iff.mp (he.and
    (lip_cd.continuous.continuousAt.eventually (ho.eventually_mem hy)))
  have m : MapsTo (tx 0) S D := fun _ hz => (hs hz).2
  have c : CdOn (flat 3) (flat 4) 30 (tx 0) S :=
    cdOn_flat_iff.mpr (lip_cd.of_le (by decide)).contDiffOn
  have hp z (hz : z ∈ S) : PosDef ((Lor.ofSlice g).first (flat 3) (tx 0) z) := by
    rw [first_eq]
    exact (hd (m hz)).1.sliced.sliceMetric_posDef
  have hfirst : EqOn ((Lor.ofSlice g).first (flat 3) (tx 0))
      ((Lor.ofSlice h).first (flat 3) (tx 0)) S := by
    intro z hz
    rw [first_eq, first_eq, (hs hz).1]; rfl
  have hk : EqOn ((Lor.ofSlice g).dataK (flat 3) (tx 0))
      ((Lor.ofSlice h).reverse.dataK (flat 3) (tx 0)) S := by
    intro z hz
    obtain ⟨sg, sh⟩ := hd (m hz)
    have hpos := hfirst hz ▸ hp z hz
    rw [Lor.reverse_dataK (rh.good _ (m hz)) hpos, dataK_eq sg.sliced, dataK_eq sh.sliced,
      (hs hz).1]; rfl
  obtain ⟨_, f, hf, -, hi, he⟩ :=
    PDE.LocalUnq.exists_isoEmbΛ (by decide) le_rfl rg.einstein rh.einstein.reverse
      hs' c c m m hp hfirst hk hy'
  have hl := hi.toLocalIso
  have hf' := hl.isOpen.eventually_mem hf
  have hc : ∀ᶠ p in 𝓝 (tx 0 y), ContDiffAt ℝ ∞ f p :=
    hf'.mono fun _ hp => (cdAt_flat_iff.mp (hl.cdAt hp)).of_le le_self_add
  refine ⟨f, he, hc, ?_, ?_⟩
  · filter_upwards [hf'] with _ hp
    rw [pullback, jacmat_eq_jac]; exact (hl.mat hp).symm
  · have hb := block (hc.self_of_nhds.differentiableAt (by simp)) he
    have ht := hg.self_of_nhds.sliced.sliceNormal_time
    have hn : (jacmat f (tx 0 y) *ᵥ sliceNormal (g (tx 0 y))) 0 < 0 := by
      rw [jacmat_eq_jac]
      exact neg_pos.mp ((hl.time_iff hf).mpr ht).2
    rw [hb.mulVec_zero] at hn
    exact neg_of_mul_neg_left hn ht.2.le

/-! ## Choice of coordinates on one side -/

variable {R : ℝ} {y : V 3} {p : V 4}

structure Fit (R : ℝ) (F : V 4 → V 4) (y : V 3) : Prop where
  fixed : F (base R y) = tx 0 y
  smooth : ∀ᶠ p in 𝓝 (base R y), ContDiffAt ℝ ∞ F p
  speed : 0 < pd 0 F (base R y) 0

def blend (θ : V 4 → ℝ) (F G : V 4 → V 4) (p : V 4) :=
  (1 - θ p) • F p + θ p • G p

namespace Fit

variable {F G : V 4 → V 4}

lemma congr (hf : Fit R F y) (e : G =ᶠ[𝓝 (base R y)] F) : Fit R G y := by
  refine ⟨e.eq_of_nhds.trans hf.fixed, ?_, e.pd_eq.symm ▸ hf.speed⟩
  filter_upwards [hf.smooth, e.eventuallyEq_nhds] with _ h e using h.congr_of_eventuallyEq e

lemma da (hf : Fit R F y) : DifferentiableAt ℝ F (base R y) :=
  hf.smooth.self_of_nhds.differentiableAt (by simp)

lemma combo (hf : Fit R F y) (hg : Fit R G y) {θ}
    (hc : ContDiff ℝ ∞ θ) (hw : θ (base R y) ∈ Icc 0 1) :
    Fit R (blend θ F G) y := by
  constructor
  · rw [blend, hf.fixed, hg.fixed, Convex.combo_self (sub_add_cancel ..)]
  · filter_upwards [hf.smooth, hg.smooth] with _ f g
    exact (((contDiff_const.sub hc).contDiffAt).smul f).add (hc.contDiffAt.smul g)
  · have hd := hc.differentiable (by simp) (base R y)
    have hd' := hd.const_sub 1
    unfold blend
    rw [pd_fun_add (hd'.fun_smul hf.da) (hd.fun_smul hg.da), pd_fun_smul hd' hf.da,
      pd_fun_smul hd hg.da, hf.fixed, hg.fixed]
    simp only [Pi.add_apply, Pi.smul_apply, tx_zero, smul_zero, zero_add]
    exact convex_Ioi (0 : ℝ) hf.speed hg.speed (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel ..)

end Fit

def cut (a b : ℝ) (p : V 4) := Real.smoothTransition ((rad (sp p) - a) / (b - a))

lemma rad_sp : Continuous (fun p : V 4 => rad (sp p)) := continuous_rad.comp continuous_sp

lemma cut_zero {a b} (h : a < b) (hp : rad (sp p) < a) :
    ∀ᶠ q in 𝓝 p, cut a b q = 0 :=
  (rad_sp.continuousAt.eventually (gt_mem_nhds hp)).mono fun _ hq =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.le) (sub_pos.mpr h).le)

lemma cut_one {a b} (h : a < b) (hp : b < rad (sp p)) :
    ∀ᶠ q in 𝓝 p, cut a b q = 1 :=
  (rad_sp.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hq =>
    Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub_right hq.le _))

lemma cut_cd {a b} (ha : 0 < a) (h : a < b) : ContDiff ℝ ∞ (cut a b) := by
  rw [contDiff_iff_contDiffAt]; intro p
  rcases eq_or_ne (sp p) 0 with e | e
  · exact contDiffAt_const.congr_of_eventuallyEq (cut_zero h (by rwa [e, rad_zero]))
  have hr := (contDiffAt_rad (k := ∞) e).comp p contDiff_sp.contDiffAt
  exact Real.smoothTransition.contDiff.contDiffAt.comp p
    ((hr.sub contDiffAt_const).div_const (b - a))

variable {m : ℝ}

def small (m : ℝ) := stamp m⁻¹ true

lemma small_fit (hR : 20000 < R) (hm : 0 < m) (hy : rad y ≤ R) : Fit R (small m) y := by
  constructor
  · rw [base_flat hR (by rarith [hy, hR])]
    exact stamp_tx0 ..
  · exact .of_forall fun _ => (stamp_cd _ _).contDiffAt
  · have hd : DifferentiableAt ℝ (small m) (base R y) := stamp_da ..
    rw [← pd_apply hd]
    simp only [small, stamp, tx_zero, sign, ↓reduceIte, one_mul]
    rw [pd_vertical (v := m⁻¹)]
    · exact inv_pos.mpr hm
    · exact (t_cd.differentiable (by simp) _).const_mul _
    · simp only [tx_zero]
      simpa using (hasDerivAt_id' _).const_mul m⁻¹

/-- Coordinates to be used on the false wing: interpolate into isotropic
coordinates, starting the interpolation a bit before the radius `R`
where isometry with the static model is guaranteed. (In this
interpolation zone we require only basic coordinate properties,
not static geometry.) -/
def basic (R m : ℝ) := blend
  (cut (20000 + (R - 20000) / 3) (R - (R - 20000) / 3)) (small m) (isoChart R)

lemma blend_left {θ F G} (h : ∀ᶠ q in 𝓝 p, θ q = 0) :
    blend θ F G =ᶠ[𝓝 p] F :=
  h.mono fun _ e => by simp [blend, e]

lemma blend_right {θ F G} (h : ∀ᶠ q in 𝓝 p, θ q = 1) :
    blend θ F G =ᶠ[𝓝 p] G :=
  h.mono fun _ e => by simp [blend, e]

lemma basic_small (hR : 20000 < R) (m) (hp : rad (sp p) ≤ 20000) :
    basic R m =ᶠ[𝓝 p] small m := by
  unfold basic
  apply blend_left
  exact cut_zero (by rarith [hR]) (by rarith [hp, hR])

lemma basic_large (hR : 20000 < R) (m) (hp : R ≤ rad (sp p)) :
    basic R m =ᶠ[𝓝 p] isoChart R := by
  unfold basic
  apply blend_right
  exact cut_one (by rarith [hR]) (by rarith [hp, hR])

variable [Static.API]

lemma basic_fit (hR : 20000 < R) (hm : 0 < m) (y) : Fit R (basic R m) y := by
  rcases le_or_gt (rad y) 20000 with h | h
  · exact (small_fit hR hm (h.trans hR.le)).congr (basic_small hR m (by rwa [sp_base]))
  have ho : Static.Outer 1 y := ⟨by rarith, by rarith [h]⟩
  have hi := clear_base hR ho
  have hf : Fit R (isoChart R) y := ⟨iso_base hR ho, hi.eventually.mono fun _ h => h.cd,
    by rw [← pd_apply (hi.cd.differentiableAt (by simp))]; exact hi.speed⟩
  rcases le_total R (rad y) with h | h
  · exact hf.congr (basic_large hR m (by rwa [sp_base]))
  exact (small_fit hR hm h).combo hf (cut_cd (by rarith [hR]) (by rarith [hR]))
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-! ## Reflecting coordinates -/

def turn (a : Car X) (f : V 4 → V 4) :=
  orient false ∘ basic a.R a.m ∘ f

abbrev phys (a : Car X) (b : Bool) (x : X) := (a.cap b x).c.physical

/-- An isometry germ across the seam, such that reflecting coordinates
via it (`turn`) still meets the coordinate conditions (`Fit`).
In the horizontal zone, equivalent to `Reflection`. -/
structure Cross (a : Car X) (x : X) (f : V 4 → V 4) (y : V 3) : Prop where
  seam : f ∘ base a.R =ᶠ[𝓝 y] base a.R
  smooth : ∀ᶠ p in 𝓝 (base a.R y), ContDiffAt ℝ ∞ f p
  pull : phys a true x =ᶠ[𝓝 (base a.R y)] pullback f (phys a false x)
  fit : Fit a.R (turn a f) y

variable {a : Car X} {x : X} {r : Raw X}
variable (ha : Prepared a r)
include ha

lemma good (y) : Fit a.R (basic a.R a.m) y :=
  basic_fit ha.ready.radius ha.ready.mass y

section

variable {f : V 4 → V 4} (hy : rad y < 2 * a.R)
include hy

lemma turn_pos (he : f (base a.R y) = base a.R y)
    (hf : DifferentiableAt ℝ f (base a.R y)) :
    0 < pd 0 (turn a f) (base a.R y) 0 ↔ jacmat f (base a.R y) 0 0 < 0 := by
  have hb := good ha y
  have hl := base_flat_germ ha.ready.radius hy
  have hj : SliceJac (jacmat (basic a.R a.m) (base a.R y)) (1 : Mat 3 3) := by
    have hd := hb.da
    rw [hl.eq_of_nhds] at hd ⊢
    exact block hd ((hl.symm.fun_comp _).trans (.of_forall fun z => (good ha z).fixed))
  have hd := show DifferentiableAt ℝ (basic a.R a.m) (f (base a.R y)) from he.symm ▸ hb.da
  have dh := hd.comp _ hf
  unfold turn
  rw [← pd_apply ((orient_da _ _).comp _ dh)]
  simp only [Function.comp_apply, orient, sign, Bool.false_eq_true, ↓reduceIte, neg_mul,
    one_mul, tx_zero, pd_fun_neg, neg_pos]
  change pd 0 (fun p => (basic a.R a.m ∘ f) p 0) _ < 0 ↔ _
  rw [pd_apply dh, pd_comp hd hf, he, ← jacmat_mulVec, hj.mulVec_zero]
  exact ⟨fun h => neg_of_mul_neg_right h hb.speed.le, mul_neg_of_pos_of_neg hb.speed⟩

lemma Cross.reflection (hf : Cross a x f y) :
    Reflection (phys a true x) (phys a false x) f y := by
  have hl := base_flat_germ ha.ready.radius hy
  refine ⟨((hl.symm.fun_comp f).trans hf.seam).trans hl,
    hl.eq_of_nhds ▸ hf.smooth, hl.eq_of_nhds ▸ hf.pull, ?_⟩
  rw [← hl.eq_of_nhds]
  exact (turn_pos ha hy hf.seam.eq_of_nhds (hf.smooth.self_of_nhds.differentiableAt
    (by simp))).mp hf.fit.speed

lemma Reflection.cross (hf : Reflection (phys a true x) (phys a false x) f y) :
    Cross a x f y := by
  have hl := base_flat_germ ha.ready.radius hy
  have he : f (base a.R y) = base a.R y := hl.eq_of_nhds.symm ▸ hf.fix
  have hc : ∀ᶠ p in 𝓝 (base a.R y), ContDiffAt ℝ ∞ f p := hl.eq_of_nhds.symm ▸ hf.smooth
  have ht := hc.self_of_nhds.continuousAt.tendsto
  rw [he] at ht
  have hb := good ha y
  refine ⟨((hl.fun_comp f).trans hf.fixes).trans hl.symm, hc, hl.eq_of_nhds.symm ▸ hf.pull,
    ?_, ?_, (turn_pos ha hy he (hc.self_of_nhds.differentiableAt (by simp))).mpr
      (hl.eq_of_nhds.symm ▸ hf.neg)⟩
  · simp only [turn, Function.comp_apply, he, hb.fixed, orient_tx0]
  · filter_upwards [hc, ht.eventually hb.smooth] with _ h1 h2 using
      (orient_cd _).contDiffAt.comp _ (h2.comp _ h1)

end

omit [Static.API] in
lemma phys_sol (x b) (hn : y ≠ 0) :
    ∀ᶠ p in 𝓝 (base a.R y), Solution (phys a b x) p :=
  ha.solution ((ha.sound b x).base_mem y) (.inl (base_ne _ hn))

lemma middle [PDE.LocalUnq] [SurfaceAPI] [SecondAPI] (x) (hn : y ≠ 0) (hy : rad y < a.R) :
    ∃ f, Cross a x f y := by
  have hl : rad y < 2 * a.R := by rarith [hy, ha.ready.radius]
  have hs := phys_sol ha x (y := y)
  rw [base_flat ha.ready.radius hl.le] at hs
  refine (from_slice (hs true hn) (hs false hn) ?_).imp fun _ hf => hf.cross ha hl
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hy), eventually_ne_nhds hn]
    with z hz hz'
  simp [Data.flipK, Data.h, Data.k, phys, ha.inner _ _ _ hz.le (.inl hz')]

/-- A cross-seam isometry exists for which reflecting gives `basic`. -/
def Exact (a : Car X) (x : X) (y : V 3) : Prop :=
  ∃ f, Cross a x f y ∧ turn a f =ᶠ[𝓝 (base a.R y)] basic a.R a.m

lemma core : ∃ t, 0 < t ∧ t < a.R ∧ ∀ y, y ≠ 0 → rad y < t → ∀ x, Exact a x y := by
  let H p := p ≠ 0 → ∀ x, phys a true x p = pullback (orient false) (phys a false x) p
  have hh : ∀ᶠ p in 𝓝 0, H p := by
    let f := stamp a.m⁻¹ true
    have ht : Tendsto f (𝓝 0) (𝓝 0) :=
      by simpa only [ContinuousAt, stamp_origin] using
        (stamp_cd a.m⁻¹ true).continuous.continuousAt (x := 0)
    filter_upwards [ht.eventually (ha.zoom true), ht.eventually (ha.zoom false)]
      with p g h hn x
    have hn' : f p ≠ 0 := mt (stamp_eq_iff (inv_pos.mpr ha.ready.mass)).mp hn
    have e : pullback f (pullback (stamp a.m true) (phys a true x)) p =
        pullback f (pullback (stamp a.m false) (phys a false x)) p :=
      pull_eq ((g x (.inl hn')).trans (h x (.inl hn')).symm)
    have e' : stamp a.m false ∘ f = orient false := by
      ext; simp [f, stamp, sign, orient, ha.ready.mass.ne']
    rwa [← pullback_comp (stamp_da ..) (stamp_da ..), ← pullback_comp (stamp_da ..) (stamp_da ..),
      show stamp a.m true ∘ f = id from funext (stamp_inv ha.ready.mass _), pullback_id, e'] at e
  have hr := ha.ready.radius
  have ht := (base_cd hr).continuous.continuousAt (x := 0)
  rw [ContinuousAt, base_origin hr] at ht
  obtain ⟨t, hp, ht⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (eventually_eventually_nhds.mpr hh))
  refine ⟨min t 1, lt_min hp zero_lt_one, (min_le_right _ _).trans_lt (by rarith [hr]), ?_⟩
  intro y hn hy x
  obtain ⟨hy, h1⟩ := lt_min_iff.mp hy
  have hp := ht (by rw [dist_zero_right]; exact (norm_le_rad y).trans_lt hy)
  have hl := base_flat_germ (x := y) hr (by rarith [h1, hr])
  have he := hl.mono (show ∀ z, _ → (orient false ∘ base a.R) z = base a.R z from
    fun z e => by rw [Function.comp_apply, e, orient_tx0])
  have hc := (orient_cd false).continuous.continuousAt (x := base a.R y)
  rw [ContinuousAt, show orient false _ = _ from he.self_of_nhds] at hc
  have hb := basic_small (p := base a.R y) hr a.m (by rw [sp_base]; rarith [h1])
  have eq : turn a (orient false) =ᶠ[𝓝 (base a.R y)] basic a.R a.m := by
    filter_upwards [hb, hc.eventually hb] with p h1 h2
    rw [turn, Function.comp_apply, Function.comp_apply, h1, h2]
    simp [orient, small, stamp, sign]
  refine ⟨_, ⟨he, .of_forall fun _ => (orient_cd _).contDiffAt, ?_, (good ha y).congr eq⟩, eq⟩
  filter_upwards [hp, eventually_ne_nhds (base_ne _ hn)] with _ h hn using h hn x

omit ha [Static.API] in
lemma orient_jac (b p) : jacmat (orient b) p =
    Matrix.diagonal (tx (sign b) (fun _ => 1)) := by
  ext i j
  let d := tx (sign b) (fun _ : Fin 3 => 1)
  have h : (fun p => orient b p i) = fun p : V 4 => d i * id p i := by
    cases i using Fin.cases <;> simp [d, orient]
    rfl
  rw [jacmat_apply, ← pd_apply (orient_da ..), h, pd_const_mul,
    pd_apply differentiableAt_id, pd_id, Pi.single_apply, Matrix.diagonal_apply]
  split <;> simp [d, *]

omit ha [Static.API] in
lemma orient_iso : pullback (orient false) (Static.iso 1) = Static.iso 1 := by
  funext p
  rw [pullback, orient_jac, Static.iso, Static.iso, orient, sp_tx, pull,
    Matrix.diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [sign]

omit ha [Static.API] in
lemma inv_exists {f : V 4 → V 4}
    (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q ∧ (jacmat f q).det ≠ 0) :
    ∃ g, g ∘ f =ᶠ[𝓝 p] id ∧ f ∘ g =ᶠ[𝓝 (f p)] id ∧
      ∀ᶠ q in 𝓝 (f p), ContDiffAt ℝ ∞ g q := by
  simp only [jacmat_eq_jac] at h
  obtain ⟨e, he, rfl, -⟩ := (cdAt_flat_iff.mpr h.self_of_nhds.1).local_inverse'
    (by simp) h.self_of_nhds.2
  refine ⟨e.symm, e.eventually_left_inverse he,
    e.symm.eventually_left_inverse (e.map_source he), ?_⟩
  rw [← e.map_nhds_eq he, eventually_map]
  filter_upwards [e.open_source.eventually_mem he, h] with _ hq ⟨hc, hd⟩
  exact cdAt_flat_iff.mp ((cdAt_flat_iff.mpr hc).symm (by simp) hq hd)

/-- Explicit reflection in the static region. -/
lemma outer [Quiet.EdgeAPI] (x) (hy : a.R ≤ rad y) : Exact a x y := by
  let p := base a.R y
  let I := isoChart a.R
  have hr := ha.ready.radius
  have ho := outer_of_le hr hy
  have hp := clear_base hr ho
  have hi : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ I q := hp.eventually.mono fun _ h => h.cd
  obtain ⟨J, hl, hr', hj⟩ := inv_exists (hp.eventually.mono fun _ h => ⟨h.cd, h.det⟩)
  let d := orient false ∘ I
  let f := J ∘ d
  have he : d ∘ base a.R =ᶠ[𝓝 y] I ∘ base a.R := by
    filter_upwards [iso_base_germ hr ho] with z h
    change orient false ((isoChart _ ∘ _) z) = (isoChart _ ∘ _) z
    rw [h, orient_tx0]
  have hs : f ∘ base a.R =ᶠ[𝓝 y] base a.R :=
    (he.fun_comp J).trans (hl.comp_tendsto (base_cd hr).continuous.continuousAt)
  have hd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ d q :=
    hi.mono fun _ h => (orient_cd _).contDiffAt.comp _ h
  have ht : Tendsto d (𝓝 p) (𝓝 (I p)) :=
    (show d p = I p from he.eq_of_nhds) ▸ hd.self_of_nhds.continuousAt
  have hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q := by
    filter_upwards [hd, ht.eventually hj] with _ hd hj using hj.comp _ hd
  have hf := hc.self_of_nhds.continuousAt
  have ht' := hf.tendsto
  rw [show f p = p from hs.eq_of_nhds] at ht'
  have eq : I ∘ f =ᶠ[𝓝 p] d := hr'.comp_tendsto ht
  have hb : basic a.R a.m =ᶠ[𝓝 p] I := basic_large hr _ (by rwa [sp_base])
  have he' : turn a f =ᶠ[𝓝 p] basic a.R a.m := by
    filter_upwards [hb, ht'.eventually hb, eq] with q h1 h2 (h : I (f q) = orient false _)
    rw [turn, Function.comp_apply, Function.comp_apply, h1, h2, h, orient_twice]
  refine ⟨_, ⟨hs, hc, ?_, (good ha y).congr he'⟩, he'⟩
  have hg b : phys a b x =ᶠ[𝓝 p] pullback I (Static.iso 1) :=
    bulk_iso (ha.sound b x) ((ha.sound b x).base_mem y) (base_wedge hr hy)
  filter_upwards [hg true, ht'.eventually (hg false), pullback_congr eq (Static.iso 1),
    hc, ht'.eventually hi, hi] with q h1 h2 h hc hi0 hi1
  unfold d at h
  rw [h1, pull_eq h2, ← pullback_comp (hi0.differentiableAt (by simp))
    (hc.differentiableAt (by simp)), h, pullback_comp (orient_da ..)
    (hi1.differentiableAt (by simp)), orient_iso]

/-! ## The actual family -/

/-- Reflect `basic` via the ODE. -/
def proxy (a : Car X) (x : X) := turn a (mirror (phys a true x) (phys a false x))

lemma proxy_action [CurvatureAPI] {f} (hf : Cross a x f y) (hn : y ≠ 0)
    (hy : rad y < 2 * a.R) :
    Through (proxy a) x (base a.R y) ∧
      proxy a x =ᶠ[𝓝 (base a.R y)] turn a f := by
  have e := base_flat ha.ready.radius hy.le
  have hr := hf.reflection ha hy
  have hs := fun b => phys_sol ha x b hn
  rw [e] at hs
  let m x := mirror (phys a true x) (phys a false x)
  have he : m x =ᶠ[𝓝 (base a.R y)] f := e.symm ▸ hr.mirror_eq
    ((hs true).mono fun _ h => h.metric) ((hs false).mono fun _ h => ⟨h.metric, h.sliced⟩)
  have hp b := (ha.sound b x).base_mem y
  have hn' := base_ne a.R hn
  have hm : Through m x (base a.R y) := by
    have ht b := ha.physical (hp b) hn'
    have hs b := (ha.solution_total (hp b) hn').mono fun _ h => h.sliced
    rw [e] at ht hs ⊢
    exact through_mirror (ht _) (ht _) (hs _) (hs _)
  have hm' : m x (base a.R y) = base a.R y := he.eq_of_nhds.trans hf.seam.eq_of_nhds
  have hb := (Through.const (x := x) (good ha y).smooth).andThen (Through.const
    (.of_forall fun _ => (orient_cd false).contDiffAt))
  have hc : Through (fun _ => orient false ∘ basic a.R a.m) x (m x (base a.R y)) := by
    rw [hm']; exact hb
  exact ⟨hm.andThen hc, he.fun_comp (orient false ∘ basic a.R a.m)⟩

/-- A cutoff selecting between `proxy` (when χ=1) and `basic` (χ=0).
An isometry must always exist. Where `basic` might be used at all,
it must already agree with the reflection as a germ (`Exact`).
Where `proxy` might be used, it will recover the reflected germ
by `proxy_action`. -/
structure Switch (a : Car X) (χ : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  off (y : V 3) : y = 0 ∨ (3 / 2) * a.R ≤ rad y →
    ∀ᶠ p in 𝓝 (base a.R y), χ p = 0
  right (x : X) (y : V 3) : y ≠ 0 → Exact a x y ∨
    ((∃ f, Cross a x f y) ∧ ∀ᶠ p in 𝓝 (base a.R y), χ p = 1)

lemma switch [Quiet.EdgeAPI] [PDE.LocalUnq] [SurfaceAPI] [SecondAPI] :
    ∃ χ, Switch a χ := by
  obtain ⟨t, hp, -, hi⟩ := core ha
  have hr := ha.ready.radius
  have h : t / 3 < t / 2 := by rarith [hp]
  have h' : a.R < (5 / 4) * a.R := by rarith [hr]
  refine ⟨fun p => cut (t / 3) (t / 2) p * (1 - cut a.R ((5 / 4) * a.R) p),
    (cut_cd (by rarith [hp]) h).mul
      (contDiff_const.sub (cut_cd (by rarith [hr]) h')), ?_, ?_⟩
  · rintro y (rfl | hy)
    · filter_upwards [cut_zero h (by rw [sp_base, rad_zero]; rarith [hp])] with _ e
      rw [e, zero_mul]
    · filter_upwards [cut_one h' (by rw [sp_base]; rarith [hy, hr])] with _ e
      rw [e, sub_self, mul_zero]
  intro x y hn
  rcases lt_or_ge (rad y) t with ht | ht
  · exact .inl (hi y hn ht x)
  rcases le_or_gt a.R (rad y) with hy | hy
  · exact .inl (outer ha x hy)
  refine .inr ⟨middle ha x hn hy, ?_⟩
  filter_upwards [cut_one h (by rw [sp_base]; rarith [hp, ht]),
    cut_zero h' (by rwa [sp_base])] with _ e e'
  rw [e, e', sub_zero, one_mul]

section

variable [CurvatureAPI] {χ : V 4 → ℝ} (hs : Switch a χ)

def ribbon (a : Car X) (χ : V 4 → ℝ) (b : Bool) (x : X) :=
  if b then blend χ (basic a.R a.m) (proxy a x) else basic a.R a.m

include hs

omit ha [Static.API] [TopologicalSpace X] [CurvatureAPI] in
lemma literal (hy : y = 0 ∨ (3 / 2) * a.R ≤ rad y) :
    ∀ᶠ p in 𝓝 (base a.R y), ∀ b x, ribbon a χ b x p = basic a.R a.m p := by
  filter_upwards [hs.off y hy] with _ e
  rintro (_ | _) _ <;> simp [ribbon, blend, e]

lemma smooth (b x y) : Through (ribbon a χ b) x (base a.R y) := by
  have hb := Through.const (x := x) (good ha y).smooth
  by_cases hz : y = 0 ∨ (3 / 2) * a.R ≤ rad y
  · exact hb.congr ((continuous_snd.continuousAt.eventually (literal hs hz)).mono fun _ e => e b _)
  cases b
  · exact hb
  push Not at hz
  obtain ⟨f, hf⟩ := (hs.right x y hz.1).elim (fun h => h.imp (fun _ => And.left)) And.left
  filter_upwards [hb, (proxy_action ha hf hz.1 (by rarith [hz.2, ha.ready.radius])).1] with _ h h'
  exact (((contDiff_const (c := (1:ℝ))).sub hs.cd).contDiffAt.tendsCAt.smul h).add
    (hs.cd.contDiffAt.tendsCAt.smul h')

/-- The coordinates constructed on the true wing agree as germs with
the reflected ones. -/
lemma action (x) (hn : y ≠ 0) :
    ∃ f, Cross a x f y ∧ ribbon a χ true x =ᶠ[𝓝 (base a.R y)] turn a f := by
  have help {f} (hf : Cross a x f y) : ∀ᶠ p in 𝓝 (base a.R y),
      χ p • proxy a x p = χ p • turn a f p := by
    rcases lt_or_ge (rad y) (2 * a.R) with hy | hy
    · filter_upwards [(proxy_action ha hf hn hy).2] with _ e
      rw [e]
    filter_upwards [hs.off y (.inr (by rarith [hy, ha.ready.radius]))] with _ e
    rw [e, zero_smul, zero_smul]
  rcases hs.right x y hn with ⟨f, hf, he⟩ | ⟨⟨f, hf⟩, he⟩ <;> refine ⟨_, hf, ?_⟩
  · filter_upwards [help hf, he] with _ h e
    rw [ribbon, ite_eq_left rfl, blend, h, e, Convex.combo_self (sub_add_cancel ..)]
  · filter_upwards [help hf, he] with _ h e
    rw [ribbon, ite_eq_left rfl, blend, h, e, sub_self, zero_smul, one_smul, zero_add]

lemma fit (b x y) : Fit a.R (ribbon a χ b x) y := by
  cases b
  · exact good ha y
  rcases eq_or_ne y 0 with e | e
  · exact (good ha y).congr ((literal hs (.inl e)).mono fun _ h => h true x)
  obtain ⟨_, hf, he⟩ := action ha hs x e
  exact hf.fit.congr he

lemma result : Ribbon a (ribbon a χ) where
  core b := by
    have he := literal hs (y := 0) (.inl rfl)
    rw [base_origin ha.ready.radius] at he
    filter_upwards [he, basic_small ha.ready.radius a.m
      (by rw [sp_zero, rad_zero]; rarith)] with _ h e x using (h b x).trans e
  flip x y hn := by
    obtain ⟨f, hf, he⟩ := action ha hs x hn
    refine ⟨_, hf.smooth.self_of_nhds.continuousAt, hf.seam.eq_of_nhds, ?_⟩
    filter_upwards [hf.smooth, hf.pull, he] with _ h1 h2 e
    refine ⟨h1.differentiableAt (by simp), h2, ?_⟩
    rw [e, turn, Function.comp_apply, orient_twice]
    rfl
  smooth := smooth ha hs
  base b x y := (fit ha hs b x y).fixed
  speed b x y := by
    have hf := fit ha hs b x y
    rw [pd_apply hf.da]; exact hf.speed
  tail y hy := by
    rw [show (1.5 : ℝ) = 3 / 2 by norm_num] at hy
    filter_upwards [literal hs (.inr hy), basic_large ha.ready.radius a.m
      (by rw [sp_base]; rarith [hy, ha.ready.radius])] with _ h e b x using (h b x).trans e

end

end Mirror
end

public theorem makeRibbon [Static.API] [Quiet.EdgeAPI] [CurvatureAPI]
    [PDE.LocalUnq] [SurfaceAPI] [SecondAPI] : RibbonAPI where
  build ha := by
    obtain ⟨χ, hs⟩ := Mirror.switch ha
    exact ⟨_, Mirror.result ha hs⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Cabinet.makeRibbon

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet
