module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Input
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# A metric line

Given two sequences of metrics with error small in C³ on scale
`rr`, join by a line in the metric variable parametrized on that
scale. Around its start we get joint C² convergence of the slope
dynamics. This lets e.g. `Emitter.Station` compare red-ray data
at accuracy on scale `rr`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet

set_option autoImplicit false
noncomputable section

open Slope Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open Coord

public structure Fine (rr : ℕ → ℝ) (f g : ℕ → MatField) (σ : MatField) (p : V 4) : Prop where
  left : TendsMetricAt 3 atTop f σ p
  right : TendsMetricAt 3 atTop g σ p
  error : TendsCAt 3 atTop (fun n q => (rr n)⁻¹ • (f n q - g n q)) 0 p

namespace Fine
open SmoothBranching.Extensions
variable {rr : ℕ → ℝ} {f g : ℕ → MatField} {σ : MatField} {p : V 4}

@[expose] public def line (rr : ℕ → ℝ) (f g : ℕ → MatField) (n : ℕ) (a : ℝ) : MatField :=
  fun q => g n q + a • (rr n)⁻¹ • (f n q - g n q)

public lemma start (n : ℕ) : line rr f g n 0 = g n := by funext; simp [line]

public lemma finish (hr : ∀ n, rr n ≠ 0) (n : ℕ) : line rr f g n (rr n) = f n := by
  funext
  rw [line, smul_inv_smul₀ (hr n), add_sub_cancel]

lemma line_tends (h : Fine rr f g σ p) :
    TendsCAt 3 atTop (fun n v => line rr f g n v.2 v.1) (fun v => σ v.1) (p, 0) := by
  refine (h.right.tends.fst'.add (tendsCAt_snd.smul h.error.fst')).congr (.of_forall fun _ => rfl) ?_
  filter_upwards with v
  rw [Pi.zero_apply, smul_zero, add_zero]

lemma line_metric (h : Fine rr f g σ p) :
    ∀ᶠ v in atTop ×ˢ 𝓝 (p, 0), IsMetricAt 2 (line rr f g v.1 v.2.2) v.2.1 := by
  have hp := h.left.metric.det_ne
  have det := ((continuous_id.matrix_det.tendsto _).comp h.line_tends.tendsto).eventually_ne hp
  have map : Tendsto (fun v : ℕ × V 4 × ℝ => (v.1, v.2.1))
      (atTop ×ˢ 𝓝 (p, 0)) (atTop ×ˢ 𝓝 p) :=
    tendsto_fst.prodMk tendsto_snd.fst_nhds
  have l : (2 : ℕ∞ω) ≤ 3 := by decide
  filter_upwards [det, map.eventually (h.left.eventually_isMetricAt l (by decide)),
    map.eventually (h.right.eventually_isMetricAt l (by decide))] with v hd hf hg
  refine ⟨hg.contDiffAt.add ((contDiffAt_const (c := v.2.2)).smul ((contDiffAt_const (c := (rr v.1)⁻¹)).smul
     (hf.contDiffAt.sub hg.contDiffAt))), ?_, hd⟩
  filter_upwards [hf.eventually_isSymm, hg.eventually_isSymm] with _ i j
  exact j.add (((i.sub j).smul _).smul _)

variable [Slope.API] {s t : ℝ} {z : Z}

lemma gam (h : Fine rr f g σ (pos t z)) :
    TendsCAt 2 atTop (fun n v => gamma (line rr f g n v.1) v.2.1 v.2.2)
      (fun v => gamma σ v.2.1 v.2.2) (0, t, z) := by
  have i := tendsCAt_id (n := 2) (l := (atTop : Filter ℕ)) (x := ((0:ℝ), t, z))
  have c := h.line_tends.christ_slice (k := 2) le_rfl h.left.metric.det_ne
  have pos' := i.snd.post contDiff_pos.contDiffAt
  have vec' := i.snd.snd.post contDiff_vec.contDiffAt
  exact (((pos'.prodMk i.fst).andThen c).prodMk (vec'.prodMk vec')).post
    contDiff_applyAlg.contDiffAt

public lemma b_line (h : Fine rr f g σ (pos t z)) :
    TendsCAt 2 atTop (fun n v => b (line rr f g n v.1) t v.2)
      (fun v => b σ t v.2) (0, z) := by
  have i := tendsCAt_id (n := 3) (l := (atTop : Filter ℕ)) (x := ((0:ℝ), z))
  have p := ((tendsCAt_fixed (c := t)).prodMk i.snd).post contDiff_pos.contDiffAt
  have v := i.snd.post contDiff_vec.contDiffAt
  have cv := ((p.prodMk i.fst).andThen h.line_tends).prodMk v
  exact (cv.post (contDiffAt_snd.dotProduct (contDiffAt_fst.matrix_mulVec contDiffAt_snd))).neg.of_le (by decide)

variable (hl : Lives σ s z t)
variable (h : ∀ u ∈ uIcc s t, Fine rr f g σ (pos u (flow σ s z u)))
include hl h

lemma flow_line :
    TendsCAt 2 atTop
      (fun n v => (evol (line rr f g n v.1)).flowMap v.2)
      (fun v => (evol σ).flowMap v.2) (0, s, z, t) := by
  refine (tendsCAt_flowMap_param (D := fun _ => (evol σ).domain) (v := fun _ => rhs σ)
    (D' := fun n a => (evol (line rr f g n a)).domain) (w := fun n a => rhs (line rr f g n a))
    (a := 0) (k := 2) (l := atTop) hl
    (.of_forall fun _ => evol_good _) (.of_forall fun _ => evol_good _)
    (by decide) (by decide) ?_ ?_ ?_).1
  · intro u hu
    exact tendsto_id.snd_nhds.eventually
      ((evol_good σ).isOpen_domain.eventually_mem ((evol_good σ).finish (hl.sub hu)))
  · intro u hu
    have a := ((contDiff_pos (k := 0)).continuous.tendsto (u, flow σ s z u))
    have b := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 ((0:ℝ), u, flow σ s z u))
    exact (tendsto_fst.prodMk ((a.comp b.snd_nhds).prodMk_nhds b.fst_nhds)).eventually (h u hu).line_metric
  · intro u hu
    have G := (h u hu).gam
    exact tendsCAt_snd.snd.snd.prodMk ((G.post contDiff_sp.contDiffAt).neg.add
      ((G.apply 0).smul tendsCAt_snd.snd.snd))

public lemma step_line :
    TendsCAt 2 atTop
      (fun n v => flow (line rr f g n v.1) s v.2 t)
      (fun v => flow σ s v.2 t) (0, z) := by
  have i := tendsCAt_id (n := 2) (l := (atTop : Filter ℕ)) (x := ((0:ℝ), z))
  exact (i.fst.prodMk ((tendsCAt_fixed (c := s)).prodMk
    (tendsCAt_snd.prodMk (tendsCAt_fixed (c := t))))).andThen (flow_line hl h)

omit hl h in
def dens (g : MatField) (s : ℝ) (z : Z) (t : ℝ) :=
  q g t (flow g s z t)

lemma dens_line :
    TendsCAt 2 atTop
      (fun n v => dens (line rr f g n v.1.1) s v.1.2 v.2)
      (fun v => dens σ s v.1.2 v.2) ((0, z), t) := by
  have i := tendsCAt_id (n := 2) (l := (atTop : Filter ℕ)) (x := (((0:ℝ), z), t))
  have γ := (i.fst.fst.prodMk ((tendsCAt_fixed (c := s)).prodMk
    (i.fst.snd.prodMk i.snd))).andThen (flow_line hl h)
  exact (i.fst.fst.prodMk (i.snd.prodMk γ)).andThen ((h t right_mem_uIcc).gam.apply 0)

public lemma theta_line :
    TendsCAt 2 atTop
      (fun n v => theta (line rr f g n v.1) s v.2 t)
      (fun v => theta σ s v.2 t) (0, z) := by
  have hd u (hu : u ∈ uIcc s t) :=
    dens_line (hl.sub hu) (fun u' hu' => h _ (uIcc_subset_uIcc_left hu hu'))
  exact ((tendsCAt_fixed (c := s) (x := ((0:ℝ), z)) (l := (atTop : Filter ℕ)) (n := 2)).integral
    (tendsCAt_fixed (c := t)) hd (by decide)).post Real.contDiff_exp.contDiffAt

end Fine

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet
