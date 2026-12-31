module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra

-- internal

/-!
# Tensor fields on manifolds

API for `M.Metric` (fields of bilinear forms, no signature etc. implied),
`M.Vector`, `M.Covector`. For regularity take components in charts:
`c.metric`, `c.vec`, `c.cov`.

* Transfer regularity of components (`metric_near`); use this to
  characterize regularity of fields by regularity of components
  in compatible charts.
* Basic operations; pullback of bilinear forms and its representation
  in charts.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

/-! ## Matrix operations -/

section
variable {d e a : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞} {s : Set E} {x : E}
  {A : E → Mat d e} {B : E → Mat e a} {G : E → Mat d}
  {u : E → X d} {v : E → X e}

namespace CNearAt

-- begin internal

private theorem k_le : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

-- end internal

theorem tp (hA : CNearAt k A s x) : CNearAt k (fun x => (A x).tp) s x := /-impl-/
  hA.post (Mat.smooth_tp.of_le k_le)

theorem mv (hA : CNearAt k A s x) (hv : CNearAt k v s x) :
    CNearAt k (fun x => (A x).mv (v x)) s x := /-impl-/
  (hA.prodMk hv).post (Mat.smooth_mv.of_le k_le)

theorem bil (hA : CNearAt k A s x) (hu : CNearAt k u s x) (hv : CNearAt k v s x) :
    CNearAt k (fun x => (A x).bil (u x) (v x)) s x := /-impl-/
  (hA.prodMk (hu.prodMk hv)).post (Mat.smooth_bil.of_le k_le)

theorem mm (hA : CNearAt k A s x) (hB : CNearAt k B s x) :
    CNearAt k (fun x => (A x).mm (B x)) s x := /-impl-/
  (hA.prodMk hB).post (Mat.smooth_mm.of_le k_le)

theorem pull (hG : CNearAt k G s x) (hA : CNearAt k A s x) :
    CNearAt k (fun x => (G x).pull (A x)) s x := /-impl-/
  (hG.prodMk hA).post (Mat.smooth_pull.of_le k_le)

theorem det (hG : CNearAt k G s x) : CNearAt k (fun x => (G x).det) s x := /-impl-/
  hG.post (Mat.smooth_det.of_le k_le)

theorem mat_inv (hG : CNearAt k G s x) (hx : x ∈ s) (h : (G x).det ≠ 0) :
    CNearAt k (fun x => (G x).inv) s x := /-impl-/
  hG.post_local hx ((Mat.isOpen_det.eventually_mem h).mono fun _ hy =>
    (Mat.smoothAt_inv hy).of_le k_le)

end CNearAt

namespace CNear

theorem tp (hA : CNear k A s) : CNear k (fun x => (A x).tp) s := /-impl-/
  fun x hx => (hA x hx).tp

theorem mv (hA : CNear k A s) (hv : CNear k v s) :
    CNear k (fun x => (A x).mv (v x)) s := /-impl-/
  fun x hx => (hA x hx).mv (hv x hx)

theorem bil (hA : CNear k A s) (hu : CNear k u s) (hv : CNear k v s) :
    CNear k (fun x => (A x).bil (u x) (v x)) s := /-impl-/
  fun x hx => (hA x hx).bil (hu x hx) (hv x hx)

theorem mm (hA : CNear k A s) (hB : CNear k B s) :
    CNear k (fun x => (A x).mm (B x)) s := /-impl-/
  fun x hx => (hA x hx).mm (hB x hx)

theorem pull (hG : CNear k G s) (hA : CNear k A s) :
    CNear k (fun x => (G x).pull (A x)) s := /-impl-/
  fun x hx => (hG x hx).pull (hA x hx)

theorem det (hG : CNear k G s) : CNear k (fun x => (G x).det) s := /-impl-/
  fun x hx => (hG x hx).det

theorem mat_inv (hG : CNear k G s) (h : ∀ x ∈ s, (G x).det ≠ 0) :
    CNear k (fun x => (G x).inv) s := /-impl-/
  fun x hx => (hG x hx).mat_inv hx (h x hx)

end CNear

end

/-! ## Components -/

namespace Chart.Valid

variable {d : ℕ} {P : Type} [TopologicalSpace P] {c b : Chart d P}
  {s : Set P} {p : P} (hc : c.Valid s)
include hc

theorem metric_coord (hp : p ∈ c.dom) (g : P → Mat d) :
    c.metric g (c.coord p) = (g p).pull (c.jac p).inv := /-impl-/ by
  rw [metric, hc.left hp]

theorem pull_metric (hp : p ∈ c.dom) (g : P → Mat d) :
    (c.metric g (c.coord p)).pull (c.jac p) = g p := /-impl-/ by
  rw [hc.metric_coord hp, Mat.inv_pull_cancel _ (hc.det _ hp)]

theorem vec_coord (hp : p ∈ c.dom) (u : P → X d) :
    c.vec u (c.coord p) = (c.jac p).mv (u p) := /-impl-/ by
  rw [vec, hc.left hp]

theorem cov_coord (hp : p ∈ c.dom) (u : P → X d) :
    c.cov u (c.coord p) = (c.jac p).inv.tp.mv (u p) := /-impl-/ by
  rw [cov, hc.left hp]

theorem det_inv (hp : p ∈ c.dom) : (c.jac p).inv.det ≠ 0 := /-impl-/ by
  rw [Mat.det_inv]
  exact inv_ne_zero (hc.det _ hp)

theorem metric_property {x : X d} (hx : x ∈ c.box) {g : P → Mat d}
    (Q : Mat d → Prop) (hQ : ∀ {g A}, Q g → (A : Mat d).det ≠ 0 → Q (g.pull A)) :
    Q (c.metric g x) ↔ Q (g (c.pt x)) := /-impl-/ by
  have hp := hc.inv_maps hx
  unfold metric
  refine ⟨fun h => ?_, fun h => hQ h (hc.det_inv hp)⟩
  have h' := hQ h (hc.det _ hp)
  rwa [Mat.inv_pull_cancel _ (hc.det _ hp)] at h'

theorem metric_isMetric {x : X d} (hx : x ∈ c.box) {g : P → Mat d} :
    (c.metric g x).IsMetric ↔ (g (c.pt x)).IsMetric := /-impl-/
  hc.metric_property hx _ Mat.IsMetric.pull

theorem metric_posDef {x : X d} (hx : x ∈ c.box) {g : P → Mat d} :
    (c.metric g x).PosDef ↔ (g (c.pt x)).PosDef := /-impl-/
  hc.metric_property hx _ Mat.PosDef.pull

theorem bil_metric (hp : p ∈ c.dom) (g : P → Mat d) (v w) :
    (c.metric g (c.coord p)).bil ((c.jac p).mv v) ((c.jac p).mv w) =
      (g p).bil v w := /-impl-/ by
  rw [← Mat.pull_bil, hc.pull_metric hp]

theorem dot_cov (hp : p ∈ c.dom) (u : P → X d) (v) :
    c.cov u (c.coord p) ⬝ᵥ ((c.jac p).mv v) = u p ⬝ᵥ v := /-impl-/ by
  rw [hc.cov_coord hp, dotProduct_comm, Mat.dot_tp_mv, Mat.inv_mv_mv (hc.det _ hp)]

-- Include both validity hypotheses for symmetry / dot notation.

set_option linter.unusedSectionVars false in
/-- Transformation rule for bilinear forms using the transition Jacobian. -/
theorem metric_trans (hb : b.Valid s) {x : X d} (hx : x ∈ c.overlap b) (g : P → Mat d) :
    c.metric g x = (b.metric g (b.coord (c.pt x))).pull (c.transJac b x) := /-impl-/ by
  rw [transJac, Mat.pull_mm, hb.pull_metric hx.2]
  rfl

theorem vec_trans (hb : b.Valid s) {x : X d} (hx : x ∈ c.overlap b) (u : P → X d) :
    c.vec u x = (c.transJac b x).inv.mv (b.vec u (b.coord (c.pt x))) := /-impl-/ by
  rw [transJac, Mat.inv_mm, Mat.inv_inv (hc.det _ (hc.inv_maps hx.1)), hb.vec_coord hx.2,
    Mat.mm_mv, Mat.inv_mv_mv (hb.det _ hx.2)]
  rfl

set_option linter.unusedSectionVars false in
theorem cov_trans (hb : b.Valid s) {x : X d} (hx : x ∈ c.overlap b) (u : P → X d) :
    c.cov u x = (c.transJac b x).tp.mv (b.cov u (b.coord (c.pt x))) := /-impl-/ by
  rw [transJac, hb.cov_coord hx.2, ← Mat.mm_mv, ← Mat.tp_mm,
    ← Mat.mm_assoc, Mat.inv_mm_self (hb.det _ hx.2), Mat.one_mm]
  rfl

/-! ### Transfer regularity (from chart `b` to chart `c`) -/

variable {k : ℕ∞} (hb : b.Valid s) (h : c.Compat b (k+1))
  (hp : p ∈ c.dom) (hp' : p ∈ b.dom)
include hb h hp hp'

theorem transJac_near :
    CNearAt k (c.transJac b) c.box (c.coord p) := /-impl-/ by
  have hx := hc.coord_mem_overlap hp hp'
  exact (h.transJac_reg hc hb _ hx).mono_of_mem_nhdsWithin ((hc.overlap_relOpen hb).nhds hx)

-- begin internal

private theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : X d → E}
    (hv : CNearAt k v b.box (b.coord p)) :
    CNearAt k (v ∘ b.coord ∘ c.pt) c.box (c.coord p) ∧
    CNearAt k (c.transJac b) c.box (c.coord p) ∧
    ∀ᶠ x in 𝓝[c.box] (c.coord p), x ∈ c.overlap b :=
  ⟨hv.chain' ((h.near hp hp').of_le le_self_add) (hc.trans_tendsto hb hp hp'),
    hc.transJac_near hb h hp hp',
    (hc.overlap_relOpen hb).nhds (hc.coord_mem_overlap hp hp')⟩

-- end internal

/-- Transfer regularity of components of a bilinear form, given compatibility
at one derivative higher. -/
theorem metric_near {u : P → Mat d}
    (hu : CNearAt k (b.metric u) b.box (b.coord p)) :
    CNearAt k (c.metric u) c.box (c.coord p) := /-impl-/ by
  obtain ⟨hf, hj, he⟩ := hc.transfer hb h hp hp' hu
  exact (hf.pull hj).congr (he.mono fun _ hy => hc.metric_trans hb hy u)

theorem vec_near {u : P → X d}
    (hu : CNearAt k (b.vec u) b.box (b.coord p)) :
    CNearAt k (c.vec u) c.box (c.coord p) := /-impl-/ by
  obtain ⟨hf, hj, he⟩ := hc.transfer hb h hp hp' hu
  have hji := hj.mat_inv (hc.maps hp) (hc.transJac_det hb (hc.coord_mem_overlap hp hp'))
  exact (hji.mv hf).congr (he.mono fun _ hy => hc.vec_trans hb hy u)

theorem cov_near {u : P → X d}
    (hu : CNearAt k (b.cov u) b.box (b.coord p)) :
    CNearAt k (c.cov u) c.box (c.coord p) := /-impl-/ by
  obtain ⟨hf, hj, he⟩ := hc.transfer hb h hp hp' hu
  exact (hj.tp.mv hf).congr (he.mono fun _ hy => hc.cov_trans hb hy u)

end Chart.Valid

namespace Atlas

variable {d e a : ℕ} {M : Atlas d} {N : Atlas e} {L : Atlas a}
  {k i j m n l : ℕ∞}
  {p : M} {c : Chart d M} {b : Chart e N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : M → E} {f f' : M → N} {g : N → L}

/-! ## Regular fields

Three deliberately parallel APIs (including some operations for general
use; keeping this layer very concrete).
-/

-- begin internal

private theorem forall_euclid {s : Set (X d)} {Q : Chart d (X d) → Prop} :
    (∀ c ∈ (euclid s).charts, Q c) ↔ Q (Chart.euclid s) :=
  ⟨fun h => h _ euclid_mem, by rintro h _ rfl; exact h⟩

section
variable (F : Chart d M → X d → E)
  (transfer : ∀ {p} {a b : Chart d M}, a.Valid M.pts → b.Valid M.pts →
    a.Compat b (k+1) → p ∈ a.dom → p ∈ b.dom →
    CNearAt k (F b) b.box (b.coord p) → CNearAt k (F a) a.box (a.coord p))
include transfer

private theorem field_in_chart (h : ∀ a ∈ M.charts, CNear k (F a) a.box)
    (hM : M.Good m) (hc : M.IsChart (k+1) c) :
    CNear k (F c) c.box := by
  refine hc.bij.forall.mpr fun p hp => ?_
  obtain ⟨a, ha, hpa⟩ := hM.cover _ (hc.mem hp)
  have va := hM.valid ha
  exact transfer hc.toValid va (hc.to_compat ha) hp hpa (h a ha _ (va.maps hpa))

private theorem field_of_local (hM : M.Good m)
    (h : ∀ p ∈ M.pts, ∃ a, M.IsChart (k+1) a ∧ p ∈ a.dom ∧
      CNearAt k (F a) a.box (a.coord p)) :
    ∀ a ∈ M.charts, CNear k (F a) a.box := by
  intro a ha
  have va := hM.valid ha
  refine va.bij.forall.mpr fun p hp => ?_
  obtain ⟨b, hb, hpb, hu⟩ := h _ (va.mem hp)
  exact transfer va hb.toValid (hb.from_compat ha) hp hpb hu

end

-- end internal

section
variable {v w : M → Mat d}

theorem Metric.of_le (hv : M.Metric k v) (hi : i ≤ k) : M.Metric i v := /-impl-/
  fun a ha => (hv a ha).of_le hi

theorem Metric.congr (hv : M.Metric k v) (hM : M.Good m) (h : EqOn w v M.pts) :
    M.Metric k w := /-impl-/ by
  refine fun a ha => (hv a ha).congr (fun x hx => ?_)
  rw [Chart.metric, Chart.metric, h ((hM.valid ha).pt_mem hx)]

theorem Metric.sub (hv : M.Metric k v) (U : Set M) : (M.sub U).Metric k v := /-impl-/ by
  rintro _ ⟨a, ha, rfl⟩
  exact ((hv a ha).mono inter_subset_left :)

/-- Components are regular in *every* compatible chart with sufficient differentiability. -/
theorem Metric.in_chart (hv : M.Metric k v) (hM : M.Good m) (hc : M.IsChart (k+1) c) :
    CNear k (c.metric v) c.box := /-impl-/
  field_in_chart (·.metric v) (·.metric_near (u := v)) hv hM hc

/-- Check regularity in just one such chart at each point. -/
theorem metric_of_local (hM : M.Good m)
    (h : ∀ p ∈ M.pts, ∃ c, M.IsChart (k+1) c ∧ p ∈ c.dom ∧
      CNearAt k (c.metric v) c.box (c.coord p)) :
    M.Metric k v := /-impl-/
  field_of_local (·.metric v) (·.metric_near (u := v)) hM h

theorem metric_euclid {s : Set (X d)} {v : X d → Mat d} :
    (euclid s).Metric k v ↔ CNear k v s := /-impl-/ by
  rw [Metric, forall_euclid, Chart.euclid_metric, Chart.euclid_box]

theorem metric_zero : M.Metric k 0 := /-impl-/
  fun _ _ => cNear_const.congr fun _ _ => Mat.zero_pull _

theorem Metric.add (hv : M.Metric k v) (hw : M.Metric k w) : M.Metric k (v + w) := /-impl-/
  fun a ha => ((hv a ha).add (hw a ha)).congr fun _ _ => Mat.add_pull _ _ _

theorem Metric.func_smul (hv : M.Metric k v) {r : M → ℝ} (hr : M.Func k r)
    (hM : M.Good m) : M.Metric k (fun p => r p • v p) := /-impl-/
  fun a ha => ((hr.on_box hM ha).smul (hv a ha)).congr fun _ _ => Mat.smul_pull _ _ _

end

section
variable {v w : M → X d}

theorem Vector.of_le (hv : M.Vector k v) (hi : i ≤ k) : M.Vector i v := /-impl-/
  fun a ha => (hv a ha).of_le hi

theorem Vector.congr (hv : M.Vector k v) (hM : M.Good m) (h : EqOn w v M.pts) :
    M.Vector k w := /-impl-/ by
  refine fun a ha => (hv a ha).congr (fun x hx => ?_)
  rw [Chart.vec, Chart.vec, h ((hM.valid ha).pt_mem hx)]

theorem Vector.sub (hv : M.Vector k v) (U : Set M) : (M.sub U).Vector k v := /-impl-/ by
  rintro _ ⟨a, ha, rfl⟩
  exact ((hv a ha).mono inter_subset_left :)

theorem Vector.in_chart (hv : M.Vector k v) (hM : M.Good m) (hc : M.IsChart (k+1) c) :
    CNear k (c.vec v) c.box := /-impl-/
  field_in_chart (·.vec v) (·.vec_near (u := v)) hv hM hc

theorem vector_of_local (hM : M.Good m)
    (h : ∀ p ∈ M.pts, ∃ c, M.IsChart (k+1) c ∧ p ∈ c.dom ∧
      CNearAt k (c.vec v) c.box (c.coord p)) :
    M.Vector k v := /-impl-/
  field_of_local (·.vec v) (·.vec_near (u := v)) hM h

theorem vector_euclid {s : Set (X d)} {v : X d → X d} :
    (euclid s).Vector k v ↔ CNear k v s := /-impl-/ by
  rw [Vector, forall_euclid, Chart.euclid_vec, Chart.euclid_box]

theorem vector_zero : M.Vector k 0 := /-impl-/
  fun _ _ => cNear_const.congr fun _ _ => Mat.mv_zero _

theorem Vector.add (hv : M.Vector k v) (hw : M.Vector k w) : M.Vector k (v + w) := /-impl-/
  fun a ha => ((hv a ha).add (hw a ha)).congr fun _ _ => Mat.mv_add _ _ _

theorem Vector.func_smul (hv : M.Vector k v) {r : M → ℝ} (hr : M.Func k r)
    (hM : M.Good m) : M.Vector k (fun p => r p • v p) := /-impl-/
  fun a ha => ((hr.on_box hM ha).smul (hv a ha)).congr fun _ _ => Mat.mv_smul _ _ _

end

section
variable {v w : M → X d}

theorem Covector.of_le (hv : M.Covector k v) (hi : i ≤ k) : M.Covector i v := /-impl-/
  fun a ha => (hv a ha).of_le hi

theorem Covector.congr (hv : M.Covector k v) (hM : M.Good m) (h : EqOn w v M.pts) :
    M.Covector k w := /-impl-/ by
  refine fun a ha => (hv a ha).congr (fun x hx => ?_)
  rw [Chart.cov, Chart.cov, h ((hM.valid ha).pt_mem hx)]

theorem Covector.sub (hv : M.Covector k v) (U : Set M) : (M.sub U).Covector k v := /-impl-/ by
  rintro _ ⟨a, ha, rfl⟩
  exact ((hv a ha).mono inter_subset_left :)

theorem Covector.in_chart (hv : M.Covector k v) (hM : M.Good m) (hc : M.IsChart (k+1) c) :
    CNear k (c.cov v) c.box := /-impl-/
  field_in_chart (·.cov v) (·.cov_near (u := v)) hv hM hc

theorem covector_of_local (hM : M.Good m)
    (h : ∀ p ∈ M.pts, ∃ c, M.IsChart (k+1) c ∧ p ∈ c.dom ∧
      CNearAt k (c.cov v) c.box (c.coord p)) :
    M.Covector k v := /-impl-/
  field_of_local (·.cov v) (·.cov_near (u := v)) hM h

theorem covector_euclid {s : Set (X d)} {v : X d → X d} :
    (euclid s).Covector k v ↔ CNear k v s := /-impl-/ by
  rw [Covector, forall_euclid, Chart.euclid_cov, Chart.euclid_box]

theorem covector_zero : M.Covector k 0 := /-impl-/
  fun _ _ => cNear_const.congr fun _ _ => Mat.mv_zero _

theorem Covector.add (hv : M.Covector k v) (hw : M.Covector k w) :
    M.Covector k (v + w) := /-impl-/
  fun a ha => ((hv a ha).add (hw a ha)).congr fun _ _ => Mat.mv_add _ _ _

theorem Covector.func_smul (hv : M.Covector k v) {r : M → ℝ} (hr : M.Func k r)
    (hM : M.Good m) : M.Covector k (fun p => r p • v p) := /-impl-/
  fun a ha => ((hr.on_box hM ha).smul (hv a ha)).congr fun _ _ => Mat.mv_smul _ _ _

end

/-! ## Contractions and derivatives -/

variable {v w α : M → X d} {G : M → Mat d}

theorem Covector.dot (hα : M.Covector k α) (hv : M.Vector k v) (hM : M.Good m) :
    M.Func k (fun p => α p ⬝ᵥ v p) := /-impl-/ by
  refine (func_iff hM).mpr fun a ha => ?_
  have va := hM.valid ha
  have hn := (cNear_const (c := Mat.one d)).bil (hα a ha) (hv a ha)
  refine hn.congr fun x hx => ?_
  simpa only [va.right hx, Function.comp_apply, Chart.vec, Mat.one_bil] using
    (va.dot_cov (va.inv_maps hx) α (v (a.pt x))).symm

theorem Metric.lower (hG : M.Metric k G) (hv : M.Vector k v) (hM : M.Good m) :
    M.Covector k (fun p => (G p).mv (v p)) := /-impl-/ by
  intro a ha
  have va := hM.valid ha
  refine ((hG a ha).mv (hv a ha)).congr fun x hx => ?_
  dsimp only
  rw [Chart.cov, Chart.metric, Chart.vec, Mat.pull, Mat.mm_mv, Mat.mm_mv,
    Mat.inv_mv_mv (va.det _ (va.inv_maps hx))]

theorem Metric.bil (hG : M.Metric k G) (hv : M.Vector k v) (hw : M.Vector k w)
    (hM : M.Good m) : M.Func k (fun p => (G p).bil (v p) (w p)) := /-impl-/
  ((hG.lower hw hM).dot hv hM).congr hM fun _ _ =>
    (Mat.bil_eq_dot ..).trans (dotProduct_comm ..)

-- begin internal

private theorem det_metric (hc : c.Valid M.pts) (hd : ∀ p ∈ M.pts, (G p).det ≠ 0)
    (x) (hx : x ∈ c.box) : (c.metric G x).det ≠ 0 := by
  rw [Chart.metric, Mat.det_pull]
  exact mul_ne_zero (hd _ (hc.pt_mem hx)) (pow_ne_zero _ (hc.det_inv (hc.inv_maps hx)))

-- end internal

theorem Metric.raise (hG : M.Metric k G) (hα : M.Covector k α) (hM : M.Good m)
    (hd : ∀ p ∈ M.pts, (G p).det ≠ 0) :
    M.Vector k (fun p => (G p).inv.mv (α p)) := /-impl-/ by
  intro a ha
  have va := hM.valid ha
  refine (((hG a ha).mat_inv (det_metric va hd)).mv (hα a ha)).congr fun x hx => ?_
  dsimp only
  have hd' := va.det _ (va.inv_maps hx)
  rw [Chart.vec, Chart.metric, Chart.cov, Mat.inv_pull_mv _ (va.det_inv (va.inv_maps hx)),
    Mat.inv_inv hd']

theorem Metric.trace (hG : M.Metric k G) {H} (hH : M.Metric k H)
    (hM : M.Good m) (hd : ∀ p ∈ M.pts, (G p).det ≠ 0) :
    M.Func k (fun p => (G p).trace (H p)) := /-impl-/ by
  refine (func_iff hM).mpr fun a ha => ?_
  have va := hM.valid ha
  let F := fun z : Mat d × Mat d => z.1.trace z.2
  have hn := ((hG a ha).prodMk (hH a ha)).post_local (g := F)
    (fun _ hx => CAt.trace contDiff_fst.contDiffAt (det_metric va hd _ hx) contDiff_snd.contDiffAt)
  exact hn.congr fun _ hx => (Mat.trace_pull _ _ (va.det_inv (va.inv_maps hx))).symm

theorem FuncAt.cov_grad {r : M → ℝ} (hr : M.FuncAt 1 r p) (hM : M.Good m) (hc : M.IsChart i c)
    (hp : p ∈ c.dom) (a : Fin d) :
    c.cov (M.grad r) (c.coord p) a =
      eDeriv c.box (r ∘ c.pt) (c.coord p) (axis (X d) a) := /-impl-/ by
  rw [hc.cov_coord hp, hr.eDeriv_chart hM hc hp, ← grad_dot, ← Mat.bil_eq_dot, Mat.bil_axis_right]

/-- Regularity of the differential as a covector field. -/
theorem Func.covector_grad {r : M → ℝ} (hr : M.Func (k+1) r) (hM : M.Good m) :
    M.Covector k (M.grad r) := /-impl-/ by
  intro a ha
  have va := hM.isChart ha
  have hn := (hr.on_box hM ha).eDeriv_reg va.thick
  refine CNear.pi fun i => (hn.clm_apply (cNear_const (c := axis (X d) i))).congr fun x hx => ?_
  dsimp only
  rw [← va.right hx]
  exact ((hr _ (va.pt_mem hx)).of_le (one_le_step k)).cov_grad hM va (va.inv_maps hx) i

theorem Func.func_deriv (hr : M.Func (k+1) r) (hv : M.Vector k v) (hM : M.Good m) :
    M.Func k (fun p => M.deriv r p (v p)) := /-impl-/ by
  refine (func_iff hM).mpr fun a ha => ?_
  have va := hM.isChart ha
  have hn := ((hr.on_box hM ha).eDeriv_reg va.thick).clm_apply (hv a ha)
  refine hn.congr fun x hx => ?_
  have he := ((hr _ (va.pt_mem hx)).of_le (one_le_step k)).deriv_chart hM va (va.inv_maps hx)
  rw [va.right hx] at he
  exact he _

/-! ## Metric pullback -/

variable {H : N → Mat e}

/-- Components of pullback are given by pullback in coordinates. -/
theorem MapAt.pull_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) (H : N → Mat e) :
    c.metric (M.pull N f H) (c.coord p) =
      (b.metric H (b.coord (f p))).pull
        (eJac c.box (b.coord ∘ f ∘ c.pt) (c.coord p)) := /-impl-/ by
  rw [hc.metric_coord hp, pull, hf.eJac_chart hM hN hc hb hp hq,
    Mat.pull_mm, Mat.pull_mm, hb.pull_metric hq]

theorem MapAt.eventually_pull_chart (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom) (H : N → Mat e) :
    ∀ᶠ x in 𝓝[c.box] (c.coord p), c.metric (M.pull N f H) x =
      (b.metric H (b.coord (f (c.pt x)))).pull (eJac c.box (b.coord ∘ f ∘ c.pt) x) := /-impl-/ by
  have ht := hc.pt_tendsto' hp
  filter_upwards [self_mem_nhdsWithin, ht.eventually (hf.eventually hM.one hN.one (hc.mem hp)),
    (hf.tendsto.comp ht) (hb.dom_mem hq)] with x hx hf hq
  have he := hf.pull_chart hM hN hc hb (hc.inv_maps hx) hq H
  rwa [hc.right hx] at he

theorem MapAt.pull_near (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (h : CNearAt (k+1) (b.coord ∘ f ∘ c.pt) c.box (c.coord p))
    (hH : CNearAt k (b.metric H) b.box (b.coord (f p))) :
    CNearAt k (c.metric (M.pull N f H)) c.box (c.coord p) := /-impl-/ by
  have ht := (hb.coord_tendsto hq).comp (hf.tendsto.comp (hc.pt_tendsto' hp))
  exact ((hH.chain' (h.of_le le_self_add) ht).pull (h.eJac_reg hc.thick)).congr
    (hf.eventually_pull_chart hM hN hc hb hp hq H)

/-- Regularity of pullback: for `k` derivatives use `k+1` derivatives on
the map (measured in terms of the given atlases). -/
theorem Metric.pull (hH : N.Metric k H) (hf : M.Map N (k+1) f)
    (hM : M.Good m) (hN : N.Good n) : M.Metric k (M.pull N f H) := /-impl-/ by
  intro c hc
  have vc := hM.isChart hc
  refine vc.bij.forall.mpr fun p hp => ?_
  obtain ⟨b, hb, hq⟩ := hN.cover _ (hf.maps (vc.mem hp))
  have vb := hN.isChart hb
  exact ((hf.mapAt (vc.mem hp)).of_le (one_le_step k)).pull_near hM hN vc vb hp hq
    (hf.reg hc _ hp hb hq) (hH b hb _ (vb.maps hq))

theorem pull_congr (hM : M.Good m) (hp : p ∈ M.pts) (h : f =ᶠ[𝓝[M.pts] p] f')
    (H : N → Mat e) : M.pull N f H p = M.pull N f' H p := /-impl-/ by
  unfold pull
  rw [diff_congr hM hp h, h.self_of_nhdsWithin hp]

theorem pull_id (hM : M.Good m) (hp : p ∈ M.pts) (G : M → Mat d) :
    M.pull M id G p = G p := /-impl-/ by
  rw [pull, diff_id hM hp, Mat.pull_one, id_eq]

theorem MapAt.pull_comp (hg : N.MapAt L 1 g (f p)) (hf : M.MapAt N 1 f p)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hp : p ∈ M.pts) (G : L → Mat a) :
    M.pull L (g ∘ f) G p = M.pull N f (N.pull L g G) p := /-impl-/ by
  rw [pull, hg.diff_comp hf hM hN hL hp, Mat.pull_mm]
  rfl

theorem Map.pull_comp (hg : N.Map L 1 g) (hf : M.Map N 1 f)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hp : p ∈ M.pts) (G : L → Mat a) :
    M.pull L (g ∘ f) G p = M.pull N f (N.pull L g G) p := /-impl-/
  (hg.mapAt (hf.maps hp)).pull_comp (hf.mapAt hp) hM hN hL hp G

theorem IsChart.pull_pt (hc : M.IsChart i c) (hM : M.Good m) {x : X d} (hx : x ∈ c.box)
    (G : M → Mat d) :
    (euclid c.box).pull M c.pt G x = c.metric G x := /-impl-/ by
  rw [pull, hc.diff_pt hM hx, Chart.metric]

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
