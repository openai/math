module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Tangent bundle

`Tangent M` is the tangent bundle of an `Mfd`. It always has a topology.
If `h : Reg M 2`, it is naturally itself a C¹ manifold `M.TM h`.

* `p : Tangent M` has `p.base : M`, `p.vec : V n` (coordinates in
  the preferred chart at the basepoint). The latter should *not* be
  treated as a continuous function.
* `tangentCoords M e p` is the full coordinate vector of p in chart e.
  See `IsChart.lift`. The preferred chart on TM at p is exactly
  the lift of the preferred chart at p.base.
* `tangentMap M N f` is the tangent map. Similarly for `tangentMapWithin`.

Construction: compute transitions of lifted charts using only
differentiability in Euclidean space, then build topology from that atlas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Matrix Topology

variable {m n : ℕ}

@[ext]
structure Tangent (M : Mfd m) where
  base : M
  vec : V m

def tangentMap (M : Mfd m) (N : Mfd n) (f : M → N) (p : Tangent M) : Tangent N :=
  ⟨f p.base, jac M N f p.base *ᵥ p.vec⟩

def tangentMapWithin (M : Mfd m) (N : Mfd n) (f : M → N) (s : Set M) (p : Tangent M) :
    Tangent N :=
  ⟨f p.base, jacWithin M N f s p.base *ᵥ p.vec⟩

def tangentCoords (M : Mfd m) (e : M → V m) (p : Tangent M) : V (m + m) :=
  vprod m m (e p.base, jac M (flat m) e p.base *ᵥ p.vec)

namespace Tangent

variable {M : Mfd m} {e f : OpenPartialHomeomorph M (V m)} {k : ℕ∞ω}

/-- Technical compatibility used in the bundle construction. -/
def Compat (M : Mfd m) (k : ℕ∞ω) (e : OpenPartialHomeomorph M (V m)) : Prop :=
  ∀ x ∈ e.source,
    ContDiffAt ℝ k (e ∘ (M.chart x).symm) (M.chart x x) ∧
    ContDiffAt ℝ k (M.chart x ∘ e.symm) (e x)

lemma compat_chart (p : M) : Compat M 1 (M.chart p) := by
  have h (a b : M) (x : M) (ha : x ∈ (M.chart a).source) (hb : x ∈ (M.chart b).source) :
      ContDiffAt ℝ 1 (M.chart b ∘ (M.chart a).symm) (M.chart a x) := by
    refine (M.compat a b).contDiffAt ?_
    refine ((M.chart a).symm.trans (M.chart b)).open_source.mem_nhds ?_
    exact ⟨(M.chart a).map_source ha, by simpa [(M.chart a).left_inv ha]⟩
  intro x hx
  exact ⟨h _ _ _ (M.mem x) hx, h _ _ _ hx (M.mem x)⟩

private lemma compat_chart_of_reg (p : M) (h : Reg M k) : Compat M k (M.chart p) := by
  intro x hx
  exact ⟨(contDiffWithinAt_univ.mp ((h x).2 x p (M.mem x) hx)),
    contDiffWithinAt_univ.mp ((h x).2 p x hx (M.mem x))⟩

lemma compat_of_isChart (he : IsChart M k e) : Compat M k e := by
  intro x hx
  constructor
  · refine ((he.cdOn x hx).2 x (e x) (M.mem x) trivial).contDiffAt ?_
    exact (M.chart x).continuousAt_symm ((M.chart x).map_source (M.mem x))
      (e.open_source.mem_nhds (by simpa [(M.chart x).left_inv (M.mem x)]))
  · have hx' := e.map_source hx
    refine ((he.symm_cdOn _ hx').2 (e x) x trivial ?_).contDiffAt ?_
    · rw [e.left_inv hx]; exact M.mem x
    · exact e.open_target.mem_nhds hx'

private lemma through_center {y : V m} (hy : y ∈ e.target) :
    let x := e.symm y
    (f ∘ e.symm) =ᶠ[𝓝 y] ((f ∘ (M.chart x).symm) ∘ (M.chart x ∘ e.symm)) := by
  intro x
  filter_upwards [(e.continuousAt_symm hy) ((M.chart x).open_source.mem_nhds (M.mem x))]
    with z hz
  exact congrArg f ((M.chart x).left_inv hz).symm

private lemma compat_trans (he : Compat M k e) (hf : Compat M k f) {y : V m}
    (hy : y ∈ e.target) (hf' : e.symm y ∈ f.source) :
    ContDiffAt ℝ k (f ∘ e.symm) y := by
  have h := (he _ (e.map_target hy)).2
  rw [e.right_inv hy] at h
  exact ((hf _ hf').1.comp y h).congr_of_eventuallyEq (through_center hy)

private lemma trans_jac (he : Compat M 1 e) (hf : Compat M 1 f) {y : V m}
    (hy : y ∈ e.target) (hf' : e.symm y ∈ f.source) (v : V m) :
    jac M (flat m) f (e.symm y) *ᵥ (jac (flat m) M e.symm y *ᵥ v) =
      fderiv ℝ (f ∘ e.symm) y v := by
  have h := (he _ (e.map_target hy)).2
  rw [e.right_inv hy] at h
  have hd1 := (h.differentiableAt one_ne_zero).hasFDerivAt
  have hd2 := ((hf _ hf').1.differentiableAt one_ne_zero).hasFDerivAt
  rw [((hd2.comp y hd1).congr_of_eventuallyEq (through_center hy)).fderiv]
  have mv (A : Mat m m) (w : V m) : A *ᵥ w = matCL m m A w :=
    (Matrix.toLin'_apply A w).symm
  rw [mv, mv]
  unfold jac
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

private lemma jac_right (he : Compat M 1 e) {y : V m} (hy : y ∈ e.target) :
    jac M (flat m) e (e.symm y) * jac (flat m) M e.symm y = 1 := by
  have eq : (e ∘ e.symm) =ᶠ[𝓝 y] id := e.eventually_right_inverse hy
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, trans_jac he he hy (e.map_target hy),
    eq.fderiv_eq, fderiv_id, Matrix.one_mulVec]
  rfl

/-- The change to a compatible chart before introducing the topology. -/
def liftPartial (he : Compat M 1 e) : PartialEquiv (Tangent M) (V (m + m)) where
  toFun := tangentCoords M e
  invFun w := let (y, v) := (vprod m m).symm w; tangentMap (flat m) M e.symm ⟨y, v⟩
  source := base ⁻¹' e.source
  target := (fun w => ((vprod m m).symm w).1) ⁻¹' e.target
  map_source' _ hp := by
    rw [mem_preimage]
    simp only [tangentCoords, ContinuousLinearEquiv.symm_apply_apply]
    exact e.map_source hp
  map_target' _ hy := e.map_target hy
  left_inv' p hp := by
    have h := jac_right he (e.map_source hp)
    rw [e.left_inv hp] at h
    simp only [tangentCoords, tangentMap, ContinuousLinearEquiv.symm_apply_apply,
      e.left_inv hp, Matrix.mulVec_mulVec, mul_eq_one_comm.mp h, Matrix.one_mulVec]
  right_inv' y hy := by
    simp only [tangentCoords, tangentMap, e.right_inv hy,
      Matrix.mulVec_mulVec, jac_right he hy, Matrix.one_mulVec, Prod.mk.eta]
    exact (vprod m m).apply_symm_apply _

lemma lift_deriv (g : V m → V n) (p : V (m + m))
    (hg : ContDiffAt ℝ (k + 1) g ((vprod m m).symm p).1) :
    ContDiffAt ℝ k (fun w =>
      vprod n n (g ((vprod m m).symm w).1,
        fderiv ℝ g ((vprod m m).symm w).1 ((vprod m m).symm w).2)) p := by
  have h : ContDiffAt ℝ k (vprod m m).symm p := (vprod m m).symm.contDiff.contDiffAt
  exact (vprod n n).contDiff.contDiffAt.comp p <|
    ((hg.of_le (le_self_add)).comp p h.fst).prodMk
      (((hg.fderiv_right le_rfl).comp p h.fst).clm_apply h.snd)

private lemma lift_open (he : Compat M 1 e) (hf : Compat M 1 f) :
    IsOpen ((liftPartial he).symm.trans (liftPartial hf)).source := by
  exact (e.symm.trans f).open_source.preimage ((vprod m m).symm.continuous.fst)

private lemma lift_trans_at (he : Compat M 1 e) (hf : Compat M 1 f)
    (w : V (m + m))
    (hw : w ∈ ((liftPartial he).symm.trans (liftPartial hf)).source)
    (hd : ContDiffAt ℝ (k + 1) (f ∘ e.symm) ((vprod m m).symm w).1) :
    ContDiffAt ℝ k (liftPartial hf ∘ (liftPartial he).symm) w := by
  refine (lift_deriv _ w hd).congr_of_eventuallyEq ?_
  filter_upwards [(lift_open he hf).mem_nhds hw] with z hz
  exact congrArg (fun v => vprod m m (_, v)) (trans_jac he hf hz.1 hz.2 _)

private lemma lift_trans (he : Compat M 1 e) (hf : Compat M 1 f)
    (he' : Compat M (k + 1) e) (hf' : Compat M (k + 1) f) (w : V (m + m))
    (hw : w ∈ ((liftPartial he).symm.trans (liftPartial hf)).source) :
    ContDiffAt ℝ k (liftPartial hf ∘ (liftPartial he).symm) w := by
  exact lift_trans_at _ _ _ hw (compat_trans he' hf' hw.1 hw.2)

def core (M : Mfd m) : ChartedSpaceCore (V (m + m)) (Tangent M) where
  atlas := {L | ∃ e, ∃ he : Compat M 1 e, L = liftPartial he}
  chartAt p := liftPartial (compat_chart p.base)
  mem_chart_source p := M.mem p.base
  chart_mem_atlas p := ⟨_, compat_chart p.base, rfl⟩
  open_source := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact lift_open he hf
  continuousOn_toFun := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩ w hw
    exact (lift_trans (k := 0) he hf (by simpa) (by simpa) w hw).continuousAt.continuousWithinAt

instance : TopologicalSpace (Tangent M) := (core M).toTopologicalSpace

def liftCompat (he : Compat M 1 e) : OpenPartialHomeomorph (Tangent M) (V (m + m)) :=
  (core M).openPartialHomeomorph (liftPartial he) ⟨e, he, rfl⟩

/-- Tangent bundle chart based at x; covers the full fiber there. -/
def chart (M : Mfd m) (x : M) : OpenPartialHomeomorph (Tangent M) (V (m + m)) :=
  liftCompat (compat_chart x)

theorem mem_chart (p : Tangent M) : p ∈ (chart M p.base).source := M.mem p.base

theorem continuous_base : Continuous (base : Tangent M → M) := by
  rw [continuous_iff_continuousAt]
  intro p
  let a := chart M p.base
  have hp : p ∈ a.source := mem_chart p
  have hinv : ContinuousAt (base ∘ a.symm) (a p) :=
    ((M.chart p.base).continuousAt_symm (a.map_source hp)).comp
      (f := fun w => ((vprod m m).symm w).1) ((vprod m m).symm.continuous.fst.continuousAt)
  refine (hinv.comp (a.continuousAt hp)).congr ?_
  filter_upwards [a.open_source.mem_nhds hp] with y hy
  exact congrArg base (a.left_inv hy)

instance : T2Space (Tangent M) := by
  rw [t2Space_iff_disjoint_nhds]
  intro p q hpq
  by_cases h : p.base = q.base
  · let e := chart M p.base
    have hp : p ∈ e.source := mem_chart p
    have hq : q ∈ e.source := by dsimp only [e]; rw [h]; exact mem_chart q
    have hne : e p ≠ e q := fun he => hpq (e.injOn hp hq he)
    exact Tendsto.disjoint (e.continuousAt hp) (disjoint_nhds_nhds.mpr hne) (e.continuousAt hq)
  · exact Tendsto.disjoint continuous_base.continuousAt (disjoint_nhds_nhds.mpr h)
      continuous_base.continuousAt

instance : SecondCountableTopology (Tangent M) := by
  obtain ⟨s, hsc, hs⟩ :=
    isOpen_iUnion_countable (fun x => (M.chart x).source) (fun x => (M.chart x).open_source)
  have : Countable s := hsc
  have (x : s) : SecondCountableTopology ↥(chart M x).source :=
    (chart M x).secondCountableTopology_source
  refine secondCountableTopology_of_countable_cover
    (fun x : s => (chart M x).open_source) ?_
  apply eq_univ_of_forall
  intro p
  have : p.base ∈ ⋃ x ∈ s, (M.chart x).source := hs.symm ▸ mem_iUnion.mpr ⟨_, M.mem p.base⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp this
  exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpx⟩
end Tangent

open Tangent

variable {M : Mfd m} {e : OpenPartialHomeomorph M (V m)} {k : ℕ∞ω}

/-- Full tangent-bundle chart. -/
def IsChart.lift (he : IsChart M 1 e) : OpenPartialHomeomorph (Tangent M) (V (m + m)) :=
  liftCompat (compat_of_isChart he)

/-- Tangent bundle as C¹ manifold. -/
abbrev Mfd.TM (M : Mfd m) (h : Reg M 2) : Mfd (m + m) where
  carrier := Tangent M
  chart p := Tangent.chart M p.base
  mem p := mem_chart p
  compat p q w hw := by
    exact (lift_trans (k := 1) (compat_chart p.base) (compat_chart q.base)
      (compat_chart_of_reg _ h) (compat_chart_of_reg _ h) w hw).contDiffWithinAt

lemma reg_TM (h : Reg M 2) (h' : Reg M (k + 1)) : Reg (M.TM h) k := by
  intro p
  refine ⟨continuousWithinAt_id, ?_⟩
  intro a b ha hb
  let f := chart M a.base
  let g := chart M b.base
  have hy : f p ∈ (f.symm.trans g).source :=
    ⟨f.map_source ha, by change f.symm (f p) ∈ g.source; rw [f.left_inv ha]; exact hb⟩
  exact (lift_trans (compat_chart a.base) (compat_chart b.base)
    (compat_chart_of_reg _ h') (compat_chart_of_reg _ h') _ hy).contDiffWithinAt

lemma IsChart.isChart_lift (he : IsChart M 1 e) (h : Reg M 2)
    (he' : IsChart M (k + 1) e) : IsChart (M.TM h) k he.lift := by
  constructor
  · intro p hp
    refine ⟨(he.lift.continuousAt hp).continuousWithinAt, ?_⟩
    intro a _ ha _
    let f := chart M a.base
    have hw : f p ∈ (f.symm.trans he.lift).source :=
      ⟨f.map_source ha, by change f.symm (f p) ∈ he.lift.source; rwa [f.left_inv ha]⟩
    refine (lift_trans_at (compat_chart a.base) (compat_of_isChart he) (f p) hw ?_).contDiffWithinAt
    have eq : ((vprod m m).symm (f p)).1 = M.chart a.base p.base :=
      congrArg Prod.fst ((vprod m m).symm_apply_apply _)
    rw [eq]
    refine ((he'.cdOn p.base hp).2 _ (e p.base) ha trivial).contDiffAt ?_
    let g := M.chart a.base
    exact (g.continuousAt_symm (g.map_source ha)) (e.open_source.mem_nhds
      ((g.left_inv ha).symm ▸ (show p.base ∈ e.source from hp)))
  · intro w hw
    refine ⟨(he.lift.symm.continuousAt hw).continuousWithinAt, ?_⟩
    intro _ a _ ha
    refine (lift_trans_at (compat_of_isChart he) (compat_chart a.base)
      w ⟨hw, ha⟩ ?_).contDiffWithinAt
    let x := ((vprod m m).symm w).1
    exact ((he'.symm_cdOn x hw).2 x a.base trivial ha).contDiffAt (e.open_target.mem_nhds hw)

lemma IsChart.lift_apply (he : IsChart M 1 e) (p : Tangent M) :
    he.lift p = tangentCoords M e p := rfl

lemma IsChart.lift_symm_apply (he : IsChart M 1 e) (w : V (m + m)) :
    he.lift.symm w = tangentMap (flat m) M e.symm
      ⟨((vprod m m).symm w).1, ((vprod m m).symm w).2⟩ := rfl

lemma IsChart.lift_source (he : IsChart M 1 e) :
    he.lift.source = base ⁻¹' e.source := rfl

lemma IsChart.lift_target (he : IsChart M 1 e) :
    he.lift.target = (fun w => ((vprod m m).symm w).1) ⁻¹' e.target := rfl

lemma IsChart.lift_chart {p : Tangent M} (he : IsChart M 1 (M.chart p.base)) (h : Reg M 2) :
    (M.TM h).chart p = he.lift := rfl

lemma tangentMap_base (N : Mfd n) (f : M → N) (p : Tangent M) :
    (tangentMap M N f p).base = f p.base := rfl

lemma tangentMap_vec (N : Mfd n) (f : M → N) (p : Tangent M) :
    (tangentMap M N f p).vec = jac M N f p.base *ᵥ p.vec := rfl

namespace Tangent

/-- The vector coordinates in a fixed chart. -/
def coord (M : Mfd m) (e : M → V m) (p : Tangent M) : V m :=
  jac M (flat m) e p.base *ᵥ p.vec

variable {ι : Type*} {l : Filter ι} {f : ι → Tangent M} {p : Tangent M}

private theorem Compat.tendsto_iff (he : Compat M 1 e) (hp : p.base ∈ e.source) :
    Tendsto f l (𝓝 p) ↔
      Tendsto (base ∘ f) l (𝓝 p.base) ∧ Tendsto (coord M e ∘ f) l (𝓝 (coord M e p)) := by
  let a := liftCompat he
  change p ∈ a.source at hp
  constructor
  · intro h
    refine ⟨continuous_base.continuousAt.tendsto.comp h, ?_⟩
    have g := ((vprod m m).symm.continuous.snd.continuousAt.tendsto.comp
      ((a.continuousAt hp).tendsto.comp h))
    simpa only [show ⇑a = tangentCoords M e from rfl, Function.comp_def, coord, tangentCoords,
      ContinuousLinearEquiv.symm_apply_apply] using g
  · rintro ⟨hb, hv⟩
    have g : Tendsto (a ∘ f) l (𝓝 (a p)) :=
      (vprod m m).continuous.continuousAt.tendsto.comp
        (((e.continuousAt hp).tendsto.comp hb).prodMk_nhds hv)
    have g' := (a.continuousAt_symm (a.map_source hp)).tendsto.comp g
    rw [a.left_inv hp] at g'
    refine g'.congr' ?_
    filter_upwards [hb.eventually (e.open_source.mem_nhds hp)] with x hx
    exact a.left_inv hx

theorem tendsto_iff (x : M) (hp : p.base ∈ (M.chart x).source) :
    Tendsto f l (𝓝 p) ↔
      Tendsto (base ∘ f) l (𝓝 p.base) ∧
      Tendsto (coord M (M.chart x) ∘ f) l (𝓝 (coord M (M.chart x) p)) :=
  (compat_chart _).tendsto_iff hp

theorem tendsto_iff_chart (he : IsChart M 1 e) (hp : p.base ∈ e.source) :
    Tendsto f l (𝓝 p) ↔
      Tendsto (base ∘ f) l (𝓝 p.base) ∧
      Tendsto (coord M e ∘ f) l (𝓝 (coord M e p)) :=
  (compat_of_isChart he).tendsto_iff hp

instance : MulAction ℝ (Tangent M) where
  smul r p := ⟨p.base, r • p.vec⟩
  one_smul p := congrArg (mk p.base) (one_smul ℝ p.vec)
  mul_smul a b p := congrArg (mk p.base) (mul_smul a b p.vec)

@[simp] theorem smul_base (r : ℝ) (p : Tangent M) : (r • p).base = p.base := rfl

@[simp] theorem smul_vec (r : ℝ) (p : Tangent M) : (r • p).vec = r • p.vec := rfl

theorem coord_smul (e : M → V m) (r : ℝ) (p : Tangent M) :
    coord M e (r • p) = r • coord M e p :=
  Matrix.mulVec_smul _ _ _

instance : ContinuousSMul ℝ (Tangent M) := by
  constructor
  rw [continuous_iff_continuousAt]
  intro w
  have hs := (tendsto_iff _ (M.mem w.2.base)).mp (continuous_snd.continuousAt (x := w))
  apply (tendsto_iff (p := w.1 • w.2) w.2.base (M.mem w.2.base)).mpr
  refine ⟨hs.1, ?_⟩
  simpa only [Function.comp_def, coord_smul] using
    (continuous_fst.continuousAt (x := w)).tendsto.smul hs.2

instance : Neg (Tangent M) where
  neg p := ⟨p.base, -p.vec⟩

@[simp] theorem neg_base (p : Tangent M) : (-p).base = p.base := rfl

@[simp] theorem neg_vec (p : Tangent M) : (-p).vec = -p.vec := rfl

theorem neg_eq_smul (p : Tangent M) : -p = (-1 : ℝ) • p :=
  congrArg (mk p.base) (neg_one_smul ℝ p.vec).symm

instance : ContinuousNeg (Tangent M) := by
  constructor
  simp_rw [neg_eq_smul]
  exact (continuous_const (y := (-1 : ℝ))).smul (continuous_id' (X := Tangent M))

end Tangent

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
