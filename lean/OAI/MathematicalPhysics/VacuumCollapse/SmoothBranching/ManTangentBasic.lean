module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

/-!
# Tangent bundle operations

* `cdWithinAt_tangent_iff`: mapping into TM, test separately the base
  and the vector coordinates in any fixed chart. Testing all preferred
  charts avoids requiring any extra regularity. See also
  `cdWithinAt_tangent_iff_of_reg` to test just one.
* Vector operations `CdWithinAt.tangentAdd` etc.
* Fiber embedding, Jacobians for base, fiber and zero section.
* Functoriality and differentiability of the tangent map.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter Topology Tangent
open scoped ContDiff Matrix

variable {m n : ℕ} {M : Mfd m} {N : Mfd n} {k : ℕ∞ω}

namespace Tangent

lemma coord_self (w : Tangent M) :
    coord M (M.chart w.base) w = w.vec := by
  rw [coord, jac_chart, Matrix.one_mulVec]

lemma chart_apply (p : M) (w : Tangent M) :
    chart M p w = vprod m m (M.chart p w.base, coord M (M.chart p) w) :=
  rfl

lemma chart_self (w : Tangent M) :
    chart M w.base w = vprod m m (M.chart w.base w.base, w.vec) := by
  rw [chart_apply, coord_self]

end Tangent

/-! ## Coordinate criterion -/

section

variable {h : Reg M 2} {s : Set N} {x : N} {f : N → Tangent M}

private lemma coord_aux (hf : CdWithinAt N (M.TM h) k f s x) (a : N) (p : M)
    (ha : x ∈ (N.chart a).source) (hp : (f x).base ∈ (M.chart p).source) :
    ContDiffWithinAt ℝ k ((fun w : Tangent M =>
      (M.chart p w.base, coord M (M.chart p) w)) ∘ f ∘ (N.chart a).symm)
      ((N.chart a).symm ⁻¹' s) (N.chart a x) := by
  have h' := (vprod m m).symm.contDiff.contDiffAt.comp_contDiffWithinAt _
    (hf.2 a ⟨p, 0⟩ ha hp)
  change ContDiffWithinAt _ _ (⇑(vprod m m).symm ∘ chart M p ∘ f ∘ _) _ _ at h'
  simpa only [Function.comp_def, chart_apply, ContinuousLinearEquiv.symm_apply_apply] using h'

lemma CdWithinAt.tangentBase (hf : CdWithinAt N (M.TM h) k f s x) :
    CdWithinAt N M k (base ∘ f) s x :=
  ⟨continuous_base.continuousAt.comp_continuousWithinAt hf.1,
   fun a p ha hp => (coord_aux hf a p ha hp).fst⟩

lemma CdWithinAt.tangentCoord (hf : CdWithinAt N (M.TM h) k f s x) {p : M}
    (hp : (f x).base ∈ (M.chart p).source) :
    CdWithinAt N (flat m) k (coord M (M.chart p) ∘ f) s x :=
  ⟨((Tangent.tendsto_iff _ hp).mp hf.1).2,
   fun a _ ha _ => (coord_aux hf a p ha hp).snd⟩

private lemma chart_aux (hb : CdWithinAt N M k (base ∘ f) s x) {p : M}
    (hp : (f x).base ∈ (M.chart p).source)
    (hc : CdWithinAt N (flat m) k (coord M (M.chart p) ∘ f) s x) :
    CdWithinAt N (flat _) k (chart M p ∘ f) s x := by
  have hf : ContinuousWithinAt f s x :=
    (Tangent.tendsto_iff _ hp).mpr ⟨hb.1, hc.1⟩
  refine ⟨((chart M p).continuousAt hp).comp_continuousWithinAt hf, ?_⟩
  intro a _ ha _
  exact (vprod m m).contDiff.contDiffAt.comp_contDiffWithinAt _
    ((hb.2 a p ha hp).prodMk (hc.2 a 0 ha trivial))

lemma cdWithinAt_tangent_iff :
    CdWithinAt N (M.TM h) k f s x ↔ CdWithinAt N M k (base ∘ f) s x ∧
      ∀ p : M, (f x).base ∈ (M.chart p).source →
        CdWithinAt N (flat m) k (coord M (M.chart p) ∘ f) s x := by
  refine ⟨fun hf => ⟨hf.tangentBase, fun _ hp => hf.tangentCoord hp⟩, ?_⟩
  rintro ⟨hb, hc⟩
  exact ⟨(Tangent.tendsto_iff _ (M.mem _)).mpr ⟨hb.1, (hc _ (M.mem _)).1⟩,
    fun a w ha hw => (chart_aux hb hw (hc w.base hw)).2 a 0 ha trivial⟩

lemma CdAt.tangentBase (hf : CdAt N (M.TM h) k f x) :
    CdAt N M k (base ∘ f) x :=
  CdWithinAt.tangentBase hf

lemma CdAt.tangentCoord (hf : CdAt N (M.TM h) k f x) {p : M}
    (hp : (f x).base ∈ (M.chart p).source) :
    CdAt N (flat m) k (coord M (M.chart p) ∘ f) x :=
  CdWithinAt.tangentCoord hf hp

lemma cdAt_tangent_iff :
    CdAt N (M.TM h) k f x ↔ CdAt N M k (base ∘ f) x ∧
      ∀ p : M, (f x).base ∈ (M.chart p).source →
        CdAt N (flat m) k (coord M (M.chart p) ∘ f) x :=
  cdWithinAt_tangent_iff

/-! ## Operations -/

variable {a : N → M} {v w : N → V m} {r : N → ℝ}

lemma CdWithinAt.tangentZero (ha : CdWithinAt N M k a s x) (h : Reg M 2) :
    CdWithinAt N (M.TM h) k (fun y => ⟨a y, 0⟩) s x := by
  refine cdWithinAt_tangent_iff.mpr ⟨ha, fun p _ => ?_⟩
  simp only [Function.comp_def, coord, Matrix.mulVec_zero]
  exact cdWithinAt_const

lemma CdWithinAt.tangentAdd
    (hv : CdWithinAt N (M.TM h) k (fun y => ⟨a y, v y⟩) s x)
    (hw : CdWithinAt N (M.TM h) k (fun y => ⟨a y, w y⟩) s x) :
    CdWithinAt N (M.TM h) k (fun y => ⟨a y, v y + w y⟩) s x := by
  refine cdWithinAt_tangent_iff.mpr ⟨hv.tangentBase, fun p hp => ?_⟩
  have hv' := hv.tangentCoord hp
  have hw' := hw.tangentCoord hp
  simp only [Function.comp_def, coord, Matrix.mulVec_add]
  exact ⟨hv'.1.add hw'.1, fun b _ hb _ => (hv'.2 b 0 hb trivial).add (hw'.2 b 0 hb trivial)⟩

lemma CdWithinAt.tangentSMul (hr : CdWithinAt N line k r s x)
    (hf : CdWithinAt N (M.TM h) k f s x) :
    CdWithinAt N (M.TM h) k (fun y => r y • f y) s x := by
  refine cdWithinAt_tangent_iff.mpr ⟨hf.tangentBase, fun p hp => ?_⟩
  have h' := hf.tangentCoord hp
  simp only [Function.comp_def, coord_smul]
  refine ⟨hr.1.smul h'.1, ?_⟩
  intro b _ hb _
  exact (contDiffWithinAt_pi.mp (hr.2 b 0 hb trivial) 0).smul (h'.2 b 0 hb trivial)

lemma CdWithinAt.tangentNeg (hf : CdWithinAt N (M.TM h) k f s x) :
    CdWithinAt N (M.TM h) k (fun y => -f y) s x := by
  simp_rw [neg_eq_smul]
  exact cdWithinAt_const.tangentSMul hf

lemma CdAt.tangentZero (ha : CdAt N M k a x) (h : Reg M 2) :
    CdAt N (M.TM h) k (fun y => ⟨a y, 0⟩) x :=
  CdWithinAt.tangentZero ha h

lemma CdAt.tangentAdd
    (hv : CdAt N (M.TM h) k (fun y => ⟨a y, v y⟩) x)
    (hw : CdAt N (M.TM h) k (fun y => ⟨a y, w y⟩) x) :
    CdAt N (M.TM h) k (fun y => ⟨a y, v y + w y⟩) x :=
  CdWithinAt.tangentAdd hv hw

lemma CdAt.tangentSMul (hr : CdAt N line k r x) (hf : CdAt N (M.TM h) k f x) :
    CdAt N (M.TM h) k (fun y => r y • f y) x :=
  CdWithinAt.tangentSMul hr hf

lemma CdAt.tangentNeg (hf : CdAt N (M.TM h) k f x) :
    CdAt N (M.TM h) k (fun y => -f y) x :=
  CdWithinAt.tangentNeg hf

end

/-! ## The fiber, projection and zero section -/

namespace Tangent

lemma isEmbedding_fiber (x : M) : IsEmbedding (mk x) := by
  refine ⟨isInducing_iff_nhds.mpr ?_, fun _ _ h => congrArg vec h⟩
  intro v
  have e (l : Filter (V m)) : l ≤ comap (mk x) (𝓝 (mk x v)) ↔ l ≤ 𝓝 v := by
    rw [← map_le_iff_le_comap]
    change Tendsto _ _ _ ↔ _
    rw [tendsto_iff x (M.mem x)]
    simp only [Function.comp_def, coord, jac_chart, Matrix.one_mulVec]
    exact (and_iff_right tendsto_const_nhds).trans tendsto_id'
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

lemma isClosedEmbedding_fiber (x : M) : IsClosedEmbedding (mk x) := by
  refine ⟨isEmbedding_fiber x, ?_⟩
  have he : range (mk x) = base ⁻¹' {x} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact rfl
    · rintro ⟨y,v⟩ (hy : y = x)
      subst y
      exact ⟨v, rfl⟩
  rw [he]
  exact isClosed_singleton.preimage continuous_base

variable (h : Reg M 2)

lemma cd_fiber (x : M) : Cd (flat m) (M.TM h) k (mk x) := by
  intro v
  refine cdAt_tangent_iff.mpr ⟨cdAt_const, fun p _ => ?_⟩
  exact cdAt_flat_iff.mpr (matCL m m (jac M (flat m) (M.chart p) x)).contDiff.contDiffAt

lemma jac_fiber_mulVec (x : M) (v w : V m) :
    jac (flat m) (M.TM h) (mk x) v *ᵥ w = vprod m m (0, w) := by
  rw [jac, matCL_symm_mulVec]
  have he : inCharts (flat m) (M.TM h) (mk x) v (mk x v) =
      vprod m m ∘ fun u => (M.chart x x, id u) :=
    funext fun u => chart_self (mk x u)
  have hd := (vprod m m).hasFDerivAt.comp v
    ((hasFDerivAt_const (M.chart x x) v).prodMk (hasFDerivAt_id v))
  rw [he, show (flat m).chart v v = v from rfl, hd.fderiv]
  rfl

lemma jac_base_mulVec (p : Tangent M) (w : V (m+m)) :
    jac (M.TM h) M base p *ᵥ w = ((vprod m m).symm w).1 := by
  rw [jac, matCL_symm_mulVec]
  let e := (M.TM h).chart p
  have he : inCharts (M.TM h) M base p p.base =ᶠ[𝓝 (e p)] fun y =>
      ((vprod m m).symm y).1 := by
    filter_upwards [e.open_target.mem_nhds (e.map_source ((M.TM h).mem p))] with y hy
    exact (M.chart p.base).right_inv hy
  rw [he.fderiv_eq, (vprod m m).symm.hasFDerivAt.fst.fderiv]
  rfl

lemma jac_zero_mulVec (x : M) (w : V m) :
    jac M (M.TM h) (fun y => mk y 0) x *ᵥ w = vprod m m (w, 0) := by
  rw [jac, matCL_symm_mulVec]
  let e := M.chart x
  have he : inCharts M (M.TM h) (fun y => mk y 0) x (mk x 0) =ᶠ[𝓝 (e x)]
      vprod m m ∘ fun u => (id u, 0) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source (M.mem x))] with u hu
    change vprod m m (e (e.symm u), _ *ᵥ 0) = vprod m m (u, 0)
    rw [e.right_inv hu, Matrix.mulVec_zero]
  have hd := (vprod m m).hasFDerivAt.comp (e x)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (0 : V m) (e x)))
  rw [he.fderiv_eq, hd.fderiv]
  rfl

end Tangent

lemma CdAt.comp_tangentBase {f : M → N} {p : Tangent M}
    (hf : CdAt M N k f p.base) (h : Reg M 2) :
    CdAt (M.TM h) N k (f ∘ base) p := by
  refine ⟨(hf.continuousAt.comp continuous_base.continuousAt).continuousWithinAt, ?_⟩
  intro a q ha hq
  let z := (M.TM h).chart a p
  have hc := hf.contDiffAt (a := a.base) (b := q) ha hq
  have eq : ((vprod m m).symm z).1 = M.chart a.base p.base :=
    congrArg Prod.fst ((vprod m m).symm_apply_apply _)
  rw [← eq] at hc
  exact (hc.comp z (vprod m m).symm.contDiff.contDiffAt.fst).contDiffWithinAt

lemma Tangent.cd_base (h : Reg M 2) (hr : Reg M k) : Cd (M.TM h) M k base :=
  fun p => (hr _).comp_tangentBase (p := p) h

/-! ## The tangent map -/

variable {f : M → N}

lemma tangentMap_id : tangentMap M M id = id := by
  funext p
  rw [tangentMap, jac_id, Matrix.one_mulVec]
  rfl

lemma tangentMap_smul (r : ℝ) (p : Tangent M) :
    tangentMap M N f (r • p) = r • tangentMap M N f p :=
  congrArg (mk (f p.base)) (Matrix.mulVec_smul _ _ _)

lemma tangentMap_comp {l} {P : Mfd l} {g : N → P}
    (p : Tangent M) (hg : CdAt N P 1 g (f p.base)) (hf : CdAt M N 1 f p.base) :
    tangentMap M P (g ∘ f) p = tangentMap N P g (tangentMap M N f p) := by
  rw [tangentMap, jac_comp _ hg hf, ← Matrix.mulVec_mulVec]
  rfl

lemma tangentMap_chart_coord {a : M} {b : N} {z : V (m+m)}
    (hz : z ∈ (chart M a).target)
    (hf : CdAt M N 1 f ((chart M a).symm z).base)
    (hb : f ((chart M a).symm z).base ∈ (N.chart b).source) :
    coord N (N.chart b) (tangentMap M N f ((chart M a).symm z)) =
      fderiv ℝ (inCharts M N f a b) ((vprod m m).symm z).1 ((vprod m m).symm z).2 := by
  let x := ((vprod m m).symm z).1
  have ha := (M.isChart a).symm_cdAt (y := x) hz
  change CdAt M N 1 f ((M.chart a).symm x) at hf
  have hb' : CdAt N (flat n) 1 (N.chart b) ((f ∘ (M.chart a).symm) x) :=
    (N.isChart b).cdAt hb
  rw [← jac_flat_mulVec, inCharts,
    jac_comp (M := flat m) x hb' (hf.comp (M := flat m) x ha),
    jac_comp (M := flat m) x hf ha, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

variable {p : Tangent M}

lemma tangentMap_transition (hf : CdAt M N (k+1) f p.base)
    {a : M} {b : N} (ha : p.base ∈ (M.chart a).source) (hb : f p.base ∈ (N.chart b).source) :
    ContDiffAt ℝ k (chart N b ∘ tangentMap M N f ∘ (chart M a).symm) (chart M a p) := by
  let e := chart M a
  have he : p ∈ e.source := ha
  have eq : ((vprod m m).symm (e p)).1 = M.chart a p.base :=
    congrArg Prod.fst ((vprod m m).symm_apply_apply _)
  have hc : ContDiffAt ℝ (k + 1) (inCharts M N f a b) ((vprod m m).symm (e p)).1 :=
    eq.symm ▸ hf.contDiffAt ha hb
  refine (lift_deriv _ _ hc).congr_of_eventuallyEq ?_
  have ht := continuous_base.continuousAt.tendsto.comp (e.tendsto_symm he)
  have h₁ : CdAt M N 1 f p.base := hf.of_le le_add_self
  filter_upwards [e.open_target.mem_nhds (e.map_source he),
    ht.eventually (h₁.eventually M.reg_one N.reg_one (by decide)),
    ht (hf.continuousAt ((N.chart b).open_source.mem_nhds hb))]
    with z hz h₁' hb'
  exact congrArg (fun v => vprod n n (_, v)) (tangentMap_chart_coord hz h₁' hb')

lemma continuousAt_tangentMap (hf : CdAt M N 1 f p.base) :
    ContinuousAt (tangentMap M N f) p := by
  let e := chart M p.base
  let d := chart N (f p.base)
  have he : p ∈ e.source := mem_chart _
  have hd : tangentMap M N f p ∈ d.source := N.mem _
  have h : ContinuousAt (d ∘ tangentMap M N f) p := by
    have hc := tangentMap_transition (p := p) (k := 0) (by simpa) (M.mem _) (N.mem (f p.base))
    refine (hc.continuousAt.comp (e.continuousAt he)).congr ?_
    filter_upwards [e.open_source.mem_nhds he] with y hy
    exact congrArg (d ∘ tangentMap M N f) (e.left_inv hy)
  have hs : tangentMap M N f ⁻¹' d.source ∈ 𝓝 p :=
    (hf.continuousAt.comp continuous_base.continuousAt)
      ((N.chart _).open_source.mem_nhds (N.mem _))
  have hi : ContinuousAt d.symm ((d ∘ tangentMap M N f) p) :=
    d.continuousAt_symm (d.map_source hd)
  refine (hi.comp h).congr ?_
  filter_upwards [hs] with y hy using d.left_inv hy

lemma CdAt.tangentMap (hf : CdAt M N (k+1) f p.base) (hM : Reg M 2) (hN : Reg N 2) :
    CdAt (M.TM hM) (N.TM hN) k (tangentMap M N f) p :=
  ⟨(continuousAt_tangentMap (hf.of_le le_add_self)).continuousWithinAt,
    fun a b ha hb =>
      (tangentMap_transition (a := a.base) (b := b.base) hf ha hb).contDiffWithinAt⟩

lemma Cd.tangentMap (hf : Cd M N (k+1) f) (hM : Reg M 2) (hN : Reg N 2) :
    Cd (M.TM hM) (N.TM hN) k (tangentMap M N f) :=
  fun _ => (hf _).tangentMap hM hN

lemma CdAt.id_TM (hr : CdAt M M (k+1) id p.base) (h : Reg M 2) :
    CdAt (M.TM h) (M.TM h) k id p := by
  rw [← tangentMap_id]
  exact hr.tangentMap h h

/-! ## Testing in one chart -/

variable {h : Reg M 2} {s : Set N} {x : N} {g : N → Tangent M}

lemma cdWithinAt_tangent_iff_of_reg (hr : CdAt M M (k+1) id (g x).base)
    {a : M} (ha : (g x).base ∈ (M.chart a).source) :
    CdWithinAt N (M.TM h) k g s x ↔ CdWithinAt N M k (base ∘ g) s x ∧
      CdWithinAt N (flat m) k (coord M (M.chart a) ∘ g) s x := by
  refine ⟨fun hg => ⟨hg.tangentBase, hg.tangentCoord ha⟩, ?_⟩
  rintro ⟨hb, hc⟩
  let e := (M.TM h).chart ⟨a, 0⟩
  have hx : g x ∈ e.source := ha
  have hi : CdAt (flat _) (M.TM h) k e.symm ((e ∘ g) x) :=
    cdAt_chart_symm (hr.id_TM h) hx
  have hs : g ⁻¹' e.source ∈ 𝓝[s] x := hb.1 ((M.chart a).open_source.mem_nhds ha)
  refine (hi.comp_cdWithinAt x (chart_aux hb ha hc)).congr_of_eventuallyEq ?_ (e.left_inv hx).symm
  filter_upwards [hs] with y hy using (e.left_inv hy).symm

lemma cdAt_tangent_iff_of_reg (hr : CdAt M M (k+1) id (g x).base)
    {a : M} (ha : (g x).base ∈ (M.chart a).source) :
    CdAt N (M.TM h) k g x ↔ CdAt N M k (base ∘ g) x ∧
      CdAt N (flat m) k (coord M (M.chart a) ∘ g) x :=
  cdWithinAt_tangent_iff_of_reg hr ha

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
