import OAI.Geometry.Skein.FramedSubmanifold

/-!
Parallel copies of an embedded torus inherit their conormal frames from the normal coordinates on
its tube.
-/

/-! ## Parallel torus pairs as genuine smooth framed sheets -/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology BigOperators Function
open _root_.Manifold Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

abbrev Torus := Circle × Circle

abbrev TorusModel := Euclidean 1 × Euclidean 1

abbrev TorusTube := Torus × Euclidean 2

abbrev TubeModel := TorusModel × Euclidean 2

instance : ChartedSpace TorusModel Torus := prodChartedSpace _ Circle _ Circle

instance : ChartedSpace TubeModel TorusTube :=
  prodChartedSpace TorusModel Torus (Euclidean 2) (Euclidean 2)

instance : IsManifold 𝓘(ℝ, TorusModel) ∞ Torus := by

  have h : IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle) := inferInstance
  rw [← modelWithCornersSelf_prod] at h
  exact h

instance : IsManifold 𝓘(ℝ, TubeModel) ∞ TorusTube := by
  have h : IsManifold (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞ (Torus × Euclidean 2) := inferInstance
  rw [← modelWithCornersSelf_prod] at h
  exact h

private def torusModelEquiv : TorusModel ≃L[ℝ] Euclidean 2 :=
  ContinuousLinearEquiv.ofFinrankEq <| by
    simp [Euclidean, TorusModel]

private lemma smooth_snd :
    ContMDiff 𝓘(ℝ, TubeModel) (𝓡 2) ∞ (Prod.snd : TorusTube → Euclidean 2) := by

  have h :
      ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓡 2) ∞ (Prod.snd : Torus × Euclidean 2 →
          Euclidean 2) :=
    contMDiff_snd
  rwa [← modelWithCornersSelf_prod] at h

private lemma tangent_snd (x : TorusTube) :
    mfderiv 𝓘(ℝ, TubeModel) (𝓡 2) (Prod.snd : TorusTube → Euclidean 2) x =
      ContinuousLinearMap.snd ℝ TorusModel (Euclidean 2) := by
  have h := mfderiv_snd (I := 𝓘(ℝ, TorusModel)) (I' := 𝓡 2) (x := x)
  rw [← modelWithCornersSelf_prod] at h
  exact h

private def sliceChart (x : TorusTube) (a : Euclidean 2) :
    Manifold.SmoothPartialEquiv TubeModel (SliceModel 2) TorusTube (SliceModel 2) :=
  let L := torusModelEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean 2))
  let D : SliceModel 2 ≃ₘ[ℝ] SliceModel 2 := {
    toFun := fun z => z - ((0, a) : SliceModel 2)
    invFun := fun z => z + ((0, a) : SliceModel 2)
    left_inv := fun _ => sub_add_cancel _ _
    right_inv := fun _ => add_sub_cancel_right _ _
    contMDiff_toFun := contDiff_id.sub contDiff_const |>.contMDiff
    contMDiff_invFun := contDiff_id.add contDiff_const |>.contMDiff }
  (ofChartAt TubeModel TorusTube x).trans ((ofLinearEquiv L).trans D.toPartialDiffeomorph)

private lemma mem_sliceChart_source (x : TorusTube) (a : Euclidean 2) :
    x ∈ (sliceChart x a).source := by
  rw [sliceChart, trans_source]; exact ⟨mem_ofChartAt_source _ _ _, Set.mem_univ _ , by trivial⟩

-- Normal component in the chart.
private lemma sliceChart_tangent (x y : TorusTube) (a : Euclidean 2)
    (hy : y ∈ (sliceChart x a).source) :
    (normalProjection 2).comp ((sliceChart x a).tangent y) = ContinuousLinearMap.snd ℝ TorusModel
      (Euclidean 2) := by
  let c := sliceChart x a
  have hh : MDifferentiableAt (𝓡 2) (𝓡 2) (fun u => id u - a) y.2 :=
    (contDiff_id.sub contDiff_const).contMDiff.mdifferentiable (n := ∞) (by simp) _
  have hv : MDifferentiableAt 𝓘(ℝ, SliceModel 2) (𝓡 2) (normalProjection 2) (c y) :=
    (normalProjection 2).contMDiff.mdifferentiable (n := ∞) (by simp) _
  have hw :
      mfderiv 𝓘(ℝ, TubeModel) (𝓡 2) ((normalProjection 2 : SliceModel 2 → Euclidean 2) ∘
          (c : TorusTube → SliceModel 2)) y =
      mfderiv 𝓘(ℝ, TubeModel) (𝓡 2) ((fun u => id u - a) ∘ Prod.snd : TorusTube → Euclidean 2) y := rfl
  rw [mfderiv_comp _ hv (c.mdifferentiableAt (by simp) hy), mfderiv_comp y hh (smooth_snd.mdifferentiable
        (by simp) y),
    mfderiv_eq_fderiv, (normalProjection 2).hasFDerivAt.fderiv, mfderiv_eq_fderiv, fderiv_sub_const,
    fderiv_id] at hw
  change (normalProjection 2).comp (c.tangent y) = (ContinuousLinearMap.id ℝ (Euclidean 2)).comp
    _ at hw
  exact hw.trans ((ContinuousLinearMap.id_comp _).trans (tangent_snd y))

def torusSlice (a : Euclidean 2) : FramedSubmanifold TubeModel TorusTube 2 where
  support := {y | y.2 = a}
  frame := by
    classical exact fun y => if y.2 = a then ContinuousLinearMap.snd ℝ TorusModel (Euclidean 2) else 0
  frame_zero_off_support := by intro y hy; classical exact ite_eq_right hy
  exists_flattening_chart x _ := by
    refine ⟨sliceChart x a, mem_sliceChart_source x a, fun y hy => ?_⟩
    classical exact ⟨sub_eq_zero, fun (hg : y.2 = a) =>
      (ite_eq_left hg).trans (sliceChart_tangent x y a hy).symm⟩

/-! ## Coordinates in the exterior piece are parameters to the following construction -/
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace AmbientSpace M]

structure FramedTube (M : Type u) [TopologicalSpace M] [ChartedSpace AmbientSpace M] where
  chart : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube M
  source_contains : univ ×ˢ disk 2 ⊆ chart.source

namespace FramedTube
variable (T : FramedTube M) (a : disk 2)

def sliceMap : Torus → M := fun z => T.chart (z, a.val)

def parallelTorus : FramedSubmanifold AmbientSpace M 2 := (torusSlice a).pushforward T.chart

lemma mem_source (z : Torus) : (z, a.val) ∈ T.chart.source := T.source_contains ⟨by trivial, a.prop⟩

lemma parallelTorus_support : (T.parallelTorus a).support = range (T.sliceMap a) := by
  ext y
  constructor
  · rintro ⟨⟨z, b⟩, ⟨_, (rfl : b = a.val)⟩, rfl⟩
    exact Set.mem_range_self _
  · rintro ⟨z, rfl⟩
    exact ⟨(z, a), ⟨T.mem_source a z, rfl⟩, rfl⟩

lemma parallelTorus_frame (z : Torus) (v : TubeModel) :
    (T.parallelTorus a).frame (T.sliceMap a z) (T.chart.tangent (z, a.val) v) = v.2 := by
  rw [parallelTorus, sliceMap, (torusSlice a).pushforward_frame_apply T.chart (T.mem_source a z)]
  simp [torusSlice]

lemma continuous_sliceMap : Continuous (T.sliceMap a) := by
  rw [← continuousOn_univ]
  apply (continuousOn T.chart).comp (continuous_id.prodMk continuous_const).continuousOn
  exact fun z _ => T.mem_source a z

lemma parallelTorus_compact : IsCompact (T.parallelTorus a).support := by
  rw [T.parallelTorus_support a, ← Set.image_univ]
  exact isCompact_univ.image (T.continuous_sliceMap a)

lemma parallelTorus_disj {a b : disk 2} (hab : a ≠ b) :
    Disjoint (T.parallelTorus a).support (T.parallelTorus b).support := by
  rw [T.parallelTorus_support a, T.parallelTorus_support b, Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
  have he := T.chart.injOn_source (T.mem_source b z) (T.mem_source a y) hz
  exact hab (Subtype.ext (congrArg Prod.snd he.symm))

-- Smooth identification between the torus and the sheet's intrinsic support including inverse.
def sliceEquiv : Torus ≃ (T.parallelTorus a).support := {
  toFun := fun z => ⟨T.sliceMap a z, by rw [T.parallelTorus_support]; exact mem_range_self _⟩
  invFun := fun x => (T.chart.symm x).1
  left_inv := fun z => by
    change (T.chart.symm (T.chart _)).1 = _
    rw [T.chart.symm_apply_apply (T.mem_source a z)]
  right_inv := fun x => by
    have hx := Set.mem_of_subset_of_mem (le_of_eq (T.parallelTorus_support a)) x.prop
    obtain ⟨z, hz⟩ := hx
    apply Subtype.ext
    change T.sliceMap a (T.chart.symm x).1 = _
    rw [← hz, show T.chart.symm (T.sliceMap a z) = (z, (a : Euclidean 2)) from
      T.chart.symm_apply_apply (T.mem_source a z)] }

lemma smoothAt_sliceMap [IsManifold 𝓘(ℝ, AmbientSpace) ∞ M] :
    ContMDiff 𝓘(ℝ, TorusModel) 𝓘(ℝ, AmbientSpace) ∞ (T.sliceMap a) := by
  intro z
  have hh :
      ContMDiff 𝓘(ℝ, TorusModel) 𝓘(ℝ, TubeModel) ∞ (fun z : Torus => ((z, a.val) : TorusTube)) := by
    have :
        ContMDiff 𝓘(ℝ, TorusModel) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞ (fun z : Torus => (z, a.val)) :=
      contMDiff_id.prodMk contMDiff_const
    rwa [← modelWithCornersSelf_prod] at this
  exact (T.chart.contMDiffAt (T.mem_source a z)).comp z (hh z)

def sliceDiffeomorph [IsManifold 𝓘(ℝ, AmbientSpace) ∞ M] :
    Torus ≃ₘ⟮𝓘(ℝ, TorusModel), 𝓡 2⟯ (T.parallelTorus a).support := {
  __ := T.sliceEquiv a
  contMDiff_toFun := by
    have he := (T.parallelTorus a).isEmbedding_inclusion.isImmersion
    rw [ContMDiff.iff_comp_isImmersion he]
    exact ⟨(T.continuous_sliceMap a).subtype_mk _, T.smoothAt_sliceMap a⟩
  contMDiff_invFun := by
    intro x
    have hs := Set.mem_of_subset_of_mem (le_of_eq (T.parallelTorus_support a)) x.prop
    obtain ⟨z, hz⟩ := hs
    have hy : (x : M) ∈ T.chart.target := by rw [← hz]; exact T.chart.mem_target (T.mem_source a z)
    have hh : ContMDiff 𝓘(ℝ, TubeModel) 𝓘(ℝ, TorusModel) ∞ (Prod.fst : TorusTube → Torus) := by
      have :
          ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) 𝓘(ℝ, TorusModel) ∞ (Prod.fst : Torus ×
              Euclidean 2 → Torus) :=
        contMDiff_fst
      rwa [← modelWithCornersSelf_prod] at this
    exact (hh _).comp x ((T.chart.symm.contMDiffAt hy).comp x ((T.parallelTorus a).isEmbedding_inclusion.contMDiff x)) }

end FramedTube

namespace ParallelTori

variable {κ : Type}

def axis (k : ℕ) (side : Bool) : ℝ :=
  let b : ℝ := ((k : ℝ)+2)⁻¹
  if side then b else -b

private lemma offset_bounds (k : ℕ) :
    0 < ((k : ℝ) + 2)⁻¹ ∧ ((k : ℝ)+2)⁻¹ < 1 := by
  refine ⟨by positivity, (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩

lemma axis_lt (k : ℕ) (side : Bool) : |axis k side| < 1 := by
  cases side <;> rw [axis] <;> split <;> simp_all only [abs_neg, abs_of_pos (offset_bounds k).1] <;>
    exact (offset_bounds k).2

lemma axis_inj {k k' : ℕ} {a b : Bool} (h : axis k a = axis k' b) : k = k' ∧ a = b := by
  have hp := (offset_bounds k).1
  have hq := (offset_bounds k').1
  cases a <;> cases b <;> simp [axis] at h ⊢ <;> linarith

def coord (k : ℕ) (side : Bool) : disk 2 :=
  ⟨EuclideanSpace.single 0 (axis k side), by simpa [disk] using axis_lt k side⟩

lemma coord_inj {k k' : ℕ} {a b : Bool} (h : coord k a = coord k' b) : k = k' ∧ a = b := by
  apply axis_inj
  simpa [coord] using congrArg (fun u : disk 2 => u.val 0) h

end ParallelTori

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.ProductCharts

noncomputable section

open Set Filter Function
open scoped _root_.Manifold ContDiff _root_.Topology Function

open Skein _root_.Manifold Manifold.PartialDiffeomorph

variable {E M F N E' M' F' N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace N'] [ChartedSpace F' N']

section Times
local instance : ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N

variable (a : Manifold.SmoothPartialEquiv E E' M M') (b : Manifold.SmoothPartialEquiv F F' N N')

/-- Product of two coordinate patches. -/
def prod : Manifold.SmoothPartialEquiv (E × F) (E' × F') (M × N) (M' × N') where
  __ := a.toPartialEquiv.prod b.toPartialEquiv
  open_source := a.open_source.prod b.open_source
  open_target := a.open_target.prod b.open_target
  contMDiffOn_toFun := by
    have h := a.contMDiffOn.prodMap b.contMDiffOn
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h
    exact h
  contMDiffOn_invFun := by
    have h := a.symm.contMDiffOn.prodMap b.symm.contMDiffOn
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h
    exact h

@[simp] lemma prod_apply (x : M × N) : prod a b x = (a x.1, b x.2) := rfl

lemma tangent_prod {p : M × N} (hp : p ∈ (prod a b).source) :
    (prod a b).tangent p = (a.tangent p.1).prodMap (b.tangent p.2) := by
  have h := mfderiv_prodMap (p := p) (a.mdifferentiableAt (by simp) hp.1) (b.mdifferentiableAt (by simp) hp.2)
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod] at h
  exact h

end Times

/-- Split the normal plane into ordered real coordinates. -/
def axes : Euclidean 2 ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] lemma axes_apply (u : Euclidean 2) : axes u = (u 0, u 1) := rfl

@[simp] lemma axes_symm_zero (v : ℝ × ℝ) : axes.symm v 0 = v.1 :=
  congrArg Prod.fst (axes.apply_symm_apply v)

@[simp] lemma axes_symm_one (v : ℝ × ℝ) : axes.symm v 1 = v.2 :=
  congrArg Prod.snd (axes.apply_symm_apply v)

variable (E) in
/-- Addition of a constant vector on a model space. -/
def translate (v : E) : E ≃ₘ[ℝ] E where
  toFun x := x + v
  invFun x := x - v
  left_inv x := add_sub_cancel_right x v
  right_inv x := sub_add_cancel x v
  contMDiff_toFun := contDiff_id.add contDiff_const |>.contMDiff
  contMDiff_invFun := contDiff_id.sub contDiff_const |>.contMDiff

abbrev SlotSpace := Torus × ℝ

abbrev SlotModel := TorusModel × ℝ

-- Charted spaces on the specific untagged products we use.
scoped instance instEdgeChart : ChartedSpace SlotModel SlotSpace :=
  prodChartedSpace TorusModel Torus ℝ ℝ
scoped instance instEdgeTimeChart : ChartedSpace (SlotModel × ℝ) (SlotSpace × ℝ) :=
  prodChartedSpace SlotModel SlotSpace ℝ ℝ

end

end OAI.Geometry.Skein.ProductCharts
