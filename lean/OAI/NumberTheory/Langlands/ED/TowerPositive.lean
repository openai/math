module

public import OAI.NumberTheory.Langlands.ED.PencilCoords.Coords
public import OAI.NumberTheory.Langlands.ED.WidthGeometry
public import OAI.NumberTheory.Langlands.AG.QC.Powers.Efface
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-! # Geometry laws and reconstruction input -/

namespace OAI.NumberTheory.Langlands.ED

open _root_.CategoryTheory AG Space Division LineData

variable [Curve] [OriginData] [LineData] [Division] [Realize] [FiberLaw] [Laws]
    {d : Type} [Fintype d]

section
omit [Laws] in
private lemma global_mul (s t : Sec d) :
    (s.global.tensor t.global).map (mulIso _ _).hom = (s*t).global :=
  QC.Sec.ext fun _ x => Fiber.mk_injective _ (show
    value x s * value x t = value x (s*t) from (map_mul ..).symm)

public lemma powers (s : Sec d) : QC.Powers s.global (fun n => (s ^ n).global) where
  first := by
    rw [pow_one]
    exact ⟨𝟙 _, rfl⟩
  add m n := by
    rw [pow_add]
    exact ⟨_, global_mul ..⟩
end

variable [CurveLaw] [AmpleAPI]

omit [Laws] [FiberLaw] in
public lemma positive_chart (s : Sec d) (hs : s.width.Positive) :
    ∃ (A : _) (j : Spec A ⟶ TE d), OpenImm j ∧ Set.range (ptMap j) = s.global.nonvanishing := by
  have ha := ((ample_line hs).relAmple QcSepScheme.separated).affine_away
    (TE.universallyClosed d) s.global
  obtain ⟨A, ⟨e⟩⟩ := ha.isAffine .pt
  have ho := s.global.isOpen_nonvanishing (L _).isLine.isBundle
  refine ⟨A, e.hom ≫ s.global.away.ι, (OpenImm.of_isIso _).comp (openImm_onSet ho), ?_⟩
  have hv : Set.range (ptMap s.global.away.ι) = s.global.nonvanishing := range_ptMap_onSet _
  refine Eq.trans ?_ hv
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, ptMap_comp .. |>.symm⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨ptMap e.inv q, by rw [← ptMap_comp, Iso.inv_hom_id_assoc]⟩

omit [Laws] [AmpleAPI] [CurveLaw] in
private lemma unit_iff (s : Sec d) {A} (x : TE d A) :
    IsUnit (value x s) ↔ ∀ p, point x p ∈ s.global.nonvanishing := by
  change _ ↔ s.global.away.mem x
  rw [value_def, Fiber.isUnit_iff, QC.Sec.away_mem_line]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
public lemma standards : Evaluator.HasStandards d := by
  have := TE.qcSep d
  intro s hs
  obtain ⟨B, j, hj, hr⟩ := positive_chart s hs
  let y := j.app (𝟙 B)
  refine ⟨B, y, ?_, ?_, ?_, ?_⟩
  · exact (unit_iff ..).mpr fun p => hr ▸ ⟨point (𝟙 B) p, rfl⟩
  · intro A x h
    obtain ⟨φ, rfl⟩ := hj.exists_lift_point x (hr ▸ (unit_iff ..).mp h)
    exact ⟨φ, by simpa using (j.naturality φ (𝟙 B)).symm⟩
  · intro b
    obtain ⟨n, v, hv⟩ := ((powers s).extend_at (M := QC.unit _) hj hr b).exists
    obtain ⟨t, ht⟩ := realizeSec.surjective (v.map (QC.tensorLid _).hom)
    refine ⟨n, ⟨_, t⟩, ?_⟩
    change Fiber.mk _ ((realizeSec t).eval _) = _
    rw [ht, QC.Sec.eval_map, hv]
    rfl
  · rintro ⟨W, t⟩ ⟨Z, u⟩ e
    obtain rfl : W = Z := congrArg Fiber.width e
    obtain ⟨n, h⟩ := ((powers s).clear_eq hj hr
      (u := realizeSec t) (v := realizeSec u) (Fiber.mk_injective _ e)).exists
    refine ⟨n, value_ext rfl (fun x => ?_)⟩
    rw [map_mul, map_mul, value_def, value_def, value_def, Fiber.mul_mk_mk, Fiber.mul_mk_mk]
    exact congrArg (fun v => Fiber.mk _ ((mulIso _ _).hom.app x (QC.Sec.eval v x))) h

open scoped TensorProduct
open QC
omit [CurveLaw] [AmpleAPI] [FiberLaw] [Laws] in
public lemma app_section (s : Division.Sec d) {B} (y : TE d B) (v) :
    (realize s.arr).app y v =
      ((unitIso d).inv.app y v : B) • s.global.eval y := by
  let c : B := (unitIso d).inv.app y v
  symm
  change c • ((unitIso d).hom ≫ realize s.arr).app y 1 = _
  rw [← Hom.app_smul, show c • (1 : B) = c from mul_one _, QC.comp_app]
  unfold c
  rw [QC.hom_inv_app]

public theorem geometryLaw : GeometryLaw where
  qcSep := TE.qcSep
  universallyClosed := TE.universallyClosed
  ample := ample_line
  basefree := PencilCoords.basefree CurveLaw.basefree
  efface {d _} s hs {M N} hM hN i hi := by
    have := TE.qcSep d
    obtain ⟨A, j, hj, hr⟩ := positive_chart s hs
    let x := j.app (𝟙 A)
    obtain ⟨r, h⟩ := hi x
    let g := tensorHom (𝟙 M) (unitIso d).inv ≫ (tensorRid M).hom
    obtain ⟨n, _, a, e⟩ := (powers s).factor hj hr
      ⟨_, hM.tensor (L _).isLine.isBundle⟩ ⟨_, hN⟩ i g ((g.appL x).comp r)
      (fun m => congrArg (g.app x) (h m))
    refine ⟨n, a, e.trans ?_⟩
    refine tensor_hom_ext fun B y m v => ?_
    let c : B := (unitIso d).inv.app y v
    rw [tensorHom_app_tmul]
    change (c • m) ⊗ₜ _ = _
    rw [TensorProduct.smul_tmul, app_section]
    rfl

public theorem framedLaw : FramedLaw :=
  letI := geometryLaw
  PencilCoords.framedLaw CurveLaw.basefree (fun _ _ => standards)

end OAI.NumberTheory.Langlands.ED
