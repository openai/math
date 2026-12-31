module

public import OAI.NumberTheory.Langlands.AG.Cap
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.QC.MatPerfect

import OAI.NumberTheory.Langlands.AG.QC.MatSmooth
import OAI.NumberTheory.Langlands.AG.PushMapAt
public import OAI.NumberTheory.Langlands.AG.QC.PushDefs
import OAI.NumberTheory.Langlands.PerfModule.Perf

/-!
# Frame-flat perfectness and sections
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace QC

open Space
variable {k : Type} [Field k] {X Y : Space k} {M : QC X} {f : X ⟶ Y}

lemma MatPerfect.res (h : M.MatPerfect) : M.Res :=
  fun _ x hx => (h x hx).res 0

lemma FrameFlat.matPerfect [FTSep X] [IsScheme Y] (h : M.FrameFlat f)
    (hf : Smooth f) (hm : M.IsFinite) : M.MatPerfect := by
  refine MatPerfect.of_chart_over f ?_
  intro A B x y φ hx hy e
  let := φ.hom.toRingHom.toAlgebra
  let := Module.compHom (M.obj x) φ.hom.toRingHom
  have : IsScalarTower B A (M.obj x) :=
    ⟨fun a b m => mul_smul (φ.hom a) b m⟩
  have : Algebra.Smooth B A := RingHom.smooth_algebraMap.mp (hf.chart hx hy e)
  have hX : LocallyFiniteType (toPt X ≫ (ptIso k).hom) :=
    (FTSep.finiteType X).locallyFiniteType.comp ((OpenImm.of_isIso _).locally _)
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp (hX.onCharts x hx)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := hm x
  have : Module.Flat B (M.obj x) := h x y φ hx hy e
  exact perfModule_of_smooth B

set_option backward.isDefEq.respectTransparency.types false in
lemma FrameFlat.graph {i : Y ⟶ X} (hi : Affine i) (e : i ≫ f = 𝟙 Y) :
    ((push i).obj (unit Y)).FrameFlat f := by
  intro A B x y φ hx hy hxy
  obtain ⟨C,ψ,v,sq⟩ := hi.exists_sq (ofPoint x)
  have e' : Spec.map φ ≫ ofPoint y = ofPoint x ≫ f := by
    rw [← ofPoint_map,hxy]
    ext; simp
  have ho : OpenImm (Spec.map (φ ≫ ψ)) := by
    let := hy.mono
    apply OpenImm.of_comp (g := ofPoint y)
    rw [Spec.map_comp, Category.assoc, e', ← Category.assoc, ← sq.w,
      Category.assoc, e, Category.comp_id]
    exact hx.base sq.flip
  have h0 : Flat (Spec.map (φ ≫ ψ)) := ho.locally _
  let := (φ ≫ ψ).hom.toRingHom.toAlgebra
  have : Module.Flat A C := h0.spec
  let := hi.hasPush
  let W := ((push i).obj (unit Y)).obj x
  let := Module.compHom W φ.hom.toRingHom
  let F : W →ₗ[A] C :=
    { toFun := pushMapAt sq (unit Y)
      map_add' := map_add _
      map_smul' := fun a w => (pushMapAt sq (unit Y)).map_smulₛₗ (φ.hom a) w }
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective F (bijective_pushMapAt sq hi _))

end QC
end OAI.NumberTheory.Langlands.AG
