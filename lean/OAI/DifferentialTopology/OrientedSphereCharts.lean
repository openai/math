module

public import OAI.DifferentialTopology.StereographicCharts
public import OAI.DifferentialTopology.InducedOrientations

/-! Orientation signs of the polar and stereographic charts. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section
variable {F : Type}
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable (p:E ≃L[ℝ] F×ℝ)

/-- The orientation extends over the outward *last* radial coordinate. -/
def outward : Orientation (unitSphere E) F :=
    (Orientation.iso p).inducedOrientation (1 : ℝ) (f := fromPolar) (fun _ => localDiffeoAt_fromPolar zero_lt_one)

lemma orientationSign_fromPolar (x : unitSphere E) :
    orientationSign ((outward p).prod (.std ℝ)) (.iso p) fromPolar (x, 1) = 1 := orientationSign_inducedOrientation _ _

lemma outwardOrientation_eq (x:unitSphere E) (A:F→L[ℝ] E) :
    (outward p).frameSign x A =
      detSign ((p:E→L[ℝ] F×ℝ) ∘L differential fromPolar (x,1) ∘L A.prodMap (1:ℝ→L[ℝ] ℝ)):= Orientation.read_iso p (fromPolar (x,1)) _

lemma orientationSign_sphereIsometry (t:E ≃ₗᵢ[ℝ] E) (x:unitSphere E) :
    orientationSign (outward p) (outward p) (sphereIsometry t) x=detSign (t.toContinuousLinearEquiv:E→L[ℝ] E):=by
 let A := Orientation.iso p
 let C := (outward p).prod (.std ℝ)
 have a : LocalDiffeoAt t (fromPolar (x, 1)) := LocalDiffeoAt.lin t.toContinuousLinearEquiv _
 have u : LocalDiffeoAt (Prod.map (sphereIsometry t) (id : ℝ → ℝ)) (x, 1) := (inverseGerms_sphereIsometry t x).localDiffeoAt.prodMap (LocalDiffeoAt.id _)
 have e : t ∘ fromPolar = fromPolar ∘ Prod.map (sphereIsometry t) id := funext fun _ => map_smul ..
 have k := orientationSign_join C A A (localDiffeoAt_fromPolar zero_lt_one) a
 rw[e, orientationSign_join C C A u (localDiffeoAt_fromPolar (show (0 : ℝ)<1 from zero_lt_one))] at k
 change orientationSign C _ (Prod.map (sphereIsometry t) (id : ℝ → ℝ)) (x, 1) * orientationSign C A fromPolar (sphereIsometry t x, 1) = _ at k
 simp only [C, A, orientationSign_prod (outward p) (outward p) (.std ℝ) (.std ℝ) (inverseGerms_sphereIsometry t x).localDiffeoAt (LocalDiffeoAt.id (1 : ℝ)),
   orientationSign_fromPolar, orientationSign_id, mul_one, one_mul, orientationSign_iso p a] at k
 exact k.trans (congrArg detSign (differential_iso t.toContinuousLinearEquiv _))

end

namespace OrthogonalSplit

variable {F : Type}
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (p : OrthogonalSplit E F ℝ)

lemma chartDifferential_zero :
    (p.equiv:E→L[ℝ] F×ℝ) ∘L differential fromPolar (p.stereographic 0,1) ∘L (differential p.stereographic 0).prodMap (1:ℝ→L[ℝ] ℝ)=
    ((2:ℝ) • (1:F→L[ℝ] F)).prodMap 1:=by
 apply ContinuousLinearMap.ext
 intro v
 change p.equiv (differential fromPolar (p.stereographic 0, 1) (differential p.stereographic 0 v.1, v.2)) = ( (2 : ℝ) • v.1, v.2)
 rw[SmoothAt.fromPolar_smoothAt.differentialRule]
 change p.equiv ((1 : ℝ) • tangentProjection (p.stereographic 0) (differential p.stereographic 0 v.1) + v.2 • (p.stereographic 0).val) = _
 rw[(p.smoothAt_stereographic 0).project_differential, one_smul, p.d_stereographic, p.zero_stereographic, p.pole_val]
 simp

lemma orientationSign_stereographic_compare (q:E ≃L[ℝ] F×ℝ) (x:F):
    orientationSign (.std F) (outward q) p.stereographic x=detSign ((q:E→L[ℝ] F×ℝ) ∘L (p.equiv.symm:F×ℝ→L[ℝ] E)):=by
 rw[orientationSign_constant_on _ _ isPreconnected_univ p.diffeoOn_stereographic.localDiffeoAt (mem_univ x) (mem_univ 0),
    orientationSign_read _ (p.inverseGerms_stereographic 0).localDiffeoAt, outwardOrientation_eq]
 let y:=(q:E→L[ℝ] F×ℝ) ∘L (p.equiv.symm:F×ℝ→L[ℝ] E)
 have e:(q:E→L[ℝ] F×ℝ)=y ∘L (p.equiv:E→L[ℝ] F×ℝ):= ContinuousLinearMap.ext fun _=>by simp [y]
 change _ = detSign y
 rw [e]
 let R:=differential fromPolar (p.stereographic 0,1) ∘L (differential p.stereographic 0).prodMap (1:ℝ→L[ℝ] ℝ)
 change detSign (y ∘L (p.equiv:E→L[ℝ] F×ℝ) ∘L R)=detSign y
 rw [p.chartDifferential_zero]
 have s := iso_smul (iso_one F) (t := (2 : ℝ)) (by norm_num)
 have t := iso_one ℝ
 rw [detSign_comp ((iso_iso q).comp (iso_iso _)) (iso_product s t),
     detSign_prod s t, detSign_scale (by positivity), detSign_one, mul_one, mul_one]

lemma orientationSign_stereographic (x : F) :
    orientationSign (.std F) (outward p.equiv) p.stereographic x = 1 := by
 rw[p.orientationSign_stereographic_compare]
 exact (congrArg detSign (ContinuousLinearMap.ext (fun v => p.equiv.apply_symm_apply v) (g := 1))).trans (detSign_one _)

lemma reflect_detSign :
    detSign ((p.equiv:E→L[ℝ] F×ℝ) ∘L (p.reflect.equiv.symm:F×ℝ→L[ℝ] E))= -1:=by
 let n:=(-1:ℝ) • (1:ℝ→L[ℝ] ℝ)
 have d : n.det<0 := by
    unfold n ContinuousLinearMap.det
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    norm_num
 have i := detSign_prod (iso_one F) (iso_det.mpr (ne_of_lt d))
 rw [detSign_minus d, detSign_one, one_mul] at i
 exact (congrArg detSign (ContinuousLinearMap.ext (by intro v; cases v; simp [n]))).trans i

lemma orientationSign_reflect_stereographic (x : F) : orientationSign (.std F)
    (outward p.equiv) p.reflect.stereographic x = -1 := by
 rw [p.reflect.orientationSign_stereographic_compare, p.reflect_detSign]

/-- Orthogonal reflection reversing outward orientation. -/
lemma transition_detSign :
    detSign ((p.reflect.transition p).toContinuousLinearEquiv:E→L[ℝ] E)= -1:=by

 change detSign ((p.equiv.symm:F×ℝ→L[ℝ] E) ∘L (p.reflect.equiv:E→L[ℝ] F×ℝ))= -1
 rw[detSign_comm (iso_iso _)]
 simpa only [reflect_reflect] using p.reflect.reflect_detSign

end OrthogonalSplit

lemma flip_det [Nontrivial E] :
    ∃p:E ≃ₗᵢ[ℝ] E, (p.toContinuousLinearEquiv:E→L[ℝ] E).det<0 := by
 obtain ⟨x, h⟩ := exists_ne (0 : E)
 let K := (ℝ ∙ x)ᗮ
 refine ⟨K.reflection,?_⟩
 change LinearMap.det (K.reflection.toLinearEquiv.toLinearMap)<0
 rw[K.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton h]
 norm_num

end DifferentialTopology

end

end

end OAI
