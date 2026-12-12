module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComplexCharts
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomainMap

/-!
# Linearity of morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology Analytic QGrp Hodge

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

variable {m n : PointedDomain}

namespace PointedDomain.Hom

variable (f : m.Hom n)

lemma map_black (x : m.dom) :
    (black x).map f.φ.d.toLinearMap = f.φ.im.skin ⊓ black (f.onDom x) := by
  rw [f.φ.skin_im]
  exact (m.h x).map_adj_part f.φ _ (f.hue x) _

/-- Linear expression in the charts. -/
def ray (x : m.dom) : black x →ₗ[ℂ] black (f.onDom x) :=
  f.φ.d.toLinearMap.restrict fun _ h =>
    ((f.map_black x).le ⟨_,h,rfl⟩).2

lemma ray_surj (s : Function.Surjective f.φ) (x : m.dom) :
    Function.Surjective (f.ray x) := by
  have e := f.map_black x
  rw [f.φ.im_top.mpr s,QSub.skin_top,top_inf_eq] at e
  intro p
  obtain ⟨z,hz,h⟩ := e.ge p.property
  exact ⟨⟨z,hz⟩,Subtype.ext h⟩

lemma align_map {x y : m.dom} {g} (a : Align g (m.h x) (m.h y)) :
    Align (f.φ g) (n.h (f.onDom x)) (n.h (f.onDom y)) := by
  have e (x) : n.h (f.onDom x) = (m.h x).map f.φ := ext_fun (f.hue x)
  rw [e,e]
  exact a.map f.φ

lemma tendsto_ray (x : m.dom) : Tendsto (f.ray x) (𝓝 0) (𝓝 0) := by
  simpa using (f.ray x).continuous_of_finiteDimensional.tendsto 0

lemma on_chart {x : m.dom} (v : ComplexChart x) (w : ComplexChart (f.onDom x)) :
    ∀ᶠ p in 𝓝 0, f.onDom (v.chart p) = w.chart (f.ray x p) := by
  have t := ((f.cont.tendsto x).comp v.tendsto).prodMk_nhds (w.tendsto.comp (f.tendsto_ray x))
  filter_upwards [v.align,(f.tendsto_ray x).eventually w.align,t.eventually (local_inj _)]
    with p hv hw hp
  have a := f.align_map hv
  rw [f.φ.map_ex] at a
  exact hp _ _ a hw

lemma hol (x : m.dom) : HolAt f.onDom x := by
  obtain ⟨g,_,h,e⟩ := flag_chart x
  exact hol_in (.of_forall fun _ => f.cont.continuousAt)
    ((f.φ.hol _).comp h) (f.onDom x) (e.mono fun _ a => f.align_map a)

lemma fiber {x : m.dom} (v : ComplexChart x) :
    ∀ᶠ p in 𝓝 0, f.onDom (v.chart p) = f.onDom x ↔ f.ray x p = 0 := by
  obtain ⟨w⟩ := face_exists (f.onDom x)
  filter_upwards [f.on_chart v w,
    (f.tendsto_ray x).eventually (w.chart.open_source.eventually_mem w.valid)] with p e hp
  rw [e]
  exact ⟨fun h => w.chart.injOn hp w.valid (h.trans w.center.symm), fun h => by rw [h,w.center]⟩

lemma local_section (s : Function.Surjective f.φ) (x : m.dom) :
    ∃ i : n.dom → m.dom, i (f.onDom x) = x ∧ HolAt i (f.onDom x) ∧
      ∀ᶠ y in 𝓝 (f.onDom x), f.onDom (i y) = y := by
  obtain ⟨v⟩ := face_exists x
  obtain ⟨w⟩ := face_exists (f.onDom x)
  obtain ⟨u,e⟩ := (f.ray x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (f.ray_surj s x))
  let j := u ∘ w.chart.symm
  have z : j (f.onDom x) = 0 := by simp [j,w.symm_center]
  have h : HolAt j (f.onDom x) := (regAt_clm u.toContinuousLinearMap).comp w.symm_hol
  have t : Tendsto j (𝓝 (f.onDom x)) (𝓝 0) := z ▸ h.continuousAt.tendsto
  have hv : HolAt v.chart (j (f.onDom x)) := by rw [z]; exact v.hol
  refine ⟨v.chart ∘ j,(congrArg v.chart z).trans v.center,hv.comp h,?_⟩
  filter_upwards [t.eventually (f.on_chart v w),w.right] with y p q
  have k : f.ray x (j y) = w.chart.symm y := DFunLike.congr_fun e _
  rw [Function.comp_apply,p,k,q]
