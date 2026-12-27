module
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gateaux
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import Mathlib.Analysis.Complex.Liouville

/-!
# Multivariable locally dominated holomorphic integrals

Combines P1's `HolomorphicIntegralAt` (including its Cauchy method to propagate
domination) with Plate's Gâteaux analyticity criterion.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
open MeasureTheory Filter Set
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace X]

def Clean (μ : Measure X) (F : E → X → ℂ) (x : E) : Prop :=
  ∃ s ∈ 𝓝 x, (∀ y ∈ s, AEStronglyMeasurable (F y) μ) ∧
    ∃ g : X → ℝ, Integrable g μ ∧
      ∀ᵐ t ∂μ, ∀ y ∈ s, AnalyticAt ℂ (F · t) y ∧ ‖F y t‖ ≤ g t

namespace Clean
variable {μ : Measure X} {F : E → X → ℂ} {x : E}

private lemma eventually (h : Clean μ F x) : ∀ᶠ y in 𝓝 x, Clean μ F y := by
  obtain ⟨s,hs,h⟩ := h
  exact (eventually_eventually_nhds.mpr hs).mono fun _ hy => ⟨s,hy,h⟩

private lemma line (h : Clean μ F x) (v : E) :
    P1.HolomorphicIntegralAt μ (fun z => F (x + z • v)) 0 := by
  obtain ⟨s,hs,m,g,hg,b⟩ := h
  let L (z : ℂ) := x + z • v
  have a (z) : AnalyticAt ℂ L z := by unfold L; fun_prop
  have c : L ⁻¹' s ∈ 𝓝 0 := (a 0).continuousAt.preimage_mem_nhds (by simpa [L])
  exact ⟨_, c, fun _ hw => m _ hw, b.mono (fun _ h w hw => (h _ hw).1.comp (a w)),
    _, hg, b.mono fun _ h _ hw => (h _ hw).2⟩

lemma integrable (h : Clean μ F x) : Integrable (F x) μ := by
  simpa using (h.line 0).integrable

lemma analyticAt [FiniteDimensional ℂ E] (h : Clean μ F x) :
    AnalyticAt ℂ (fun y => ∫ t, F y t ∂μ) x := by
  refine Plate.analyticAt_of_gateaux (h.eventually.mono fun y hy =>
    ⟨?_, fun v => (hy.line v).analyticAt.differentiableAt⟩)
  obtain ⟨s,hs,m,g,hg,b⟩ := hy
  refine continuousAt_of_dominated (eventually_of_mem hs m) ?_ hg ?_
  · exact eventually_of_mem hs fun _ hw => b.mono fun _ h => (h _ hw).2
  · exact b.mono fun _ h => (h _ (mem_of_mem_nhds hs)).1.continuousAt

variable {G : E → X → ℂ} {v : E}

lemma derivative (h : Clean μ F x)
    (d : ∀ᵐ t ∂μ, ∀ y, HasLineDerivAt ℂ (F · t) (G y t) y v) :
    HasLineDerivAt ℂ (fun y => ∫ t, F y t ∂μ) (∫ t, G x t ∂μ) x v := by
  unfold HasLineDerivAt
  convert! (h.line v).hasDerivAt using 1
  exact integral_congr_ae (d.mono fun _ ht => (ht x).lineDeriv.symm)

private lemma measurable (h : Clean μ F x)
    (d : ∀ᵐ t ∂μ, ∀ y, HasLineDerivAt ℂ (F · t) (G y t) y v) :
    AEStronglyMeasurable (G x) μ :=
  (h.line v).derivAt.integrable.1.congr (d.mono fun _ ht => (ht x).lineDeriv)

lemma step (h : Clean μ F x)
    (d : ∀ᵐ t ∂μ, ∀ y, HasLineDerivAt ℂ (F · t) (G y t) y v) :
    Clean μ G x := by
  have m := h.eventually.mono fun y hy => hy.measurable d
  obtain ⟨s,hs,-,g,hg,b⟩ := h
  let L (p : E × ℂ) := p.1 + p.2 • v
  have c : Continuous L := by unfold L; fun_prop
  have hpre : L ⁻¹' s ∈ 𝓝 (x, 0) := c.continuousAt.preimage_mem_nhds (by simpa [L])
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨r,rpos,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨_,inter_mem (inter_mem hs hU) m,fun _ h => h.2,_,hg.div_const r,?_⟩
  filter_upwards [b,d] with t bt dt y hy
  constructor
  · have a := (bt y hy.1.1).1
    refine (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp a.fderiv).congr ?_
    filter_upwards [a.eventually_analyticAt] with w hw
    exact hw.differentiableAt.lineDeriv_eq_fderiv.symm.trans (dt w).lineDeriv
  · let f (z : ℂ) := F (y+z•v) t
    have H z (hz : z ∈ Metric.closedBall (0:ℂ) r) :=
      bt _ (hUV (a := (y,z)) ⟨hy.1.2,hr hz⟩)
    have hd : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
      fun z hz => ((H z hz).1.differentiableAt.comp (f := fun w => y+w•v) z
        (by fun_prop)).differentiableWithinAt
    rw [← (dt y).lineDeriv]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rpos
      (hd.diffContOnCl_ball Subset.rfl) fun z hz => (H z (Metric.sphere_subset_closedBall hz)).2

lemma sum [MeasurableSingletonClass X] [Countable X] (h : Clean .count F x) :
    HasSum (F x) (∫ t, F x t ∂.count) := by
  have s : Summable (F x) := Summable.of_norm (integrable_count_iff.mp h.integrable)
  simpa [integral_countable h.integrable] using s.hasSum

end Clean

/-! Wirtinger derivatives of the diagonal. -/
open scoped ComplexConjugate

def Jet (f : ℂ → ℂ) (z a b : ℂ) : Prop :=
  ∃ l : ℂ →L[ℝ] ℂ, HasFDerivAt f l z ∧ ∀ v, l v = v * a + conj v * b

abbrev V := ℂ × ℂ × ℂ
def spoke (s z : ℂ) : V := (s,z,conj z)
def vZ : V := (0,1,0)
def vW : V := (0,0,1)

lemma jet_spoke {f : V → ℂ} {s z : ℂ} (h : AnalyticAt ℂ f (spoke s z)) :
    Jet (fun u => f (spoke s u)) z (lineDeriv ℂ f (spoke s z) vZ)
      (lineDeriv ℂ f (spoke s z) vW) := by
  rw [h.differentiableAt.lineDeriv_eq_fderiv, h.differentiableAt.lineDeriv_eq_fderiv]
  have d := (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk
    ((hasFDerivAt_id z).prodMk (Complex.conjCLE.hasFDerivAt (x := z)))
  refine ⟨_,(h.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z d,?_⟩
  intro v
  change fderiv ℂ f (spoke s z) (0,v,conj v) = _
  rw [show ((0,v,conj v) : V) = v • vZ + conj v • vW by simp [vZ,vW]]
  simp

namespace Jet
variable {f g : ℂ → ℂ} {z a b c d : ℂ}

lemma holomorphic (h : Jet f z a 0) : HasDerivAt f a z := by
  obtain ⟨_,d,q⟩ := h
  rw [hasDerivAt_iff_isLittleO]
  simpa [q] using d.isLittleO

lemma real (h : Jet f z a b) (e : ∀ᶠ y in 𝓝 z, conj (f y) = f y) : b = conj a := by
  obtain ⟨l,d,q⟩ := h
  have h' := Complex.conjCLE.hasFDerivAt.comp z d
  have eq := d.unique (h'.congr_of_eventuallyEq (e.mono fun _ h => h.symm))
  have h v : conj (l v) = l v := DFunLike.congr_fun eq.symm v
  have e1 := h 1
  have e2 := h Complex.I
  simp [q] at e1 e2
  have E : (b-conj a)*Complex.I = 0 := by
    linear_combination (norm := ring) -Complex.I / 2 * e1 + (1/2) * e2
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right Complex.I_ne_zero)

lemma sub (h : Jet f z a b) (k : Jet g z c d) :
    Jet (fun y => f y - g y) z (a - c) (b - d) := by
  obtain ⟨_,e,q⟩ := h
  obtain ⟨_,j,r⟩ := k
  exact ⟨_,e.sub j, fun v => by rw [sub_apply,q,r]; ring⟩

lemma shift (h : Jet f (z+c) a b) : Jet (fun y => f (y+c)) z a b := by
  obtain ⟨_,d,q⟩ := h
  exact ⟨_,d.comp z ((hasFDerivAt_id z).add_const c),q⟩

lemma scale (h : Jet f z a b) (r : ℂ) : Jet (fun y => r * f y) z (r*a) (r*b) := by
  obtain ⟨l,d,q⟩ := h
  exact ⟨_,d.const_mul _,fun v => by change r * l v = _; rw [q]; ring⟩

lemma log (d : HasDerivAt f a z) (n : f z ≠ 0) :
    Jet (fun y => 2 * Real.log ‖f y‖) z (a/f z) (conj (a/f z)) := by
  have hz : f z * conj (f z) ∈ Complex.slitPlane := by
    left
    rw [Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr n
  have df := d.hasFDerivAt.restrictScalars ℝ
  have eq : (fun y => (2 * Real.log ‖f y‖ : ℂ)) =
      Complex.log ∘ (fun y => f y * conj (f y)) := by
    funext y
    rw [Function.comp_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_log (by positivity),Real.log_pow]
    norm_cast
  rw [eq]
  have E := df.mul (Complex.conjCLE.hasFDerivAt.comp z df)
  refine ⟨_, ((Complex.hasDerivAt_log hz).hasFDerivAt.restrictScalars ℝ).comp z E, ?_⟩
  intro v
  simp
  have : conj (f z) ≠ 0 := by simpa
  field_simp
  ring

end Jet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
