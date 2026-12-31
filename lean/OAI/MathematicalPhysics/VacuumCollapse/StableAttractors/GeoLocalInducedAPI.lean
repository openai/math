module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzNormal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorGauss -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Naturality of induced data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

namespace CData

theorem ext_eval {P : Type} {d d' : CData P}
    (h : ∀ x, d.eval x = d'.eval x) : d = d' :=
  Prod.ext (funext fun x => congrArg Prod.fst (h x))
    (funext fun x => congrArg Prod.snd (h x))

variable {φ ψ : X 3 → X 3} {x : X 3}

theorem pull_congr {d d' : CData (X 3)}
    (h : d.eval (φ x) = d'.eval (φ x)) :
    (d.pull φ).eval x = (d'.pull φ).eval x :=
  congrArg (fun p => (p.1.pull (jac φ x), p.2.pull (jac φ x))) h

theorem pull_inj {d d' : CData (X 3)} (hφ : (jac φ x).det ≠ 0) :
    (d.pull φ).eval x = (d'.pull φ).eval x ↔ d.eval (φ x) = d'.eval (φ x) := /-impl-/ by
  refine ⟨fun h => Prod.ext ?_ ?_, pull_congr⟩
  · exact Mat.pull_injective hφ (congrArg Prod.fst h)
  · exact Mat.pull_injective hφ (congrArg Prod.snd h)

@[simp] theorem pull_id (d : CData (X 3)) : d.pull id = d := /-impl-/ by
  apply ext_eval
  intro x
  simp only [eval, pull, pullMetric, id_eq, jac_id, Mat.pull_one]

theorem pull_comp (d : CData (X 3)) (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ ψ (φ x)) :
    (d.pull (ψ ∘ φ)).eval x = ((d.pull ψ).pull φ).eval x := /-impl-/ by
  simp only [eval, pull, pullMetric, jac_comp hψ hφ, Function.comp_apply, Mat.pull_mm]

end CData

variable {F F' : X 3 → X 4} {g g' : X 4 → Mat 4}
  {τ τ' : X 4 → X 4} {x : X 3}

theorem induced_congr (eF : F =ᶠ[𝓝 x] F') (eg : g =ᶠ[𝓝 (F x)] g')
    (eτ : τ (F x) = τ' (F x)) :
    (induced F g τ).eval x = (induced F' g' τ').eval x := /-impl-/ by
  simp only [CData.eval, induced]
  rw [pullMetric_congr eF eg.self_of_nhds, second_congr eF eg, eτ, jac_congr eF,
    eg.self_of_nhds, eF.self_of_nhds]

theorem induced_congr_orient (h : Oriented (g (F x)) (τ (F x)))
    (h' : IsTime (g (F x)) (τ (F x)) (τ' (F x)))
    (hp : (pullMetric F g x).PosDef) :
    (induced F g τ).eval x = (induced F g τ').eval x := /-impl-/ by
  simp only [CData.eval, induced]
  rw [h.unitNormal_time hp h']

theorem induced_eventuallyEq (hF : CAt 1 F x) (hg : MetricAt 1 g (F x))
    (hp : (pullMetric F g x).PosDef)
    (h : ∀ᶠ y in 𝓝 x, Oriented (g (F y)) (τ (F y)) ∧
      IsTime (g (F y)) (τ (F y)) (τ' (F y))) :
    (induced F g τ).2 =ᶠ[𝓝 x] (induced F g τ').2 := /-impl-/ by
  have reg : CAt 0 (pullMetric F g) x :=
    ((hg.reg.chain hF).lower (by decide)).pull (jac_reg hF)
  filter_upwards [reg.continuousAt.eventually hp.eventually, h]
    with y hpy ⟨ho, ht⟩
  exact congrArg Prod.snd (induced_congr_orient ho ht (hpy (ho.lorentz.symm.pull _)))

set_option linter.unusedVariables false in -- hg retained for API compatibility
/-- Spatial change of coordinates. -/
theorem induced_precomp {φ : X 3 → X 3}
    (hφ : CAt 2 φ x) (hd : (jac φ x).det ≠ 0)
    (hF : CAt 2 F (φ x)) (hg : MetricAt 1 g (F (φ x)))
    (ho : Oriented (g (F (φ x))) (τ (F (φ x))))
    (hp : (pullMetric F g (φ x)).PosDef) :
    (induced (F ∘ φ) g τ).eval x = ((induced F g τ).pull φ).eval x := /-impl-/ by
  simp only [CData.eval, induced, CData.pull, pullMetric, Function.comp_apply,
    jac_comp (hF.diff (by decide)) (hφ.diff (by decide)), Mat.pull_mm]
  rw [ho.unitNormal_mm hp hd, second_precomp hF hφ (ho.unitNormal_ortho hp)]

/-- Ambient isometry. Only 1-jets of metrics matter; here we
assume an open neighborhood isometry. -/
theorem induced_postcomp {f : X 4 → X 4}
    (hf : CAt 2 f (F x)) (hF : CAt 2 F x)
    (hg' : MetricAt 1 g' (f (F x)))
    (ho : Oriented (g (F x)) (τ (F x)))
    (ho' : Oriented (g' (f (F x))) (τ' (f (F x))))
    (hm : pullMetric f g' =ᶠ[𝓝 (F x)] g)
    (hfut : ∀ v, Future (g (F x)) (τ (F x)) v →
      Future (g' (f (F x))) (τ' (f (F x))) ((jac f (F x)).mv v))
    (hp : (pullMetric F g x).PosDef) :
    (induced (f ∘ F) g' τ').eval x = (induced F g τ).eval x := /-impl-/ by
  have he : (g' (f (F x))).pull (jac f (F x)) = g (F x) := hm.self_of_nhds
  have hdet : (jac f (F x)).det ≠ 0 := by
    have hd := ho.lorentz.det
    rw [← he, Mat.det_pull, mul_ne_zero_iff, sq, mul_ne_zero_iff] at hd
    exact hd.2.1
  have hchrist := (christ_congr hm.symm).trans (christ_pull hg' hf hdet)
  simp only [CData.eval, induced, pullMetric, Function.comp_apply,
    jac_comp (hf.diff (by decide)) (hF.diff (by decide)), Mat.pull_mm, he]
  rw [← ho.map_unitNormal hp ho' he hfut, second_postcomp hf hF hdet he.symm hchrist]

theorem jac_cons_mv {d : ℕ} (t : ℝ) (x v : X d) :
    (jac (X.cons t) x).mv v = X.cons 0 v := /-impl-/ by
  rw [jac_mv]
  simpa only [fderiv_const_apply, zero_apply, fderiv_id,
    ContinuousLinearMap.id_apply] using!
      X.fderiv_cons (differentiableAt_const t) (differentiableAt_id (x := x)) v

theorem pullMetric_cons {d : ℕ} (t : ℝ) (g : X (d+1) → Mat (d+1)) (x : X d) :
    pullMetric (X.cons t) g x = (g (X.cons t x)).slice := /-impl-/ by
  apply Mat.ext_bil
  intro v w
  rw [pullMetric, Mat.pull_bil, jac_cons_mv, jac_cons_mv]
  simp [Mat.bil, Fin.sum_univ_succ, Mat.slice]

theorem pullMetric_cons_pos {t : ℝ} (hg : Temporal (g (X.cons t x))) :
    (pullMetric (X.cons t) g x).PosDef := /-impl-/ by
  rw [pullMetric_cons]
  exact hg.slice_posDef

-- begin internal

private theorem unitNormal_cons {t : ℝ} (hg : Temporal (g (X.cons t x))) :
    (g (X.cons t x)).unitNormal dtCov (jac (X.cons t) x) = (g (X.cons t x)).normal :=
  hg.unitNormal_slice (pullMetric_cons_pos hg) fun v => by rw [jac_cons_mv, X.cons_zero]

-- end internal

theorem induced_cons {t : ℝ} (hg : Temporal (g (X.cons t x))) :
    (induced (X.cons t) g).eval x = Loc.data g t x := /-impl-/ by
  simp only [CData.eval, induced, Loc.data, unitNormal_cons hg]

theorem induced_symm (τ : X 4 → X 4) (hF : CAt 2 F x)
    (hg : MetricAt 1 g (F x)) :
    ((induced F g τ).2 x).Symm := /-impl-/
  second_symm hF hg _

/-- The normal depends smoothly on (metric, tangent plane);
the orientation only selects the local branch. -/
theorem unitNormal_local {n : ℕ} {g : Mat (n+1)} {τ : X (n+1)} {A : Mat (n+1) n}
    (ho : Oriented g τ) (hp : (g.pull A).PosDef) :
    ∃ f : Mat (n+1) × Mat (n+1) n → X (n+1),
      (∀ᶠ z in 𝓝 (g, A), CAt ⊤ f z) ∧
      ∀ᶠ z in 𝓝 (g, A, τ), z.1.Symm →
        z.1.unitNormal z.2.2 z.2.1 = f (z.1, z.2.1) := /-impl-/ by
  let f (z : Mat (n+1) × Mat (n+1) n) := z.1.unitNormal τ z.2
  refine ⟨f, ?_, ?_⟩
  · have reg : ContDiff ℝ ↑(⊤ : ℕ∞) (fun z : Mat (n+1) × Mat (n+1) n =>
        (z.1, τ, z.2)) := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have := (reg.continuous.continuousAt (x := (g, A))).eventually (ho.eventually_unitNormal_reg hp)
    exact this.mono fun z hz => by
      have h := hz.comp z reg.contDiffAt
      exact h
  · let p := (g, A, τ)
    have hpull : CAt 1 (fun z => z.1.pull z.2.1) p :=
      CAt.pull contDiffAt_fst (contDiffAt_fst.comp p contDiffAt_snd)
    have hom := ((continuous_fst.prodMk continuous_const).continuousAt
      (x := p)).eventually ho.eventually
    have htime := ((continuous_fst.prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))).continuousAt
      (x := p)).eventually ho.isTime.eventually
    filter_upwards [hpull.continuousAt.eventually hp.eventually, hom, htime]
      with z hp ho ht hs using (ho hs).unitNormal_time (hp (hs.pull _)) ht

theorem induced_normal_reg {k : ℕ∞} (hF : CAt (k+1) F x)
    (hg : MetricAt k g (F x))
    (ho : Oriented (g (F x)) (τ (F x)))
    (hc : ContinuousAt τ (F x)) (hp : (pullMetric F g x).PosDef) :
    CAt k (fun y => (g (F y)).unitNormal (τ (F y)) (jac F y)) x := /-impl-/ by
  obtain ⟨f, hf, he⟩ := unitNormal_local ho hp
  have G := hg.reg.chain (hF.lower le_self_add)
  have J := jac_reg hF
  have high := (hf.self_of_nhds.lower le_top).comp x (G.prodMk J)
  refine high.congr_of_eventuallyEq ?_
  filter_upwards [(G.continuousAt.prodMk
    (J.continuousAt.prodMk (hc.comp hF.continuousAt))).eventually he,
    hF.continuousAt.eventually hg.symm] with y hy hs using hy hs

theorem induced_reg {k : ℕ∞} (hF : CAt (k+2) F x)
    (hg : MetricAt (k+1) g (F x))
    (ho : Oriented (g (F x)) (τ (F x)))
    (hc : ContinuousAt τ (F x)) (hp : (pullMetric F g x).PosDef) :
    CAt (k+1) (induced F g τ).1 x ∧ CAt k (induced F g τ).2 x := /-impl-/ by
  refine ⟨pullMetric_reg ?_ hg.reg, second_reg hF hg.reg hg.det ?_⟩
  · rwa [add_assoc]
  exact induced_normal_reg (hF.lower (add_le_add_right (by decide) k))
    (hg.lower le_self_add) ho hc hp

-- begin internal

private theorem induced_hypersurface (hF : CAt 3 F x)
    (hg : MetricAt 2 g (F x))
    (ho : Oriented (g (F x)) (τ (F x)))
    (hc : ContinuousAt τ (F x)) (hp : (pullMetric F g x).PosDef) :
    HypersurfaceAt F g (fun y => (g (F y)).unitNormal (τ (F y)) (jac F y)) x := by
  have hn := induced_normal_reg (k := 1) (hF.lower (by decide))
    (hg.lower (by decide)) ho hc hp
  have ev : ∀ᶠ y in 𝓝 x, Oriented (g (F y)) (τ (F y)) ∧ (pullMetric F g y).PosDef := by
    filter_upwards [hF.continuousAt.eventually hg.symm,
      hF.continuousAt.eventually ((hg.reg.continuousAt.prodMk hc).eventually ho.eventually),
      (pullMetric_reg hF hg.reg).continuousAt.eventually hp.eventually]
      with y hs ho hp using ⟨ho hs, hp (hs.pull _)⟩
  exact ⟨hF, hg, hp.det, hn, ev.mono fun _ h => h.1.unitNormal_unit h.2,
    ev.mono fun _ h => h.1.unitNormal_ortho h.2⟩

-- end internal

/-- Gauss–Codazzi constraints for data induced on a spacelike slice. -/
theorem induced_constraints {Λ : ℝ} (hF : CAt 3 F x)
    (hg : MetricAt 2 g (F x))
    (ho : Oriented (g (F x)) (τ (F x)))
    (hc : ContinuousAt τ (F x)) (hp : (pullMetric F g x).PosDef)
    (hr : ric g (F x) = Λ • g (F x)) :
    ConstraintsAt Λ (induced F g τ).1 (induced F g τ).2 x := /-impl-/ by
  apply ((induced_hypersurface hF hg ho hc hp).constraints_iff Λ).mpr
  rw [(ein_add_eq_zero_iff_four hg.isMetric Λ).mpr hr, Mat.zero_mv]

theorem induced_ortho {t Λ : ℝ} (hg : TemporalAt 2 g (X.cons t x))
    (hc : ConstraintsAt Λ (induced (X.cons t) g).1 (induced (X.cons t) g).2 x) :
    (ein g (X.cons t x) + Λ • g (X.cons t x)).mv (g (X.cons t x)).normal = 0 := /-impl-/ by
  have hF : CAt 3 (X.cons t) x :=
    (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hx := induced_hypersurface (τ := fun _ => dtCov) hF hg.metricAt hg.temporal
    continuousAt_const (pullMetric_cons_pos hg.temporal)
  rw [← unitNormal_cons hg.temporal]
  exact (hx.constraints_iff Λ).mp hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
