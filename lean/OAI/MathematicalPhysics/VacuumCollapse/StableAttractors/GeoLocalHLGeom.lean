module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI

-- internal

/-!
# Sobolev regularity of metric components in different coordinates

Key lemmas: `hlAt_of_isometry`, `hlAt_of_inverse`,
`HLAt.pullMetric`, `hlAt_induced`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology
section

variable {d m n l : ℕ} {J : ℕ∞} {x : X d}

theorem HLAt.apply {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X d → ι → E}
    (hf : HLAt J f x) (i : ι) : HLAt J (fun y => f y i) x :=
  hlAt_pi.mp hf i

theorem HLAt.mul {f g : X d → ℝ} (hf : HLAt J f x) (hg : HLAt J g x)
    (hJ : (d : ℕ∞) + 4 ≤ J) : HLAt J (fun y => f y * g y) x :=
  hf.smul hg hJ

theorem HLAt.tp {A : X d → Mat m n} (h : HLAt J A x) :
    HLAt J (fun y => (A y).tp) x :=
  hlAt_pi.mpr fun _ => hlAt_pi.mpr fun _ => (h.apply _).apply _

theorem HLAt.mm {A : X d → Mat m n} {B : X d → Mat n l} (ha : HLAt J A x) (hb : HLAt J B x)
    (hJ : (d : ℕ∞) + 4 ≤ J) : HLAt J (fun y => (A y).mm (B y)) x := by
  refine hlAt_pi.mpr fun i => hlAt_pi.mpr fun j => ?_
  unfold Mat.mm
  exact hlAt_sum fun k _ => ((ha.apply i).apply k).mul ((hb.apply k).apply j) hJ

theorem HLAt.pull {g : X d → Mat m} {A : X d → Mat m n} (hg : HLAt J g x) (ha : HLAt J A x)
    (hJ : (d : ℕ∞) + 4 ≤ J) : HLAt J (fun y => (g y).pull (A y)) x :=
  ha.tp.mm (hg.mm ha hJ) hJ

theorem HLAt.bil {A : X d → Mat m n} {u : X d → X m} {v : X d → X n}
    (ha : HLAt J A x) (hu : HLAt J u x) (hv : HLAt J v x)
    (hJ : (d : ℕ∞) + 4 ≤ J) : HLAt J (fun y => (A y).bil (u y) (v y)) x := by
  unfold Mat.bil
  exact hlAt_sum fun i _ => hlAt_sum fun j _ =>
    (((ha.apply i).apply j).mul (hu.apply i) hJ).mul (hv.apply j) hJ

theorem HLAt.minv {A : X d → Mat m} (ha : HLAt J A x)
    (hJ : (d : ℕ∞) + 4 ≤ J) (hd : (A x).det ≠ 0) :
    HLAt J (fun y => (A y).inv) x := /-impl-/ by
  apply ha.post (g := Mat.inv) hJ
  exact (Mat.continuous_det.continuousAt.eventually_ne hd).mono fun _ => Mat.smoothAt_inv

theorem hlAt_succ_iff_jac {F : X d → X m} (hf : CAt 1 F x) :
    HLAt (J+1) F x ↔ HLAt J (jac F) x := by
  rw [hlAt_succ_iff hf]
  exact ⟨fun h => hlAt_pi.mpr fun i => hlAt_pi.mpr fun j => (h j).apply i,
    fun h j => hlAt_pi.mpr fun i => (h.apply i).apply j⟩

theorem HLAt.jac {F : X d → X m} (hf : HLAt (J+1) F x) (hJ : (d : ℕ∞) + 4 ≤ J) :
    HLAt J (jac F) x :=
  hlAt_pi.mpr fun i => hlAt_pi.mpr fun j => (hf.pd (hJ.trans le_self_add) le_rfl j).apply i

theorem HLAt.pullMetric {F : X d → X d} {g : X d → Mat d}
    (hg : HLAt J g (F x)) (hf : HLAt (J+1) F x) (hJ : (d : ℕ∞) + 4 ≤ J)
    (hd : (StableAttractors.jac F x).det ≠ 0) : HLAt J (pullMetric F g) x :=
  (hg.comp (hf.of_le le_self_add) hJ hd).pull (hf.jac hJ) hJ

/-- Christoffel regularity along a map (can be lower-dimensional),
given traces of the metric and its first derivatives. -/
theorem HLAt.christ_comp {F : X d → X m} {g : X m → Mat m}
    (hg : HLAt J (g ∘ F) x) (hpd : ∀ i, HLAt J (StableAttractors.pd i g ∘ F) x)
    (hJ : (d : ℕ∞) + 4 ≤ J) (hd : (g (F x)).det ≠ 0) :
    HLAt J (christ g ∘ F) x := by
  have hv i j k := ((hpd i).apply j).apply k
  refine hlAt_pi.mpr fun k => hlAt_pi.mpr fun i => hlAt_pi.mpr fun j => ?_
  simp only [Function.comp_apply, christ, div_eq_mul_inv]
  exact hlAt_sum fun l _ => ((((hg.minv hJ hd).apply k).apply l).mul
    (((hv i j l).add (hv j i l)).sub (hv l i j)) hJ).mul hlAt_const hJ

theorem HLAt.christ {g : X d → Mat d}
    (hg : HLAt (J+1) g x) (hJ : (d : ℕ∞) + 4 ≤ J) (hd : (g x).det ≠ 0) :
    HLAt J (christ g) x :=
  christ_comp (F := id) (hg.of_le le_self_add) (hg.pd (hJ.trans le_self_add) le_rfl) hJ hd

/-! ## Upgrading coordinate maps -/

-- begin internal

private theorem bootstrap {F : X d → X d} (hc : CAt ((d : ℕ∞) + 5) F x)
    (step : ∀ᶠ y in 𝓝 x, ∀ K : ℕ∞, (d : ℕ∞) + 4 ≤ K → K+1 ≤ J →
      HLAt (K+1) F y → HLAt (K+1+1) F y) :
    HLAt (J+1) F x := by
  have hb := hlAt_of_cAt (J := (d : ℕ∞) + 5) (hc.eventually (by rw [Ne, WithTop.coe_eq_coe]; simp))
  refine hlAt_iff.mpr ?_
  filter_upwards [step, hb.eventually] with y hy hyb
  intro j hj
  change HLAt j F y
  induction j with
  | zero => exact hyb.of_le (by simp)
  | succ j ih =>
    by_cases h : j + 1 ≤ d + 5
    · exact hyb.of_le (by exact_mod_cast h)
    cases j with
    | zero => omega
    | succ k =>
      have hi := ih ((show ((k+1 : ℕ) : ℕ∞) ≤ ↑(k+1+1 : ℕ) by norm_cast; omega).trans hj)
      push_cast at hi hj ⊢
      refine hy k (by exact_mod_cast (show d + 4 ≤ k by omega)) ?_ hi
      simpa using hj

private theorem reg2 {F : X d → X d} (hc : CAt ((d : ℕ∞) + 5) F x) :
    CAt 2 F x := hc.of_le (by norm_cast; omega)

-- end internal

/-- Inversion by bootstrap. Equation is given in coordinates
on the side where the new regularity is sought. -/
theorem hlAt_of_inverse {F G : X d → X d} (hJ : (d : ℕ∞) + 4 ≤ J)
    (hf : CAt ((d : ℕ∞) + 5) F x) (hg : HLAt (J+1) G (F x))
    (he : G ∘ F =ᶠ[𝓝 x] id) : HLAt (J+1) F x := /-impl-/ by
  have cf : CAt 1 F x := (reg2 hf).of_le (by norm_cast)
  have cg : CAt 1 G (F x) := hg.cAt
    (le_trans (by norm_cast; omega) (hJ.trans le_self_add))
  have ej : ∀ᶠ y in 𝓝 x, (jac G (F y)).mm (jac F y) = Mat.one d := by
    filter_upwards [cf.eventually (by simp), cf.continuousAt.eventually
      (cg.eventually (by simp)), he.eventuallyEq_nhds] with y hy hy' ey
    rw [← jac_comp (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp)),
      jac_congr ey, jac_id]
  apply bootstrap hf
  filter_upwards [cf.eventually (by simp), cf.continuousAt.eventually hg.eventually,
    eventually_eventually_nhds.mpr ej] with y cy hy ey
  intro K hK hKJ hfy
  have eq := ey.self_of_nhds
  have high := (hy.of_le (add_le_add_left hKJ 1)).jac (hK.trans le_self_add)
  have high' := high.comp hfy (hK.trans le_self_add) (Mat.det_ne_of_left_inv eq)
  exact (hlAt_succ_iff_jac cy).mpr <|
    (high'.minv (hK.trans le_self_add) (Mat.det_ne_of_right_inv eq)).congr <|
      ey.mono fun _ h => (Mat.inv_eq_right_inv h).symm

variable {g g' : X d → Mat d} {F : X d → X d}

-- begin internal

private def ChristIso (g g' : X d → Mat d) (F : X d → X d) (x : X d) : Prop :=
  (g x).det ≠ 0 ∧ (g' (F x)).det ≠ 0 ∧ (jac F x).det ≠ 0 ∧
    christ g x = pullChrist F x (christ g' (F x))

private theorem iso_step {K : ℕ∞} (hK : (d : ℕ∞) + 4 ≤ K)
    (cf : CAt 1 F x)
    (hg : HLAt (K+1) g x) (hg' : HLAt (K+1) g' (F x))
    (he : ∀ᶠ y in 𝓝 x, ChristIso g g' F y)
    (hf : HLAt (K+1) F x) : HLAt (K+1+1) F x := by
  obtain ⟨dg, dg', df, -⟩ := he.self_of_nhds
  have h := hg.christ hK dg
  have h' := (hg'.christ hK dg').comp (hf.of_le le_self_add) hK df
  have p := (hlAt_succ_iff cf).mp hf
  refine (hlAt_succ_iff cf).mpr fun j => ?_
  have cj : CAt 1 (pd j F) x := (p j).cAt (le_trans (by norm_cast; omega) hK)
  refine (hlAt_succ_iff cj).mpr fun i => ?_
  refine HLAt.congr ?_ (he.mono fun _ hy => pd_pd_of_pullChrist hy.2.2.1 hy.2.2.2 i j)
  exact hlAt_pi.mpr fun a =>
    (hlAt_sum fun k _ => ((p k).apply a).mul (((h.apply k).apply i).apply j) hK).sub
      ((h'.apply a).bil (p i) (p j) hK)

private theorem christIso_of_isometry (cf : CAt 2 F x)
    (cg : MetricAt 1 g x) (cg' : MetricAt 1 g' (F x))
    (he : pullMetric F g' =ᶠ[𝓝 x] g) :
    ∀ᶠ y in 𝓝 x, ChristIso g g' F y := by
  filter_upwards [cf.eventually (by simp), cg.ev (by decide),
    cf.continuousAt.eventually (cg'.ev (by decide)), he.eventuallyEq_nhds]
    with y hf hg hg' he
  have hd : (jac F y).det ≠ 0 := by
    have h := hg.det
    rw [← he.self_of_nhds, pullMetric, Mat.det_pull, mul_ne_zero_iff, sq, mul_ne_zero_iff] at h
    exact h.2.1
  exact ⟨hg.det, hg'.det, hd, (christ_congr he.symm).trans (christ_pull hg' hf hd)⟩

-- end internal

/-- Christoffel bootstrap: an isometry between level-`J` metrics
is level `J+1`. (No lower bound on `J` since the map is assumed
sufficiently classical.) -/
theorem hlAt_of_isometry (cf : CAt ((d : ℕ∞) + 5) F x)
    (cg : MetricAt 1 g x) (cg' : MetricAt 1 g' (F x))
    (hg : HLAt J g x) (hg' : HLAt J g' (F x))
    (he : pullMetric F g' =ᶠ[𝓝 x] g) :
    HLAt (J+1) F x := /-impl-/ by
  apply bootstrap cf
  have c := reg2 cf
  filter_upwards [c.eventually (by simp), hg.eventually,
    cf.continuousAt.eventually hg'.eventually,
    eventually_eventually_nhds.mpr (christIso_of_isometry c cg cg' he)] with y cy hy hy' ey
  exact fun _ hK hKJ => iso_step hK (cy.of_le (by norm_cast))
    (hy.of_le hKJ) (hy'.of_le hKJ) ey

end

/-! ## Induced data -/

theorem HLAt.unitNormal {d n : ℕ} {x : X d} {J : ℕ∞} (hJ : (d : ℕ∞) + 4 ≤ J)
    {g : X d → Mat (n+1)} {τ : X d → X (n+1)} {A : X d → Mat (n+1) n}
    (hg : HLAt J g x) (hA : HLAt J A x) (hc : ContinuousAt τ x)
    (hs : ∀ᶠ y in 𝓝 x, (g y).Symm)
    (ho : Oriented (g x) (τ x)) (hp : ((g x).pull (A x)).PosDef) :
    HLAt J (fun y => (g y).unitNormal (τ y) (A y)) x := /-impl-/ by
  obtain ⟨f, hf, e⟩ := unitNormal_local ho hp
  refine ((hg.prodMk hA).post hJ hf).congr ?_
  filter_upwards [(hg.continuousAt.prodMk (hA.continuousAt.prodMk hc)).eventually e, hs]
    with y he hs
  exact he hs

theorem HLAt.neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {x : X d} {J : ℕ∞} {f : X d → E} (hf : HLAt J f x) :
    HLAt J (fun y => -f y) x :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

/-- Regularity of induced data given regular traces. -/
theorem hlAt_induced {F : X 3 → X 4} {g : X 4 → Mat 4} {τ : X 4 → X 4} {x : X 3}
    {J : ℕ∞} (hJ : 10 ≤ J)
    (hf : HLAt (J+1) F x)
    (hg : HLAt J (g ∘ F) x) (hpd : ∀ i, HLAt (J-1) (pd i g ∘ F) x)
    (hc : MetricAt 1 g (F x))
    (ho : Oriented (g (F x)) (τ (F x)))
    (ht : ContinuousAt τ (F x)) (hp : (pullMetric F g x).PosDef) :
    HLAt J (induced F g τ).1 x ∧ HLAt (J-1) (induced F g τ).2 x := /-impl-/ by
  have l : (3 : ℕ∞) + 4 ≤ J := (by decide : (3 : ℕ∞) + 4 ≤ 10).trans hJ
  have l' : (3 : ℕ∞) + 4 ≤ J - 1 :=
    (by decide : (3 : ℕ∞) + 4 ≤ 10 - 1).trans (tsub_le_tsub_right hJ 1)
  have a := hf.jac l
  have v := HLAt.unitNormal l hg a (ht.comp hf.continuousAt)
    (hf.continuousAt.eventually hc.symm) ho hp
  refine ⟨hg.pull a l, hlAt_pi.mpr fun i => hlAt_pi.mpr fun j => ?_⟩
  have m : J - 1 ≤ J := tsub_le_self
  have ch := (hg.of_le m).christ_comp hpd l' hc.det
  have p := hf.pd (l.trans le_self_add) le_rfl
  have e : J - 1 + 1 = J := tsub_add_cancel_of_le ((by decide : (1 : ℕ∞) ≤ 10).trans hJ)
  simp only [induced, second]
  exact ((hg.of_le m).bil (v.of_le m)
    (hlAt_pi.mpr fun k => (((p j).pd l e.le i).apply k).add
      ((ch.apply k).bil ((p i).of_le m) ((p j).of_le m) l')) l').neg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
