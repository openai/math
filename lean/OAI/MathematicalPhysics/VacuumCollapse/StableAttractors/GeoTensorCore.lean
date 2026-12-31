module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Regularity and locality of geometric operations

API for concrete fields (`Geo.Tensor.Higher` and its imports).
* First, `CAt` rules for the `est` tactic. These give regularity
  results like `ric_reg` for a metric with two derivatives to spare;
  typically require metric determinant nonzero, but not symmetry.
* Then lemmas like `ric_congr`: locality in terms of
  equality on a neighborhood.
* Finally the `MetricAt` API (includes symmetry near the point).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open scoped Est

open Filter Topology

variable {d e : ℕ} {k : ℕ∞}

/-! ## Regularity -/

/-! Algebraic operations; also register Jacobian. -/

attribute [est] jac_reg CAt.mm CAt.mv CAt.tp CAt.det CAt.matInv CAt.bil
  CAt.tr CAt.pull CAt.trace CAt.pair

namespace CAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {g h : E → Mat d} {R S : E → Arr4 d} {A : E → Mat d e}

@[est] theorem col (ha : CAt k A x) (i : Fin e) :
    CAt k (fun y => (A y).col i) x := by unfold Mat.col; est

@[est] theorem pull3 {T : E → Arr3 d} (ht : CAt k T x) (ha : CAt k A x) :
    CAt k (fun y => (T y).pull (A y)) x := by unfold Arr3.pull; est

@[est] theorem eval4 {u v w z : E → X d} (hr : CAt k R x)
    (hu : CAt k u x) (hv : CAt k v x) (hw : CAt k w x) (hz : CAt k z x) :
    CAt k (fun y => (R y).eval (u y) (v y) (w y) (z y)) x := by unfold Arr4.eval; est

@[est] theorem pull4 (hr : CAt k R x) (ha : CAt k A x) :
    CAt k (fun y => (R y).pull (A y)) x := by unfold Arr4.pull; est

@[est] theorem pair4 (hg : CAt k g x) (hne : (g x).det ≠ 0)
    (hr : CAt k R x) (hs : CAt k S x) :
    CAt k (fun y => (g y).pair4 (R y) (S y)) x := by unfold Mat.pair4; est

@[est] theorem kulkarni (hg : CAt k g x) (hh : CAt k h x) :
    CAt k (fun y => kulkarni (g y) (h y)) x := by
  -- Work at scalar level; no need for the product algebra on the nested Pi type.
  refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => mat_iff.mpr fun i j => ?_
  unfold StableAttractors.kulkarni
  est

@[est] theorem dInv (hg : CAt k g x) (hne : (g x).det ≠ 0)
    (hh : CAt k h x) :
    CAt k (fun y => (g y).dInv (h y)) x := by unfold Mat.dInv; est

@[est] theorem dens (hg : CAt k g x) (hne : (g x).det ≠ 0) :
    CAt k (fun y => (g y).dens) x := by
  unfold Mat.dens
  refine ContDiffAt.sqrt ?_ (abs_ne_zero.mpr hne)
  simpa only [Real.sqrt_sq_eq_abs] using (hg.det.pow 2).sqrt (pow_ne_zero _ hne)

end CAt

/-! Differential operators -/

variable {g g' h h' T T' : X d → Mat d} {Γ Γ' H H' : X d → Arr3 d}
  {R R' : X d → Arr4 d} {V V' ω ω' : X d → X d} {f f' : X d → ℝ} {x : X d}

@[est] theorem curvature_reg (hΓ : CAt (k+1) Γ x) :
    CAt k (curvature Γ) x := by unfold curvature; est

@[est] theorem lie_reg (hV : CAt (k+1) V x) (hg : CAt (k+1) g x) :
    CAt k (lie V g) x := by unfold lie; est

@[est] theorem gradCov_reg (hf : CAt (k+1) f x) :
    CAt k (gradCov f) x := by unfold gradCov; est

@[est] theorem gradVec_reg (hg : CAt k g x) (hne : (g x).det ≠ 0) (hf : CAt (k+1) f x) :
    CAt k (gradVec g f) x := by unfold gradVec; est

@[est] theorem dCurvature_reg (hΓ : CAt k Γ x) (hH : CAt (k+1) H x) :
    CAt k (dCurvature Γ H) x := by unfold dCurvature; est

/-! Operations using one metric derivative. -/

section
variable (hg : CAt (k+1) g x) (hne : (g x).det ≠ 0)
include hg hne

@[est] theorem christ_reg : CAt k (christ g) x := by unfold christ; est

@[est] theorem nablaV_reg (hV : CAt (k+1) V x) : CAt k (nablaV g V) x := by unfold nablaV; est

@[est] theorem divV_reg (hV : CAt (k+1) V x) : CAt k (divV g V) x := by unfold divV; est

@[est] theorem nabla1_reg (hω : CAt (k+1) ω x) : CAt k (nabla1 g ω) x := by unfold nabla1; est

@[est] theorem hess_reg (hf : CAt (k+2) f x) : CAt k (hess g f) x := by unfold hess; est

@[est] theorem box_reg (hf : CAt (k+2) f x) : CAt k (box g f) x := by unfold box; est

@[est] theorem nabla2_reg (hT : CAt (k+1) T x) : CAt k (nabla2 g T) x := by unfold nabla2; est

@[est] theorem nabla3_reg (hΓ : CAt (k+1) Γ x) : CAt k (nabla3 g Γ) x := by unfold nabla3; est

@[est] theorem nabla4_reg (hR : CAt (k+1) R x) : CAt k (nabla4 g R) x := by unfold nabla4; est

@[est] theorem div2_reg (hT : CAt (k+1) T x) : CAt k (div2 g T) x := by unfold div2; est

@[est] theorem momentum_reg (hh : CAt (k+1) h x) : CAt k (momentum g h) x := by unfold momentum; est

@[est] theorem dChrist_reg (hh : CAt (k+1) h x) : CAt k (dChrist g h) x := by unfold dChrist; est

@[est] theorem dDiv2_reg (hh : CAt (k+1) h x) (hT : CAt (k+1) T x) :
    CAt k (dDiv2 g h T) x := by unfold dDiv2; est

end

/-! Operations using two metric derivatives. -/

section
variable (hg : CAt (k+2) g x) (hne : (g x).det ≠ 0)
include hg hne

@[est] theorem riem_reg : CAt k (riem g) x := by unfold riem; est

@[est] theorem ric_reg : CAt k (ric g) x := by unfold ric; est

@[est] theorem scal_reg : CAt k (scal g) x := by unfold scal; est

@[est] theorem ein_reg : CAt k (ein g) x := by unfold ein; est

@[est] theorem kretsch_reg : CAt k (kretsch g) x := by unfold kretsch; est

@[est] theorem schouten_reg : CAt k (schouten g) x := by unfold schouten; est

@[est] theorem weyl_reg : CAt k (weyl g) x := by unfold weyl; est

@[est] theorem box2_reg (hT : CAt (k+2) T x) : CAt k (box2 g T) x := by unfold box2; est

@[est] theorem hamilton_reg (hh : CAt k h x) : CAt k (hamilton g h) x := by unfold hamilton; est

@[est] theorem dRic_reg (hh : CAt (k+2) h x) : CAt k (dRic g h) x := by unfold dRic; est

@[est] theorem dScal_reg (hh : CAt (k+2) h x) : CAt k (dScal g h) x := by unfold dScal; est

@[est] theorem dEin_reg (hh : CAt (k+2) h x) : CAt k (dEin g h) x := by unfold dEin; est

end

/-! Operations with maps. -/

@[est] theorem pullMetric_reg {F : X d → X e} {g : X e → Mat e}
    (hF : CAt (k+1) F x) (hg : CAt k g (F x)) :
    CAt k (pullMetric F g) x :=
  (hg.chain (hF.lower le_self_add)).pull (jac_reg hF)

@[est] theorem pullVector_reg {F : X d → X d}
    (hF : CAt (k+1) F x) (hne : (jac F x).det ≠ 0) (hV : CAt k V (F x)) :
    CAt k (pullVector F V) x :=
  ((jac_reg hF).matInv hne).mv (hV.chain (hF.lower le_self_add))

@[est] theorem pullCovector_reg {F : X d → X e} {ω : X e → X e}
    (hF : CAt (k+1) F x) (hω : CAt k ω (F x)) :
    CAt k (pullCovector F ω) x :=
  (jac_reg hF).tp.mv (hω.chain (hF.lower le_self_add))

@[est] theorem pullChrist_reg {F : X d → X d}
    (hF : CAt (k+2) F x) (hne : (jac F x).det ≠ 0) (hΓ : CAt k Γ x) :
    CAt k (fun y => pullChrist F y (Γ y)) x := by unfold pullChrist; est

@[est] theorem second_reg {F : X d → X e} {g : X e → Mat e} {n : X d → X e}
    (hF : CAt (k+2) F x) (hg : CAt (k+1) g (F x)) (hne : (g (F x)).det ≠ 0)
    (hn : CAt k n x) :
    CAt k (fun y => second F g y (n y)) x := by unfold second; est

/-! ## Locality -/

theorem curvature_congr (hΓ : Γ =ᶠ[𝓝 x] Γ') : curvature Γ x = curvature Γ' x := by
  unfold curvature
  simp only [hΓ.eq_of_nhds, fun i => pd_congr i hΓ]

theorem lie_congr (hV : V =ᶠ[𝓝 x] V') (hg : g =ᶠ[𝓝 x] g') : lie V g x = lie V' g' x := by
  unfold lie
  simp only [hV.eq_of_nhds, hg.eq_of_nhds, fun i => pd_congr i hV, fun i => pd_congr i hg]

theorem gradCov_congr (hf : f =ᶠ[𝓝 x] f') : gradCov f x = gradCov f' x := by
  unfold gradCov
  simp only [fun i => pd_congr i hf]

theorem dCurvature_congr (hΓ : Γ =ᶠ[𝓝 x] Γ') (hH : H =ᶠ[𝓝 x] H') :
    dCurvature Γ H x = dCurvature Γ' H' x := by
  unfold dCurvature
  simp only [hΓ.eq_of_nhds, hH.eq_of_nhds, fun i => pd_congr i hH]

section
variable (hg : g =ᶠ[𝓝 x] g')
include hg

theorem christ_congr : christ g x = christ g' x := by
  unfold christ
  simp only [hg.eq_of_nhds, fun i => pd_congr i hg]

theorem christ_congr_ev : christ g =ᶠ[𝓝 x] christ g' := by
  filter_upwards [hg.eventually_nhds] with y hg using christ_congr hg

theorem riem_congr : riem g x = riem g' x := by
  unfold riem
  rw [hg.eq_of_nhds, curvature_congr (christ_congr_ev hg)]

theorem ric_congr : ric g x = ric g' x := by
  unfold ric
  rw [curvature_congr (christ_congr_ev hg)]

theorem scal_congr : scal g x = scal g' x := by
  unfold scal
  rw [hg.eq_of_nhds, ric_congr hg]

theorem ein_congr : ein g x = ein g' x := by
  unfold ein
  rw [hg.eq_of_nhds, ric_congr hg, scal_congr hg]

theorem kretsch_congr : kretsch g x = kretsch g' x := by
  unfold kretsch
  rw [hg.eq_of_nhds, riem_congr hg]

theorem schouten_congr : schouten g x = schouten g' x := by
  unfold schouten
  rw [hg.eq_of_nhds, ric_congr hg, scal_congr hg]

theorem weyl_congr : weyl g x = weyl g' x := by
  unfold weyl
  rw [hg.eq_of_nhds, riem_congr hg, schouten_congr hg]

end

section
variable (hg : g =ᶠ[𝓝 x] g')
include hg

theorem gradVec_congr (hf : f =ᶠ[𝓝 x] f') : gradVec g f x = gradVec g' f' x := by
  unfold gradVec
  rw [hg.eq_of_nhds, gradCov_congr hf]

theorem nablaV_congr (hV : V =ᶠ[𝓝 x] V') : nablaV g V x = nablaV g' V' x := by
  unfold nablaV
  simp only [christ_congr hg, hV.eq_of_nhds, fun i => pd_congr i hV]

theorem divV_congr (hV : V =ᶠ[𝓝 x] V') : divV g V x = divV g' V' x := by
  unfold divV
  rw [nablaV_congr hg hV]

theorem nabla1_congr (hω : ω =ᶠ[𝓝 x] ω') : nabla1 g ω x = nabla1 g' ω' x := by
  unfold nabla1
  simp only [christ_congr hg, hω.eq_of_nhds, fun i => pd_congr i hω]

theorem hess_congr (hf : f =ᶠ[𝓝 x] f') : hess g f x = hess g' f' x := by
  unfold hess
  simp only [christ_congr hg, fun i => pd_congr i hf, fun i j => pd_congr i (pd_congr_ev j hf)]

theorem box_congr (hf : f =ᶠ[𝓝 x] f') : box g f x = box g' f' x := by
  unfold box
  rw [hg.eq_of_nhds, hess_congr hg hf]

theorem nabla2_congr (hT : T =ᶠ[𝓝 x] T') : nabla2 g T x = nabla2 g' T' x := by
  unfold nabla2
  simp only [christ_congr hg, hT.eq_of_nhds, fun i => pd_congr i hT]

theorem nabla2_congr_ev (hT : T =ᶠ[𝓝 x] T') : nabla2 g T =ᶠ[𝓝 x] nabla2 g' T' := by
  filter_upwards [hg.eventually_nhds, hT.eventually_nhds] with y hg hT using nabla2_congr hg hT

theorem nabla3_congr (hΓ : Γ =ᶠ[𝓝 x] Γ') : nabla3 g Γ x = nabla3 g' Γ' x := by
  unfold nabla3
  simp only [christ_congr hg, hΓ.eq_of_nhds, fun i => pd_congr i hΓ]

theorem nabla4_congr (hR : R =ᶠ[𝓝 x] R') : nabla4 g R x = nabla4 g' R' x := by
  unfold nabla4
  simp only [christ_congr hg, hR.eq_of_nhds, fun i => pd_congr i hR]

theorem div2_congr (hT : T =ᶠ[𝓝 x] T') : div2 g T x = div2 g' T' x := by
  unfold div2
  rw [hg.eq_of_nhds, nabla2_congr hg hT]

theorem box2_congr (hT : T =ᶠ[𝓝 x] T') : box2 g T x = box2 g' T' x := by
  unfold box2
  rw [hg.eq_of_nhds, nabla3_congr hg (nabla2_congr_ev hg hT)]

end

section
variable (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h')
include hg hh

theorem hamilton_congr : hamilton g h x = hamilton g' h' x := by
  unfold hamilton
  rw [hg.eq_of_nhds, hh.eq_of_nhds, scal_congr hg]

theorem momentum_congr : momentum g h x = momentum g' h' x := by
  apply div2_congr hg
  filter_upwards [hg, hh] with y hgy hhy
  rw [hgy, hhy]

theorem dChrist_congr : dChrist g h x = dChrist g' h' x := by
  unfold dChrist
  simp only [hg.eq_of_nhds, hh.eq_of_nhds, fun i => pd_congr i hg, fun i => pd_congr i hh]

theorem dChrist_congr_ev : dChrist g h =ᶠ[𝓝 x] dChrist g' h' := by
  filter_upwards [hg.eventually_nhds, hh.eventually_nhds] with y hg hh using dChrist_congr hg hh

theorem dRic_congr : dRic g h x = dRic g' h' x := by
  unfold dRic
  rw [dCurvature_congr (christ_congr_ev hg) (dChrist_congr_ev hg hh)]

theorem dScal_congr : dScal g h x = dScal g' h' x := by
  unfold dScal
  rw [hg.eq_of_nhds, hh.eq_of_nhds, ric_congr hg, dRic_congr hg hh]

theorem dEin_congr : dEin g h x = dEin g' h' x := by
  unfold dEin
  rw [hg.eq_of_nhds, hh.eq_of_nhds, dRic_congr hg hh, dScal_congr hg hh, scal_congr hg]

theorem dDiv2_congr (hT : T =ᶠ[𝓝 x] T') : dDiv2 g h T x = dDiv2 g' h' T' x := by
  unfold dDiv2
  rw [hg.eq_of_nhds, hh.eq_of_nhds, hT.eq_of_nhds, nabla2_congr hg hT, dChrist_congr hg hh]

end

theorem constraints_congr {Λ : ℝ} (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    ConstraintsAt Λ g h x ↔ ConstraintsAt Λ g' h' x := by
  unfold ConstraintsAt
  rw [hamilton_congr hg hh, momentum_congr hg hh]

theorem ConstraintsAt.congr {Λ : ℝ} (hc : ConstraintsAt Λ g h x)
    (hg : g' =ᶠ[𝓝 x] g) (hh : h' =ᶠ[𝓝 x] h) : ConstraintsAt Λ g' h' x :=
  (constraints_congr hg hh).mpr hc

theorem pullMetric_congr {F F' : X d → X e} {g g' : X e → Mat e}
    (hF : F =ᶠ[𝓝 x] F') (hg : g (F x) = g' (F x)) :
    pullMetric F g x = pullMetric F' g' x := by
  unfold pullMetric
  rw [jac_congr hF, hg, hF.eq_of_nhds]

theorem second_congr {F F' : X d → X e} {g g' : X e → Mat e}
    (hF : F =ᶠ[𝓝 x] F') (hg : g =ᶠ[𝓝 (F x)] g') :
    second F g x = second F' g' x := by
  unfold second
  rw [hg.eq_of_nhds, christ_congr hg, hF.eq_of_nhds]
  simp only [fun i => pd_congr i hF, fun i j => pd_congr i (pd_congr_ev j hF)]

theorem pullChrist_congr {F F' : X d → X d} (hF : F =ᶠ[𝓝 x] F') :
    pullChrist F x = pullChrist F' x := by
  unfold pullChrist
  simp only [jac_congr hF, fun i => pd_congr i hF,
    fun i j => pd_congr i (pd_congr_ev j hF)]

/-- Transfer a local congruence up to a dense-interior boundary. E.g.
`congr_boundary hx he (fun _ => ric_congr) ...` when metrics agree near
the point within the domain. Same argument as `pds_eq_boundary` in `Calc.Higher`. -/
theorem congr_boundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {x : X} {s : Set X} {f g : X → Y} {p : X → Prop}
    (hx : x ∈ closure (interior s)) (he : ∀ᶠ y in 𝓝[s] x, p y)
    (h : ∀ y, (∀ᶠ z in 𝓝 y, p z) → f y = g y)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    f x = g x := by
  apply tendsto_nhds_unique_of_frequently_eq hf hg
  rw [eventually_nhdsWithin_iff] at he
  refine ((mem_closure_iff_frequently.mp hx).and_eventually he.eventually_nhds).mono ?_
  rintro y ⟨hy, hy'⟩
  apply h
  filter_upwards [mem_interior_iff_mem_nhds.mp hy, hy'] with z hz hz'
  exact hz' hz

/-! ## Metric germs -/

namespace MetricAt

theorem isMetric (hg : MetricAt k g x) : (g x).IsMetric :=
  ⟨hg.symm.self_of_nhds, hg.det⟩

theorem ev_isMetric (hg : MetricAt k g x) : ∀ᶠ y in 𝓝 x, (g y).IsMetric :=
  (hg.symm.and (hg.reg.continuousAt.eventually (Mat.isOpen_det.eventually_mem hg.det))).mono
    fun _ hy => ⟨hy.1, hy.2⟩

theorem of_ev (hreg : CAt k g x) (h : ∀ᶠ y in 𝓝 x, (g y).IsMetric) :
    MetricAt k g x :=
  ⟨hreg, h.mono fun _ hy => hy.symm, h.self_of_nhds.det⟩

theorem lower {l : ℕ∞} (hg : MetricAt k g x) (hl : l ≤ k) : MetricAt l g x :=
  ⟨hg.reg.lower hl, hg.symm, hg.det⟩

theorem ev (hg : MetricAt k g x) (hk : k ≠ ⊤) : ∀ᶠ y in 𝓝 x, MetricAt k g y :=
  ((hg.reg.ev hk).and hg.ev_isMetric.eventually_nhds).mono fun _ hy => of_ev hy.1 hy.2

theorem ev_nat {n : ℕ} (hg : MetricAt n g x) : ∀ᶠ y in 𝓝 x, MetricAt n g y :=
  hg.ev (by simp)

theorem congr (hg : MetricAt k g x) (he : g' =ᶠ[𝓝 x] g) : MetricAt k g' x := by
  apply of_ev (hg.reg.congr he)
  filter_upwards [he, hg.ev_isMetric] with y hey hy
  rwa [hey]

theorem const {A : Mat d} (ha : A.IsMetric) : MetricAt k (fun _ => A) x :=
  of_ev (.const A) (.of_forall fun _ => ha)

theorem inv (hg : MetricAt k g x) : MetricAt k (fun y => (g y).inv) x :=
  of_ev (hg.reg.matInv hg.det) (hg.ev_isMetric.mono fun _ hy => hy.inv)

theorem conformal (hg : MetricAt k g x) (hf : CAt k f x) (hne : f x ≠ 0) :
    MetricAt k (fun y => f y • g y) x :=
  ⟨hf.smul hg.reg, hg.symm.mono fun _ hy => hy.smul _, (hg.isMetric.smul hne).det⟩

theorem pull_of_det {F : X d → X e} {g : X e → Mat e}
    (hg : MetricAt k g (F x)) (hF : CAt (k+1) F x)
    (hd : (pullMetric F g x).det ≠ 0) :
    MetricAt k (pullMetric F g) x :=
  ⟨pullMetric_reg hF hg.reg,
    (hF.continuousAt.eventually hg.symm).mono fun _ hy => hy.pull _, hd⟩

theorem pull {F : X d → X d} (hg : MetricAt k g (F x)) (hF : CAt (k+1) F x)
    (hne : (jac F x).det ≠ 0) :
    MetricAt k (pullMetric F g) x :=
  hg.pull_of_det hF (hg.isMetric.pull hne).det

end MetricAt

theorem ev_jac_det {F : X d → X d} (hF : CAt 1 F x) (hne : (jac F x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (jac F y).det ≠ 0 :=
  (jac_reg (k := 0) hF).continuousAt.eventually (Mat.isOpen_det.eventually_mem hne)

theorem metric_line_tendsto (g h : X d → Mat d) (x : X d) :
    Tendsto (fun t : ℝ => (g + t • h) x) (𝓝 0) (𝓝 (g x)) := by
  simpa only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, id_eq] using
    (tendsto_const_nhds (x := g x)).add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := h x)))

theorem MetricAt.perturb (hg : MetricAt k g x) (hh : CAt k h x)
    (hs : ∀ᶠ y in 𝓝 x, (h y).Symm) :
    ∀ᶠ t : ℝ in 𝓝 0, MetricAt k (g + t • h) x :=
  ((metric_line_tendsto g h x).eventually (Mat.isOpen_det.eventually_mem hg.det)).mono
    fun t ht => ⟨hg.reg.add (contDiffAt_const.smul hh),
      (hg.symm.and hs).mono fun _ hy => hy.1.add (hy.2.smul t), ht⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
