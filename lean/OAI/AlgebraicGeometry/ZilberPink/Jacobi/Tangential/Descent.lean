module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Height

/-!
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator

def sky {Y : Type} [TopologicalSpace Y] (x : Y) := 𝓝 x ×ˢ high

variable {Y : Type} [TopologicalSpace Y] {x : Y}
instance : NeBot (sky x) := inferInstanceAs (NeBot (_ ×ˢ _))

variable {P : Y × ℂ → Prop}

lemma sky_near (h : ∀ᶠ y in sky x, P y) :
    ∀ᶠ v in 𝓝 x, ∀ᶠ y in sky v, P y := by
  obtain ⟨u,hu,v,hv,e⟩ := mem_prod_iff.mp h
  exact (eventually_eventually_nhds.mpr hu).mono fun x' hx' => mem_prod_iff.mpr ⟨u,hx',v,hv,e⟩

lemma sky_const : Tendsto (fun z => (x,z)) high (sky x) :=
  tendsto_const_nhds.prodMk tendsto_id

def skyDown (y : Y × ℂ) := (y.1,e y.2)

lemma sky_clear : Tendsto skyDown (sky x) (𝓝 (x,0)) := by
  rw [nhds_prod_eq]
  exact tendsto_fst.prodMk ((high_e.mono_right nhdsWithin_le_nhds).comp tendsto_snd)

lemma tendsto_sky_step : Tendsto (fun y => (y.1,y.2+1)) (sky x) (sky x) :=
  tendsto_fst.prodMk ((show Tendsto (·+1) high high from tendsto_comap_iff.mpr (by
    simpa [Function.comp_def,high] using (tendsto_comap : Tendsto Complex.im high atTop))).comp tendsto_snd)

lemma high_convex {s : Set ℂ} (h : s ∈ high) :
    ∃ t ∈ high, IsOpen t ∧ Convex ℝ t ∧ t ⊆ s := by
  obtain ⟨a,ha⟩ := high_iff.mp h
  exact ⟨{z : ℂ | a < z.im}, high_gt a, isOpen_lt continuous_const Complex.continuous_im,
    convex_halfSpace_gt Complex.imLm.isLinear _, fun z hz => ha z hz⟩

lemma sky_eventually (h : ∀ᶠ y in sky x, P y) :
    ∀ᶠ y in sky x, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨u,hu,v,hv,e⟩ := mem_prod_iff.mp h
  obtain ⟨t,ht,o,-,i⟩ := high_convex hv
  refine mem_prod_iff.mpr ⟨_,eventually_eventually_nhds.mpr hu,t,ht,?_⟩
  intro y hy
  exact mem_of_superset (prod_mem_nhds hy.1 (mem_of_superset (o.mem_nhds hy.2) i)) e

lemma sky_connected [LocallyConnectedSpace Y] {s : Set (Y × ℂ)} (h : s ∈ sky x) :
    ∃ t ∈ sky x, IsPreconnected t ∧ t ⊆ s := by
  obtain ⟨u,hu,v,hv,e⟩ := mem_prod_iff.mp h
  obtain ⟨p,⟨po,xp,pc⟩,ps⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hu
  obtain ⟨t,ht,-,c,i⟩ := high_convex hv
  exact ⟨_,prod_mem_prod (po.mem_nhds xp) ht,pc.isPreconnected.prod c.isPreconnected,
    (prod_mono ps i).trans e⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma sky_convex {x : W} {s : Set (W × ℂ)} (h : s ∈ sky x) :
    ∃ t ∈ sky x, IsOpen t ∧ Convex ℝ t ∧ t ⊆ s := by
  obtain ⟨u,hu,v,hv,e⟩ := mem_prod_iff.mp h
  obtain ⟨r,rp,i⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨t,ht,o,c,j⟩ := high_convex hv
  exact ⟨_,prod_mem_prod (Metric.ball_mem_nhds x rp) ht, Metric.isOpen_ball.prod o,
    (convex_ball ..).prod c, (prod_mono i j).trans e⟩

lemma e_step (z) : e (z+1) = e z := by simp [e,tatePeriod,mul_add,Complex.exp_add]

lemma analyticAt_e {z} : AnalyticAt ℂ e z := by unfold e; fun_prop

lemma der_e (z) : HasDerivAt e (e z*tatePeriod) z :=
  ((by simpa using (hasDerivAt_id' z).const_mul tatePeriod :
    HasDerivAt (fun z => tatePeriod*z) tatePeriod z)).cexp

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
