module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# ODEs on manifolds

An evolution on a manifold, with RHS given in preferred frames. As elsewhere,
one tests its regularity in *fixed* charts. We prove:

* `mode_good`: wellposed evolution if, locally in some chart, the RHS is
  locally Lipschitz in the state and continuous.
* `Evolution.Good.modeChart_good`: the evolution in any C¹ chart is then
  wellposed too (even though Lipschitz regularity can be lost).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {n : ℕ} (M : Mfd n)
  (D : Set (ℝ × M)) (v : ℝ × M → V n) (e : OpenPartialHomeomorph M (V n))

/-- RHS in a fixed chart. -/
def modeField (p : ℝ × V n) : V n :=
  jac M (flat n) e (e.symm p.2) *ᵥ v (p.1, e.symm p.2)

/-- Domain in a fixed chart. -/
def modeDomain : Set (ℝ × V n) :=
  {p | p.2 ∈ e.target ∧ (p.1, e.symm p.2) ∈ D}

/-- Evolution in a fixed chart. -/
def modeChart : Evolution (V n) :=
  ode (modeDomain M D e) (modeField M v e)

/-- Sufficient local regularity of a RHS for ODE wellposedness:
in some fixed chart around this point, continuity and uniform Lipschitz
control in the state. -/
def ModeAt (p : ℝ × M) : Prop :=
  ∃ e, IsChart M 1 e ∧ p.2 ∈ e.source ∧ OdeAt (modeField M v e) (p.1, e p.2)

variable {M D v e} {s t : ℝ} {x : M} {y : V n}
  {γ δ : ℝ → M} {η : ℝ → V n} {I J : Set ℝ}

lemma ModeAt.eventually {p : ℝ × M} (hv : ModeAt M v p) :
    ∀ᶠ q in 𝓝 p, ModeAt M v q := by
  obtain ⟨e, he, hx, hv⟩ := hv
  filter_upwards [continuousAt_snd (e.open_source.mem_nhds hx),
    (continuousAt_fst.prodMk ((e.continuousAt hx).comp continuousAt_snd)).eventually
      hv.eventually] with q hq hv using ⟨e, he, hq, hv⟩

lemma modeField_apply (hx : x ∈ e.source) :
    modeField M v e (s, e x) = jac M (flat n) e x *ᵥ v (s, x) := by
  simp only [modeField, e.left_inv hx]

lemma mem_modeDomain (hx : x ∈ e.source) :
    (s, e x) ∈ modeDomain M D e ↔ (s, x) ∈ D := by
  change _ ∧ (s, e.symm (e x)) ∈ D ↔ _
  rw [e.left_inv hx, and_iff_right (e.map_source hx)]

lemma modeDomain_mem_nhds (hy : y ∈ e.target) (hd : D ∈ 𝓝 (s, e.symm y)) :
    modeDomain M D e ∈ 𝓝 (s, y) :=
  inter_mem (continuousAt_snd (e.open_target.mem_nhds hy))
    ((continuousAt_fst.prodMk ((e.symm.continuousAt hy).comp continuousAt_snd)) hd)

lemma mode_continuousOn (hγ : (mode M D v).Sol γ I) : ContinuousOn γ I :=
  fun t ht => (hγ t ht).2.continuousWithinAt

lemma mode_mono (hγ : (mode M D v).Sol γ I) (h : J ⊆ I) : (mode M D v).Sol γ J :=
  fun t ht => ⟨(hγ t (h ht)).1, (hγ t (h ht)).2.mono h⟩

lemma mode_congr (hγ : (mode M D v).Sol γ I) (he : EqOn δ γ I) :
    (mode M D v).Sol δ I := by
  intro t ht
  rw [he ht]
  exact ⟨(hγ t ht).1, (hγ t ht).2.congr_of_eventuallyEq_of_mem
    (eventually_mem_nhdsWithin.mono fun _ hx => he hx) ht⟩

lemma HasVelWithinAt.union {v : V n}
    (h₁ : HasVelWithinAt M γ v I t) (h₂ : HasVelWithinAt M γ v J t) :
    HasVelWithinAt M γ v (I ∪ J) t := by
  rw [hasVelWithinAt_iff_chart] at *
  exact ⟨h₁.1.union h₂.1, h₁.2.union h₂.2⟩

lemma mode_vel_of_isClosed (hI : IsClosed I) (hγ : (mode M D v).Sol γ I) (t : ℝ) :
    HasVelWithinAt M γ (v (t, γ t)) I t := by
  by_cases ht : t ∈ I
  · exact (hγ t ht).2
  · rw [hasVelWithinAt_iff_chart]
    have h : t ∉ closure I := hI.closure_eq.symm ▸ ht
    exact ⟨continuousWithinAt_of_notMem_closure h, HasFDerivWithinAt.of_notMem_closure h⟩

lemma mode_union (hI : IsClosed I) (hJ : IsClosed J)
    (h₁ : (mode M D v).Sol γ I) (h₂ : (mode M D v).Sol γ J) :
    (mode M D v).Sol γ (I ∪ J) :=
  fun t ht => ⟨ht.elim (fun h => (h₁ _ h).1) (fun h => (h₂ _ h).1),
    (mode_vel_of_isClosed hI h₁ t).union (mode_vel_of_isClosed hJ h₂ t)⟩

lemma mode_sheaf : (mode M D v).Sheaf where
  mono := mode_mono
  congr := mode_congr
  union := mode_union
  locality h t ht := by
    obtain ⟨_, hJ, h⟩ := h t ht
    obtain ⟨hm, hd⟩ := h t (mem_of_mem_nhdsWithin ht hJ)
    exact ⟨hm, hd.mono_of_mem_nhdsWithin hJ⟩

/-! ## Moving to a chart and back -/

lemma mode_chart (he : IsChart M 1 e)
    (hγ : (mode M D v).Sol γ I) (hs : MapsTo γ I e.source) :
    (modeChart M D v e).Sol (e ∘ γ) I := by
  intro t ht
  refine ⟨(mem_modeDomain (hs ht)).mpr (hγ t ht).1, ?_⟩
  rw [Function.comp_apply, modeField_apply (hs ht)]
  exact (hγ t ht).2.chart he (hs ht)

lemma mode_unchart (he : IsChart M 1 e) (hη : (modeChart M D v e).Sol η I) :
    (mode M D v).Sol (e.symm ∘ η) I := by
  intro t ht
  obtain ⟨⟨hy, hm⟩, h⟩ := hη t ht
  change η t ∈ e.target at hy
  refine ⟨hm, (hasVelWithinAt_iff he (show (e.symm ∘ η) t ∈ _ from e.map_target hy)).mpr
    ⟨(e.symm.continuousAt hy).comp_continuousWithinAt h.continuousWithinAt, ?_⟩⟩
  exact h.congr_of_mem (fun u hu => e.right_inv (hη u hu).1.1) ht

/-! ## Wellposedness -/

lemma ModeAt.unique_local (hv : ModeAt M v (s, γ s)) (hI : IsPreconnected I)
    (hγ : (mode M D v).Sol γ I) (hδ : (mode M D v).Sol δ I)
    (hs : s ∈ I) (heq : γ s = δ s) : γ =ᶠ[𝓝[I] s] δ := by
  obtain ⟨e, he, hx : γ s ∈ e.source, hv⟩ := hv
  have h : ∀ᶠ t in 𝓝[I] s, γ t ∈ e.source ∧ δ t ∈ e.source :=
    inter_mem (mode_continuousOn hγ s hs (e.open_source.mem_nhds hx))
      (mode_continuousOn hδ s hs (e.open_source.mem_nhds (heq ▸ hx)))
  obtain ⟨r, hr, hj⟩ := (nhds_basis_Ioo s).eventually_iff.mp (eventually_nhdsWithin_iff.mp h)
  let J := I ∩ Ioo r.1 r.2
  have hJ : IsPreconnected J := (hI.ordConnected.inter ordConnected_Ioo).isPreconnected
  have m : J ∈ 𝓝[I] s :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioo_mem_nhds hr.1 hr.2))
  have eq : e ∘ γ =ᶠ[𝓝[J] s] e ∘ δ := hv.unique_local hJ
    (mode_chart he (mode_mono hγ inter_subset_left) (fun _ ht => (hj ht.2 ht.1).1))
    (mode_chart he (mode_mono hδ inter_subset_left) (fun _ ht => (hj ht.2 ht.1).2))
    ⟨hs, hr⟩ (congrArg e heq)
  filter_upwards [h, eq.filter_mono (nhdsWithin_le_of_mem m)] with t ht using e.injOn ht.1 ht.2

lemma ModeAt.exists_local (hv : ModeAt M v (s, x)) (hd : D ∈ 𝓝 (s, x)) :
    ∃ F : ℝ × M × ℝ → M, ∀ᶠ p in 𝓝 (s, x, s), ContinuousAt F p ∧
      ∃ γ, (mode M D v).Sol γ (uIcc p.1 p.2.2) ∧ γ p.1 = p.2.1 ∧ γ p.2.2 = F p := by
  obtain ⟨e, he, hx : x ∈ e.source, hv : OdeAt _ (s, e x)⟩ := hv
  have hd' : modeDomain M D e ∈ 𝓝 (s, e x) :=
    modeDomain_mem_nhds (e.map_source hx) (by rwa [e.left_inv hx])
  obtain ⟨F, hf⟩ := hv.exists_local hd'
  let f (p : ℝ × M × ℝ) := (p.1, e p.2.1, p.2.2)
  have c {p : ℝ × M × ℝ} (hp : p.2.1 ∈ e.source) : ContinuousAt f p :=
    continuousAt_fst.prodMk (((e.continuousAt hp).comp_of_eq continuousAt_snd.fst rfl).prodMk
      continuousAt_snd.snd)
  refine ⟨e.symm ∘ F ∘ f, ?_⟩
  have ev : ∀ᶠ p in 𝓝 (s, x, s), p.2.1 ∈ e.source :=
    continuousAt_snd.fst (e.open_source.mem_nhds hx)
  filter_upwards [ev, (c (p := (s, x, s)) hx).eventually hf] with p hp h
  obtain ⟨hc, η, hη, hi : η p.1 = e p.2.1, hj : η p.2.2 = F (f p)⟩ := h
  have hm : F (f p) ∈ e.target := by rw [← hj]; exact (hη _ right_mem_uIcc).1.1
  exact ⟨(e.symm.continuousAt hm).comp_of_eq (hc.comp (c hp)) rfl,
    _, mode_unchart he hη, (congrArg e.symm hi).trans (e.left_inv hp), congrArg e.symm hj⟩

lemma mode_local (hd : IsOpen D) (hv : ∀ p ∈ D, ModeAt M v p) :
    (mode M D v).Local where
  toSheaf := mode_sheaf
  maps hγ ht := (hγ _ ht).1
  continuousOn := mode_continuousOn
  unique_local hI hγ hδ hs := (hv _ (hγ _ hs).1).unique_local hI hγ hδ hs
  exists_local hx := (hv _ hx).exists_local (hd.mem_nhds hx)

/-- Wellposed evolution given local Lipschitz control in charts. -/
theorem mode_good (hd : IsOpen D) (hv : ∀ p ∈ D, ModeAt M v p) :
    (mode M D v).Good :=
  (mode_local hd hv).good

theorem mode_good_of_contDiffAt (hd : IsOpen D)
    (hv : ∀ p ∈ D, ContDiffAt ℝ 1 (modeField M v (M.chart p.2)) (p.1, M.chart p.2 p.2)) :
    (mode M D v).Good :=
  mode_good hd fun p hp => ⟨_, M.isChart _, M.mem _, OdeAt.of_contDiffAt (hv p hp)⟩

namespace Evolution.Good

variable (h : (mode M D v).Good)
include h

lemma hasVelAt (hl : (mode M D v).Lives s x t) :
    HasVelAt M ((mode M D v).flow s x) (v (t, (mode M D v).flow s x t)) t :=
  (h.sol_flow s x t hl).2.hasVelAt ((h.isOpen_life s x).mem_nhds hl)

/-! ## Wellposedness in an arbitrary chart -/

variable (he : IsChart M 1 e)
include he

lemma modeChart_local : (modeChart M D v e).Local where
  toSheaf := ode_sheaf
  maps hη ht := (hη _ ht).1
  continuousOn := ode_continuousOn
  unique_local hI hη hθ hs heq := by
    have h' := h.unique hI (mode_unchart he hη) (mode_unchart he hθ) hs (congrArg e.symm heq)
    filter_upwards [self_mem_nhdsWithin] with t ht using
      e.symm.injOn (hη t ht).1.1 (hθ t ht).1.1 (h' ht)
  exists_local {s y} hy := by
    let P := mode M D v
    let f (p : ℝ × V n × ℝ) := (p.1, e.symm p.2.1, p.2.2)
    have c {p : ℝ × V n × ℝ} (hp : p.2.1 ∈ e.target) : ContinuousAt f p :=
      continuousAt_fst.prodMk
        (((e.symm.continuousAt hp).comp_of_eq continuousAt_snd.fst rfl).prodMk
          continuousAt_snd.snd)
    have ev : ∀ᶠ p in 𝓝 (s, y, s), p.2.1 ∈ e.target :=
      continuousAt_snd.fst (e.open_target.mem_nhds hy.1)
    have cl : ContinuousAt f (s, y, s) := c hy.1
    have hl : P.Lives s (e.symm y) s := h.lives_refl hy.2
    have hs : ∀ u ∈ uIcc s s, Prod.snd ⁻¹' e.source ∈ 𝓝 (u, P.flow s (e.symm y) u) := by
      intro u hu
      obtain rfl : u = s := by simpa using hu
      rw [flow_self]
      exact continuousAt_snd (e.open_source.mem_nhds (e.map_target hy.1))
    refine ⟨e ∘ P.flowMap ∘ f, ?_⟩
    filter_upwards [ev, cl (h.isOpen_flowSet.mem_nhds hl),
      cl.eventually (h.eventually_segment hl hs)] with p hp hl' hs'
    have hm : P.flowMap (f p) ∈ e.source := hs' _ right_mem_uIcc
    exact ⟨(e.continuousAt hm).comp_of_eq ((h.continuousAt_flowMap hl').comp (c hp)) rfl,
      _, mode_chart he (h.sol_segment hl') (fun _ ht => hs' _ ht),
      (congrArg e (P.flow_self p.1 (e.symm p.2.1))).trans (e.right_inv hp), rfl⟩

theorem modeChart_good : (modeChart M D v e).Good :=
  (h.modeChart_local he).good

omit h he in
lemma follows {X : Type*} [TopologicalSpace X] {P : Evolution X} {γ : ℝ → X} {x : X}
    (h : P.Good) (hγ : P.Sol γ (uIcc s t)) (hs : γ s = x) :
    P.Lives s x t ∧ P.flow s x t = γ t := by
  subst x
  exact ⟨⟨γ, hγ, rfl⟩, h.eq_of_sol isPreconnected_uIcc hγ left_mem_uIcc right_mem_uIcc⟩

lemma chart_flow (hl : (mode M D v).Lives s x t)
    (hs : MapsTo ((mode M D v).flow s x) (uIcc s t) e.source) :
    (modeChart M D v e).Lives s (e x) t ∧
      (modeChart M D v e).flow s (e x) t = e ((mode M D v).flow s x t) :=
  (h.modeChart_good he).follows (mode_chart he (h.sol_segment hl) hs)
    (congrArg e ((mode M D v).flow_self ..))

lemma unchart_flow (hl : (modeChart M D v e).Lives s y t) :
    (mode M D v).Lives s (e.symm y) t ∧
      (mode M D v).flow s (e.symm y) t = e.symm ((modeChart M D v e).flow s y t) :=
  h.follows (mode_unchart he ((h.modeChart_good he).sol_segment hl))
    (congrArg e.symm ((modeChart M D v e).flow_self ..))

lemma unchart_flow_of_mem (hx : x ∈ e.source) (hl : (modeChart M D v e).Lives s (e x) t) :
    (mode M D v).Lives s x t ∧
      (mode M D v).flow s x t = e.symm ((modeChart M D v e).flow s (e x) t) := by
  simpa only [e.left_inv hx] using h.unchart_flow he hl

lemma lives_chart_iff (hx : x ∈ e.source) :
    (modeChart M D v e).Lives s (e x) t ↔ (mode M D v).Lives s x t ∧
      MapsTo ((mode M D v).flow s x) (uIcc s t) e.source := by
  refine ⟨fun hl => ⟨(h.unchart_flow_of_mem he hx hl).1, ?_⟩,
    fun h' => (h.chart_flow he h'.1 h'.2).1⟩
  intro u hu
  have hl' := (h.modeChart_good he).uIcc_life hl hu
  rw [(h.unchart_flow_of_mem he hx hl').2]
  exact e.map_target ((h.modeChart_good he).finish hl').1

end Evolution.Good

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
