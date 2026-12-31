module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasConstruct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasProduct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth

-- internal

/-!
# Maximal flow on a manifold

The autonomous maximal flow of an atlas vector field. For existence
and smooth dependence at interior points, use chart ODEs. For
uniqueness we need not assume the atlas open nor the trajectory in the
interior.

Under the assumptions in `FlowData`, we get `FlowData.unique`,
`.flow_eq` (compare any solution), `.sol_flow` (solution on maximal
domain), `.flow_add`, as well as `.eventually_interior`, `.mapAt_flow`
(open domain and smooth dependence along interior trajectories).
-/

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

set_option autoImplicit false

open Filter Function Set
open scoped Topology

section
variable {d : ℕ} (M : Atlas d)

/-- Integral curve for an autonomous vector field. -/
def Sol (v : M → X d) (x : ℝ → M) (I : Set ℝ) : Prop :=
  M.Tangent x (v ∘ x) I

/-- Maximal flow domain (assume good atlas and regular vector field). -/
def Flows (v : M → X d) (p : M) (t : ℝ) : Prop :=
  ∃ x, M.Sol v x (uIcc 0 t) ∧ x 0 = p

/-- Flow from `p` to time `t`. Use where `M.Flows v p t`. -/
def flow (v : M → X d) (p : M) (t : ℝ) : M := by
  classical
  exact if h : M.Flows v p t then h.choose t else p

/-- Bundle the regularity assumptions for an ODE on a manifold. -/
structure FlowData (k : ℕ∞) (v : M → X d) : Prop where
  good : M.Good k
  vector : M.Vector k v
  one_le : 1 ≤ k

end

variable {d : ℕ} {M : Atlas d} {v : M → X d} {k : ℕ∞}
  {I J : Set ℝ} {x y : ℝ → M} {s t : ℝ} {p : M}

theorem Sol.mono (h : M.Sol v x I) (hJI : J ⊆ I) : M.Sol v x J := /-impl-/ by
  exact Tangent.mono h hJI

theorem Sol.mem (h : M.Sol v x I) (ht : t ∈ I) : x t ∈ M.pts := /-impl-/ by
  exact Tangent.maps h ht

-- begin internal

private theorem Sol.shift {u : ℝ} (h : M.Sol v x I) (hI : OrdConnected I)
    (hs : s + u ∈ I) (ht : t + u ∈ I) :
    M.Sol v (fun r => x (r + u)) (uIcc s t) := by
  have hm : MapsTo (· + u) (uIcc s t) I := fun a ha =>
    hI.uIcc_subset hs ht (by simpa [mem_uIcc] using ha)
  intro r hr
  simpa only [one_smul, Function.comp_def] using (h _ (hm hr)).comp (a := (· + u))
    ((hasDerivWithinAt_id _ _).add_const u) (eventually_mem_nhdsWithin.mono hm)

-- end internal

theorem Sol.flows (h : M.Sol v x I) (hI : OrdConnected I)
    (hs : s ∈ I) (ht : t ∈ I) : M.Flows v (x s) (t - s) := /-impl-/ by
  refine ⟨_, h.shift (u := s) hI (by simpa) (by simpa), by simp⟩

theorem Flows.start (h : M.Flows v p t) : p ∈ M.pts := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hx.mem left_mem_uIcc

theorem Flows.mono (h : M.Flows v p t) (hs : s ∈ uIcc 0 t) : M.Flows v p s := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx.mono (uIcc_subset_uIcc_left hs), rfl⟩

theorem Flows.mem (h : M.Flows v p t) : M.flow v p t ∈ M.pts := by
  rw [flow, dite_eq_left h]
  exact h.choose_spec.1.mem right_mem_uIcc

@[simp] theorem flows_zero : M.Flows v p 0 ↔ p ∈ M.pts := /-impl-/ by
  refine ⟨Flows.start, fun hp => ⟨fun _ => p, ?_, rfl⟩⟩
  rw [uIcc_self]
  rintro _ rfl
  exact ⟨.of_forall (fun _ => hp), continuousWithinAt_const,
    fun _ _ _ => HasFDerivWithinAt.of_subsingleton subsingleton_singleton⟩

@[simp] theorem flow_zero : M.flow v p 0 = p := by
  unfold flow
  split
  · rename_i h
    exact h.choose_spec.2
  · rfl

theorem ordConnected_flows : OrdConnected {t | M.Flows v p t} := /-impl-/ by
  exact ordConnected_of_uIcc_subset_left fun _ h _ => Flows.mono h

namespace FlowData

/-! ### Uniqueness and the group law -/

variable (hd : M.FlowData k v)
include hd

-- begin internal

private theorem k_ne : (k : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hd.one_le))

-- end internal

theorem unique (hx : M.Sol v x I) (hy : M.Sol v y I) (hI : OrdConnected I)
    (hs : s ∈ I) (hxy : x s = y s) : EqOn x y I := /-impl-/ by
  have cx : ContinuousOn x I := fun r hr => (hx _ hr).cont
  have cy : ContinuousOn y I := fun r hr => (hy _ hr).cont
  refine Ode.propagate_closed hI (cx.prodMk cy) isClosed_diagonal hs hxy ?_
  intro a ha e
  change x a = y a at e
  -- In a chart, both solve an ODE. Take care to use the *same*
  -- smooth extension g of the vector field for both solutions.
  obtain ⟨c, hc, hxa⟩ := hd.good.cover _ (hx.mem ha)
  have hv := hd.good.valid hc
  obtain ⟨g, he, hg⟩ := hd.vector _ hc _ (hv.maps hxa)
  let P (z : ℝ → M) (r : ℝ) :=
    z r ∈ c.dom ∧ Ode.Regular (fun _ => g) r (c.coord (z r)) ∧
      HasDerivWithinAt (c.coord ∘ z) (g (c.coord (z r))) I r
  have hp (z : ℝ → M) (hz : M.Sol v z I) (hzx : z a = x a) : ∀ᶠ r in 𝓝[I] a, P z r := by
    have hz' := (hz a ha).tendsto
    rw [hzx] at hz'
    filter_upwards [hz'.eventually (hv.dom_mem hxa), hz'.eventually
      ((hv.coord_tendsto hxa).eventually (he.and hg)), self_mem_nhdsWithin] with r hr h hr'
    refine ⟨hr, Ode.regular_of_contDiffAt
      (h.2.comp (f := Prod.snd) (r, _) contDiffAt_snd) hd.k_ne, ?_⟩
    rw [h.1, Chart.vec, hv.left hr]
    exact (hz r hr').deriv hc hr
  have hh := Ode.eventually_segment hI ha ((hp _ hx rfl).and (hp _ hy e.symm))
  filter_upwards [hh, self_mem_nhdsWithin] with b h hb
  have hz {z : ℝ → M} (hz : ∀ r ∈ uIcc a b, P z r) :
      Ode.Sol (fun _ => g) (c.coord ∘ z) (uIcc a b) :=
    fun r hr => ⟨(hz _ hr).2.1, (hz _ hr).2.2.mono (hI.uIcc_subset ha hb)⟩
  have hx := hz fun _ hr => (h _ hr).1
  have hy := hz fun _ hr => (h _ hr).2
  obtain ⟨px, py⟩ := h _ right_mem_uIcc
  change x b = y b
  rw [← hv.left px.1, ← hv.left py.1]
  exact congrArg _ (hx.unique hy ordConnected_uIcc left_mem_uIcc (congrArg c.coord e)
    right_mem_uIcc)

theorem flow_eq (hx : M.Sol v x I) (hI : OrdConnected I)
    (hs : s ∈ I) (ht : t ∈ I) : M.flow v (x s) (t - s) = x t := /-impl-/ by
  have h := hx.flows hI hs ht
  rw [flow, dite_eq_left h]
  obtain ⟨hy, he⟩ := h.choose_spec
  simpa using hd.unique hy (hx.shift (u := s) hI (by simpa) (by simpa))
    ordConnected_uIcc left_mem_uIcc (by simpa) right_mem_uIcc

-- begin internal

omit hd in
private theorem tangent (h : M.Sol v x I) (hc : IsClosed I) (t : ℝ) :
    M.TangentAt x ((v ∘ x) t) I t := by
  by_cases ht : t ∈ I
  · exact h t ht
  have hn : 𝓝[I] t = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hc.closure_eq])
  refine ⟨by simp [hn], by simp [ContinuousWithinAt, hn], ?_⟩
  intros
  simp [hasDerivWithinAt_iff_isLittleO, hn]

omit hd in
private theorem lower {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {S : Set α} {x : α} (hx : x ∈ S) : ∃ a ∈ S, Ici a ∈ 𝓝[S] x := by
  by_cases h : ∃ a ∈ S, a < x
  · obtain ⟨a, ha, h⟩ := h
    exact ⟨a, ha, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)⟩
  exact ⟨x, hx, mem_of_superset self_mem_nhdsWithin
    (fun a ha => le_of_not_gt fun e => h ⟨a, ha, e⟩)⟩

-- end internal

theorem sol_flow_uIcc (h : M.Flows v p t) : M.Sol v (M.flow v p) (uIcc 0 t) := /-impl-/ by
  obtain ⟨x, hx, rfl⟩ := h
  have he : EqOn (M.flow v (x 0)) x (uIcc 0 t) := fun r hr => by
    simpa using hd.flow_eq hx ordConnected_uIcc left_mem_uIcc hr
  exact Tangent.congr hx he (fun _ hr => congrArg v (he hr))

theorem sol_flow : M.Sol v (M.flow v p) {t | M.Flows v p t} := /-impl-/ by
  intro t ht
  let I : Set ℝ := {r | M.Flows v p r}
  -- Glue solutions on a left and a right interval about zero
  -- (or two intervals going the same way).
  obtain ⟨a, ha, ha'⟩ := lower (show t ∈ I from ht)
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ I, Iic b ∈ 𝓝[I] t := lower (α := ℝᵒᵈ) ht
  have h : uIcc 0 a ∪ uIcc 0 b ∈ 𝓝[I] t := by
    rw [uIcc_comm 0 a]
    exact mem_of_superset (inter_mem ha' hb')
      (Icc_subset_uIcc.trans uIcc_subset_uIcc_union_uIcc)
  have ha := tangent (hd.sol_flow_uIcc ha) isClosed_Icc t
  have hb := tangent (hd.sol_flow_uIcc hb) isClosed_Icc t
  refine TangentAt.mono_of_mem ⟨?_, ha.cont.union hb.cont,
    fun _ hc hp => (ha.deriv hc hp).union (hb.deriv hc hp)⟩ h
  rw [nhdsWithin_union]
  exact ⟨ha.mem, hb.mem⟩

theorem flows_add_iff (h : M.Flows v p s) :
    M.Flows v (M.flow v p s) t ↔ M.Flows v p (s + t) := /-impl-/ by
  have h0 := (flows_zero (v := v)).mpr h.start
  constructor
  · intro g
    have g0 := hd.sol_flow.flows ordConnected_flows h h0
    have e := hd.flow_eq hd.sol_flow ordConnected_flows h h0
    simpa only [e, flow_zero, sub_sub_eq_add_sub, sub_zero, add_comm t] using
      hd.sol_flow.flows ordConnected_flows g0 g
  · intro g
    simpa using hd.sol_flow.flows ordConnected_flows h g

theorem flow_add (h : M.Flows v p s) (g : M.Flows v p (s + t)) :
    M.flow v p (s + t) = M.flow v (M.flow v p s) t := /-impl-/ by
  simpa using (hd.flow_eq hd.sol_flow ordConnected_flows h g).symm

/-! ### Smooth dependence

`Through`: the trajectory exists and stays in the interior.
`Nice`: given a plot in initial point and time, get a plot of
endpoints and also `Through` nearby. This formulation is for easy
chaining along the trajectory.

Both conditions compose (`through_trans`, `nice_trans`). A chart
gives `Nice` locally in short time, then propagate along the original
trajectory (`nice_of_through`). Finally test on a chart of the
product to get `MapAt` (`both`).
-/

-- begin internal

private def Through (v : M → X d) (p : M) (t : ℝ) : Prop :=
  M.Flows v p t ∧ ∀ r ∈ uIcc 0 t, M.Interior (M.flow v p r)

private theorem through_trans (h : Through v p s) (g : Through v (M.flow v p s) t) :
    Through v p (s + t) := by
  refine ⟨(hd.flows_add_iff h.1).mp g.1, fun r hr => ?_⟩
  rcases (show r ∈ uIcc 0 s ∪ uIcc s (s + t) from uIcc_subset_uIcc_union_uIcc hr) with hr | hr
  · exact h.2 r hr
  have hu : r - s ∈ uIcc 0 t := by
    simpa only [mem_uIcc, add_zero, sub_le_iff_le_add', le_sub_iff_add_le'] using hr
  have hf := (hd.flows_add_iff h.1).mp (g.1.mono hu)
  have he := hd.flow_add h.1 hf
  rw [add_sub_cancel] at he
  rw [he]
  exact g.2 _ hu

private def Nice (k : ℕ∞) (v : M → X d) (p : M) (t : ℝ) : Prop :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {a : E}
    {f : E → M} ⦃u : E → ℝ⦄, a ∈ U → M.PlotAt k f U a → CNearAt k u U a →
    f a = p → u a = t →
    M.PlotAt k (fun y => M.flow v (f y) (u y)) U a ∧
      ∀ᶠ y in 𝓝[U] a, Through v (f y) (u y)

private theorem nice_trans (h : Nice k v p s) (g : Nice k v (M.flow v p s) (t - s)) :
    Nice k v p t := by
  rintro E _ _ U a f u ha hf hu rfl rfl
  obtain ⟨h₁, e₁⟩ := h ha hf cNearAt_const rfl rfl
  obtain ⟨h₂, e₂⟩ := g ha h₁ (hu.sub cNearAt_const) rfl rfl
  constructor
  · refine h₂.congr ha ?_
    filter_upwards [e₁, e₂] with y hy hy'
    simpa using hd.flow_add hy.1 (hd.through_trans hy hy').1
  · filter_upwards [e₁, e₂] with y hy hy'
    simpa using hd.through_trans hy hy'

private theorem through_of_chart {c : Chart d M} (hc : M.IsChart k c) (hp : p ∈ c.dom)
    (h : Ode.Flows (fun _ => c.vec v) 0 t (c.coord p))
    (hi : ∀ r ∈ uIcc 0 t,
      Ode.flow (fun _ => c.vec v) 0 r (c.coord p) ∈ interior c.box) :
    Through v p t ∧ M.flow v p t ∈ c.dom ∧
      c.coord (M.flow v p t) = Ode.flow (fun _ => c.vec v) 0 t (c.coord p) := by
  let x (r : ℝ) := Ode.flow (fun _ => c.vec v) 0 r (c.coord p)
  let z := c.pt ∘ x
  have hm {r} (hr : r ∈ uIcc 0 t) : z r ∈ c.dom := hc.inv_maps (interior_subset (hi r hr))
  have he : EqOn (c.coord ∘ z) x (uIcc 0 t) := fun r hr =>
    hc.right (interior_subset (hi r hr))
  have hz : M.Sol v z (uIcc 0 t) := fun r hr =>
    TangentAt.of_chart hc hr (eventually_mem_nhdsWithin.mono (fun _ => hm))
      ((h.sol r hr).2.congr he (he hr))
  have he0 : z 0 = p := by simpa [z, x] using hc.left hp
  have hz' {r} (hr : r ∈ uIcc 0 t) : M.flow v p r = z r := by
    simpa [he0] using hd.flow_eq hz ordConnected_uIcc left_mem_uIcc hr
  rw [hz' right_mem_uIcc]
  refine ⟨⟨⟨z, hz, he0⟩, ?_⟩, hm right_mem_uIcc, he right_mem_uIcc⟩
  intro r hr
  rw [hz' hr, hc.interior_iff hd.good (hm hr), (show c.coord (z r) = _ from he hr)]
  exact hi _ hr

omit hd in
private theorem nhds_prod : (𝓝[M.pts] p ×ˢ 𝓝 t) = 𝓝[M.pts ×ˢ univ] (p, t) := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]

private theorem nice_near (hp : M.Interior p) :
    ∀ᶠ z in 𝓝[M.pts] p ×ˢ 𝓝 (0 : ℝ), Nice k v z.1 z.2 := by
  obtain ⟨c, hc, hp'⟩ := hd.good.cover _ hp.1
  have hc' := hd.good.isChart hc
  have hi := hp.2 hc hp'
  let w := fun _ : ℝ => c.vec v
  have hw {x} {r : ℝ} (hx : x ∈ interior c.box) : CAt k (uncurry w) (r, x) :=
    ((hd.vector _ hc _ (interior_subset hx)).cAt (mem_interior_iff_mem_nhds.mp hx)).comp
      (f := Prod.snd) (r, x) contDiffAt_snd
  have h : Ode.Flows w 0 0 (c.coord p) := (Ode.regular_of_contDiffAt (hw hi) hd.k_ne).flows
  -- Get nearby coordinate flows staying in the interior. First a
  -- rectangle on which the endpoint lies in the interior.
  have ht : Tendsto (fun z => ((0 : ℝ), z.2, c.coord z.1)) (𝓝[M.pts] p ×ˢ 𝓝 (0 : ℝ))
      (𝓝 (0, 0, c.coord p)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_snd.prodMk_nhds
      (((hc'.coord_tendsto hp').mono_right nhdsWithin_le_nhds).comp tendsto_fst))
  obtain ⟨_, hq, _, hs, hb⟩ := eventually_prod_iff.mp <| ht.eventually
    (h.eventually.and (h.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa using hi))))
  let F (z : ℝ × ℝ × X d) := Ode.flow w z.1 z.2.1 z.2.2
  have he : ∀ᶠ z in 𝓝[M.pts] p ×ˢ 𝓝 (0 : ℝ),
      z.1 ∈ c.dom ∧ Through v z.1 z.2 ∧ M.flow v z.1 z.2 ∈ c.dom ∧
      c.coord (M.flow v z.1 z.2) = F (0, z.2, c.coord z.1) ∧ CAt k F (0, z.2, c.coord z.1) := by
    filter_upwards [tendsto_fst.eventually (hc'.dom_mem hp'),
      tendsto_fst.eventually hq,
      (tendsto_const_nhds.uIcc tendsto_snd).eventually hs.smallSets] with z hz hq hs
    have hg : Ode.Flows w 0 z.2 (c.coord z.1) := (hb hq (hs _ right_mem_uIcc)).1
    have hi (r) (hr : r ∈ uIcc 0 z.2) := (hb hq (hs _ hr)).2
    obtain ⟨ht, hm, he⟩ := hd.through_of_chart hc' hz hg hi
    exact ⟨hz, ht, hm, he, hg.contDiffAt (fun r hr => hw (hi r hr))⟩
  -- At any of these points the same holds nearby. A plot into
  -- initial data thus gives a plot of endpoints, by checking in c.
  rw [nhds_prod] at he ⊢
  filter_upwards [he, eventually_eventually_nhdsWithin.mpr he]
  rintro ⟨q, s⟩ h0 he E _ _ U a f u ha hf hu rfl rfl
  rw [← nhds_prod] at he
  have hy := (hf.tendsto.prodMk (hu.continuousWithinAt ha)).eventually he
  refine ⟨PlotAt.of_chart hc' ha (hy.mono fun _ h => h.2.2.1) ?_, hy.mono fun _ h => h.2.1⟩
  exact ((cNearAt_const.prodMk (hu.prodMk (hf.in_chart hd.good hc' ha h0.1))).post_of_eventually
    (g := F) (hy.mono fun _ h => h.2.2.2.2)).congr (hy.mono fun _ h => h.2.2.2.1)

private theorem nice_of_through (h : Through v p t) : Nice k v p t := by
  have hp : M.Interior p := by simpa using h.2 _ left_mem_uIcc
  have h0 := hd.nice_near hp
  rw [nhds_prod] at h0
  refine (isPreconnected_uIcc.induction₂ (fun a b => Nice k v p a ↔ Nice k v p b) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_uIcc (b := t)) right_mem_uIcc).mp (h0.self_of_nhdsWithin ⟨hp.1, trivial⟩)
  intro a ha
  -- Travel both ways locally near a, so that `Nice` is both open and closed.
  have h₁ : Tendsto (fun b => b - a) (𝓝[uIcc 0 t] a) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := uIcc 0 t) (x := a)).sub_const a
  have h₂ : Tendsto (fun b => a - b) (𝓝[uIcc 0 t] a) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := uIcc 0 t) (x := a)).const_sub a
  have h₃ : Tendsto (fun _ : ℝ => M.flow v p a) (𝓝[uIcc 0 t] a)
      (𝓝[M.pts] (M.flow v p a)) := tendsto_const_nhdsWithin (h.2 a ha).1
  have g := hd.nice_near (h.2 a ha)
  filter_upwards [(h₃.prodMk h₁).eventually g,
    ((hd.sol_flow_uIcc h.1 a ha).tendsto.prodMk h₂).eventually g] with b h₁ h₂
  exact ⟨fun e => hd.nice_trans e h₁, fun e => hd.nice_trans e h₂⟩

private theorem both (h : Through v p t) :
    (∀ᶠ z in 𝓝[M.pts] p ×ˢ 𝓝 t, Through v z.1 z.2) ∧
    (M.prod (real univ)).MapAt M k (uncurry (M.flow v)) (p, t) := by
  have hr : (real univ).Good k := good_real thick_univ
  have hg := hd.good.prod hr
  obtain ⟨c, hc, hp⟩ := hg.exists_chart (p := (p, t)) ⟨h.1.start, trivial⟩
  have ha := hc.maps hp
  have h₀ := hc.plot_pt.plotAt ha
  obtain ⟨h₁, h₂⟩ := hd.nice_of_through h ha (h₀.fst hr ha)
    (((plotAt_real ha).mp (h₀.snd hd.good ha)).2)
    (congrArg Prod.fst (hc.left hp)) (congrArg Prod.snd (hc.left hp))
  refine ⟨?_, MapAt.of_plot hg hc hp h₁⟩
  rw [nhds_prod]
  exact (hc.eventually_iff hp).mpr h₂

-- end internal

theorem eventually_interior (h : M.Flows v p t)
    (hi : ∀ r ∈ uIcc 0 t, M.Interior (M.flow v p r)) :
    ∀ᶠ z in (𝓝[M.pts] p ×ˢ 𝓝 t), M.Flows v z.1 z.2 ∧
      ∀ r ∈ uIcc 0 z.2, M.Interior (M.flow v z.1 r) := /-impl-/ by
  exact (hd.both ⟨h, hi⟩).1

theorem mapAt_flow (h : M.Flows v p t)
    (hi : ∀ r ∈ uIcc 0 t, M.Interior (M.flow v p r)) :
    (M.prod (real univ)).MapAt M k (uncurry (M.flow v)) (p, t) := /-impl-/ by
  exact (hd.both ⟨h, hi⟩).2

/-! ### Continuation and open-atlas corollaries -/

-- begin internal

omit hd in
private theorem through_zero (hp : M.Interior p) : Through v p 0 := by
  simp [Through, hp, hp.1]

-- end internal

theorem eventually_flows_end (h : M.Flows v p t)
    (hi : M.Interior (M.flow v p t)) :
    ∀ᶠ s in 𝓝 t, M.Flows v p s := /-impl-/ by
  have g : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 t)).sub_const t
  filter_upwards [((tendsto_const_nhdsWithin hi.1).prodMk g).eventually
    (hd.both (through_zero hi)).1] with s hs
  simpa using (hd.flows_add_iff h).mp hs.1

theorem flows_of_frequently_interior {q : M} (hq : M.Interior q)
    (h : ∃ᶠ z in 𝓝 (q, t), M.Flows v p z.2 ∧ M.flow v p z.2 = z.1) :
    M.Flows v p t ∧ M.flow v p t = q := /-impl-/ by
  have g : Tendsto (fun z : M × ℝ => (z.1, t - z.2)) (𝓝[M.pts] q ×ˢ 𝓝 t)
      (𝓝[M.pts] q ×ˢ 𝓝 0) := by
    refine tendsto_fst.prodMk ?_
    rw [← sub_self t]
    exact tendsto_snd.const_sub t
  have hf : ∃ᶠ z in 𝓝[M.pts] q ×ˢ 𝓝 t, M.Flows v p z.2 ∧ M.flow v p z.2 = z.1 := by
    rw [nhds_prod, frequently_nhdsWithin_iff]
    exact h.mono fun z hz => ⟨hz, hz.2 ▸ hz.1.mem, trivial⟩
  obtain ⟨he, hm⟩ := hd.both (through_zero hq)
  -- Frequently, we can jump directly from a point of
  -- the trajectory through p to time t.
  have hz : ∃ᶠ z in 𝓝[M.pts] q ×ˢ 𝓝 t,
      M.Flows v p t ∧ M.flow v p t = M.flow v z.1 (t - z.2) := by
    refine (hf.and_eventually (g.eventually he)).mono ?_
    rintro ⟨_, s⟩
    dsimp only
    rintro ⟨⟨hs, rfl⟩, hz⟩
    have hg := (hd.flows_add_iff hs).mp hz.1
    exact ⟨by simpa using hg, by simpa using hd.flow_add hs hg⟩
  refine ⟨hz.exists.choose_spec.1, ?_⟩
  have hl : Tendsto (fun z : M × ℝ => M.flow v z.1 (t - z.2)) (𝓝[M.pts] q ×ˢ 𝓝 t) (𝓝 q) := by
    rw [nhds_prod (t := 0)] at g
    simpa only [comp_def, uncurry, flow_zero] using hm.cont.tendsto.comp g
  exact (isClosed_singleton.mem_of_frequently_of_tendsto
    (hz.mono fun _ h => h.2.symm) hl).symm

-- begin internal

private theorem through_of_open (hM : M.Open) (h : M.Flows v p t) : Through v p t :=
  ⟨h, fun _ hr => hM.interior hd.good (h.mono hr).mem⟩

-- end internal

theorem eventually_flows (hM : M.Open) (h : M.Flows v p t) :
    ∀ᶠ z in (𝓝[M.pts] p ×ˢ 𝓝 t), M.Flows v z.1 z.2 := /-impl-/ by
  exact (hd.both (hd.through_of_open hM h)).1.mono fun _ hz => hz.1

theorem isOpen_flows (hM : M.Open) : IsOpen {t | M.Flows v p t} := /-impl-/ by
  exact isOpen_iff_mem_nhds.mpr fun t ht =>
    hd.eventually_flows_end ht (hM.interior hd.good (Flows.mem ht))

theorem flows_of_frequently (hM : M.Open) {q : M} (hq : q ∈ M.pts)
    (h : ∃ᶠ z in 𝓝 (q, t), M.Flows v p z.2 ∧ M.flow v p z.2 = z.1) :
    M.Flows v p t ∧ M.flow v p t = q := /-impl-/ by
  exact hd.flows_of_frequently_interior (hM.interior hd.good hq) h

theorem continuousOn_flow (hM : M.Open) :
    ContinuousOn (uncurry (M.flow v)) {z | M.Flows v z.1 z.2} := /-impl-/ by
  rintro ⟨p, t⟩ h
  exact (hd.both (hd.through_of_open hM h)).2.cont.mono fun z hz => ⟨Flows.start hz, trivial⟩

theorem plot_flow (hM : M.Open) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ∞} {U : Set E} {p : E → M} {t : E → ℝ}
    (hjk : j ≤ k) (hp : M.Plot j p U) (ht : CNear j t U)
    (h : ∀ a ∈ U, M.Flows v (p a) (t a)) :
    M.Plot j (fun a => M.flow v (p a) (t a)) U := /-impl-/ by
  refine plot_iff.mpr fun a ha => ?_
  have hm := (hd.both (hd.through_of_open hM (h a ha))).2.of_le hjk
  have ht : (real univ).PlotAt j t U a :=
    (plotAt_real ha).mpr ⟨.of_forall (fun _ => trivial), ht a ha⟩
  exact hm.comp_plot (u := fun a => (p a, t a)) ((hp.plotAt ha).prodMk ht)
    (hd.good.prod (good_real thick_univ)) hd.good ha

end FlowData

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas
