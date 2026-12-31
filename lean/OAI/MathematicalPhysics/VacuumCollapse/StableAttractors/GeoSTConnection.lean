module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRepresentative
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality

-- internal

/-!
# Connection under coordinate changes and isometries

We prove Christoffel covariance across a thick boundary and the
interior regularity upgrade for isometries.

Strategy: in charts, ordinary Euclidean naturality for the pulled-back
metric. It agrees with the source metric on the thick domain, enough
to identify connections there. Solving the transformation rule for
second derivatives of the map then gives the upgrade. At boundary
points this last step needs a separate primitive criterion in order
to recover extendibility; see `Upgrade` for a geometric hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

/-! ## Coordinate transformations -/

section
variable {d : ℕ} {s : Set (X d)} {x : X d}
  {G H : X d → Mat d} {F : X d → X d} {k : ℕ∞}

theorem Thick.christ_eq (hs : Thick s) (hx : x ∈ s)
    (hG : CAt 1 G x) (hH : CAt 1 H x) (he : G =ᶠ[𝓝[s] x] H) :
    christ G x = christ H x := /-impl-/ by
  ext i j l; simp only [christ, pd, hs.fderiv_eq hx hG hH he, he.self_of_nhdsWithin hx]

theorem det_of_pullMetric (hG : (G x).det ≠ 0) (he : pullMetric F H x = G x) :
    (jac F x).det ≠ 0 := /-impl-/
  iso_det hG he

/-- Connection transformation under metric pullback agreement on a thick set. -/
theorem Thick.christ_pull (hs : Thick s) (hx : x ∈ s)
    (hF : CAt 2 F x) (hG : MetricAt 1 G x)
    (hH : MetricAt 1 H (F x)) (he : pullMetric F H =ᶠ[𝓝[s] x] G) :
    christ G x = pullChrist F x (christ H (F x)) := /-impl-/ by
  have hd := det_of_pullMetric hG.det (he.self_of_nhdsWithin hx)
  rw [← StableAttractors.christ_pull hH hF hd]
  exact hs.christ_eq hx hG.reg (hH.pull hF hd).reg he.symm

theorem Thick.eventually_christ_pull (hs : Thick s)
    (hF : CAt 2 F x) (hG : MetricAt 1 G x)
    (hH : MetricAt 1 H (F x)) (he : pullMetric F H =ᶠ[𝓝[s] x] G) :
    ∀ᶠ y in 𝓝[s] x, (jac F y).det ≠ 0 ∧
      christ G y = pullChrist F y (christ H (F y)) := /-impl-/ by
  filter_upwards [(hF.ev (by simp)).filter_mono nhdsWithin_le_nhds,
    (hG.ev (by simp)).filter_mono nhdsWithin_le_nhds,
    (hF.continuousAt.eventually (hH.ev (by simp))).filter_mono nhdsWithin_le_nhds,
    eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin] with y hF hG hH he hy
  exact ⟨det_of_pullMetric hG.det (he.self_of_nhdsWithin hy), hs.christ_pull hy hF hG hH he⟩

/-! ## Coordinate regularity upgrade -/

/-- Local primitive regularity criterion, used to bootstrap across boundaries. -/
def PrimitiveStep (s : Set (X d)) (x : X d) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃F : X d → X d⦄, CAt 1 F x → CNearAt n (fderiv ℝ F) s x →
    CNearAt (n+1) F s x

-- begin internal

private theorem primitive_univ : PrimitiveStep univ x := by
  intro n F hF hd
  apply CNearAt.of_cAt _ (by simp)
  have : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) F x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fderiv ℝ F, ⟨_, hF.ev (by simp), fun _ h => (CAt.diff1 h).hasFDerivAt⟩,
        hd.cAt univ_mem⟩
  exact this

private theorem near_jac (hp : ∀ i : Fin d, CNearAt k (pd i F) s x) :
    CNearAt k (jac F) s x :=
  CNearAt.pi fun j => CNearAt.pi fun i => (hp i).apply j

private theorem step (hl : PrimitiveStep s x) {n : ℕ} (hF : CAt 1 F x)
    (hp : ∀ i : Fin d, CNearAt n (pd i F) s x) : CNearAt (n+1) F s x :=
  hl hF (((near_jac hp).post Mat.clmEquiv.contDiff).congr
    (Eventually.of_forall fun _ => (jac_clm ..).symm))

private theorem pd_upgrade {n : ℕ} (hs : Thick s) (hx : x ∈ s) (hl : PrimitiveStep s x)
    (hF : CAt 2 F x) (hG : MetricAt n G x)
    (hH : MetricAt n H (F x)) (he : pullMetric F H =ᶠ[𝓝[s] x] G) :
    ∀ i : Fin d, CNearAt n (pd i F) s x := by
  -- Given regularity of first derivatives at order n, we get regularity
  -- of F and then, solving for its second derivatives, regularity of
  -- first derivatives at order n+1. Use the primitive step both times.
  have hp (i : Fin d) := hF.pd i (l := 1) le_rfl
  induction n with
  | zero => exact fun i => CNearAt.of_cAt ((hp i).lower bot_le) (by simp)
  | succ n ih =>
    rw [Nat.cast_succ] at hG hH ⊢
    have hij := ih (hG.lower le_self_add) (hH.lower le_self_add)
    have he' := hs.eventually_christ_pull hF (hG.lower (one_le_step _))
      (hH.lower (one_le_step _)) he
    have hGF : CNearAt n (christ G) s x := CNearAt.of_cAt (christ_reg hG.reg hG.det) (by simp)
    have hnear := step hl (hF.lower (one_le_step 1)) hij
    have hHF := (hnear.of_le le_self_add).post_local hx ((christ_reg hH.reg hH.det).ev (by simp))
    intro j
    refine step hl (hp j) fun i => ?_
    have h₁ := (near_jac hij).mv (v := fun y a => christ G y a i j)
      (CNearAt.pi fun a => ((hGF.apply a).apply i).apply j)
    refine (h₁.sub (f' := fun y a => (christ H (F y) a).bil (pd i F y) (pd j F y))
      (CNearAt.pi fun a => (hHF.apply a).bil (hij i) (hij j))).congr ?_
    exact he'.mono fun _ h => pd_pd_of_pullChrist h.1 h.2 i j

-- end internal

theorem PrimitiveStep.reg_pull (hl : PrimitiveStep s x) (hs : Thick s) (hx : x ∈ s)
    (hk : k ≠ ⊤) (hF : CAt 2 F x) (hG : MetricAt k G x)
    (hH : MetricAt k H (F x)) (he : pullMetric F H =ᶠ[𝓝[s] x] G) :
    CNearAt (k+1) F s x := /-impl-/ by
  lift k to ℕ using hk
  exact step hl (hF.lower (one_le_step 1)) (pd_upgrade hs hx hl hF hG hH he)

/-- Recover regularity by solving the Christoffel transformation
rule for the second derivatives. -/
theorem reg_of_pullMetric (hF : CAt 2 F x) (hG : MetricAt k G x)
    (hH : MetricAt k H (F x)) (he : pullMetric F H =ᶠ[𝓝 x] G) :
    CAt (k+1) F x := /-impl-/ by
  have h {i} (hi : i ≤ k) (h' : i ≠ ⊤) : CAt (i+1) F x :=
    (primitive_univ.reg_pull thick_univ (mem_univ x) h' hF (hG.lower hi) (hH.lower hi)
      (by rwa [nhdsWithin_univ])).cAt univ_mem
  by_cases hk : k = ⊤
  · subst k
    rw [top_add]
    exact contDiffAt_infty.mpr fun n => (h (i := n) le_top (by simp)).lower le_self_add
  · exact h le_rfl hk

end

/-! ## In atlases -/

namespace Atlas

variable {d : ℕ} {k m n i j : ℕ∞}
  {M : Atlas d} {N : Atlas d}
  {p : M} {c : Chart d M} {b : Chart d N}
  {g : M → Mat d} {h : N → Mat d}
  {G : X d → Mat d} {H : X d → Mat d}
  {f : M → N} {F : X d → X d}

section
variable (hf : M.MetricIsoAt N g h f p) (hM : M.Good m) (hN : N.Good n)
  (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
  (hF : RepAt 2 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
  (hG : c.RepMetricAt 1 g (c.coord p) G)
  (hH : b.RepMetricAt 1 h (b.coord (f p)) H)
include hf hM hN hc hb hp hq hF hG hH

theorem MetricIsoAt.eventually_christ :
    ∀ᶠ y in 𝓝[c.box] (c.coord p),
      christ G y = pullChrist F y (christ H (F y)) := /-impl-/ by
  have hH' : MetricAt 1 H (F (c.coord p)) := by
    rw [hF.coord_map hc.toValid hp]; exact hH.metricAt
  exact (hc.thick.eventually_christ_pull hF.reg hG.metricAt hH'
    (hf.pull_rep hM hN hc hb hp hq (hF.of_le (one_le_step 1)) hG hH)).mono fun _ h => h.2

/-- Connection transformation for an isometry, using arbitrary representatives. -/
theorem MetricIsoAt.christ_chart :
    christ G (c.coord p) = pullChrist F (c.coord p) (christ H (b.coord (f p))) := /-impl-/ by
  rw [← hF.coord_map hc.toValid hp]
  exact (hf.eventually_christ hM hN hc hb hp hq hF hG hH).self_of_nhdsWithin (hc.maps hp)

end

theorem Good.metricIsoAt_id (hM : M.Good 2) (g : M → Mat d) (hp : p ∈ M.pts) :
    M.MetricIsoAt M g g id p := /-impl-/
  ⟨hM.map_id.mapAt hp, eventually_mem_nhdsWithin.mono fun _ hx => pull_id hM hx g⟩

theorem IsChart.christ_chart {b : Chart d M}
    (hc : M.IsChart i c) (hb : M.IsChart j b) (hM : M.Good 2)
    (hp : p ∈ c.dom) (hq : p ∈ b.dom)
    (hF : RepAt 2 (b.coord ∘ c.pt) c.box (c.coord p) F)
    (hG : c.RepMetricAt 1 g (c.coord p) G)
    (hH : b.RepMetricAt 1 g (b.coord p) H) :
    christ G (c.coord p) = pullChrist F (c.coord p) (christ H (b.coord p)) := /-impl-/
  (hM.metricIsoAt_id g (hc.mem hp)).christ_chart hM hM hc hb hp hq hF hG hH

theorem MetricIsoAt.reg_of (hf : M.MetricIsoAt N g h f p)
    (hg : M.GoodMetric k g) (hh : N.GoodMetric k h)
    (hr : ∀ c ∈ M.charts, p ∈ c.dom →
      c.coord p ∈ interior c.box ∨ (k ≠ ⊤ ∧ PrimitiveStep c.box (c.coord p))) :
    M.MapAt N (k+1) f p := /-impl-/ by
  refine ⟨hf.map.mem, hf.map.cont, fun c hc hp b hb hq => ?_⟩
  have hC := hg.good.isChart hc
  have hB := hh.good.isChart hb
  have hG := hg.repMetric hC
  have hH := hh.repMetric hB
  obtain ⟨F, hF⟩ := (hf.map.reg hc hp hb hq).exists_repAt (hC.maps hp)
  have he := hf.pull_rep hg.good hh.good hC hB hp hq (hF.of_le (one_le_step 1))
    (hG.repAt (hC.maps hp)) (hH.repAt (hB.maps hq))
  have hmem : ∀ᶠ y in 𝓝[c.box] (c.coord p), F y ∈ b.box := by
    filter_upwards [hf.map.tendsto.comp (hC.pt_tendsto' hp) (hB.dom_mem hq), hF.eq] with y hy he
    rw [he]
    exact hB.maps hy
  suffices CNearAt (k+1) F c.box (c.coord p) from this.congr hF.eq.symm
  rcases hr c hc hp with hi | ⟨hk, hl⟩
  · refine ⟨F, EventuallyEq.refl .., ?_⟩
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at he
    filter_upwards [hF.eventually (by simp), self_mem_nhdsWithin, hmem,
      he.eventually_nhds.filter_mono nhdsWithin_le_nhds]
    exact fun _ hy hx hy' he => reg_of_pullMetric hy.reg (hG.metricAt hx) (hH.metricAt hy') he
  · exact hl.reg_pull hC.thick (hC.maps hp) hk hF.reg (hG.metricAt (hC.maps hp))
      (hH.metricAt (hmem.self_of_nhdsWithin (hC.maps hp))) he

/-- Isometry regularity upgrade at interior points (even to smooth order). -/
theorem MetricIsoAt.reg_interior (hf : M.MetricIsoAt N g h f p) (hg : M.GoodMetric k g)
    (hh : N.GoodMetric k h)
    (hi : M.Interior p) :
    M.MapAt N (k+1) f p := /-impl-/
  hf.reg_of hg hh fun _ hc hp => Or.inl (hi.2 hc hp)

end Atlas

/-! ## In spacetimes -/

namespace ST

variable {S T : ST} {k : ℕ∞} {p : S} {f : S → T}

theorem IsoAt.reg_interior (hf : S.IsoAt T f p) (hs : S.Regular k) (ht : T.Regular k)
    (hi : S.Interior p) :
    S.MapAt T.toAtlas (k+1) f p := /-impl-/
  hf.metricIsoAt.reg_interior hs.goodMetric ht.goodMetric hi

theorem PreservesMetric.reg_open (hf : S.PreservesMetric T f)
    (hm : S.Map T.toAtlas 2 f) (hs : S.Regular k) (ht : T.Regular k) (ho : S.Open) :
    S.Map T.toAtlas (k+1) f := /-impl-/
  (Atlas.map_iff hs.good).mpr fun _ hp => (hf.metricIsoAt hm hp).reg_interior
    hs.goodMetric ht.goodMetric (ho.interior hs.good hp)

theorem Iso.reg_open (hf : S.Iso T f) (hs : S.Regular k) (ht : T.Regular k) (ho : S.Open) :
    S.Map T.toAtlas (k+1) f := /-impl-/
  hf.metric.reg_open hf.map hs ht ho

theorem IsoEmb.reg_open (hf : S.IsoEmb T f) (hs : S.Regular k) (ht : T.Regular k) (ho : S.Open) :
    S.Embedding T.toAtlas (k+1) f := /-impl-/
  ⟨hf.iso.reg_open hs ht ho, hf.emb.inj, hf.emb.tendsto_inv, hf.emb.immersion⟩

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
