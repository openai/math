module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import Mathlib.Analysis.Calculus.Deriv.Add -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRepresentative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent

-- internal

/-!
# Geodesics and covariant derivatives: local calculus

Restriction, gluing, affine reparameterization. Check covariant derivative
(or parallelism or geodesic status) in a chart by `covAt_chart`,
`parallel_chart`, `geodesic_chart`. Also metric compatibility (`CovAt.bil`) and
naturality under isometries (`covAt_map`). As in the definitions, in general
one must supply actual tangency of the given velocity.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

open Set Filter Topology

variable {S : ST} {x y : ℝ → S} {v w A B : ℝ → X 4}
  {I J : Set ℝ} {s t : ℝ}

open Mat Atlas -- internal

namespace CovAt

variable {u a b : X 4}

lemma mono (h : S.CovAt x u A a I t) (hJI : J ⊆ I) :
    S.CovAt x u A a J t := /-impl-/
  fun _ hc hp => (h hc hp).mono hJI

lemma mono_of_mem (h : S.CovAt x u A a I t) (hm : I ∈ 𝓝[J] t) :
    S.CovAt x u A a J t := /-impl-/
  fun _ hc hp => HasDerivWithinAt.mono_of_mem_nhdsWithin (h hc hp) hm

lemma congr (h : S.CovAt x u A a I t) (ht : t ∈ I)
    (hx : x =ᶠ[𝓝[I] t] y) (ha : A =ᶠ[𝓝[I] t] B) :
    S.CovAt y u B a I t := /-impl-/ by
  intro c hc hp
  rw [← hx.self_of_nhdsWithin ht] at hp ⊢
  apply (h hc hp).congr ht
  filter_upwards [hx, ha] with s hx ha
  rw [hx, ha]

lemma zero : S.CovAt x u (fun _ => 0) 0 I t := /-impl-/ by
  intro c hc hp
  simp only [mv_zero]
  exact Coord.CovAt.zero

lemma add (h : S.CovAt x u A a I t) (g : S.CovAt x u B b I t) :
    S.CovAt x u (fun t => A t + B t) (a+b) I t := /-impl-/ by
  intro c hc hp
  simp only [mv_add]
  exact (h hc hp).add (g hc hp)

lemma const_smul (h : S.CovAt x u A a I t) (r : ℝ) :
    S.CovAt x u (fun t => r • A t) (r • a) I t := /-impl-/ by
  intro c hc hp
  simp only [mv_smul]
  exact (h hc hp).const_smul r

lemma comp {f : ℝ → ℝ} {r : ℝ} (h : S.CovAt x u A a I (f t))
    (hf : HasDerivWithinAt f r J t) (hm : MapsTo f J I) :
    S.CovAt (x ∘ f) (r • u) (A ∘ f) (r • a) J t := /-impl-/ by
  intro c hc hp
  rw [mv_smul, mv_smul]
  exact (h hc hp).comp hf hm

end CovAt

namespace Parallel

lemma mono (h : S.Parallel x v A I) (hJI : J ⊆ I) :
    S.Parallel x v A J := /-impl-/
  fun t ht => (h t (hJI ht)).mono hJI

lemma congr (h : S.Parallel x v A I)
    (hx : EqOn x y I) (hv : EqOn v w I) (ha : EqOn A B I) :
    S.Parallel y w B I := /-impl-/ by
  intro t ht
  rw [← hv ht]
  exact (h t ht).congr ht hx.eventuallyEq_nhdsWithin ha.eventuallyEq_nhdsWithin

lemma of_local (h : ∀ t ∈ I, ∃ J ∈ 𝓝[I] t, S.Parallel x v A J) :
    S.Parallel x v A I := /-impl-/ by
  intro t ht
  obtain ⟨_, hm, hj⟩ := h t ht
  exact (hj t (mem_of_mem_nhdsWithin ht hm)).mono_of_mem hm

lemma zero : S.Parallel x v (fun _ => 0) I := /-impl-/
  fun _ _ => CovAt.zero

lemma add (h : S.Parallel x v A I) (g : S.Parallel x v B I) :
    S.Parallel x v (fun t => A t + B t) I := /-impl-/ by
  intro t ht
  simpa using (h t ht).add (g t ht)

lemma const_smul (h : S.Parallel x v A I) (r : ℝ) :
    S.Parallel x v (fun t => r • A t) I := /-impl-/ by
  intro t ht
  simpa using (h t ht).const_smul r

lemma comp (h : S.Parallel x v A I) {f g : ℝ → ℝ} (hm : MapsTo f J I)
    (hf : ∀ t ∈ J, HasDerivWithinAt f (g t) J t) :
    S.Parallel (x ∘ f) (fun t => g t • v (f t)) (A ∘ f) J := /-impl-/ by
  intro t ht
  simpa using (h _ (hm ht)).comp (hf t ht) hm

end Parallel

namespace Geodesic

lemma maps (h : S.Geodesic x v I) : MapsTo x I S.pts := /-impl-/
  h.tangent.maps

lemma cont (h : S.Geodesic x v I) : ContinuousOn x I := /-impl-/
  h.tangent.cont

lemma mono (h : S.Geodesic x v I) (hJI : J ⊆ I) : S.Geodesic x v J := /-impl-/
  ⟨h.tangent.mono hJI, h.parallel.mono hJI⟩

lemma congr (h : S.Geodesic x v I)
    (hx : EqOn x y I) (hv : EqOn v w I) : S.Geodesic y w I := /-impl-/
  ⟨h.tangent.congr hx.symm hv.symm, h.parallel.congr hx hv hv⟩

lemma of_local (h : ∀ t ∈ I, ∃ J ∈ 𝓝[I] t, S.Geodesic x v J) :
    S.Geodesic x v I := /-impl-/ by
  constructor <;> intro t ht <;> obtain ⟨_, hm, hj⟩ := h t ht
  · exact (hj.tangent t (mem_of_mem_nhdsWithin ht hm)).mono_of_mem hm
  · exact (hj.parallel t (mem_of_mem_nhdsWithin ht hm)).mono_of_mem hm

lemma const {p : S} (hp : p ∈ S.pts) :
    S.Geodesic (fun _ => p) (fun _ => 0) I := /-impl-/
  ⟨fun _ _ => tangentAt_const hp, Parallel.zero⟩

lemma singleton (ht : x t ∈ S.pts) : S.Geodesic x v {t} := /-impl-/ by
  constructor <;> rintro _ rfl
  · exact ⟨by simpa, continuousWithinAt_singleton, fun _ _ _ => HasFDerivWithinAt.singleton⟩
  · exact fun _ _ _ => HasFDerivWithinAt.singleton

lemma comp (h : S.Geodesic x v I) {f : ℝ → ℝ} {a : ℝ} (hm : MapsTo f J I)
    (hf : ∀ t ∈ J, HasDerivWithinAt f a J t) :
    S.Geodesic (x ∘ f) (fun t => a • v (f t)) J := /-impl-/ by
  exact ⟨fun t ht => (h.tangent _ (hm ht)).comp (hf t ht)
    (eventually_nhdsWithin_of_forall fun _ h => hm h),
    (h.parallel.comp (g := fun _ => a) hm hf).const_smul a⟩

lemma translate (h : S.Geodesic x v I) (hm : MapsTo (s + ·) J I) :
    S.Geodesic (fun t => x (s+t)) (fun t => v (s+t)) J := /-impl-/ by
  simpa using! h.comp hm (fun _ _ => ((hasDerivAt_id' _).const_add s).hasDerivWithinAt)

end Geodesic

lemma Jacobi.mono (h : S.Jacobi x v A B I) (hJI : J ⊆ I) :
    S.Jacobi x v A B J := /-impl-/
  ⟨fun t ht => (h.first t (hJI ht)).mono hJI,
    fun t ht => (h.second t (hJI ht)).mono hJI⟩

lemma Jacobi.congr (h : S.Jacobi x v A B I) {A' B' : ℝ → X 4}
    (hx : EqOn x y I) (hv : EqOn v w I)
    (ha : EqOn A A' I) (hb : EqOn B B' I) :
    S.Jacobi y w A' B' I := /-impl-/ by
  constructor <;> intro t ht <;> rw [← hv ht]
  · rw [← hb ht]
    exact (h.first t ht).congr ht hx.eventuallyEq_nhdsWithin ha.eventuallyEq_nhdsWithin
  · rw [← hx ht, ← ha ht]
    exact (h.second t ht).congr ht hx.eventuallyEq_nhdsWithin hb.eventuallyEq_nhdsWithin

/-! ## Coordinate covariance -/

variable {c : Chart 4 S} {G : X 4 → Mat 4} {u a : X 4}

-- begin internal

private def Test (S : ST) (c : Chart 4 S) (G : X 4 → Mat 4)
    (x : ℝ → S) (u : X 4) (A : ℝ → X 4) (a : X 4) (I : Set ℝ) (t : ℝ) : Prop :=
  Coord.CovAt G (c.coord (x t)) ((c.jac (x t)).mv u)
    (fun t => (c.jac (x t)).mv (A t)) ((c.jac (x t)).mv a) I t

private lemma change_chart {T : ST} {b : Chart 4 T} {H : X 4 → Mat 4} {f : S → T}
    (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : S.MetricIsoAt T.toAtlas S.g T.g f (x t))
    (hc : S.IsChart 2 c) (hb : T.IsChart 2 b)
    (hg : c.RepMetric 1 S.g G) (hh : b.RepMetric 1 T.g H)
    (hx : S.TangentAt x u I t) (ht : t ∈ I)
    (hp : x t ∈ c.dom) (hq : f (x t) ∈ b.dom)
    {u' a' : X 4}
    (hu : (S.diff T.toAtlas f (x t)).mv u = u')
    (ha : (S.diff T.toAtlas f (x t)).mv a = a')
    (he : ∀ᶠ s in 𝓝[I] t, (S.diff T.toAtlas f (x s)).mv (A s) = B s) :
    Test S c G x u A a I t ↔ Test T b H (f ∘ x) u' B a' I t := by
  obtain ⟨F, hF⟩ := hf.map.exists_rep hS.good hT.good hc hb hp hq
  have point := hF.coord_map hc.toValid hp
  have le : (1 : ℕ∞) ≤ 2 := by decide
  have det := hf.det_chart hS.goodMetric hT.good hc hb hp hq (hF.of_le le)
  have m := hh.rep_coord hb.toValid hq
  have mh : MetricAt 1 H (F (c.coord (x t))) := point.symm ▸ m.metricAt
  have jac : ∀ᶠ s in 𝓝[I] t, ∀ v,
      (jac F (c.coord (x s))).mv ((c.jac (x s)).mv v) =
        (b.jac (f (x s))).mv ((S.diff T.toAtlas f (x s)).mv v) := by
    have j := (hf.map.of_le le).eventually_jac_chart hS.good hT.good hc hb hp hq (hF.of_le le)
    filter_upwards [hx.tendsto.eventually j, hx.tendsto (hc.dom_mem hp)] with q j hq v
    rw [j, mm_mv, inv_mv_mv (hc.det _ hq), mm_mv]
  have j := jac.self_of_nhdsWithin ht
  refine Iff.trans ?_ ((Coord.covAt_pull (q := fun t => c.coord (x t)) (t := t)
    (A := fun t => (c.jac (x t)).mv (A t)) (w := (c.jac (x t)).mv a)
    hF.reg det mh (hx.in_chart hS.good hc ht hp)).trans ?_)
  · -- G is interchangeable with the pulled back coordinates: metrics
    -- agree on a thick set so their first derivatives agree as well.
    have n := hg.rep_coord hc.toValid hp
    have mem := hc.maps hp
    have e := (hf.pull_rep hS.good hT.good hc hb hp hq (hF.of_le le) n m).symm
    have d := hc.thick.fderiv_eq mem n.metricAt.reg (pullMetric_reg hF.reg mh.reg) e
    unfold Test Coord.CovAt
    rw [conn_congr (e.self_of_nhdsWithin mem) d]
  · rw [point, j, j, hu, ha]
    have e : (fun s => (StableAttractors.jac F (c.coord (x s))).mv ((c.jac (x s)).mv (A s))) =ᶠ[𝓝[I] t]
        (fun s => (b.jac (f (x s))).mv (B s)) := by
      filter_upwards [jac, he] with s js es
      rw [js, es]
    exact ⟨fun h => h.congr ht e, fun h => Coord.CovAt.congr h ht e.symm⟩

-- end internal

/-- One chart representative suffices; independent of representative. -/
lemma covAt_chart (hS : S.Regular 1) (hc : S.IsChart 2 c)
    (hg : c.RepMetric 1 S.g G)
    (hx : S.TangentAt x u I t) (ht : t ∈ I) (hp : x t ∈ c.dom) :
    S.CovAt x u A a I t ↔ Coord.CovAt G (c.coord (x t)) ((c.jac (x t)).mv u)
      (fun t => (c.jac (x t)).mv (A t)) ((c.jac (x t)).mv a) I t := /-impl-/ by
  have m := hx.mem_pts ht
  have e (q : S) (hq : q ∈ S.pts) (v : X 4) : (S.diff S.toAtlas id q).mv v = v := by
    rw [diff_id hS.good hq, one_mv]
  have eq {b} (hb : b ∈ S.charts) (hq : x t ∈ b.dom) :
      Test S c G x u A a I t ↔ Test S b (b.repMetric 1 S.g) x u A a I t := by
    have hc' := hS.good.isChart hb
    exact change_chart hS hS (hS.isoEmb_id.isoAt m).metricIsoAt hc hc' hg (hS.repMetric hc')
      hx ht hp hq (e _ m _) (e _ m _) (hx.mem.mono fun _ h => e _ h _)
  constructor
  · intro h
    obtain ⟨_, hb, hq⟩ := hS.good.cover _ m
    exact (eq hb hq).mpr (h hb hq)
  · exact fun h _ hb hq => (eq hb hq).mp h

lemma parallel_chart (hS : S.Regular 1) (hc : S.IsChart 2 c)
    (hg : c.RepMetric 1 S.g G)
    (hx : S.Tangent x v I) (hm : MapsTo x I c.dom) :
    S.Parallel x v A I ↔ Coord.Parallel G (c.coord ∘ x)
      (fun t => (c.jac (x t)).mv (v t)) (fun t => (c.jac (x t)).mv (A t)) I := /-impl-/ by
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [covAt_chart hS hc hg (hx t ht) ht (hm ht), mv_zero]
  rfl

lemma geodesic_chart (hS : S.Regular 1) (hc : S.IsChart 2 c)
    (hg : c.RepMetric 1 S.g G) (hm : MapsTo x I c.dom) :
    S.Geodesic x v I ↔ Coord.Geodesic G (c.coord ∘ x)
      (fun t => (c.jac (x t)).mv (v t)) I := /-impl-/ by
  constructor
  · intro h
    exact ⟨fun t ht => (h.tangent t ht).in_chart hS.good hc ht (hm ht),
      (parallel_chart hS hc hg h.tangent hm).mp h.parallel⟩
  · intro h
    have dx : S.Tangent x v I := fun t ht => TangentAt.of_chart hc ht
      (eventually_nhdsWithin_of_forall fun _ h => hm h) (h.deriv t ht)
    exact ⟨dx, (parallel_chart hS hc hg dx hm).mpr h.parallel⟩

lemma geodesic_pt (hS : S.Regular 1) (hc : S.IsChart 2 c)
    (hg : c.RepMetric 1 S.g G) {z : ℝ → X 4} (hm : MapsTo z I c.box) :
    S.Geodesic (c.pt ∘ z) (fun t => (c.jac (c.pt (z t))).inv.mv (v t)) I ↔
      Coord.Geodesic G z v I := /-impl-/ by
  rw [Function.comp_def, geodesic_chart hS hc hg (fun _ ht => hc.inv_maps (hm ht))]
  constructor
  · exact fun h => h.congr (fun _ ht => hc.right (hm ht))
      (fun _ ht => mv_inv_mv (hc.det _ (hc.inv_maps (hm ht))) _)
  · exact fun h => h.congr (fun _ ht => (hc.right (hm ht)).symm)
      (fun _ ht => (mv_inv_mv (hc.det _ (hc.inv_maps (hm ht))) _).symm)

lemma CovAt.bil (h : S.CovAt x u A a I t) {b : X 4} (g : S.CovAt x u B b I t)
    (hS : S.Regular 1) (hx : S.TangentAt x u I t) (ht : t ∈ I) :
    HasDerivWithinAt (fun t => (S.g (x t)).bil (A t) (B t))
      ((S.g (x t)).bil a (B t) + (S.g (x t)).bil (A t) b) I t := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hS.good.exists_chart (hx.mem_pts ht)
  have hg := hS.repMetric hc
  have d := (covAt_chart hS hc hg hx ht hp).mp h
  have e := (covAt_chart hS hc hg hx ht hp).mp g
  have eq q (hq : q ∈ c.dom) (v w) :
      (c.repMetric 1 S.g (c.coord q)).bil ((c.jac q).mv v) ((c.jac q).mv w) = (S.g q).bil v w := by
    rw [hg.eq (hc.maps hq), hc.bil_metric hq]
  rw [← eq _ hp a, ← eq _ hp _ b]
  have j := d.bil (q := fun s => c.coord (x s)) e (hg.metricAt (hc.maps hp))
    (hx.in_chart hS.good hc ht hp)
  refine j.congr_of_eventuallyEq ?_ (eq _ hp _ _).symm
  filter_upwards [hx.tendsto (hc.dom_mem hp)] with s hs
  exact (eq _ hs _ _).symm

lemma Parallel.cont (h : S.Parallel x v A I)
    (hS : S.Regular 1) (hx : S.Tangent x v I) :
    ContinuousOn (fun t => (⟨x t, A t⟩ : S.tan)) I := /-impl-/ by
  intro t ht
  obtain ⟨c, hc, hp⟩ := hS.good.exists_chart (hx.maps ht)
  have d := (covAt_chart hS hc (hS.repMetric hc) (hx t ht) ht hp).mp (h t ht)
  refine (tendsto_tan_iff hS.good hc ?_).mpr ⟨(hx t ht).tendsto, d.continuousWithinAt⟩
  exact hp

lemma Geodesic.cont_lift (h : S.Geodesic x v I) (hS : S.Regular 1) :
    ContinuousOn (fun t => (⟨x t, v t⟩ : S.tan)) I := /-impl-/
  h.parallel.cont hS h.tangent

lemma covAt_map {T : ST} {f : S → T} (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : S.MapAt T.toAtlas 2 f (x t))
    (hg : S.pull T.toAtlas f T.g =ᶠ[𝓝[S.pts] (x t)] S.g)
    (hx : S.TangentAt x u I t) (ht : t ∈ I) :
    T.CovAt (f ∘ x) ((S.diff T.toAtlas f (x t)).mv u) (S.pushAlong T f x A)
      ((S.diff T.toAtlas f (x t)).mv a) I t ↔ S.CovAt x u A a I t := /-impl-/ by
  have h1 := hf.of_le (by decide : (1 : ℕ∞) ≤ 2)
  have dx := h1.comp_tangent hx hS.good hT.good ht
  obtain ⟨_, hc, hp⟩ := hS.good.exists_chart (hx.mem_pts ht)
  obtain ⟨_, hb, hq⟩ := hT.good.exists_chart (dx.mem_pts ht)
  rw [covAt_chart hS hc (hS.repMetric hc) hx ht hp,
    covAt_chart hT hb (hT.repMetric hb) dx ht hq]
  exact (change_chart hS hT ⟨hf, hg⟩ hc hb (hS.repMetric hc) (hT.repMetric hb)
    hx ht hp hq rfl rfl (Eventually.of_forall fun _ => rfl)).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
