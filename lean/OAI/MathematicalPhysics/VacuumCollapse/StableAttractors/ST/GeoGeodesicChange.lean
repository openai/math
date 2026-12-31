module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.ThickSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyST

-- internal

/-!
# Change of spacetime

Jacobi criterion in a chart. Results on `Geodesic`, `Parallel`, `Jacobi`
for coordinate spacetimes, maps preserving metric, isometries, restriction
to thick subsets. Also geodesics and homotheties.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

open scoped TensRing

open Set Filter Topology

variable {S : ST} {x : ℝ → S} {v A B : ℝ → X 4} {I : Set ℝ}
  {c : Chart 4 S} {G : X 4 → Mat 4}

/-! ## Jacobi fields in charts -/

-- begin internal

open Mat Atlas

private def slot (R : Arr4 4) (v w : X 4) : Mat 4 := fun i j => (R i j).bil v w

private lemma raise {D : Mat 4} (h : D.det ≠ 0) (g : Mat 4)
    (R : Arr4 4) (v w : X 4) :
    D.mm ((g.pull D).inv.mm (slot (R.pull D) v w)) =
      (g.inv.mm (slot R (D.mv v) (D.mv w))).mm D := by
  have e : slot (R.pull D) v w = (slot R (D.mv v) (D.mv w)).pull D := by
    funext i j
    simp only [slot, Arr4.pull, Arr4.eval, Mat.pull, mm_apply, mv_apply, bil, tp, col]
    tens_ring
  unfold Mat.pull at e
  rw [e]
  apply ext_mv
  intro x
  rw [mm_mv, mm_mv, mm_mv, mm_mv, mv_inv_pull_mv _ h, mm_mv, mm_mv]

-- end internal

lemma curvOp_chart (hS : S.Regular 2) (hc : S.IsChart 3 c)
    (hg : c.RepMetric 2 S.g G) {p : S} (hp : p ∈ c.dom) (u v : X 4) :
    (c.jac p).mm (S.curvOp p u v) =
      (StableAttractors.curvOp G (c.coord p) ((c.jac p).mv u) ((c.jac p).mv v)).mm (c.jac p) := /-impl-/ by
  have h := hg.rep_coord hc.toValid hp
  unfold ST.curvOp
  rw [hS.riem_chart (hc.of_le (by decide)) hp h, ← h.pull hc.toValid hp]
  refine (raise (hc.det _ hp) _ _ u v).trans ?_
  unfold slot
  rw [← curvOp_riem, ← mm_assoc, inv_mm_self h.metricAt.det, one_mm]

lemma jacobi_chart (hS : S.Regular 2) (hc : S.IsChart 3 c)
    (hg : c.RepMetric 2 S.g G)
    (hx : S.Tangent x v I) (hm : MapsTo x I c.dom) :
    S.Jacobi x v A B I ↔ Coord.Jacobi G (c.coord ∘ x)
      (fun t => (c.jac (x t)).mv (v t))
      (fun t => (c.jac (x t)).mv (A t)) (fun t => (c.jac (x t)).mv (B t)) I := /-impl-/ by
  have le : (1 : ℕ∞) ≤ 2 := by decide
  have eq {A a} (t) (ht : t ∈ I) := covAt_chart (A := A) (a := a) (hS.of_le le)
    (hc.of_le (by decide)) (hg.of_le le) (hx t ht) ht (hm ht)
  constructor
  · intro h
    refine ⟨fun t ht => (eq t ht).mp (h.first t ht), fun t ht => ?_⟩
    have e := (eq t ht).mp (h.second t ht)
    rw [← mm_mv, curvOp_chart hS hc hg (hm ht), mm_mv] at e
    exact e
  · intro h
    refine ⟨fun t ht => (eq t ht).mpr (h.first t ht), fun t ht => ?_⟩
    rw [eq t ht, ← mm_mv, curvOp_chart hS hc hg (hm ht), mm_mv]
    exact h.second t ht

/-! ## Coordinate spacetimes -/

section

variable {U : Set (X 4)} {τ : X 4 → X 4} {z : ℝ → X 4}

lemma geodesic_coord (h : (coord U G τ).Regular 1)
    (hg : ∀ x ∈ U, MetricAt 1 G x)
    (hm : MapsTo z I U) :
    (coord U G τ).Geodesic z v I ↔ Coord.Geodesic G z v I := /-impl-/ by
  simpa [Chart.euclid] using geodesic_chart (x := z) (v := v) h (h.good.isChart (by rfl))
    (Chart.repMetric_euclid hg) hm

lemma parallel_coord (h : (coord U G τ).Regular 1)
    (hg : ∀ x ∈ U, MetricAt 1 G x)
    (hx : (coord U G τ).Tangent z v I) :
    (coord U G τ).Parallel z v A I ↔ Coord.Parallel G z v A I := /-impl-/ by
  simpa [Chart.euclid] using parallel_chart (A := A) h (h.good.isChart (by rfl))
    (Chart.repMetric_euclid hg) hx hx.maps

lemma jacobi_coord (h : (coord U G τ).Regular 2)
    (hg : ∀ x ∈ U, MetricAt 2 G x)
    (hx : (coord U G τ).Tangent z v I) :
    (coord U G τ).Jacobi z v A B I ↔ Coord.Jacobi G z v A B I := /-impl-/ by
  simpa [Chart.euclid] using jacobi_chart (A := A) (B := B) h (h.good.isChart (by rfl))
    (Chart.repMetric_euclid hg) hx hx.maps

end

/-! ## Isometries -/

variable {T : ST} {f : S → T}

lemma curvOp_map {p : S} (hS : S.Regular 2) (hT : T.Regular 2)
    (hf : S.MapAt T.toAtlas 2 f p)
    (hg : S.pull T.toAtlas f T.g =ᶠ[𝓝[S.pts] p] S.g)
    (hp : p ∈ S.pts) (u v : X 4) :
    let D := S.diff T.toAtlas f p
    D.mm (S.curvOp p u v) = (T.curvOp (f p) (D.mv u) (D.mv v)).mm D := /-impl-/ by
  have h : S.MetricIsoAt T.toAtlas S.g T.g f p := ⟨hf, hg⟩
  unfold ST.curvOp
  rw [riem_map h hS hT hp, ← h.eq hp]
  exact raise (h.det hS.goodMetric hp) _ _ u v

lemma parallel_map (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : ∀ t ∈ I, S.MapAt T.toAtlas 2 f (x t))
    (hg : ∀ t ∈ I, S.pull T.toAtlas f T.g =ᶠ[𝓝[S.pts] (x t)] S.g)
    (hx : S.Tangent x v I) :
    T.Parallel (f ∘ x) (S.pushAlong T f x v) (S.pushAlong T f x A) I ↔
      S.Parallel x v A I := /-impl-/ by
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [← covAt_map hS hT (hf t ht) (hg t ht) (hx t ht) ht, mv_zero]
  rfl

lemma geodesic_map (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : ∀ t ∈ I, S.MapAt T.toAtlas 2 f (x t))
    (hg : ∀ t ∈ I, S.pull T.toAtlas f T.g =ᶠ[𝓝[S.pts] (x t)] S.g)
    (hm : MapsTo x I S.pts) (hx : ContinuousOn x I) :
    T.Geodesic (f ∘ x) (S.pushAlong T f x v) I ↔ S.Geodesic x v I := /-impl-/ by
  have d : S.Tangent x v I ↔ T.Tangent (f ∘ x) (S.pushAlong T f x v) I := by
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    have m : S.MetricIsoAt T.toAtlas S.g T.g f (x t) := ⟨hf t ht, hg t ht⟩
    exact (m.map.of_le (by decide)).tangentAt_iff hS.good hT.good ht
      (mv_injective (m.det hS.goodMetric (hm ht))) ((hx t ht).tendsto_nhdsWithin hm)
  exact ⟨fun h => ⟨d.mpr h.tangent, (parallel_map hS hT hf hg (d.mpr h.tangent)).mp h.parallel⟩,
    fun h => ⟨d.mp h.tangent, (parallel_map hS hT hf hg h.tangent).mpr h.parallel⟩⟩

lemma jacobi_map (hS : S.Regular 2) (hT : T.Regular 2)
    (hf : ∀ t ∈ I, S.MapAt T.toAtlas 2 f (x t))
    (hg : ∀ t ∈ I, S.pull T.toAtlas f T.g =ᶠ[𝓝[S.pts] (x t)] S.g)
    (hx : S.Tangent x v I) :
    T.Jacobi (f ∘ x) (S.pushAlong T f x v)
      (S.pushAlong T f x A) (S.pushAlong T f x B) I ↔
      S.Jacobi x v A B I := /-impl-/ by
  have le : (1 : ℕ∞) ≤ 2 := by decide
  have eq {A a} (t) (ht : t ∈ I) := (covAt_map (A := A) (a := a) (hS.of_le le) (hT.of_le le)
    (hf t ht) (hg t ht) (hx t ht) ht).symm
  have curv (t) (ht : t ∈ I) := curvOp_map hS hT (hf t ht) (hg t ht) (hx.maps ht)
  constructor
  · intro h
    refine ⟨fun t ht => (eq t ht).mpr (h.first t ht), fun t ht => ?_⟩
    rw [eq t ht, ← mm_mv, curv t ht, mm_mv]
    exact h.second t ht
  · intro h
    refine ⟨fun t ht => (eq t ht).mp (h.first t ht), fun t ht => ?_⟩
    have e := (eq t ht).mp (h.second t ht)
    rw [← mm_mv, curv t ht, mm_mv] at e
    exact e

lemma geodesic_isoAt (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : ∀ t ∈ I, S.IsoAt T f (x t))
    (hm : MapsTo x I S.pts) (hx : ContinuousOn x I) :
    T.Geodesic (f ∘ x) (S.pushAlong T f x v) I ↔ S.Geodesic x v I := /-impl-/
  geodesic_map hS hT (fun t ht => (hf t ht).map) (fun t ht => (hf t ht).metric) hm hx

lemma parallel_isoAt (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : ∀ t ∈ I, S.IsoAt T f (x t))
    (hx : S.Tangent x v I) :
    T.Parallel (f ∘ x) (S.pushAlong T f x v) (S.pushAlong T f x A) I ↔
      S.Parallel x v A I := /-impl-/
  parallel_map hS hT (fun t ht => (hf t ht).map) (fun t ht => (hf t ht).metric) hx

lemma jacobi_isoAt (hS : S.Regular 2) (hT : T.Regular 2)
    (hf : ∀ t ∈ I, S.IsoAt T f (x t))
    (hx : S.Tangent x v I) :
    T.Jacobi (f ∘ x) (S.pushAlong T f x v)
      (S.pushAlong T f x A) (S.pushAlong T f x B) I ↔
      S.Jacobi x v A B I := /-impl-/
  jacobi_map hS hT (fun t ht => (hf t ht).map) (fun t ht => (hf t ht).metric) hx

lemma Geodesic.map (h : S.Geodesic x v I) (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : S.Map T.toAtlas 2 f) (hg : S.PreservesMetric T f) :
    T.Geodesic (f ∘ x) (S.pushAlong T f x v) I := /-impl-/
  (geodesic_map hS hT (fun _ ht => hf.mapAt (h.maps ht))
    (fun _ _ => hg.eventuallyEq_nhdsWithin) h.maps h.cont).mpr h

lemma Geodesic.isoAt (h : S.Geodesic x v I) (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : ∀ t ∈ I, S.IsoAt T f (x t)) :
    T.Geodesic (f ∘ x) (S.pushAlong T f x v) I := /-impl-/
  (geodesic_isoAt hS hT hf h.maps h.cont).mpr h

lemma Geodesic.iso (h : S.Geodesic x v I) (hS : S.Regular 1) (hT : T.Regular 1)
    (hf : S.Iso T f) :
    T.Geodesic (f ∘ x) (S.pushAlong T f x v) I := /-impl-/
  h.isoAt hS hT (fun _ ht => hf.isoAt (h.maps ht))

namespace IsoEmb

lemma geodesic_iff (hf : S.IsoEmb T f) (hS : S.Regular 1) (hT : T.Regular 1)
    (hm : MapsTo x I S.pts) :
    T.Geodesic (f ∘ x) (S.pushAlong T f x v) I ↔ S.Geodesic x v I := /-impl-/ by
  constructor
  · intro h
    have c : ContinuousOn x I := fun t ht => hf.emb.tendsto_inv _ (hm ht) _
      (eventually_nhdsWithin_of_forall fun _ hs => hm hs)
      (tendsto_map'_iff.mpr (h.cont t ht))
    exact (geodesic_isoAt hS hT (fun _ ht => hf.isoAt (hm ht)) hm c).mp h
  · exact fun h => h.iso hS hT hf.iso

lemma parallel_iff (hf : S.IsoEmb T f) (hS : S.Regular 1) (hT : T.Regular 1)
    (hx : S.Tangent x v I) :
    T.Parallel (f ∘ x) (S.pushAlong T f x v) (S.pushAlong T f x A) I ↔
      S.Parallel x v A I := /-impl-/
  parallel_isoAt hS hT (fun _ ht => hf.isoAt (hx.maps ht)) hx

lemma jacobi_iff (hf : S.IsoEmb T f) (hS : S.Regular 2) (hT : T.Regular 2)
    (hx : S.Tangent x v I) :
    T.Jacobi (f ∘ x) (S.pushAlong T f x v)
      (S.pushAlong T f x A) (S.pushAlong T f x B) I ↔
      S.Jacobi x v A B I := /-impl-/
  jacobi_isoAt hS hT (fun _ ht => hf.isoAt (hx.maps ht)) hx

lemma lift_geodesic (hf : S.IsoEmb T f) (hS : S.Regular 1) (hT : T.Regular 1)
    (hm : MapsTo x I S.pts) (hg : T.Geodesic (f ∘ x) v I) :
    S.Geodesic x (fun t => (S.diff T.toAtlas f (x t)).inv.mv (v t)) I := /-impl-/ by
  refine (hf.geodesic_iff hS hT hm).mp (hg.congr (fun _ _ => rfl) ?_)
  intro t ht
  exact (mv_inv_mv ((hf.isoAt (hm ht)).det hS (hm ht)) _).symm

end IsoEmb

/-! ## Restriction -/

variable {U : Set S}

-- begin internal

private lemma sub_eq {k : ℕ∞} (hS : S.Regular k) (hU : S.ThickSub U)
    (hm : MapsTo x I (S.sub U).pts) (v : ℝ → X 4) :
    EqOn ((S.sub U).pushAlong S id x v) v I := by
  intro t ht
  exact (congrArg (fun M => M.mv (v t)) (diff_incl hS.good hU (hm ht))).trans (one_mv _)

-- end internal

lemma geodesic_sub (hS : S.Regular 1) (hU : S.ThickSub U) :
    (S.sub U).Geodesic x v I ↔ S.Geodesic x v I ∧ MapsTo x I U := /-impl-/ by
  have iff := fun (hm : MapsTo x I (S.sub U).pts) =>
    (hS.isoEmb_incl hU).geodesic_iff (v := v) (hS.sub hU) hS hm
  constructor
  · intro h
    exact ⟨((iff h.maps).mpr h).congr (fun _ _ => rfl) (sub_eq hS hU h.maps v),
      fun _ ht => (h.maps ht).2⟩
  · rintro ⟨h, m⟩
    have hm : MapsTo x I (S.sub U).pts := fun _ ht => ⟨h.maps ht, m ht⟩
    exact (iff hm).mp (h.congr (fun _ _ => rfl) (sub_eq hS hU hm v).symm)

lemma parallel_sub (hS : S.Regular 1) (hU : S.ThickSub U)
    (hx : S.Tangent x v I) (hm : MapsTo x I U) :
    (S.sub U).Parallel x v A I ↔ S.Parallel x v A I := /-impl-/ by
  have e := sub_eq hS hU (hx.sub hm).maps
  rw [← (hS.isoEmb_incl hU).parallel_iff (hS.sub hU) hS (hx.sub hm)]
  exact ⟨fun h => h.congr (fun _ _ => rfl) (e v) (e A),
    fun h => h.congr (fun _ _ => rfl) (e v).symm (e A).symm⟩

lemma jacobi_sub (hS : S.Regular 2) (hU : S.ThickSub U)
    (hx : S.Tangent x v I) (hm : MapsTo x I U) :
    (S.sub U).Jacobi x v A B I ↔ S.Jacobi x v A B I := /-impl-/ by
  have e := sub_eq hS hU (hx.sub hm).maps
  have hf := (hS.of_le (by decide : (1 : ℕ∞) ≤ 2)).isoEmb_incl hU
  rw [← hf.jacobi_iff (hS.sub hU) hS (hx.sub hm)]
  exact ⟨fun h => h.congr (fun _ _ => rfl) (e v) (e A) (e B),
    fun h => h.congr (fun _ _ => rfl) (e v).symm (e A).symm (e B).symm⟩

/-! ## Reversal (time orientation) and scaling -/

lemma geodesic_rev : S.rev.Geodesic x v I ↔ S.Geodesic x v I := /-impl-/
  ⟨fun h => ⟨h.tangent, h.parallel⟩, fun h => ⟨h.tangent, h.parallel⟩⟩

lemma geodesic_scale {r : ℝ} (hS : S.Regular 1) (hr : 0 < r) :
    (S.scale r).Geodesic x v I ↔ S.Geodesic x v I := /-impl-/ by
  have e (h : S.Tangent x v I) : (S.scale r).Parallel x v v I ↔ S.Parallel x v v I := by
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    obtain ⟨c, hc, hp⟩ := hS.good.exists_chart (h.maps ht)
    have hg := hS.repMetric hc
    rw [covAt_chart (hS.scale hr) hc (hg.scale hr) (h t ht) ht hp,
      covAt_chart hS hc hg (h t ht) ht hp]
    unfold Coord.CovAt conn
    rw [christ_smul (by positivity)]
  exact ⟨fun h => ⟨h.tangent, (e h.tangent).mp h.parallel⟩,
    fun h => ⟨h.tangent, (e h.tangent).mpr h.parallel⟩⟩

lemma Geodesic.homothety (h : S.Geodesic x v I) (hS : S.Regular 1) (hT : T.Regular 1)
    {r : ℝ} (hf : S.Homothety T r f) :
    T.Geodesic (f ∘ x) (S.pushAlong T f x v) I := /-impl-/
  ((geodesic_scale hS hf.pos).mpr h).iso (hS.scale hf.pos) hT hf.emb.iso

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
