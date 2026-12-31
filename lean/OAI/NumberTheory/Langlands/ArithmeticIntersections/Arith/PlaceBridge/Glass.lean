module
public import OAI.NumberTheory.Langlands.LMS.Embedding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Glass.GlassRel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.BTSubspaces
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
The metric comparison is also closed under interpolation. On the target side
we can always approximate by the target core: its closure, being a complete
BT-subspace, has geodesics. On the source side use CAT(0) and distance
convergence against the two endpoints to see any sufficiently good target
approximation has to be good in source too.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open _root_.Filter
open scoped Ac Topology
noncomputable section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}

namespace Glass

open Langlands

private theorem close_interp [BT.AptAPI.{0}]
    {X : Type} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
    [CAT0 X] [CompleteSpace X]
    {s : Set X} (sh : ∀ x ∈ s, ∀ u, shift x u ∈ s)
    (su : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s)
    (si : ∀ x ∈ s, ∀ y ∈ s, x ⊓ y ∈ s)
    {x y : X} (hx : x ∈ closure s) (hy : y ∈ closure s) (t) :
    interp x y t ∈ closure s := by
  have := BTMetric.topologicalLattice X
  let S : BT.Subspace X := {
    has := (· ∈ closure s)
    sup a b := map_mem_closure₂ continuous_sup a b su
    inf a b := map_mem_closure₂ continuous_inf a b si
    shifted a u := map_mem_closure (f := fun x => shift x u)
      (BTMetric.continuous_shift.comp (continuous_id.prodMk continuous_const)) a (fun _ h => sh _ h u) }
  have : CompleteSpace S.Pt :=
    (isClosed_closure (s := s)).completeSpace_coe
  change S.has x at hx
  change S.has y at hy
  change S.has (interp x y t)
  clear_value S
  have := BTMetric.rankCC S.Pt
  have := BT.cat S.Pt
  let x' : S.Pt := ⟨x, hx⟩
  let y' : S.Pt := ⟨y, hy⟩
  have isom : Isometry (fun z : S.Pt => z.val) := fun _ _ => rfl
  change S.has (interp x'.val y'.val t)
  rw [← isom.interp]
  exact (interp x' y' t).property

private def valAt {X : Type} [MetricSpace X] (s : ℝ) (x y z : X) : ℝ :=
  (1-s) * dist x z ^ 2 + s * dist y z ^ 2 - s * (1-s) * dist x y ^ 2

private theorem good {X : Type} [MetricSpace X] [CAT0 X] {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (x y : X) {ε : ℝ} (he : 0 < ε) :
    {z | dist (interp x y s) z < ε ∧ valAt s x y z < ε ^ 2} ∈ 𝓝 (interp x y s) := by
  have hv : valAt s x y (interp x y s) = 0 := by
    rw [valAt, dist_comm x, dist_interp_left _ _ hs hs', dist_comm y, dist_interp_right _ _ hs hs']
    ring
  have hc : Continuous (valAt s x y) := by unfold valAt; fun_prop
  exact inter_mem
    ((continuous_const.dist continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa)))
    (hc.continuousAt.eventually (gt_mem_nhds (by rw [hv]; positivity)))

universe u
variable {J : Type u}
variable {br : PlaceBridge p v w} {l : Filter J} {f : J → I}
  {P : ∀ j, LMS (R (f j)).B} {Q : LMS S.B}
  {A C : ∀ i, Row (R i).B} {B D : Row S.B}
  {q : Bridge p (fun i => (A i).bdl) B.bdl} {r : Bridge p (fun i => (C i).bdl) D.bdl}
  {x x' : ∀ j, P j (A (f j))} {y y' : Q B}
  {z : ∀ j, P j (C (f j))} {t : Q D}
variable {g : Glass br l f P Q}

private theorem projected (h : g.Rel A B q x y) :
    y ∈ closure {y | ∃ x, g.Core A B q x y} := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨_,_,h,hy,_⟩ := h ε he
  exact ⟨_,⟨_,h⟩,hy⟩

variable [l.NeBot] [GoodModelAPI] [BT.AptAPI.{0}]

private theorem interp_closed (h : g.Rel A B q x y) (k : g.Rel A B q x' y')
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    g.Rel A B q (fun j => interp (x j) (x' j) s) (interp y y' s) := by
  have hu : interp y y' s ∈ closure {y | ∃ x, g.Core A B q x y} := by
    refine close_interp ?_ ?_ ?_ (projected h) (projected k) s
    · rintro _ ⟨_, h⟩ t; exact ⟨_, h.shift t⟩
    · rintro _ ⟨_, h⟩ _ ⟨_, k⟩; exact ⟨_, h.sup k⟩
    · rintro _ ⟨_, h⟩ _ ⟨_, k⟩; exact ⟨_, h.inf k⟩
  intro ε he
  obtain ⟨b,⟨hb,hb'⟩,a,ha⟩ := mem_closure_iff_nhds.mp hu _ (good hs hs' y y' he)
  have hv : Tendsto (fun j => valAt s (x j) (x' j) (a j)) l (𝓝 (valAt s y y' b)) :=
    (((h.tendsto_dist ha.rel).pow 2).const_mul _ |>.add
      (((k.tendsto_dist ha.rel).pow 2).const_mul _)).sub
      (((h.tendsto_dist k).pow 2).const_mul _)
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [hv.eventually (gt_mem_nhds hb')] with j hj
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((dist_interp_sq_le _ _ _ hs hs').trans_lt hj)

theorem Rel.interp (h : g.Rel A B q x y) (k : g.Rel A B q x' y') (s) :
    g.Rel A B q (fun j => interp (x j) (x' j) s) (interp y y' s) := by
  simpa only [interp_clamp] using interp_closed h k (le_max_left 0 (min s 1))
    (max_le zero_le_one (min_le_right ..))

end Glass

variable [LMS.CompletionTheory.{0}]

/-- The integrated comparison. -/
def glass (br : PlaceBridge p v w) :
    br.Glass U.f id (fun i => (v i).system) w.system where
  src i := (v i).rawEmb.toHom
  tgt := w.rawEmb.toHom
  rank {A B} q {x y} h := by
    change Tendsto (fun i => Ranked.rk (x i).pt) U.f (𝓝 (Ranked.rk y.pt))
    simp only [Place.Lat.rank_pt]
    exact h.latPair.tendsto_rk.div q.tendsto_rank B.dim_ne_zero

theorem BoundPair.glass_rel {br : PlaceBridge p v w}
    {A : ∀ i, Row (R i).B} {B : Row S.B} {q : Bridge p (fun i => (A i).bdl) B.bdl}
    {x y} (h : br.BoundPair q x y) :
    br.glass.Rel A B q (fun i => (x i).pt) y.pt :=
  Glass.Core.rel ⟨x,y,h,rfl,rfl⟩

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
