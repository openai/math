import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.SeamCharts

/-!
Seam charts and a finite cover produce local families of cuts with controlled exterior and boundary
behavior.
-/

/-! Straightening a piecewise smooth family of framed wires. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision

variable {P : Topology.Prism} {p : P}

/-- Locally `RegularFrameAt` on pieces. -/
def LocalPlot (A : OpenManifold 3) (w : P → Frame A) (p : P) (x : A.X) :=
  ∀ᶠ t in Topology.AffinePlot.cover P.s, p.val ∈ t.v →
    ∃ u, RegularFamilyAt (vec P.E) A t.v u (p.val, x) ∧
      ∀ q : P, q.val ∈ t.v → u q.val = w q

namespace LocalPlot

variable {M : Manifold.Collars.CollaredPiece 2}

lemma from_act {s : P → WeightedTangle.Boundary M} {a : ∀ q, DecoratedTangle (s q)}
    (h : DecoratedTanglePlot a) (x) :
    LocalPlot (Inner M) (fun q => frame (a q)) p x := by
  filter_upwards [h] with t ht hp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  refine ⟨_, ((ht ρ e).compatible (p.val, x) hp).regularFrame, ?_⟩
  intro q i
  exact congrArg (fun q => frame (a q)) (fixPiece t e q i)

variable {A B : OpenManifold 3}

lemma pull {w : P → Frame A} {g y}
    (h : LocalPlot A w p (g y)) (j : LocalDiffeoAt B A g y) :
    LocalPlot B (fun q => pullFrame B g (w q)) p y := by
  filter_upwards [h] with t ht hp
  obtain ⟨u, n, k⟩ := ht hp
  have f : FiberwiseDiffeoAt (vec P.E) B A (fun z => g z.2) t.v (p.val, y) :=
    ⟨hp, (j.smoothAt.comp smoothAt_snd).smoothGermWithin, j⟩
  exact ⟨_, f.pull n, fun q i => congrArg (pullFrame B g) (k q i)⟩

lemma near_nice {w x} (h : LocalPlot A w p x) :
    ∀ᶠ z in 𝓝 (p, x), RegularFrameAt A (w z.1) z.2 := by
  apply eventually_prod_of_pieces
  filter_upwards [h] with t ht hp
  obtain ⟨u, n, k⟩ := ht hp
  filter_upwards [(PlotAt.pv (A := A)).eventually n.near] with z g hz
  rw [← k z.1 hz]
  exact g.slice hz

structure TransverseCoordinate (A : OpenManifold 3) (x : A.X) (w : Frame A) where
  ψ : A.X → ℝ
  smoothGerm : SmoothAt A LineM ψ x
  center : ψ x = 0
  iso : Injective ((w x).prod (derivAt A LineM ψ x))

lemma transverseCoordinate {x : A.X} {w : Frame A} (h : Surjective (w x)) :
    Nonempty (TransverseCoordinate A x w) := by
  let F := (w x).toLinearMap
  have d := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, A.atlas.dim] at d
  have ep := (Manifold.Collars.euclidean 2).atlas.dim
  change Module.finrank ℝ Plane + _ = _ at d
  let e : LinearMap.ker F ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [show Module.finrank ℝ Plane = 2 from ep] at d
      rw [Module.finrank_self]; omega)
  obtain ⟨L, hL⟩ := e.toLinearMap.exists_extend
  obtain ⟨ψ, s, c, j⟩ := realize_d (E := ℝ) x (Module.finrank_self ℝ) 0 L.toContinuousLinearMap
  refine ⟨⟨ψ, s, c, ?_⟩⟩
  erw [j]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let u : LinearMap.ker F := ⟨v, show F v = 0 from congrArg Prod.fst hv⟩
  have z : e u = 0 := (DFunLike.congr_fun hL u).symm.trans (congrArg Prod.snd hv)
  exact congrArg Subtype.val ((map_eq_zero_iff _ e.injective).mp z)

lemma TransverseCoordinate.localDiffeoAt {x : A.X} {w : Frame A} (n : TransverseCoordinate A x w)

    {f} (j : SmoothAt A ArcSubdivision.disk f x) (k : derivAt A ArcSubdivision.disk f x = w x) :
    LocalDiffeoAt A PortSpace (fun y => (f y, n.ψ y)) x := by
  apply (j.pair n.smoothGerm).localDiffeoAt_inj _ rfl
  rw [j.d_pair n.smoothGerm, k]
  exact n.iso

private abbrev E := Skein.Euclidean 3

private abbrev D := (Manifold.Collars.euclidean 3).toOpenManifold

private def Points (ψ : E → ℝ) (w : Frame D) (y : E) :=
  {z | z ∈ TangleCategory.support w ∧ ψ z = ψ y}

/-- If there is a strict closest point, take that point. -/
private def pin (s : Set E) (y : E) : E :=
  Classical.epsilon fun z => z ∈ s ∧ ∀ a ∈ s, dist a y ≤ dist z y → a = z

private lemma pin_eq {s : Set E} {y z} (h : z ∈ s)
    (k : ∀ a ∈ s, dist a y ≤ dist z y → a = z) : pin s y = z := by
  obtain ⟨j, u⟩ : pin s y ∈ s ∧ _ := Classical.epsilon_spec (p := fun b => b ∈ s ∧
      ∀ a ∈ s, dist a y ≤ dist b y → a = b) ⟨z, h, k⟩
  rcases le_total (dist (pin s y) y) (dist z y) with d|d
  · exact k _ j d
  exact (u z h d).symm

private def retract (ψ : E → ℝ) (w : Frame D) (y : E) :=
  pin (Points ψ w y) y

private lemma retract_eq (ψ : E → ℝ) {w : Frame D} {y : E} (h : y ∈ TangleCategory.support w) :
    retract ψ w y = y :=
  pin_eq (s := Points ψ w y) ⟨h, rfl⟩ fun _ _ e =>
    dist_le_zero.mp ((dist_self y) ▸ e)

section

variable {m : ℕ} {T : OpenManifold m} {s : Set T.X} {t : T.X}
  {w : T.X → Frame D} {x : E}

private theorem follow_piece (n : TransverseCoordinate D x (w t))
    (h : RegularFamilyAt T D s w (t, x)) (ht : t ∈ s) (hx : x ∈ TangleCategory.support (w t)) :
    ∃ r : T.X × E → E, SmoothAt (T.prod D) D r (t, x) ∧
    ∃ a, SmoothAt (T.prod D) (vec (E →L[ℝ] Plane)) a (t, x) ∧
    ∀ᶠ z in 𝓝 (t, x), z.1 ∈ s →
      r z = retract n.ψ (w z.1) z.2 ∧
      r z ∈ Points n.ψ (w z.1) z.2 ∧ a z = w z.1 (r z) := by
  obtain ⟨f, j⟩ := h
  let F z := (f z, n.ψ z.2)
  have g : FiberwiseDiffeoAt T D PortSpace F univ (t, x) :=
    ⟨mem_univ _, (j.1.pair (n.smoothGerm.comp smoothAt_snd)).smoothGermWithin,
      n.localDiffeoAt j.1.slice (j.jet ht hx).2⟩
  obtain ⟨G, k, l, i⟩ := g.inverse

  simp only [fiberNhds, preimage_univ, nhdsWithin_univ] at l i
  let proj (z : T.X × E) := (z.1, (0 : Plane), n.ψ z.2)
  have u : SmoothAt (T.prod D) (T.prod PortSpace) proj (t, x) :=
    smoothAt_fst.pair ((smoothAt_const _).pair (n.smoothGerm.comp smoothAt_snd))
  have e : proj (t, x) = «over» F (t, x) :=
    Prod.ext rfl (Prod.ext ((j.test ht).mpr hx).symm rfl)
  rw [← e] at k i
  let r : T.X × E → E := G ∘ proj
  have r0 : r (t, x) = x := by
    rw [show r (t, x) = G _ from rfl, e]
    exact congrArg Prod.snd l.eq_of_nhds
  have sr : SmoothAt (T.prod D) D r (t, x) :=
    (k.smoothGermWithin.smoothAt (by simp)).comp u
  let f₂ (z : (T.X × E) × E) := f (z.1.1, z.2)
  have sf : SmoothAt ((T.prod D).prod D) ArcSubdivision.disk f₂ ((t, x), r (t, x)) := by
    rw [r0]
    exact j.1.comp ((smoothAt_fst.comp smoothAt_fst).pair smoothAt_snd)
  refine ⟨r, sr, _, smoothAt_deriv_slice D.atlas.dim ArcSubdivision.disk.atlas.dim sf sr, ?_⟩
  have ct : Tendsto r (𝓝 (t, x)) (𝓝 (r (t, x))) := sr.continuous.tendsto
  rw [r0] at ct
  have v : Tendsto (fun z => (z.1, r z)) (𝓝 (t, x)) (𝓝 (t, x)) :=
    continuous_fst.continuousAt.prodMk_nhds ct
  obtain ⟨o, ho, b, hb, a⟩ := mem_nhds_prod_iff.mp (j.near.and l)
  change (b : Set E) ∈ 𝓝 x at hb
  obtain ⟨d, d0, db⟩ := Metric.mem_nhds_iff.mp (show (show Set E from b) ∈ 𝓝 x from hb)

  have small : ∀ᶠ z in 𝓝 (t, x), dist (r z) z.2 + dist z.2 x < d :=
    ((ct.dist continuous_snd.continuousAt).add (continuous_snd.continuousAt.dist
      tendsto_const_nhds)).eventually (gt_mem_nhds (by simpa))
  filter_upwards [v.eventually j.near, u.continuous.eventually i,
    continuous_fst.continuousAt.tendsto ho, small] with ⟨q, y⟩ jy iy qo s₀ hq
  have eq : f (q, r (q, y)) = 0 ∧ n.ψ (r (q, y)) = n.ψ y :=
    ⟨congrArg (fun z => z.2.1) iy, congrArg (fun z => z.2.2) iy⟩
  have yr : r (q, y) ∈ Points n.ψ (w q) y := ⟨(jy.test hq).mp eq.1, eq.2⟩
  refine ⟨(pin_eq yr ?_).symm, yr, (jy.jet hq yr.1).2⟩
  intro z hz dz
  obtain ⟨jz,lz⟩ := @a (q,z) ⟨qo,db <|
    (dist_triangle z y x).trans_lt ((add_le_add_left dz _).trans_lt s₀)⟩

  have zz : «over» F (q, z) = proj (q, y) :=
    Prod.ext rfl (Prod.ext ((jz.test hq).mpr hz.1) hz.2)
  exact (congrArg Prod.snd lz).symm.trans (congrArg G zz)

end

variable {w : P → Frame D} {x : E}

private theorem follow (h : LocalPlot D w p x) (hx : x ∈ TangleCategory.support (w p))
    (n : TransverseCoordinate D x (w p)) :
    ∃ r : P → E → E, PlotAt D D r p x ∧
      PlotAt D (vec (E →L[ℝ] Plane)) (fun q y => w q (r q y)) p x ∧
      (∀ᶠ z in 𝓝 (p, x), r z.1 z.2 ∈ Points n.ψ (w z.1) z.2) ∧
      (∀ q y, y ∈ TangleCategory.support (w q) → r q y = y) := by
  let r q := retract n.ψ (w q)
  have piece : ∀ᶠ t in Topology.AffinePlot.cover P.s, p.val ∈ t.v →
      ∃ g : P.E × E → E, SmoothAt ((vec P.E).prod D) D g (p.val, x) ∧
      ∃ a, SmoothAt ((vec P.E).prod D) (vec (E →L[ℝ] Plane)) a (p.val, x) ∧
        ∀ᶠ z in 𝓝 (p, x), z.1.val ∈ t.v →
          g (z.1.val, z.2) = r z.1 z.2 ∧
          a (z.1.val, z.2) = w z.1 (r z.1 z.2) ∧ r z.1 z.2 ∈ Points n.ψ (w z.1) z.2 := by
    filter_upwards [h] with t ht hp
    obtain ⟨u, hu, eq⟩ := ht hp
    obtain ⟨g, sg, a, sa, k⟩ := follow_piece
      ⟨n.ψ, n.smoothGerm, n.center, by rw [eq p hp]; exact n.iso⟩ hu hp (by rw [eq p hp]; exact hx)

    refine ⟨g, sg, a, sa, ?_⟩
    filter_upwards [(PlotAt.pv (A := D)).eventually k] with z j hz
    specialize j hz
    rw [eq _ hz] at j
    rw [show r z.1 z.2 = _ from j.1.symm]
    exact ⟨rfl, j.2.2, j.2.1⟩
  refine ⟨r, ?_, ?_, eventually_prod_of_pieces ?_, fun _ _ k => retract_eq _ k⟩ <;>
    filter_upwards [piece] with t ht hp <;>
    obtain ⟨g, sg, a, sa, v⟩ := ht hp
  · exact ⟨g, sg, v.mono fun _ e i => (e i).1⟩
  · exact ⟨a, sa, v.mono fun _ e i => (e i).2.1⟩
  exact v.mono fun _ e i => (e i).2.2

private lemma tangent {w : Frame D} (h : RegularFrameAt D w x) {r : E → E}
    (j : SmoothAt D D r x) (e : r x = x) (m : ∀ᶠ y in 𝓝 x, r y ∈ TangleCategory.support w) :
    (w x).comp (derivAt D D r x) = 0 := by
  obtain ⟨f,s,a⟩ : RegularFrameAt D w (r x) := by rwa [e]
  have v : f ∘ r =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [j.continuous.eventually a, m] with y g t
    exact g.1.mpr t
  have q := s.d_comp j
  erw [d_congr v, d_const, (a.self_of_nhds.2 m.self_of_nhds).2] at q
  conv at q => rhs; lhs; rw [e]
  exact q.symm

private lemma cut_jet {w : E → E →L[ℝ] Plane} {r : E → E}
    (j : SmoothAt D D r x) (e : r x = x)
    (s : SmoothAt D (vec (E →L[ℝ] Plane)) (w ∘ r) x)
    (t : (w x).comp (derivAt D D r x) = 0) :
    derivAt D ArcSubdivision.disk (fun y : E => w (r y) (y - r y)) x = w x := by
  have dr : HasFDerivAt r (show E →L[ℝ] E from derivAt D D r x) x := by
    erw [d_self D.atlas.dim D.atlas.dim]
    exact ((smoothAt_self_iff _ _ _ _).mp j |>.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have da : DifferentiableAt ℝ (w ∘ r) x :=

    ((smoothAt_self_iff _ _ _ _).mp s).self_of_nhds.differentiableAt (by simp)
  refine (d_self D.atlas.dim ArcSubdivision.disk.atlas.dim _ _).trans
    ((da.hasFDerivAt.clm_apply ((hasFDerivAt_id _).sub dr)).fderiv.trans ?_)
  rw [Pi.sub_apply, id_eq, comp_apply, e, sub_self, map_zero, add_zero,
    ContinuousLinearMap.comp_sub, t, sub_zero]
  rfl

lemma axis_cut {w : Frame A} {y f} (s : SmoothAt A PortSpace f y)
    (k : (f y).1 = 0 → y ∈ TangleCategory.support w) (l : y ∈ TangleCategory.support w → (f y).1 = 0)
    (d0 : y ∈ TangleCategory.support w → derivAt A ArcSubdivision.disk (Prod.fst ∘ f) y = w y) :
    pullFrame A f axis y = w y := by
  by_cases m : y ∈ TangleCategory.support w
  · rw [← d0 m, smoothAt_fst.d_comp s, d_fst]
    unfold pullFrame
    rw [span_axis (l m)]
    rfl
  have a : axis (f y) = 0 :=
    not_not.mp (mt (fun z => k (axis_support.mp z)) m)
  rw [pullFrame_mono (b' := 0) a, pullFrame_zero]
  exact (not_not.mp m).symm

private theorem localPlot_out (h : LocalPlot D w p x) (hx : x ∈ TangleCategory.support (w p)) :
    ∃ f, PlotAt D PortSpace f p x ∧ LocalDiffeoAt D PortSpace (f p) x ∧ f p x =
      (0 : PortCoordinates) ∧
      ∀ᶠ z in 𝓝 (p, x), pullFrame D (f z.1) axis z.2 = w z.1 z.2 := by
  obtain ⟨n⟩ := transverseCoordinate (h.near_nice.self_of_nhds.surjective hx)
  obtain ⟨r, s, a, m, k⟩ := h.follow hx n
  let c (q) (y : E) := w q (r q y) (y - r q y)
  let f q (y : E) := (c q y, n.ψ y)
  have j : PlotAt D ArcSubdivision.disk c p x :=
    (a.prodVec (PlotAt.identityMap.sub s)).apply_smooth
      (fun z : (E →L[ℝ] Plane) × E => z.1 z.2) (by fun_prop) ArcSubdivision.disk.atlas.dim

  have dc : ∀ᶠ z in 𝓝 (p, x), z.2 ∈ TangleCategory.support (w z.1) →
      derivAt D ArcSubdivision.disk (c z.1) z.2 = w z.1 z.2 := by
    filter_upwards [s.smoothGerm, a.smoothGerm, h.near_nice, eventually_eventually_nhds.mpr m]
      with ⟨q, y⟩ u v t g l
    exact cut_jet u (k q y l) v (tangent t u (k q y l)
      (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually g).mono fun _ e => e.1))
  have pp : PlotAt D PortSpace f p x := j.pair (.const n.smoothGerm)
  have ii := n.localDiffeoAt j.smoothGerm.self_of_nhds (dc.self_of_nhds hx)
  have zero (q y) (hy : y ∈ TangleCategory.support (w q)) : c q y = 0 := by
    simp [c, k q y hy]
  refine ⟨f, pp, ii, Prod.ext (zero p x hx) n.center, ?_⟩
  have t := s.tendsto
  rw [k p x hx] at t
  filter_upwards [pp.smoothGerm, m, pp.eventually_inj ii continuous_fst.continuousAt
    continuous_snd.continuousAt t, dc] with ⟨q, y⟩ u b g e
  refine axis_cut u ?_ (zero _ _) e
  intro z
  have r0 : y = r q y :=
    g (Prod.ext (z.trans (zero _ _ b.1).symm) b.2.symm)
  exact r0 ▸ b.1

private theorem flat_chart (h : LocalPlot D w p x) (hx : x ∈ TangleCategory.support (w p)) :
    ∃ f, PlotAt PortSpace D f p (0 : PortCoordinates) ∧ LocalDiffeoAt PortSpace D (f p)
      (0 : PortCoordinates) ∧
      f p (0 : PortCoordinates) = x ∧
      ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), pullFrame PortSpace (f z.1) (w z.1) z.2 = axis z.2 := by
  obtain ⟨c, j, i, c0, b⟩ := h.localPlot_out hx
  obtain ⟨f, k, l, r⟩ := j.inverse i
  rw [← c0]
  refine ⟨f, k, i.of_left (slice_eq (show
    uncurry (fun q => f q ∘ c q) =ᶠ[𝓝 (p, x)] uncurry (fun _ => id) from l)),
    l.self_of_nhds, ?_⟩
  have t := k.tendsto_graph
  rw [show f p (c p x) = x from l.self_of_nhds] at t
  filter_upwards [eventually_eventually_nhds.mpr r, k.smoothGerm,
    t.eventually (j.smoothGerm.and b)] with z e a u
  have m : c z.1 ∘ f z.1 =ᶠ[𝓝 z.2] id :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e
  rw [← pullFrame_mono u.2, a.pullFrame_comp u.1, pullFrame_germ axis m, pullFrame_id]

theorem any_chart {w x} (h : LocalPlot A w p x) (hx : x ∈ TangleCategory.support (w p)) :
    ∃ f, PlotAt PortSpace A f p (0 : PortCoordinates) ∧ LocalDiffeoAt PortSpace A (f p)
      (0 : PortCoordinates) ∧
      f p (0 : PortCoordinates) = x ∧

      ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), pullFrame PortSpace (f z.1) (w z.1) z.2 = axis z.2 := by
  obtain ⟨c, hc⟩ := A.atlas.exists_euclidean_chart x
  have r : LocalDiffeoAt A D c x := localDiffeoAt_partialDiffeo (A := A) (B := D) c hc
  have y : LocalPlot A w p (r.inv (c x)) := by rwa [r.at_inv]
  obtain ⟨f, k, i, f0, b⟩ := (y.pull r.localDiffeoAt_inv).flat_chart
    (r.localDiffeoAt_inv.supp_iff.mpr (by rwa [r.at_inv]))
  have g : LocalDiffeoAt D A r.inv (f p (0 : PortCoordinates)) := f0.symm ▸ r.localDiffeoAt_inv
  refine ⟨fun q => r.inv ∘ f q, k.then_smoothGerm g.smoothAt, g.comp i,
    (congrArg r.inv f0).trans r.at_inv, ?_⟩
  filter_upwards [k.smoothGerm, k.tendsto.eventually g.smoothAt.near, b] with _ a u e
  exact (a.pullFrame_comp u _).symm.trans e

def reverse (z : PortCoordinates) := (z.1, -z.2)

lemma rev_pos :
    Manifold.Orientation.PreservesOrientation ambientOrientation ambientOrientation.neg
      reverse := by
  have j := (Manifold.Orientation.PreservesOrientation.identity transverseOrientation).prod
    (Manifold.Orientation.negative_real (f := fun t => -t) (by fun_prop) (fun _ => by simp))
  rw [Manifold.Orientation.rightFirst_neg_right] at j
  exact j

lemma rev_axis (z : PortCoordinates) :
    pullFrame PortSpace (B := PortSpace) reverse axis z = axis z :=
  axis_cut (LocalDiffeoAt.smoothAt (rev_pos.regular z)) axis_support.mpr axis_support.mp
    (fun m => (span_axis (axis_support.mp m)) ▸ d_fst)

open Manifold.TangentOrientation Manifold.Cutting in
theorem chart {X : Manifold.Collars.OrientedManifold 3} {w x} (h : LocalPlot X.toOpenManifold w p x)
    (hx : x ∈ TangleCategory.support (w p)) :
    ∃ f, OrientedChart X f p 0 ∧ f p 0 = x ∧
      ∀ᶠ z in 𝓝 (p, (0 : PortCoordinates)), pullFrame PortSpace (f z.1) (w z.1) z.2 = axis z.2 := by
  obtain ⟨f, k, i, c, b⟩ := h.any_chart hx
  rcases Orientation.eq_or_eq_neg (map (AtlasOrientation.derivativeEquiv i) 3 (ambientOrientation.field _))
    (X.orientation.field (f p (0 : PortCoordinates))) (by simp [X.atlas.dim]) with a|a
  · exact ⟨f, ⟨k, ⟨i, a⟩⟩, c, b⟩
  have j :
      Manifold.Orientation.PreservesOrientationAt ambientOrientation X.orientation.neg (f p)
        (0 : PortCoordinates) := ⟨i, a⟩
  have r : PlotAt PortSpace PortSpace (fun _ => reverse) p (0 : PortCoordinates) :=
    .const (LocalDiffeoAt.smoothAt (rev_pos.regular _))
  have e : reverse 0 = (0 : PortCoordinates) := Prod.ext rfl (neg_zero)
  rw [← e] at k j c b
  refine ⟨fun q => f q ∘ reverse,
    ⟨k.comp (A := PortSpace) (B := PortSpace) (C := X.toOpenManifold) (P := P) (g := f) (f := fun _ => reverse) r, (rev_pos.pointwise _).comp j.negL⟩, c, ?_⟩

  filter_upwards [r.smoothGerm, r.tendsto_graph.eventually (k.smoothGerm.and b)] with _ s u
  rw [← s.pullFrame_comp u.1, pullFrame_mono u.2, rev_axis]

end LocalPlot

variable {M : Manifold.Collars.CollaredPiece 2} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
  {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)} {A : ∀ q,
      ColoredOp (t q) (s q)}

lemma free_of_inExterior {f c} (h : Seam A p f c) (u : ∀ b, InExterior A p f b) :
    free A p (f p 0) :=
  h.plot.lift h.localDiffeoAt (halfGerm_merge h.cut u)

lemma admissibleSeam_boundary (h : MatchedPorts A p) {x} (l : WeightedSupport (A p) x)
    (y : ¬free A p x) :
    ∃ k, AdmissibleSeam A p k ∧ k.center p = x ∧
      ∃ b i u, IsPortSection (fun q => t q i) u ∧ AtInput A p k.chart k.weight b i u := by
  obtain ⟨c, n, e⟩ := l
  obtain ⟨f, g, rfl⟩ := (h.free_or_seam c _ n e).resolve_left y
  obtain ⟨b, a⟩ := not_forall.mp (mt (free_of_inExterior g) y)
  obtain ⟨i, u, r, w⟩ := (g.sides b).resolve_left a
  exact ⟨⟨f, c⟩, ⟨g, atInput_orientedChart g w, n⟩, rfl, b, i, u, r, w⟩

theorem admissibleSeam_free [Finite I] (h : ColoredOpPlot A) (m : DisjointWeights (A p).profile) {x}
    (l : WeightedSupport (A p) x) (y : free A p x) :
    ∃ k, AdmissibleSeam A p k ∧ k.center p = x := by
  obtain ⟨c, n, e⟩ := l

  let a q i := ((h.dom i).realizable.choose q).toColoredTangle
  let b q := (A q).regularOp (a q)
  have ok : ColoredTanglePlot b := h.regularOp fun i => (h.dom i).realizable.choose_spec
  have ext (q d) {z} (r : z ∈ Exterior (A q).placements) : (b q).profile d z = (A q).profile d z :=
    (A q).exterior _ _ r
  have quiet : ∀ᶠ z in 𝓝 (p, x), ∀ d, c ≠ d → (b z.1).profile d z.2 = 0 := by
    refine eventually_forall_of_cofinite ?_ ?_
    · filter_upwards [ok.2.zero] with d g z _
      rw [g]
      rfl
    intro d
    by_cases cd : c = d
    · exact .of_forall fun _ a => (a cd).elim
    have d0 : (b p).profile d x = 0 :=
      (ext p d y.self_of_nhds).trans (by_contradiction fun k => cd (m _ _ _ e k))
    exact (absent_act (ok.1 d) d0).mono fun _ g _ => g
  obtain ⟨f, g, rfl, j⟩ := LocalPlot.chart (X := M.inside)
    (LocalPlot.from_act (ok.1 c) (p := p) x)
    (fun k => e ((ext p c y.self_of_nhds).symm.trans k))
  have a0 := g.plot.tendsto_graph.eventually y
  refine ⟨⟨f, c⟩, ⟨⟨g.plot, g.localDiffeoAt, (tendsto_tip p).eventually a0, ?_, fun b =>
    Or.inl ((halfGerm_inc p b).eventually a0)⟩, g, n⟩, rfl⟩
  filter_upwards [j, g.plot.tendsto_graph.eventually quiet] with z k t r d

  refine (pullFrame_mono (ext _ d r).symm).trans ?_
  unfold weightedAxis
  split
  · subst d
    exact k
  rw [pullFrame_mono (b' := 0) (t d (by assumption)), pullFrame_zero]

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
