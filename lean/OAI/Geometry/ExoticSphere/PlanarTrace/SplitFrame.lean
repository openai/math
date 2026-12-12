import OAI.Geometry.ExoticSphere.Disk.BarrelCharts
import OAI.Geometry.ExoticSphere.Disk.RegularRadii
import OAI.Geometry.ExoticSphere.Disk.StrandExchange
import OAI.Geometry.ExoticSphere.PlanarTrace.StrandEndpoints

/-!
The two branches of the reference expansion have distinct transverse coordinates and inherit the
split frame.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart

def portEndpoint (p : Ends) (s : Bool) (i : Fin (p.side s).n) : Endpoint :=
  ⟨s, (p.side s).y i, (p.side s).abs_y i⟩

lemma endpoint_ext {b b' : PlanarTrace.Endpoint} (h : b.side = b'.side) (k : b.y = b'.y) :
    b = b' := by
  cases b; cases b'; cases h; cases k; rfl

lemma lining_side (p : Ends) {x : Solid} {s} (h : axisCoord x = sign s) :
    p.piecewiseFrame =ᶠ[𝓝 x] (p.side s).line := by
  cases s
  · exact p.lining_left (by rw [h]; norm_num [sign])
  exact p.lining_right (by rw [h]; norm_num [sign])

lemma exists_portEndpoint {p : Ends} {x : Solid} (n : x ∈ rim) (m : x ∈ TangleCategory.support p.piecewiseFrame) :
    ∃ s i, (portEndpoint p s i).point = x := by
  have h : ‖normalCoords x‖ < 1 := lt_of_not_ge fun h => m (p.lining_zero h).eq_of_nhds
  have a : |axisCoord x| = 1 := n.1.1.eq_or_lt.resolve_right (fun k => n.2 ⟨k,h⟩)
  obtain ⟨s, e⟩ : ∃ s, axisCoord x = sign s := by
    rcases lt_or_ge (axisCoord x) 0 with l | g
    · rw [abs_of_neg l] at a; exact ⟨false, neg_eq_iff_eq_neg.mp a⟩
    exact ⟨true, (abs_of_nonneg g).symm.trans a⟩
  change p.piecewiseFrame x ≠ 0 at m
  rw [(lining_side p e).eq_of_nhds] at m
  obtain ⟨i, k, l⟩ := ((p.side s).line_iff x).mp m
  exact ⟨s, i, Prod.ext (Prod.ext e.symm k.symm) l.symm⟩

/-- `RegularFrameAt` framed wires which match along one common arc match on an open germ. -/
lemma match_arc {M : OpenManifold 3} {A : OpenManifold 1} {f : A.X → M.X} {a}
    {w v : Frame M}
    (n : RegularFrameAt M w (f a)) (n' : RegularFrameAt M v (f a)) (i : ImmersionAt A M f a)
    (h : ∀ᶠ t in 𝓝 a, w (f t) = v (f t)) (e : ∀ᶠ t in 𝓝 a, f t ∈ TangleCategory.support v) :
    w =ᶠ[𝓝 (f a)] v := by
  have k : ∀ᶠ t in 𝓝 a, f t ∈ TangleCategory.support w :=
    (h.and e).mono fun t l => show w (f t) ≠ 0 from l.1.symm ▸ l.2
  have hw : ∀ᶠ x in 𝓝 (f a), x ∈ TangleCategory.support w → w x = v x := by
    apply eventually_nhdsWithin_iff.mp
    rw [← LocallyEmbedded.axis (.inl (frameRegularity_interiorPoint n k.self_of_nhds)) i k]
    exact eventually_map.mpr h
  have hv : ∀ᶠ x in 𝓝 (f a), x ∈ TangleCategory.support v → w x = v x := by
    apply eventually_nhdsWithin_iff.mp
    rw [← LocallyEmbedded.axis (.inl (frameRegularity_interiorPoint n' e.self_of_nhds)) i e]
    exact eventually_map.mpr h
  filter_upwards [hw, hv] with x h k
  by_cases p : x ∈ TangleCategory.support w
  · exact h p
  by_cases q : x ∈ TangleCategory.support v
  · exact k q
  rw [zero_of_off p, zero_of_off q]

lemma boundaryMatching_of_endpoints {w : BarrelFrame} {p : Ends}
    (n : ∀ x ∈ rim, RegularFrameAt ambientSpace w x)
    (covers : ∀ x ∈ rim, x ∈ TangleCategory.support w → ∃ s i, (portEndpoint p s i).point = x)
    (frame : ∀ s i, ∀ᶠ t in 𝓝 (sign s), ∀ v : Solid,
      w ((portEndpoint p s i).line t) v = (p.side s).frame i (normalCoords v)) :
    BoundaryGerm p w := by
  refine eventually_nhdsSet_iff_forall.mpr fun x m => ?_
  by_cases k : ∃ s i, (portEndpoint p s i).point = x
  · obtain ⟨s, i, rfl⟩ := k
    refine EventuallyEq.trans ?_
      ((lining_side p (x := (portEndpoint p s i).point) (s := s) rfl).symm)
    refine match_arc (M := ambientSpace) (A := R) (a := sign s) (f := (portEndpoint p s i).line)
      (n _ m) ((p.side s).line_regular _) ((portEndpoint p s i).imm_line _) ?_ ?_
    · filter_upwards [frame s i] with t h
      exact DFunLike.ext _ _ fun v => (h v).trans ((p.side s).line_at i t v).symm
    exact Eventually.of_forall fun _ => ((p.side s).line_iff _).mpr ⟨i, rfl, rfl⟩
  filter_upwards [(n _ m).off (mt (covers x m) k),
    (p.lining_regular m.2).off (mt (exists_portEndpoint m) k)] with y a b
  exact (not_not.mp a).trans (not_not.mp b).symm

lemma Cuttable.straightAtEnds {w : BarrelFrame} (c : Cuttable w) : TransverseBoundary w := by
  intro x m h
  obtain ⟨b, rfl, k⟩ := c.ends _ m h
  refine ⟨(Boundary.norm_tip _).trans_lt b.bound, ?_⟩
  filter_upwards [k.local_line] with y l
  rw [l]
  rcases y with ⟨⟨_, _⟩, _⟩
  simp [axisCoord, Endpoint.line, Endpoint.point, eq_comm]

lemma cross_zero {w : BarrelFrame} (f : TransverseBoundary w) (s : PositiveVertical w)
    (h : Flat w) (g : Solid → ℤ) : CrossingWritheCount w g 0 := by
  refine ⟨f, s,∅, 0, ?_, by simp, by simp⟩
  rintro x y ⟨a, b, c, d, -, e⟩
  rw [h x a b, h y c d] at e
  exact (lt_irrefl _ e).elim

lemma boundaryFunction_apply (b : PlanarTrace.Endpoint) (p) :
    b.boundaryFunction p = fun x => Boundary.signedFrame p (normalCoords x) +
      zip2 (0, sign p * b.y) := by
  funext x
  rw [Boundary.signedFrame_apply, ← map_add]
  cases p <;> simp [Endpoint.boundaryFunction, sign, normalCoords, zip2_fst, zip2_snd,
    Prod.mk_add_mk, sub_eq_add_neg, add_comm]

lemma d_sharp (b : PlanarTrace.Endpoint) (p) (x v) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) (b.boundaryFunction p) x v =
      Boundary.signedFrame p (normalCoords v) := by
  have s :
      SmoothAt ambientSpace (TangleCategory.Euclidean 2) (fun y => Boundary.signedFrame p
          (normalCoords y)) x :=
    (smoothAt_normalCoords _).post _ (Boundary.signedFrame p).contDiff _
  rw [boundaryFunction_apply]
  erw [s.d_add (smoothAt_const (B := TangleCategory.Euclidean 2) _), d_const, add_zero]
  exact (DFunLike.congr_fun ((smoothAt_normalCoords x).d_post
    (Boundary.signedFrame p).toContinuousLinearMap _) v).trans
    (congrArg (Boundary.signedFrame p) (d_normalCoords x v))

def translateHeight (x : Solid) (t : ℝ) : Solid := (x.1, x.2 + t)

lemma translateHeight_zero (x) : translateHeight x 0 = x := Prod.ext rfl (add_zero _)

lemma translateHeight_smooth (x) : SmoothAt R ambientSpace (translateHeight x) 0 :=
  (smoothAt_const (B := floorPlane) _).pair ((smoothAt_const (B := R) _).add smoothAt_id)

lemma d_translateHeight (x) : derivAt R ambientSpace (translateHeight x) 0 (1 : ℝ) = Diagram.vertical := by
  erw [(smoothAt_const (B := floorPlane) _).d_pair
    ((smoothAt_const (B := R) _).add smoothAt_id), d_const,
    (smoothAt_const (B := R) _).d_add smoothAt_id, d_const, d_id, zero_add]
  rfl

lemma vertical_d_plane {q : Solid → Skein.Euclidean 2} {x v}
    (s : SmoothAt ambientSpace (TangleCategory.Euclidean 2) q x)
    (h : q ∘ translateHeight x =ᶠ[𝓝 0] (fun t : ℝ => q x + t • v)) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) q x Diagram.vertical = v := by
  have z : SmoothAt ambientSpace (TangleCategory.Euclidean 2) q (translateHeight x 0) := by rw [translateHeight_zero]; exact s
  have k := z.d_comp (translateHeight_smooth x)
  rw [d_congr h, translateHeight_zero] at k
  erw [(smoothAt_const (B := TangleCategory.Euclidean 2) _).d_add
    (smoothAt_id.smul (smoothAt_const (B := TangleCategory.Euclidean 2) v)), d_const, zero_add,
    smoothAt_id.d_smul (smoothAt_const (B := TangleCategory.Euclidean 2) v), d_const, smul_zero, zero_add, d_id] at k
  rw [← d_translateHeight x]
  exact (DFunLike.congr_fun k.symm (1 : ℝ)).trans (one_smul ℝ v)

lemma vertical_d_translateHeight {f : Solid → Solid} {x} {r : ℝ}
    (s : SmoothAt ambientSpace ambientSpace f x)
    (h : f ∘ translateHeight x =ᶠ[𝓝 0] (fun t => translateHeight (f x) (r * t))) :
    derivAt ambientSpace ambientSpace f x Diagram.vertical = r • Diagram.vertical := by
  have z : SmoothAt ambientSpace ambientSpace f (translateHeight x 0) := by rw [translateHeight_zero]; exact s
  have k := z.d_comp (translateHeight_smooth x)
  rw [d_congr h, translateHeight_zero] at k
  have b := translateHeight_smooth (f x)
  have a : SmoothAt R R (fun t : ℝ => t • r) 0 := smoothAt_id.smul (smoothAt_const (B := R) r)
  have e :
      (fun t => translateHeight (f x) (r * t)) = translateHeight (f x) ∘ (fun t : ℝ => t • r) :=
    funext fun t => congrArg _ (mul_comm r t)
  have c : SmoothAt R ambientSpace (translateHeight (f x)) ((0:ℝ) • r) := by rw [zero_smul]; exact b
  erw [e, c.d_comp a, smoothAt_id.d_smul (smoothAt_const (B := R) r),
    d_const, d_id, smul_zero, zero_add, zero_smul] at k
  nth_rw 1 [← d_translateHeight x]
  erw [← d_translateHeight (f x), ← map_smul]
  exact (DFunLike.congr_fun k.symm (1 : ℝ)).trans (congrArg (derivAt R ambientSpace
        (translateHeight (f x)) 0)
    (show (1:ℝ) • r = r • (1:ℝ) by simp))

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2}
  {K : Set M.X} {r : ℝ} {c : Chart o} {x : Solid}

lemma frameFunction_at {w : Frame M} (q : DefiningMap M w g)
    (i : LocalDiffeoAt ambientSpace M c.f x)
    (h : c.f x ∈ TangleCategory.support w) :
    c.read w x = derivAt ambientSpace (TangleCategory.Euclidean 2) (g ∘ c.f) x :=
  have a := q _ h
  (a.jet ▸ a.smoothAt.d_comp i.smoothAt).symm

def OnOffsetLevel (c : Chart o) (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ) (x : Solid) :=
  c.f x ∈ K ∧ ∃ k, g (c.f x) = r • offset k

lemma reference (s : RegularRadius m g K r) (i : LocalDiffeoAt ambientSpace M c.f x) :
    x ∈ TangleCategory.support (c.read (parallelFrame m g K r)) ↔
      x ∈ TangleCategory.support (c.read m.blue) ∨ OnOffsetLevel c g K r x := by
  erw [i.supp_iff, i.supp_iff, s.supp_ref, mem_union, s.mem_doubleStrand]
  rfl

lemma reference_red (s : RegularRadius m g K r) (b : m.blue = 0)
    (i : LocalDiffeoAt ambientSpace M c.f x) :
    x ∈ TangleCategory.support (c.read (parallelFrame m g K r)) ↔ OnOffsetLevel c g K r x := by
  rw [reference s i, b, or_iff_right_iff_imp]
  exact fun h => (h rfl).elim

lemma OnOffsetLevel.frame (h : OnOffsetLevel c g K r x) (s : RegularRadius m g K r)
    (i : LocalDiffeoAt ambientSpace M c.f x) :
    c.read (parallelFrame m g K r) x = r⁻¹ • derivAt ambientSpace (TangleCategory.Euclidean 2)
      (g ∘ c.f) x := by
  rw [Chart.read, pullFrame_eq, s.inside_ref h.1, doubleStrand_here s.pos h.1 h.2,
    (s.smoothAt _ h.1).d_comp i.smoothAt]
  rfl

lemma reference_blue (s : RegularRadius m g K r) (i : LocalDiffeoAt ambientSpace M c.f x)
    (h : x ∈ TangleCategory.support (c.read m.blue)) :
    c.read (parallelFrame m g K r) x = c.read m.blue x := by
  have z := disjoint_left.mp s.apart_doubleStrand (i.supp_iff.mp h)
  apply pullFrame_mono
  rw [parallelFrame, Pi.add_apply, zero_of_off z, add_zero]

lemma charge_near [T2Space M.X] (w : TubularNeighborhood m g K)
    {P : Solid → Prop}
    (h : ∀ x ∈ trimmedSupport (c.read m.red), ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ barrel, OnOffsetLevel c g K r x → P x := by
  let S := interior {x | P x}
  have k : IsClosed (c.f '' (barrel \ S)) :=
    ((compact_barrel.diff isOpen_interior).image_of_continuousOn
      (fun _ i => (c.regular i.1).continuous.continuousWithinAt)).isClosed
  have u : (c.f '' (barrel \ S))ᶜ ∈ 𝓝ˢ (TangleCategory.support m.red) := by
    apply k.isOpen_compl.mem_nhdsSet.mpr
    rintro _ i ⟨x, ⟨b, n⟩, rfl⟩
    exact n (mem_interior_iff_mem_nhds.mpr (h x ⟨b, (c.regular b).supp_iff.mpr i⟩))
  filter_upwards [w.regularRadius, w.doubleStrand_subset u] with r s t x b h
  have i := t (s.mem_doubleStrand.mpr h)
  exact interior_subset (by_contradiction fun n => i ⟨x, ⟨b, n⟩, rfl⟩ : x ∈ S)

def splitCoord (r : ℝ) (p : Bool) (y : ℝ) (i : Fin 2) :=
  y + sign p * (r * strandY i)

lemma offset_split (b : PlanarTrace.Endpoint) (p r i) :
    b.offset p (r • offset i) = ((sign b.side, splitCoord r p b.y i), 0) := by
  simp [offset, Endpoint.offset, zip2_fst, zip2_snd, splitCoord]

lemma sharp_split (b : PlanarTrace.Endpoint) (p r i t) :
    b.boundaryFunction p ((t, splitCoord r p b.y i), 0) = r • offset i := by
  simp [Endpoint.boundaryFunction, splitCoord, sign_cancel, offset, ← map_smul]

lemma splitCoord_limit (p y i) :
    Tendsto (fun r => splitCoord r p y i) (𝓝 0) (𝓝 y) := by
  have h : ContinuousAt (fun r => splitCoord r p y i) 0 := by unfold splitCoord; fun_prop
  unfold ContinuousAt at h; simpa [splitCoord] using h

lemma splitCoord_injective (p y) (n : 0 < r) : Injective (splitCoord r p y) := by
  intro i j e
  have k : strandY i = strandY j := by
    apply mul_left_cancel₀ n.ne'
    apply mul_left_cancel₀ (show sign p ≠ 0 by cases p <;> simp [sign])
    exact add_left_cancel e
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [strandY] at k

lemma frame_split (w : TubularNeighborhood m g K) {b : PlanarTrace.Endpoint} {p : Bool}
    (h : c.f b.point ∈ TangleCategory.support m.red)
    (z : g ∘ c.f =ᶠ[𝓝 b.point] b.boundaryFunction p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ᶠ t in 𝓝 (sign b.side), ∀ v : Solid,
      c.read (parallelFrame m g K r) ((t, splitCoord r p b.y i), 0) v =
        r⁻¹ • (Boundary.signedFrame p (normalCoords v)) := by
  have k := c.regular b.point_mem_boundary.1
  have loc : ∀ᶠ x in 𝓝 b.point,
      LocalDiffeoAt ambientSpace M c.f x ∧ c.f x ∈ K ∧ g ∘ c.f =ᶠ[𝓝 x] b.boundaryFunction p :=
    k.near.and ((k.continuous.eventually (mem_interior_iff_mem_nhds.mp (w.inside h))).and
      z.eventually_nhds)
  apply eventually_all.mpr
  intro i
  have l : Tendsto (fun r => ((sign b.side, splitCoord r p b.y i), (0 : ℝ)))
      (𝓝 0) (𝓝 b.point) :=
    (tendsto_const_nhds.prodMk_nhds (splitCoord_limit ..)).prodMk_nhds tendsto_const_nhds
  filter_upwards [w.regularRadius, (l.eventually loc.eventually_nhds).filter_mono
      nhdsWithin_le_nhds]
    with r s loc
  have q := ((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds
    tendsto_const_nhds).eventually loc
  filter_upwards [q] with t ⟨a, b', z⟩ v
  have e : OnOffsetLevel c g K r ((t, splitCoord r p b.y i), 0) :=
    ⟨b', i, z.eq_of_nhds.trans (sharp_split ..)⟩
  erw [e.frame s a, d_congr z, smul_apply, d_sharp]

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
