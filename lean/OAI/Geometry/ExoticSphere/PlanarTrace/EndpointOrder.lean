import OAI.Geometry.ExoticSphere.PlanarTrace.FramedExpansion

/-!
Doubled strand endpoints carry an order on each face of the cylinder, giving common boundary data
for planar charts.
-/

/-! ## Common doubled port on the outside of planar charts -/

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
attribute [local instance] TubularCover.finite

structure Endpoints where
  points : Set PlanarTrace.Endpoint
  finite : points.Finite
  sign : PlanarTrace.Endpoint → Bool

lemma endpointsFin (B : Endpoints) : Finite ↥B.points := B.finite

attribute [local instance] endpointsFin

variable {w v : BarrelFrame}

def TubularCover.endpoints (S : TubularCover w) : Endpoints :=
  ⟨{b | b.point ∈ TangleCategory.support w}, S.cut.finite_supportedEndpoints, endpointOrientation w⟩

lemma endpoints_match (S : TubularCover w) (T : TubularCover v)
    (e : w =ᶠ[𝓝ˢ rim] v) :
    S.endpoints = T.endpoints := by
  have k (b : PlanarTrace.Endpoint) : w b.point = v b.point :=
    (e.filter_mono (nhds_le_nhdsSet b.point_mem_boundary)).eq_of_nhds
  have p : endpointOrientation w = endpointOrientation v :=
    funext fun b => endpointOrientation_congr (k b)
  have u : S.endpoints.points = T.endpoints.points := by
    ext b
    change w b.point ≠ 0 ↔ v b.point ≠ 0
    rw [k]
  dsimp only [TubularCover.endpoints]
  rw [p]
  congr

lemma enumeration {A : Type} [Finite A] {y : A → ℝ} (i : Injective y) :
    ∃ n, ∃ e : Fin n ≃ A, StrictMono (y ∘ e) := by
  let := Fintype.ofFinite (range y)
  let g := Equiv.ofInjective y i
  let e := Fintype.orderIsoFinOfCardEq (range y) rfl
  refine ⟨_, e.toEquiv.trans g.symm, fun a b h => ?_⟩
  change g (g.symm (e a)) < g (g.symm (e b))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.strictMono h

namespace Endpoints

abbrev DoubledSide (B : Endpoints) (s : Bool) := {b : B.points // b.val.side = s} × Fin 2

structure BoundaryOrder (B : Endpoints) (r : ℝ) where
  port : Ends
  indexEquiv (s : Bool) : Fin (port.side s).n ≃ B.DoubledSide s
  y (s i) : (port.side s).y i =
    splitCoord r (B.sign (indexEquiv s i).1.1) (indexEquiv s i).1.1.1.y (indexEquiv s i).2
  frame (s i v) : (port.side s).frame i v = r⁻¹ • Boundary.signedFrame (B.sign (indexEquiv s i).1.1) v

lemma small_boundaryOrder (B : Endpoints) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (B.BoundaryOrder r) := by
  have per (s) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ m : Boundary, ∃ e : Fin m.n ≃ B.DoubledSide s,
          (∀ i, m.y i = splitCoord r (B.sign (e i).1.1) (e i).1.1.1.y (e i).2) ∧
          ∀ i v, m.frame i v = r⁻¹ • Boundary.signedFrame (B.sign (e i).1.1) v := by
    let y r (b : B.DoubledSide s) := splitCoord r (B.sign b.1.1) b.1.1.1.y b.2
    have lim (b : B.DoubledSide s) :
        Tendsto (fun r => y r b) (𝓝[>] 0) (𝓝 b.1.1.1.y) :=
      (splitCoord_limit ..).mono_left nhdsWithin_le_nhds
    have bound : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b, |y r b| < 1 :=
      eventually_all.mpr fun b => (lim b).abs.eventually
        (eventually_lt_nhds b.1.1.1.bound)
    have sep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b b', y r b = y r b' → b = b' := by
      refine eventually_all.mpr fun b => eventually_all.mpr fun d => ?_
      by_cases h : b.1.1.1.y = d.1.1.1.y
      · have k := endpoint_ext (b.1.2.trans d.1.2.symm) h
        filter_upwards [self_mem_nhdsWithin] with r p e
        unfold y at e
        rw [k] at e
        exact Prod.ext (Subtype.ext (Subtype.ext k)) (splitCoord_injective _ _ p e)
      filter_upwards [((lim b).prodMk_nhds (lim d)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem h)]
        with r n e using (n e).elim
    filter_upwards [self_mem_nhdsWithin, bound, sep] with r p h i
    obtain ⟨n, e, mono⟩ := enumeration (show Injective (y r) from fun _ _ => i _ _)
    refine ⟨Boundary.make (y r ∘ e) (fun _ => h _) mono
      (fun j => scaledAxis (B.sign (e j).1.1) (inv_pos.mpr p))
      (fun _ => batonScale_bb ..), e, fun _ => rfl, fun j v => ?_⟩
    rw [Boundary.make_frame]; rfl
  filter_upwards [per false, per true] with r ⟨l, e, h, k⟩ ⟨l', e', h', k'⟩
  exact ⟨⟨⟨l,l'⟩,(fun | false => e | true => e'),
    (fun | false => h | true => h'), (fun | false => k | true => k')⟩⟩

end Endpoints

/-- End time (edge only). -/
def endpointParam : (j : CurveShape) → Bool → j.dom.X
| .edge => endParam
| .loop => fun _ => (1 : Circle)

lemma endpointParam_end {j : CurveShape} (h : j = .edge) (e) : endpointParam j e ∈ j.ends := by
  subst j; exact ends_edge.mpr ⟨e, rfl⟩

lemma endpointParam_isLastEnd {j : CurveShape} (h : j = .edge) (e) :
    isLastEnd j (endpointParam j e) = e := by
  subst j; exact isLastEnd_endParam _

lemma end_endpointParam {j : CurveShape} {a : j.dom.X} (m : a ∈ j.ends) :
    j = .edge ∧ ∃ e, endpointParam j e = a := by
  cases j
  · exact ⟨rfl, ends_edge.mp m⟩
  exact m.elim

def Endpoints.outgoing (B : Endpoints) (b : B.points) : Bool := B.sign b == b.val.side

namespace TubularCover
variable (S : TubularCover w)

abbrev Edge := {i : S.ι // S.shape i = .edge}

abbrev Loop := {i : S.ι // S.shape i = .loop}

structure EndpointBijection where
  equiv : (S.Edge × Bool) ≃ S.endpoints.points
  point_eq (i : S.Edge) (e : Bool) :
    (equiv (i, e)).val.point = S.core i (endpointParam (S.shape i) e)

private lemma stops : Nonempty S.EndpointBijection := by
  have q (i : S.Edge × Bool) :
      ∃ b : S.endpoints.points, b.val.point = S.core i.1 (endpointParam (S.shape i.1) i.2) := by
    obtain ⟨b, k, m⟩ := (S.tubular i.1).endpoint (endpointParam_end i.1.2 i.2)
    exact ⟨⟨b, m⟩, k⟩
  choose f k using q
  refine ⟨⟨.ofBijective f ⟨?_, ?_⟩, fun i e => k (i, e)⟩⟩
  · rintro ⟨i, e⟩ ⟨j, d⟩ h
    have z : S.core i (endpointParam (S.shape i) e) = S.core j (endpointParam (S.shape j) d) :=
      (k (i, e)).symm.trans (h ▸ k (j, d))
    have mi := (S.shape i).ends_sub (endpointParam_end i.2 e)
    have mj := (S.shape j).ends_sub (endpointParam_end j.2 d)
    obtain rfl : i = j := Subtype.ext (S.strands.unique ⟨_, mi, z⟩ ⟨_, mj, rfl⟩)
    obtain rfl : e = d := by
      have := congrArg (isLastEnd _) ((S.tubular i).inj mi mj z)
      rwa [endpointParam_isLastEnd i.2, endpointParam_isLastEnd i.2] at this
    rfl
  intro b
  obtain ⟨i, t, m, e⟩ := S.endpoint b.prop
  obtain ⟨u, d, rfl⟩ := end_endpointParam m
  exact ⟨(⟨i, u⟩, d), Subtype.ext (Endpoint.injective ((k _).trans e))⟩

def endpointEquiv := (Classical.choice S.stops).equiv

lemma endpointEquiv_apply (i : S.Edge) (e : Bool) :
    (S.endpointEquiv (i, e)).val.point = S.core i (endpointParam (S.shape i) e) :=
  (Classical.choice S.stops).point_eq i e

lemma stop_flag (i : S.Edge) (e : Bool) : S.endpoints.outgoing (S.endpointEquiv (i, e)) = e := by
  have h :=
    ((S.tubular i).frame_at_endpoint S.cut (endpointParam_end i.2 e)
        (S.endpointEquiv_apply i e).symm).1
  change (endpointOrientation w _ == _) = e
  rw [h, endpointParam_isLastEnd i.2, Endpoint.aligned]
  generalize (S.endpointEquiv (i, e)).val.side = s
  cases e <;> cases s <;> rfl

def HasEndpointFormula (r : ℝ) :=
  ∀ (i : S.Edge) e k,
    S.lane r i k (endpointParam (S.shape i) e) =
    (S.endpointEquiv (i, e)).val.offset (S.endpoints.sign (S.endpointEquiv (i, e))) (r • offset k)

lemma hasEndpointFormula : ∀ᶠ r in 𝓝[>] (0 : ℝ), S.HasEndpointFormula r := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun e => eventually_all.mpr fun k => ?_
  have c : Tendsto (fun r : ℝ => r • offset k) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Ioi (0 : ℝ)) (tendsto_id.smul (tendsto_const_nhds (x := offset k))))
  exact c.eventually ((S.tubular i).frame_at_endpoint S.cut (endpointParam_end i.2 e)
      (S.endpointEquiv_apply i e).symm).2.1

end TubularCover

variable {M : OpenManifold 3} {o : Orientation.Field M}
  {S : TubularCover w} {c : Chart o} {m : ColoredLink M} {g : M.X → Skein.Euclidean 2} {K : Set M.X}

lemma Endpoints.BoundaryOrder.endpoint_formula {r : ℝ} (L : S.endpoints.BoundaryOrder r)
    (pun : S.HasEndpointFormula r) (s j) (i : S.Edge) (e)
    (h : (L.indexEquiv s j).1.val = S.endpointEquiv (i, e)) :
    S.lane r i (L.indexEquiv s j).2 (endpointParam (S.shape i) e) =
      (portEndpoint L.port s j).point := by
  rw [pun i, ← h, offset_split, (L.indexEquiv s j).1.2]
  simp [Endpoint.point, Endpoint.line, portEndpoint, L.y]

lemma FramedChart.boundaryOrder_boundaryMatching [T2Space M.X] (h : FramedChart S c m g K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : S.endpoints.BoundaryOrder r,
      c.boundaryGerm L.port (parallelFrame m g K r) := by
  have f := eventually_all.mpr (fun b : S.endpoints.points =>
    frame_split h.toTubularNeighborhood ((h.support b.val.point_mem_boundary.1).mpr b.2) (h.reads.endpoint_formula b.2))
  filter_upwards [f, h.expand, S.hasEndpointFormula] with r a ex pun L
  refine boundaryMatching_of_endpoints (fun x i => (c.regular i.1).pull
      (ex.toRegularRadius.tidy.frameRegularity _)) ?_ ?_
  · intro x n m
    obtain ⟨i, k, t, mt, rfl⟩ := ex.traces ⟨n.1, m⟩
    have l : t ∈ (S.shape i).ends := by
      by_contra u
      exact n.2 ((ex.tubularChartAt_lane k mt).core.mpr ⟨mt, u⟩)
    obtain ⟨d, e, rfl⟩ := end_endpointParam l
    let j : S.Edge := ⟨i, d⟩
    let b := S.endpointEquiv (j, e)
    obtain ⟨u, w⟩ := (L.indexEquiv b.val.side).surjective (⟨b, rfl⟩, k)
    have z := L.endpoint_formula pun _ u j e (by rw [w])
    rw [w] at z
    exact ⟨_, _, z.symm⟩
  intro s j
  have d := a (L.indexEquiv s j).1.1 (L.indexEquiv s j).2
  rw [(L.indexEquiv s j).1.2] at d
  filter_upwards [d] with t h v
  simp only [Endpoint.line, portEndpoint, L.y, L.frame]
  exact h v

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
