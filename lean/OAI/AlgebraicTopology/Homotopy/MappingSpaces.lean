module

public import OAI.AlgebraicTopology.Homotopy.Groups
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Analysis.Convex.PathConnected

/-!
# Evaluation on mapping spaces

For compact subsets `K` of the line and targets `X` with a continuous interpolation
near the diagonal, `π₀ C(K,X) ≃ LC(K,π₀ X)`, and similarly for higher homotopy groups
with base point constant. In fact we need only prove the first: apply it also to
`X` replaced by the space of based cube maps.
-/

open OAI.AlgebraicTopology.Homotopy

/-!
## Filling short gaps (§17)

We implement the gap-filling argument of Corollary 17.3, using an interpolation near
the diagonal in place of short geodesics (for poses we will just use the orbit charts).

To handle continuity at accumulations of gaps without estimates: the union of short
gaps including endpoints and degeneracies is a quotient of the *compact* space of data
(left endpoint, right endpoint, interpolation parameter).

Thus a compact family of curves extends over all sufficiently short gaps and now
contracts piecewise, leaving constant family members unchanged.
-/

noncomputable section
namespace OAI.AlgebraicTopology.Homotopy

open Set Topology
open scoped unitInterval

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]

@[expose] public section

/-- A continuous interpolation near the diagonal. -/
structure Connector (X : Type*) [TopologicalSpace X] where
  U : Set (X × X)
  op : IsOpen U
  diag : ∀ x, (x, x) ∈ U
  run : C(U × I, X)
  start (p : U) : run (p, 0) = p.val.1
  stop (p : U) : run (p, 1) = p.val.2
  fixed (x : X) (t : I) : run (⟨(x, x), diag x⟩, t) = x

/-- A topological space with a continuous injection to the line. -/
def OnLine (K : Type*) [TopologicalSpace K] : Prop :=
  ∃ e : C(K, ℝ), Function.Injective e

end

namespace Gaps

variable (e : C(K, ℝ)) (δ : ℝ)

-- Parameterize points of the filled set.
def pairs : Set (K × K) :=
  {p | e p.1 ≤ e p.2 ∧ e p.2 - e p.1 ≤ δ ∧ ∀ k, e k ≤ e p.1 ∨ e p.2 ≤ e k}

instance [CompactSpace K] : CompactSpace (pairs e δ) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  simp only [pairs, ofPred_and, ofPred_forall, ofPred_or]
  apply IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
  apply isClosed_iInter
  intro
  apply IsClosed.union <;> apply isClosed_le <;> fun_prop

def seg : C(pairs e δ × I, ℝ) where
  toFun p := Path.segment (e p.1.val.1) (e p.1.val.2) p.2
  continuous_toFun := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    fun_prop

variable {e δ}

lemma bounds (p : pairs e δ × I) : seg e δ p ∈ Icc (e p.1.val.1) (e p.1.val.2) := by
  rw [← segment_eq_Icc p.1.property.1, ← Path.range_segment]
  exact ⟨_, rfl⟩

-- Short intervals with endpoints on K lie in the filled set.
lemma cover [CompactSpace K] (i j : K) (h : dist (e i) (e j) ≤ δ) :
    uIcc (e i) (e j) ⊆ range (seg e δ) := by
  wlog hij : e i ≤ e j generalizing i j
  · rw [uIcc_comm]
    exact this j i (dist_comm (e i) (e j) ▸ h) (le_of_not_ge hij)
  rw [uIcc_of_le hij]
  rintro x ⟨hi, hj⟩
  have hK := isCompact_range e.continuous
  obtain ⟨_, ⟨⟨a, rfl⟩, ha⟩, hl⟩ := (hK.inter_right isClosed_Iic).exists_isGreatest
    ⟨_, mem_range_self i, hi⟩
  obtain ⟨_, ⟨⟨b, rfl⟩, hb⟩, hr⟩ := (hK.inter_right isClosed_Ici).exists_isLeast
    ⟨_, mem_range_self j, hj⟩
  have hab := (mem_Iic.mp ha).trans hb
  obtain ⟨t, ht⟩ : x ∈ range (Path.segment (e a) (e b)) := by
    rw [Path.range_segment, segment_eq_Icc hab]; exact ⟨ha, hb⟩
  refine ⟨(⟨(a, b), hab, ?_, ?_⟩, t), ht⟩
  · rw [Real.dist_eq, abs_sub_comm] at h
    exact (sub_le_sub (hr ⟨mem_range_self j, hj⟩) (hl ⟨mem_range_self i, hi⟩)).trans
      (le_trans (le_abs_self _) h)
  · exact fun k ↦ (le_total (e k) x).imp (fun h ↦ hl ⟨mem_range_self k, h⟩)
      (fun h ↦ hr ⟨mem_range_self k, h⟩)

-- Pick one representative in K per filled component.
lemma reps [CompactSpace K] (hd : 0 < δ) (e : C(K, ℝ)) :
    ∃ r : LocallyConstant K K, (∀ k, r (r k) = r k) ∧
      ∀ k, uIcc (e k) (e (r k)) ⊆ range (seg e δ) := by
  let S : Setoid K := {
    r i j := uIcc (e i) (e j) ⊆ range (seg e δ)
    iseqv := {
      refl i := cover i i ((dist_self _).trans_le hd.le)
      symm := by intro i j h; rwa [uIcc_comm]
      trans := fun h₁ h₂ ↦ uIcc_subset_uIcc_union_uIcc.trans (union_subset h₁ h₂) } }
  let q := Quotient.mk S
  have lc : IsLocallyConstant q := (IsLocallyConstant.iff_eventually_eq _).mpr fun i ↦ by
    filter_upwards [(e.continuous.tendsto i).eventually (Metric.ball_mem_nhds _ hd)] with j hj
    exact Quotient.sound (cover j i (Metric.mem_ball.mp hj).le)
  exact ⟨⟨_, lc.comp Quotient.out⟩, fun i ↦ congrArg Quotient.out (q i).out_eq,
    fun i ↦ Quotient.exact (q i).out_eq.symm⟩

-- Off K, the gap and segment parameter are unique.
lemma fiber (he : Function.Injective e) (p q : pairs e δ × I)
    {x : ℝ} (hp : seg e δ p = x) (hq : seg e δ q = x) (hx : x ∉ range e) :
    p = q := by
  have int (p : pairs e δ × I) (h : seg e δ p = x) :
      e p.1.val.1 < x ∧ x < e p.1.val.2 := by
    obtain ⟨hl, hr⟩ := bounds p
    rw [h] at hl hr
    exact ⟨hl.lt_of_ne (fun hh ↦ hx ⟨_, hh⟩), hr.lt_of_ne (fun hh ↦ hx ⟨_, hh.symm⟩)⟩
  have uniq (p q : pairs e δ × I) (h : seg e δ p = x) (h' : seg e δ q = x) :
      e p.1.val.1 ≤ e q.1.val.1 ∧ e q.1.val.2 ≤ e p.1.val.2 :=
    ⟨(q.1.property.2.2 _).resolve_right ((int p h).1.trans (int q h').2).not_ge,
      (q.1.property.2.2 _).resolve_left ((int q h').1.trans (int p h).2).not_ge⟩
  obtain ⟨a, s⟩ := p
  obtain ⟨b, t⟩ := q
  obtain ⟨h, h'⟩ := uniq _ _ hp hq
  obtain ⟨g, g'⟩ := uniq _ _ hq hp
  obtain rfl : a = b := Subtype.ext (Prod.ext (he (h.antisymm g)) (he (g'.antisymm h')))
  obtain ⟨hl, hr⟩ := int _ hp
  exact Prod.ext rfl (Path.segment_injective_of_ne (hl.trans hr).ne (hp.trans hq.symm))

variable (c : Connector X) (f : C(K, X))

def Fits (e : C(K, ℝ)) (δ : ℝ) : Prop :=
  ∀ p ∈ pairs e δ, (f p.1, f p.2) ∈ c.U

-- Joint interpolation possible for all sufficiently short gaps.
lemma small [CompactSpace K] (he : Function.Injective e) : ∃ δ > 0, Fits c f e δ := by
  let V := (fun p : K × K ↦ (f p.1, f p.2)) ⁻¹' c.U
  let d : C(K × K, ℝ) := ⟨fun p ↦ e p.2 - e p.1, by fun_prop⟩
  have hcl : IsClosed (d '' Vᶜ) :=
    d.continuous.isClosedMap _ (c.op.preimage (by fun_prop)).isClosed_compl
  have hz : 0 ∈ (d '' Vᶜ)ᶜ := by
    rintro ⟨⟨a, b⟩, h, h'⟩
    obtain rfl : b = a := he (sub_eq_zero.mp h')
    exact h (c.diag _)
  obtain ⟨δ, hd, hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hcl.isOpen_compl.mem_nhds hz)
  refine ⟨δ, hd, fun p hp ↦ by_contradiction fun hh ↦ hg (a := d p) ?_ ⟨p, hh, rfl⟩⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (show 0 ≤ d p from sub_nonneg.mpr hp.1)]
  exact hp.2.1

variable {c f}

def glue (h : Fits c f e δ) : C(pairs e δ × I, X) where
  toFun p := c.run (⟨_, h _ p.1.property⟩, p.2)

lemma glue_on (he : Function.Injective e) (h : Fits c f e δ) (p : pairs e δ × I) (k : K)
    (hk : seg e δ p = e k) : glue h p = f k := by
  have hb := bounds p
  rw [hk] at hb
  obtain ⟨⟨⟨a, b⟩, hp⟩, t⟩ := p
  by_cases hab : e a = e b
  · obtain rfl : a = b := he hab
    obtain rfl : a = k := he (hb.1.antisymm hb.2)
    exact c.fixed _ _
  let seg' := Path.segment (e a) (e b)
  rcases hp.2.2 k with hl | hr
  · obtain rfl : a = k := he (hb.1.antisymm hl)
    obtain rfl : t = 0 := Path.segment_injective_of_ne hab (hk.trans seg'.source.symm)
    exact c.start _
  · obtain rfl : b = k := he (hr.antisymm hb.2)
    obtain rfl : t = 1 := Path.segment_injective_of_ne hab (hk.trans seg'.target.symm)
    exact c.stop _

-- Therefore 'glue' descends along 'seg', extending f continuously.
lemma extend [CompactSpace K] (he : Function.Injective e) (h : Fits c f e δ) :
    ∃ g : C(range (seg e δ), X), (∀ x k, x.val = e k → g x = f k) ∧
      range g ⊆ range (glue h) := by
  let q : C(pairs e δ × I, range (seg e δ)) := ⟨fun p ↦ ⟨_, mem_range_self p⟩, by fun_prop⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
    rangeFactorization_surjective
  have fac : Function.FactorsThrough (glue h) q := by
    intro p p' hpp'
    have hseg : seg e δ p = seg e δ p' := congrArg Subtype.val hpp'
    by_cases hk : seg e δ p' ∈ range e
    · obtain ⟨k, hk⟩ := hk
      rw [glue_on he _ _ k (hseg.trans hk.symm), glue_on he _ _ k hk.symm]
    · rw [fiber he _ _ hseg rfl hk]
  let g := hq.lift _ fac
  have hg (p) : g (q p) = glue h p := DFunLike.congr_fun (hq.lift_comp _ fac) p
  refine ⟨g, fun x k hx ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hq.surjective x
    exact (hg p).trans (glue_on he _ _ _ hx)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := hq.surjective x
    exact ⟨_, (hg p).symm⟩

end Gaps

namespace Connector

open Gaps in
/-- Reduction to locally constant curves. The extra conclusion tracks how values are
interpolated, so we can apply this to families and keep constant curves fixed. -/
public theorem deform (c : Connector X) [CompactSpace K] (hK : OnLine K) (f : C(K, X)) :
    ∃ (r : LocallyConstant K K) (H : f.Homotopy (f.comp r.toContinuousMap)),
      (∀ k, r (r k) = r k) ∧ ∀ z, ∃ (a b : K) (h : (f a, f b) ∈ c.U) (t : I),
        c.run (⟨_, h⟩, t) = H z := by
  obtain ⟨e, he⟩ := hK
  obtain ⟨δ, hd, h⟩ := small c f he
  obtain ⟨g, hg, hr⟩ := extend he h
  obtain ⟨r, hid, hs⟩ := reps hd e
  let contract : C(I × K, range (seg e δ)) := {
    toFun z := ⟨Path.segment (e z.2) (e (r z.2)) z.1, hs z.2 (by
      rw [← segment_eq_uIcc, ← Path.range_segment]; exact mem_range_self _)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
      have := r.continuous
      fun_prop }
  refine ⟨r, ⟨g.comp contract, fun i ↦ hg _ i (Path.source _),
    fun i ↦ hg _ (r i) (Path.target _)⟩, hid, fun z ↦ ?_⟩
  obtain ⟨p, hp⟩ := hr (mem_range_self (contract z))
  exact ⟨_, _, h _ p.1.property, _, hp⟩

@[expose] public section

lemma fixed' (c : Connector X) {a b x : X} (h : (a, b) ∈ c.U) (t : I)
    (ha : a = x) (hb : b = x) : c.run (⟨_, h⟩, t) = x := by
  subst a b
  exact c.fixed x t

/-- Restrict interpolation. -/
def subtype (c : Connector X) (S : Set X)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ (hab : (a, b) ∈ c.U) (t), c.run (⟨_, hab⟩, t) ∈ S) :
    Connector S where
  U := (fun p ↦ (p.1.val, p.2.val)) ⁻¹' c.U
  op := c.op.preimage (by fun_prop)
  diag x := c.diag x
  run := ⟨fun p ↦ ⟨_, h _ p.1.val.1.property _ p.1.val.2.property p.1.property p.2⟩, by fun_prop⟩
  start _ := Subtype.ext (c.start _)
  stop _ := Subtype.ext (c.stop _)
  fixed _ _ := Subtype.ext (c.fixed _ _)

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]

/-- Interpolate pointwise. -/
def cm (c : Connector X) : Connector C(A, X) where
  U := (fun p ↦ p.1.prodMk p.2) ⁻¹' {f | MapsTo f univ c.U}
  op := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ c.op).preimage
    (ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : (C(A, X) × C(A, X)) × A ↦ (p.1.1 p.2, p.1.2 p.2)
      fun_prop))
  diag x _ _ := c.diag _
  run := ContinuousMap.curry ⟨fun p ↦ c.run (⟨(p.1.1.val.1 p.2, p.1.1.val.2 p.2),
    p.1.1.property (mem_univ p.2)⟩, p.1.2), by fun_prop⟩
  start _ := ContinuousMap.ext fun _ ↦ c.start _
  stop _ := ContinuousMap.ext fun _ ↦ c.stop _
  fixed _ _ := ContinuousMap.ext fun _ ↦ c.fixed _ _

lemma cm_fixed (c : Connector X) {f g : C(A, X)} {x : X} (h : (f, g) ∈ c.cm.U)
    (t : I) (a : A) (hf : f a = x) (hg : g a = x) : c.cm.run (⟨_, h⟩, t) a = x :=
  c.fixed' _ _ hf hg

/-- A compact family of curves deforms to curves constant on the pieces of
a common finite clopen partition (fibers of `r`), keeping constant curves fixed. -/
lemma deform_family (c : Connector X) [CompactSpace K] [T2Space K] (hK : OnLine K)
    (f : C(A, C(K, X))) :
    ∃ (r : LocallyConstant K K) (g : C(A, C(K, X))), (∀ k, r (r k) = r k) ∧
      (∀ a k, g a k = f a (r k)) ∧ f.HomotopicRel g {a | ∀ i j, f a i = f a j} := by
  let F : C(K, C(A, X)) := ContinuousMap.curry ⟨fun z ↦ f z.2 z.1, by fun_prop⟩
  obtain ⟨r, H, hr, hp⟩ := c.cm.deform hK F
  let g : C(A, C(K, X)) := ContinuousMap.curry
    ⟨fun z ↦ f z.1 (r z.2), by have := r.continuous; fun_prop⟩
  let G : C(I × A, C(K, X)) := ContinuousMap.curry
    ⟨fun z ↦ H (z.1.1, z.2) z.1.2, by fun_prop⟩
  refine ⟨r, g, hr, fun _ _ ↦ rfl, ⟨{
    toContinuousMap := G
    map_zero_left a := ContinuousMap.ext fun k ↦ DFunLike.congr_fun (H.apply_zero k) a
    map_one_left a := ContinuousMap.ext fun k ↦ DFunLike.congr_fun (H.apply_one k) a
    prop' := fun t a ha ↦ ContinuousMap.ext fun k ↦ ?_ }⟩⟩
  obtain ⟨i, j, h, s, hs⟩ := hp (t, k)
  exact (DFunLike.congr_fun hs.symm a).trans (c.cm_fixed h s a (ha i k) (ha j k))

end
end Connector
end OAI.AlgebraicTopology.Homotopy

/-! ## Evaluation isomorphisms -/

@[expose] public section

open scoped _root_.ContinuousMap Topology Topology.Homotopy unitInterval

variable {N K X : Type*} [TopologicalSpace K] [TopologicalSpace X]

lemma OAI.AlgebraicTopology.Homotopy.Path.joined_source {x y : X} (p : Path x y) (t : I) : Joined x (p t) :=
  ⟨(p.truncateOfLE t.prop.left).cast p.extend_zero.symm (p.extend_apply t.prop).symm⟩

lemma OAI.AlgebraicTopology.Homotopy.ContinuousMap.HomotopyEquiv.pathConnectedSpace {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : X ≃ₕ Y) : PathConnectedSpace X :=
  pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨(ZerothHomotopy.congr e).nonempty, (ZerothHomotopy.congr e).subsingleton⟩

namespace OAI.AlgebraicTopology.Homotopy.Connector
open _root_.ZerothHomotopy
open _root_.ZerothHomotopy renaming mk → zmk

variable (c : Connector X)

/-- The short path. -/
def path {a b : X} (h : (a, b) ∈ c.U) : Path a b where
  toFun t := c.run (⟨_, h⟩, t)
  source' := c.start _
  target' := c.stop _

include c

lemma lc : IsLocallyConstant (zmk (X := X)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  have hopen := c.op.preimage (continuous_id.prodMk (continuous_const (y := x)))
  filter_upwards [hopen.mem_nhds (c.diag x)] with y hy
  exact sound (c.path hy)

lemma connected_eq (x : X) : connectedComponent x = pathComponent x :=
  (pathComponent_subset_component _).antisymm' fun _ hy ↦ ZerothHomotopy.mk_eq_mk.mp
    (c.lc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent hy)

lemma connectedPath (x : X) : PathConnectedSpace (connectedComponent x) := by
  rw [c.connected_eq]
  exact isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

/-- Interpolate in a connected component. -/
def component (x : X) : Connector (connectedComponent x) :=
  c.subtype _ fun a ha _ _ h t ↦ by
    rw [c.connected_eq] at ha ⊢
    exact (Path.joined_source (c.path h) t).mem_pathComponent ha

-- Join to a canonical representative by deforming and then joining piecewise.
lemma normal [CompactSpace K] (hK : OnLine K) (f g : C(K, X))
    (hg : ∀ k, g k = (zmk (f k)).out) : Joined f g := by
  obtain ⟨r, H, -⟩ := c.deform hK f
  let p (x : X) : Path x ((zmk x).out) := (ZerothHomotopy.mk_eq_mk.mp (Quotient.out_eq _).symm).some
  let q : C(K, C(I, X)) := (r.map fun k ↦ (p (f k)).toContinuousMap).toContinuousMap
  apply Joined.trans (y := f.comp r.toContinuousMap)
  · exact ⟨⟨H.toContinuousMap.curry, ContinuousMap.ext H.apply_zero,
      ContinuousMap.ext H.apply_one⟩⟩
  · exact ⟨⟨ContinuousMap.curry ⟨fun z ↦ q z.2 z.1, by fun_prop⟩,
      ContinuousMap.ext fun k ↦ (p (f (r k))).source, ContinuousMap.ext fun k ↦
        (p (f (r k))).target.trans (((hg k).trans
          (congrArg Quotient.out (sound (H.evalAt k)))).symm)⟩⟩

/-- Evaluation classifies path components. -/
def eval₀ [CompactSpace K] (hK : OnLine K) :
    ZerothHomotopy C(K, X) ≃ LocallyConstant K (ZerothHomotopy X) where
  toFun a := ⟨fun k ↦ ZerothHomotopy.map (ContinuousMap.evalPoint k) a, by
    cases a with | mk f => exact c.lc.comp_continuous f.continuous⟩
  invFun g := zmk (g.map Quotient.out).toContinuousMap
  left_inv a := by
    cases a
    exact (ZerothHomotopy.mk_eq_mk.mpr (c.normal hK _ _ fun _ ↦ rfl)).symm
  right_inv g := LocallyConstant.ext fun _ ↦ Quotient.out_eq _

@[simp] lemma eval₀_mk [CompactSpace K] (hK : OnLine K) (f : C(K, X)) (k : K) :
    c.eval₀ hK (.mk f) k = zmk (f k) := rfl

lemma pathConnected [PathConnectedSpace X] [CompactSpace K] (hK : OnLine K) :
    PathConnectedSpace C(K, X) where
  nonempty := ⟨.const _ (Classical.arbitrary X)⟩
  joined _ _ := ZerothHomotopy.mk_eq_mk.mp ((c.eval₀ hK).injective (LocallyConstant.ext fun _ ↦
    ZerothHomotopy.mk_eq_mk.mpr (PathConnectedSpace.joined _ _)))

/-- Interpolate in the based loop space. -/
def loops (x : X) : Connector (Ω^ N X x) :=
  c.cm.subtype _ fun _ ha _ hb h t s hs ↦ c.cm_fixed h t s (ha s hs) (hb s hs)

end OAI.AlgebraicTopology.Homotopy.Connector

namespace OAI.AlgebraicTopology.Homotopy.GenLoop

open _root_.GenLoop

variable [LocallyCompactSpace K] {x : X}

/-- Exchange the parameter and cube. -/
def exchange : Ω^ N C(K, X) (.const K x) ≃ₜ C(K, Ω^ N X x) where
  toFun a := ⟨fun k ↦ map (ContinuousMap.evalPoint k) rfl a, by
    apply continuous_of_uncurry
    change Continuous fun z : K × I^N ↦ a z.2 z.1
    fun_prop⟩
  continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ (by
    apply continuous_of_uncurry
    change Continuous fun z : ((Ω^ N C(K, X) (.const K x)) × K) × I^N ↦ z.1.1 z.2 z.1.2
    fun_prop)
  invFun f := ⟨ContinuousMap.curry ⟨fun z ↦ f z.2 z.1, by fun_prop⟩,
    fun s hs ↦ ContinuousMap.ext fun k ↦ boundary (f k) s hs⟩
  continuous_invFun := continuous_of_uncurry (ContinuousMap.continuous_of_continuous_uncurry _
    (by
      change Continuous fun z : (C(K, Ω^ N X x) × I^N) × K ↦ z.1.1 z.2 z.1.2
      fun_prop))
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.AlgebraicTopology.Homotopy.GenLoop

namespace OAI.AlgebraicTopology.Homotopy.Connector

open _root_.HomotopyGroup

variable [CompactSpace K] [T2Space K] (c : Connector X) {x : X}

/-- Equivalence by evaluation, before group structure. -/
def evalEquiv (hK : OnLine K) : HomotopyGroup N C(K, X) (.const K x) ≃
    LocallyConstant K (HomotopyGroup N X x) :=
  HomotopyGroup.zeroth.trans <| (ZerothHomotopy.congr GenLoop.exchange.toHomotopyEquiv).trans <|
    ((c.loops x).eval₀ hK).trans (LocallyConstant.congrRight HomotopyGroup.zeroth.symm)

variable [DecidableEq N] [Nonempty N]

lemma evalEquiv_apply (hK : OnLine K) (a : HomotopyGroup N C(K, X) (.const K x)) (k : K) :
    c.evalEquiv hK a k = HomotopyGroup.map (y := x) (ContinuousMap.evalPoint k) rfl a := by cases a; rfl

/-- Evaluation classifies homotopy groups. -/
def eval (hK : OnLine K) : HomotopyGroup N C(K, X) (.const K x) ≃*
    LocallyConstant K (HomotopyGroup N X x) where
  toEquiv := c.evalEquiv hK
  map_mul' a b := by
    change c.evalEquiv hK (a * b) = c.evalEquiv hK a * c.evalEquiv hK b
    ext k
    rw [LocallyConstant.mul_apply, evalEquiv_apply, evalEquiv_apply, evalEquiv_apply, map_mul]

@[simp] lemma eval_apply (hK : OnLine K) (a : HomotopyGroup N C(K, X) (.const K x)) (k : K) :
    c.eval hK a k = HomotopyGroup.map (y := x) (ContinuousMap.evalPoint k) rfl a := c.evalEquiv_apply hK a k

end OAI.AlgebraicTopology.Homotopy.Connector

namespace OAI.AlgebraicTopology.Homotopy

/-! ## Modeling a single path component -/

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

lemma image_joined (f : C(X, Y)) {x x' : X} (h : Joined x x') :
    Joined (f x) (f x') :=
  ⟨h.some.map f.continuous⟩

/-- A path component of X with a specified homotopy equivalence to a model Y. -/
structure ComponentModel (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  S : Set X
  sat : ∀ {x x'}, Joined x x' → x ∈ S → x' ∈ S
  equiv : S ≃ₕ Y
  model_connected : PathConnectedSpace Y

namespace ComponentModel

variable (p : ComponentModel X Y)

/-- Path used for changing to an arbitrary base point on the model side. -/
def path (a : p.S) (y : Y) : Path (p.equiv a) y :=
  letI := p.model_connected
  PathConnectedSpace.somePath _ _

/-- Transfer homotopy groups to the model and change base point. -/
def transfer {n : ℕ} [NeZero n] (a : p.S) (y : Y) : π_ n _ a ≃* π_ n _ y :=
  (HomotopyGroup.congr p.equiv a).trans (HomotopyGroup.change (p.path a y))

lemma connected : PathConnectedSpace p.S := by
  have := p.model_connected
  exact ContinuousMap.HomotopyEquiv.pathConnectedSpace p.equiv

lemma exact_component : ∃ x, p.S = pathComponent x := by
  have := p.connected
  let a := Classical.arbitrary p.S
  refine ⟨a, Set.ext fun x ↦ ⟨fun h ↦ ?_, fun h ↦ p.sat h a.prop⟩⟩
  exact image_joined ⟨_, continuous_subtype_val⟩ (PathConnectedSpace.joined a ⟨x, h⟩)

lemma restrict {f : C(Z, Z)} (hf : f.Homotopic (.id _)) {S : Set Z}
    (hs : ∀ {x y}, Joined x y → x ∈ S → y ∈ S)
    (g : C(S, S)) (hg : ∀ x, (g x).val = f x) :
    g.Homotopic (.id _) := by
  obtain ⟨H⟩ := hf
  exact ⟨{
    toFun z := ⟨H (z.1, z.2), hs (Path.joined_source (H.evalAt z.2) z.1)
      ((hg z.2) ▸ (g z.2).prop)⟩
    map_zero_left x := Subtype.ext ((H.apply_zero _).trans (hg x).symm)
    map_one_left _ := Subtype.ext (H.apply_one _) }⟩

/-- Pull back along a homotopy equivalence. -/
def pull (e : Z ≃ₕ X) : ComponentModel Z Y where
  S := e ⁻¹' p.S
  sat h := p.sat (image_joined e.toFun h)
  equiv := ContinuousMap.HomotopyEquiv.trans ({
    toFun := ⟨fun z ↦ ⟨e z, z.prop⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
    invFun := ⟨fun x ↦ ⟨e.invFun x, by
      obtain ⟨H⟩ := e.right_inv
      exact p.sat ⟨(H.evalAt x).symm⟩ x.prop⟩, by fun_prop⟩
    left_inv := restrict e.left_inv (fun h ↦ p.sat (image_joined e.toFun h)) _ (fun _ ↦ rfl)
    right_inv := restrict e.right_inv p.sat _ (fun _ ↦ rfl) } : (e ⁻¹' p.S) ≃ₕ p.S) p.equiv
  model_connected := p.model_connected

variable {ι : Type*} {A B : ι → Type*} [∀ i, TopologicalSpace (A i)]
  [∀ i, TopologicalSpace (B i)]

/-- Product of components. -/
def pi (p : ∀ i, ComponentModel (A i) (B i)) : ComponentModel (∀ i, A i) (∀ i, B i) where
  S := {x | ∀ i, x i ∈ (p i).S}
  sat h hx i := (p i).sat (image_joined (.eval i) h) (hx i)
  equiv :=
    let e : {x : ∀ i, A i // ∀ i, x i ∈ (p i).S} ≃ₜ ∀ i, (p i).S := {
      toFun x i := ⟨_, x.prop i⟩
      continuous_toFun := continuous_pi fun i ↦
        continuous_induced_rng.mpr ((continuous_apply i).comp continuous_subtype_val)
      invFun y := ⟨fun i ↦ (y i).val, fun i ↦ (y i).prop⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    e.toHomotopyEquiv.trans (.piCongrRight fun i ↦ (p i).equiv)
  model_connected := by
    have := fun i ↦ (p i).model_connected
    infer_instance

end ComponentModel

/-- Curves taking values in a fixed connected component. -/
def Connector.part [CompactSpace K] [T2Space K] (c : Connector X) (hK : OnLine K) (x : X) :
    ComponentModel C(K, X) C(K, connectedComponent x) where
  S := {f | ∀ k, f k ∈ connectedComponent x}
  sat := by
    intro f g h hf k
    simp only [Set.mem_ofPred_eq, c.connected_eq] at hf ⊢
    exact (image_joined (ContinuousMap.evalPoint k) h).mem_pathComponent (hf k)
  equiv := Homeomorph.toHomotopyEquiv {
    toFun f := ⟨_, f.val.continuous.subtype_mk f.property⟩
    invFun g := ⟨⟨_, g.continuous.subtype_val⟩, fun k ↦ (g k).prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
      (Continuous.subtype_mk (continuous_fst.subtype_val.eval continuous_snd) _)
    continuous_invFun := continuous_induced_rng.mpr
      (ContinuousMap.continuous_of_continuous_uncurry _ continuous_eval.subtype_val) }
  model_connected := by
    have := c.connectedPath x
    exact (c.component x).pathConnected hK

end OAI.AlgebraicTopology.Homotopy
