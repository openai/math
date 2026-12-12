import OAI.Geometry.ExoticSphere.Diagram.ChargeRealization
import OAI.Geometry.ExoticSphere.Diagram.HalfTurn

/-!
A common neighborhood of the crossing chart and link trivializes the charge data, allowing the
crossing relation to be checked after truncation.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

namespace Truncate
open scoped unitInterval
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3} [T2Space M.X] [SecondCountableTopology M.X]

/-- End of a homotopy. -/
structure HomotopyEndpoint (a : Ribbon M) (B D : Set M.X) where
  f : I × M.X → M.X
  ct : Continuous f
  exteriorSupport (x) : f (0, x) = x
  fix (x) : x ∈ a.s ∪ B → f (1, x) = x
  maps_into_support (x) : x ∈ D → ∀ᶠ y in 𝓝 x, f (1, y) ∈ a.s

variable {a : Ribbon M} {B : Set M.X}

omit [T2Space M.X] [SecondCountableTopology M.X] in
lemma aim {x} (mx : x ∈ a.s) :
    ∃ g : M.X → M.X, ContinuousAt g x ∧ g x = x ∧ ∀ᶠ y in 𝓝 x,
      ContinuousAt g y ∧ g y ∈ a.s ∧ (y ∈ a.s → g y = y) := by
  obtain ⟨f, r, rfl, i, h⟩ := a.interiorPoint x mx
  obtain ⟨p, s, e⟩ := i.ret
  have c : SmoothAt M M (f ∘ p) (f r) :=
    s.comp_smoothMap (by rw [show p (f r) = r from e.eq_of_nhds]; exact i.smoothAt)
  have hit : ∀ᶠ y in 𝓝 (p (f r)), f y ∈ a.s := by
    rw [show p (f r) = r from e.eq_of_nhds]
    change a.s ∈ _root_.Filter.map f (𝓝 r)
    rw [h]; exact self_mem_nhdsWithin
  have fix : f ∘ p =ᶠ[𝓝[a.s] (f r)] id := by
    rw [← h]
    exact eventually_map.mpr (e.mono fun _ w => congrArg f w)
  refine ⟨_, c.continuous, fix.eq_of_nhdsWithin mx, ?_⟩
  filter_upwards [c.near, s.continuous.eventually hit, eventually_nhdsWithin_iff.mp fix] with y i j
    k
  exact ⟨i.continuous, j, k⟩

lemma press_one (cl : IsClosed B) {x} (mx : x ∈ a.s) (n : x ∉ B) :
    ∃ D ∈ 𝓝 x, Nonempty (HomotopyEndpoint a B D) := by
  classical
  obtain ⟨g, ct, e, j⟩ := aim mx
  obtain ⟨k, s⟩ : ∃ k : PartialDiffeo M (TangleCategory.Euclidean 3), x ∈ k.source :=
    M.atlas.exists_euclidean_chart _
  obtain ⟨r, rp, sub⟩ : ∃ r : ℝ, 0 < r ∧
      (Metric.ball (k x : Skein.Euclidean 3) r : Set (Skein.Euclidean 3)) ⊆ k.target :=
    Metric.mem_nhds_iff.mp (k.open_target.mem_nhds (k.map_source s))
  have in_ball : ∀ᶠ y in 𝓝 x, y ∈ k.source ∧ k y ∈ Metric.ball (k x : Skein.Euclidean 3) r :=
    (k.open_source.eventually_mem s).and ((localDiffeoAt_partialDiffeo k s).continuous (Metric.ball_mem_nhds _ rp))
  obtain ⟨U, w, op, m⟩ := mem_nhds_iff.mp
    (j.and ((cl.isOpen_compl.eventually_mem n).and
      (in_ball.and (ct.eventually (by rw [e]; exact in_ball)))))
  obtain ⟨d, t, h, left, right⟩ := bump M op.isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_singleton_right.mpr (fun L => L m))
  let z := fun p : I × M.X => (p.1 : ℝ) * d p.2
  have Z (p) : z p ∈ seg :=
    ⟨mul_nonneg p.1.2.1 (h _).1, (mul_le_of_le_one_left (h _).1 p.1.2.2).trans (h _).2⟩

  let K : M.X → Skein.Euclidean 3 := k
  let v := fun p => (1 - z p) • K p.2 + z p • K (g p.2)
  let f := fun p => if p.2 ∈ U then k.symm (v p) else p.2
  have off (p) (e : z p = 0) : f p = p.2 := by
    dsimp [f]; split
    · rename_i m
      simpa only [v, e, K, sub_zero, one_smul, zero_smul, add_zero] using!
        k.left_inv (w m).2.2.1.1
    · rfl
  have cont (p) : ContinuousAt f p := by
    have cz : ContinuousAt z p :=
      ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
        (((t _).continuous).comp continuous_snd.continuousAt))
    by_cases m : p.2 ∈ U
    · obtain ⟨⟨cg, _, _⟩, _, ⟨s, y⟩, ⟨sg, a⟩⟩ := w m
      have kl : ContinuousAt K p.2 := (localDiffeoAt_partialDiffeo k s).continuous
      have kr : ContinuousAt K (g p.2) := (localDiffeoAt_partialDiffeo k sg).continuous
      have cv : ContinuousAt v p :=
        ((continuousAt_const.sub cz).smul (kl.comp continuous_snd.continuousAt)).add
          (cz.smul ((kr.comp cg).comp continuous_snd.continuousAt))
      have vp : v p ∈ k.target :=
        sub (convex_ball _ _ y a (sub_nonneg.mpr (Z p).2) (Z p).1 (by ring))
      exact ((localDiffeoAt_partialDiffeo k.symm vp).continuous.comp cv).congr
        ((continuous_snd.continuousAt.eventually (op.eventually_mem m)).mono
          fun _ n => (ite_eq_left n).symm)

    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (left.filter_mono (nhds_le_nhdsSet m))] with q k
    exact (off q (by simp [z, k])).symm
  have ink : ∀ᶠ y in 𝓝 x, f (1, y) ∈ a.s := by
    filter_upwards [op.mem_nhds m, right.filter_mono (nhds_le_nhdsSet rfl)] with y l k'
    have i := k.left_inv (w l).2.2.2.1
    have e : f (1, y) = g y := by
      simpa [f, v, z, l, k', K] using i
    exact e.symm ▸ (w l).1.2.1
  refine ⟨_, ink.eventually_nhds, f, continuous_iff_continuousAt.mpr cont,
    fun x => off (0,x) (by simp [z]),?_,fun _ h => h⟩
  intro y hy
  by_cases m : y ∈ U
  · have ge := (w m).1.2.2 (hy.resolve_right (w m).2.1)
    simpa only [f, m, ite_true, v, ge, ← add_smul, sub_add_cancel, one_smul, K] using!
      k.left_inv (w m).2.2.1.1
  exact ite_eq_right m

lemma press_all (cl : IsClosed B) {D : Set M.X}
    (cp : IsCompact D) (sub : D ⊆ a.s \ B) :
    Nonempty (HomotopyEndpoint a B D) := by
  rw [← inter_self D]
  refine cp.induction_on (p := fun S => Nonempty (HomotopyEndpoint a B (S ∩ D))) ?_ ?_ ?_ ?_
  · exact ⟨_, continuous_snd, fun _ => rfl, fun _ _ => rfl, fun _ k => k.1.elim⟩
  · rintro S T l ⟨h⟩
    exact ⟨{ h with maps_into_support := fun x m => h.maps_into_support x ⟨l m.1, m.2⟩ }⟩
  · rintro S T ⟨p⟩ ⟨q⟩
    let f := fun y : I × M.X => q.f (y.1, p.f y)
    refine ⟨f,q.ct.comp (continuous_fst.prodMk p.ct),fun x => by simp [f,p.exteriorSupport,q.exteriorSupport],
      fun x m => by simp [f,p.fix _ m,q.fix _ m],?_⟩
    rintro x ⟨m|m,k⟩
    · filter_upwards [p.maps_into_support x ⟨m, k⟩] with y n
      change q.f (1, p.f (1, y)) ∈ _
      rwa [q.fix _ (Or.inl n)]
    have t :=
      (p.ct.comp ((continuous_const (y := (1 : I))).prodMk continuous_id')).continuousAt (x := x)
    change Tendsto (fun y => p.f (1, y)) (𝓝 x) (𝓝 (p.f (1, x))) at t
    rw [p.fix x (Or.inl (sub k).1)] at t
    exact t.eventually (q.maps_into_support x ⟨m, k⟩)
  · intro x mx
    obtain ⟨_, r, ⟨h⟩⟩ := press_one cl (sub mx).1 (sub mx).2
    exact ⟨_, nhdsWithin_le_nhds r, ⟨{ h with maps_into_support := fun x n => h.maps_into_support x n.1 }⟩⟩

section
variable {X : Type} [TopologicalSpace X] [T2Space X]

def RepresentativesNear (K : Set X) : Prop :=
  ∀ u, ∃ L, IsLineClass L u ∧ ∃ t, L.SectionOn t K

lemma representativesNear_one (x : X) : RepresentativesNear {x} := by
  intro u
  obtain ⟨L, b, s, rfl⟩ := lineClass_surj u
  exact ⟨_, lineClass_spec _ _ _, 1, L.on_singleton _ _⟩

lemma RepresentativesNear.spread [SecondCountableTopology X]
    {B K : Set X} (v : RepresentativesNear B) (cp : IsCompact K)
    (F : I × X → X) (ct : ContinuousOn F (univ ×ˢ K))
    (start : ∀ x ∈ K, F (0, x) = x) (finish : ∀ x ∈ K, F (1, x) ∈ B) : RepresentativesNear K := by
  let := isCompact_iff_compactSpace.mp cp
  let f : K → X := Subtype.val
  let H : I × K → X := fun p => F (p.1, f p.2)
  have h : Continuous H :=
    ct.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun x => ⟨trivial, x.2.2⟩)
  let g := H ∘ Prod.mk 1
  have pf : IsProperMap f := continuous_subtype_val.isProperMap
  have pg : IsProperMap g := (h.comp (continuous_const.prodMk continuous_id)).isProperMap
  intro u
  obtain ⟨L, p, t, s⟩ := v u
  have z : pull pg 2 u = 0 :=
    (p.pull pg).eq_zero.mpr
      ⟨_, Line.on_univ.mp (s.pull pg.continuous.continuousOn
        (fun x _ => finish _ x.2)),by simp [cocompact_eq_bot,EventuallyEq]⟩

  have motion : pull pf 2 = pull pg 2 :=
    pull_homotopy h.isProperMap (funext fun x => start _ x.2) rfl
  rw [← motion] at z
  obtain ⟨r, rh, _⟩ := (p.pull pf).eq_zero.mp z
  refine ⟨_, p, Function.extend f r 1, ?_⟩
  have emb : Topology.IsEmbedding f := .subtypeVal
  have ok : L.SectionOn (Function.extend f r 1) (range f) :=
    (Line.pull_has_iff emb _ _).mp (by
      rw [show Function.extend f r 1 ∘ f = r from funext (emb.injective.extend_apply r 1)]
      exact rh)
  rwa [show range f = K from Subtype.range_val] at ok

end

lemma RepresentativesNear.union_support (v : RepresentativesNear B) (cp : IsCompact B)
    (a : Ribbon M) :
    RepresentativesNear (B ∪ a.s) := by
  intro u
  obtain ⟨L, p, t, s⟩ := v u
  obtain ⟨w, k, rfl, i, j⟩ := chargeRealization.evade p cp s (finite_singleton a.s)
    (by rintro _ (rfl : _ = a.s); exact a.curveSet)
  have off : Disjoint (TangleCategory.support w) (B ∪ a.s) := disjoint_union_right.mpr ⟨i, j _ rfl⟩
  exact ⟨_, k.pic, 1, fun _ m => (phaseLine_off (disjoint_right.mp off m)).within _⟩

lemma representativesNear_thick (v : RepresentativesNear B) (cp : IsCompact B) (a : Ribbon M)
    {C} (cp' : IsCompact C) (s : C ⊆ interior B) :
    ∃ K, IsCompact K ∧ C ∪ a.s ⊆ interior K ∧ RepresentativesNear K := by

  obtain ⟨p⟩ := press_all cp'.isClosed (a.compact.diff isOpen_interior)
    (show a.s \ interior B ⊆ a.s \ C from sdiff_subset_sdiff Subset.rfl s)
  have e : C ∪ a.s ⊆ interior {x | p.f (1,x) ∈ B ∪ a.s} := by
    intro x m
    rw [mem_interior_iff_mem_nhds]
    by_cases n : x ∈ interior B
    · have v := p.fix x (Or.symm m)
      exact (show ContinuousAt (fun y => p.f (1, y)) x from
        (p.ct.comp (continuous_const.prodMk continuous_id)).continuousAt)
        (mem_of_superset (mem_interior_iff_mem_nhds.mp (show p.f (1, x) ∈ interior B from v.symm ▸ n)) subset_union_left)
    exact (p.maps_into_support x ⟨m.resolve_left (fun j => n (s j)), n⟩).mono fun _ => Or.inr
  let := locallyCompact M
  obtain ⟨_, k, l, r⟩ := exists_compact_between (cp'.union a.compact) isOpen_interior e
  exact ⟨_, k, l, (v.union_support cp a).spread k p.f p.ct.continuousOn
      (fun x _ => p.exteriorSupport x)
    (fun _ m => (r.trans interior_subset) m)⟩

lemma fade_mem (t : I) {x : Solid} (m : x ∈ barrel) :
    (1-(t : ℝ)) • x ∈ barrel := by
  have z : 0 ≤ 1-(t : ℝ) := sub_nonneg.mpr t.2.2
  have l : 1-(t : ℝ) ≤ 1 := sub_le_self _ t.2.1
  refine ⟨?_, ?_⟩
  · change |(1-(t:ℝ)) * axisCoord x| ≤ _
    rw [abs_mul, abs_of_nonneg z]
    exact (mul_le_of_le_one_left (abs_nonneg _) l).trans m.1
  rw [show normalCoords ((1-(t : ℝ)) • x) = (1-(t : ℝ)) • normalCoords x from map_smul zip2
      (1-(t : ℝ)) (x.1.2, x.2),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg z]
  exact (mul_le_of_le_one_left (norm_nonneg _) l).trans m.2

lemma representativesNear_chart {o : Orientation.Field M} (c : Chart o) :
    ∃ B, IsCompact B ∧ c.area ⊆ interior B ∧ RepresentativesNear B := by
  let := locallyCompact M
  let : Nonempty ambientSpace.X := inferInstanceAs (Nonempty Solid)
  obtain ⟨k, e, s, _⟩ :=
    compact_partialDiffeo compact_barrel (fun _ r => c.regular r) c.inj univ_mem
  let q : M.X → Solid := k.symm
  let v := fun p : I × M.X => (1-(p.1 : ℝ)) • q p.2
  have cv (p : I × M.X) (h : p.2 ∈ k.target) : ContinuousAt v p :=
    (continuousAt_const.sub ((continuous_subtype_val.comp continuous_fst).continuousAt)).smul
      ((localDiffeoAt_partialDiffeo k.symm h).continuous.comp continuous_snd.continuousAt)
  let U := {p | p.2 ∈ k.target ∧ v p ∈ k.source}
  have op : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun p h =>
      (continuous_snd.continuousAt.eventually (k.open_target.eventually_mem h.1)).and
        ((cv p h.1).eventually (k.open_source.eventually_mem h.2))
  have area : univ ×ˢ c.area ⊆ U := by
    rintro ⟨t, x⟩ ⟨_, y, m, rfl⟩
    rw [← e]
    refine ⟨k.map_source (s m), s ?_⟩
    exact fade_mem t (by rw [show q (t, k y).2 = y from k.left_inv (s m)]; exact m)
  obtain ⟨_, S, _, o, l, m, h⟩ := generalized_tube_lemma isCompact_univ c.compact_area op area
  obtain ⟨B, p, b, r⟩ := exists_compact_between c.compact_area o m

  have j : univ ×ˢ B ⊆ U := (prod_mono l r).trans h
  refine ⟨_, p, b, (representativesNear_one (k (0 : Solid))).spread p (k ∘ v)
    (fun p n => ((localDiffeoAt_partialDiffeo k (j n).2).continuous.comp (cv p (j n).1)).continuousWithinAt)
    (fun x n => ?_) (fun x n => ?_)⟩
  · have g : x ∈ k.target := (j (show ((0 : I), x) ∈ _ from ⟨trivial, n⟩)).1
    simpa [v] using! k.right_inv g
  · simp [v]

variable {X Y : Manifold.Collars.OrientedManifold 3}

lemma RepresentativesNear.avoidsPrescribedSet {K : Set Y.X} (v : RepresentativesNear K)
    (cp : IsCompact K)
    (f : Manifold.Collars.OrientedEmbedding X Y) (h : range f.f ⊆ K) : AvoidsPrescribedSet f := by
  intro u
  obtain ⟨L, p, g, l⟩ := v u
  obtain ⟨_, t, rfl, d, _⟩ := chargeRealization.evade p cp l finite_empty (fun _ m => m.elim)
  exact ⟨_, t, rfl, d.mono_right (closure_minimal h cp.isClosed)⟩

def openInclusion (Y : Manifold.Collars.OrientedManifold 3) (U : TopologicalSpace.Opens Y.X) :
    Manifold.Collars.OrientedEmbedding (Y.part U) Y where
  f := Subtype.val
  preservesOrientation := Manifold.Orientation.positive_pullOrientation _ _
  inj := Subtype.val_injective

section Back
variable [Nonempty X.X] (f : Manifold.Collars.OrientedEmbedding X Y)

lemma inverse_positiveAt {y} (k : y ∈ range f.f) :
    Manifold.Orientation.PreservesOrientationAt Y.orientation X.orientation (invFun f.f) y := by
  obtain ⟨x, rfl⟩ := k
  exact (f.preservesOrientation.pointwise x).of_comp_right
    (by rw [(leftInverse_invFun f.inj).id]; exact (Manifold.Orientation.PreservesOrientation.identity _).pointwise _)

lemma apply_inverse {y} (k : y ∈ range f.f) :
    f.f (invFun f.f y) = y := invFun_eq k

lemma near_fb {y} (k : y ∈ range f.f) :
    f.f ∘ invFun f.f =ᶠ[𝓝 y] id := by
  obtain ⟨x, rfl⟩ := k
  exact (placeHere f x).lift (Eventually.of_forall fun z => congrArg f.f
      (leftInverse_invFun f.inj z))

lemma inverse_injOn : InjOn (invFun f.f) (range f.f) :=
  LeftInvOn.injOn (f₁' := f.f) (fun _ m => apply_inverse f m)

lemma exists_preimage_diagram (j : Ribbon Y.toOpenManifold) (sub : j.s ⊆ range f.f) :
    ∃ i, Ribbon.place i f = j := by
  let i :=
    j.map (invFun f.f) (fun _ n => LocalDiffeoAt.immersionAt (inverse_positiveAt f (sub n)).regular)
    ((inverse_injOn f).mono sub)
  have mem {x} (k : x ∈ j.s) : invFun f.f x ∈ i.s := ⟨_, k, rfl⟩
  refine ⟨i, Eq.symm (Ribbon.ext ?_ ?_)⟩
  · change _ = f.f '' (invFun f.f '' j.s)
    rw [← image_comp, (EqOn.image_eq (s := j.s) (f₁ := f.f ∘ invFun f.f) (f₂ := id)
          (fun _ m => apply_inverse f (sub m))), image_id]
  intro x m
  have s : SmoothAt Y.toOpenManifold X.toOpenManifold (invFun f.f) x :=
    LocalDiffeoAt.smoothAt (inverse_positiveAt f (sub m)).regular
  have e := Ribbon.place_v f (mem m)
  rw [show i.v _ = _ from Ribbon.map_v m, apply_inverse f (sub m),
    ← ContinuousLinearMap.comp_apply, ← (placeHere f _).smoothAt.d_comp s,
    d_congr (near_fb f (sub m)), d_id] at e
  exact e.symm

variable (c : Chart Y.orientation) (k : c.area ⊆ range f.f)

def pullChart (k : c.area ⊆ range f.f) : Chart X.orientation :=
  c.along (invFun f.f) (fun _ m => inverse_positiveAt f (k m)) ((inverse_injOn f).mono k)

lemma near_chart {q} (m : q ∈ barrel) :
    f.f ∘ (pullChart f c k).f =ᶠ[𝓝 q] c.f :=
  (near_fb f (k ⟨q, m, rfl⟩)).comp_tendsto (c.regular m).continuous

end Back

section
variable {f : Manifold.Collars.OrientedEmbedding X Y} {c : Chart Y.orientation}
  {d' : Chart X.orientation}
  (g : ∀ q ∈ barrel, f.f ∘ d'.f =ᶠ[𝓝 q] c.f)
  {i j : Ribbon X.toOpenManifold}

lemma stage (x) : f.f x ∈ (i.place f).s ↔ x ∈ i.s :=
  f.inj.mem_set_image

lemma copy (x) :
    (i.place f).v (f.f x) = derivAt X.toOpenManifold Y.toOpenManifold f.f x (i.v x) := by
  by_cases k : x ∈ i.s
  · exact Ribbon.place_v f k
  rw [(i.place f).zero _ (mt (stage _).mp k), i.zero x k, map_zero]

include g
lemma supportInChart {t S} (h : SupportInChart t c (i.place f) S) : SupportInChart t d' i S where
  support_iff q m := by rw [← h.support_iff q m, ← (g q m).eq_of_nhds, comp_apply,stage]
  up q m u k := by
    have e : f.f (d'.f q) = c.f q := (g q m).eq_of_nhds
    apply (placeHere f (d'.f q)).bij.1
    rw [← ContinuousLinearMap.comp_apply,
      ← (placeHere f _).smoothAt.d_comp (d'.regular m).smoothAt, d_congr (A := ambientSpace) (g q m), ←copy, e]
    exact h.up q m u (e ▸ (stage _).mpr k)

lemma away (h : Away c (i.place f) (j.place f)) : Away d' i j := by
  intro x n
  apply (placeHere f x).bij.1
  rw [←copy, ←copy]
  apply h
  rintro ⟨q, k, e⟩
  exact n ⟨q, k, f.inj ((g q k.1).eq_of_nhds.trans e)⟩

lemma split (h : Split c (i.place f)) : Split d' i := by
  intro n
  have e (b) := (g _ (entryPoint_mem b)).eq_of_nhds
  apply h
  rw [← e true, ← e false, comp_apply, comp_apply]
  have ct : Continuous f.f := continuous_iff_continuousAt.mpr fun x => (placeHere f x).continuous
  have m : d'.f (entryPoint true) ∈ i.s := by
    by_contra q
    rw [connectedComponentIn_eq_empty q] at n
    exact n
  exact ct.continuousOn.mapsTo_connectedComponentIn m n

lemma realizes_after_truncation {s m b} (vol : CrossingAndResolution (9/10) c m s (i.place f)
      (j.place f) (Ribbon.place b f))
    (sp : Split c (i.place f)) :
    RealizesSplitTriple X s i j b :=
  ⟨d', m, ⟨supportInChart g vol.throughLanes, supportInChart g vol.cross, supportInChart g vol.bent,
        away g vol.crossing_agrees_off, away g vol.smoothing_agrees_off⟩, split g sp⟩

end

lemma addend {c : Chart Y.orientation} {p q : Ribbon Y.toOpenManifold} (g : Away c p q) :
    q.s ⊆ c.area ∪ p.s := by
  intro x m
  by_cases l : x ∈ c.area
  · exact Or.inl l
  apply Or.inr
  rw [mem_support_iff, g (show x ∉ _ from fun k => l (image_mono (fun _ n => n.1) k))]
  exact (mem_support_iff _ _).mp m

theorem trim : AdmitsTruncation where
  truncate Y := by
    rintro s i j b ⟨c, m, vol, sp⟩
    obtain ⟨_, cp, l, v⟩ := representativesNear_chart c
    obtain ⟨K, k, u, w⟩ := representativesNear_thick v cp i c.compact_area l
    let U : TopologicalSpace.Opens Y.X := ⟨interior K, isOpen_interior⟩
    let f := openInclusion Y U
    have e : range f.f = interior K := Subtype.range_val
    rw [← e] at u
    have r := subset_union_left.trans u
    have n : (range f.f).Nonempty :=
      ⟨_, r ⟨_, entryPoint_mem true, rfl⟩⟩
    let : Nonempty (Y.part U).X := let ⟨_, x, _⟩ := n; ⟨x⟩
    obtain ⟨_, rfl⟩ := exists_preimage_diagram f i (subset_union_right.trans u)
    obtain ⟨_, rfl⟩ := exists_preimage_diagram f j ((addend vol.crossing_agrees_off).trans u)
    obtain ⟨_, rfl⟩ := exists_preimage_diagram f b ((addend vol.smoothing_agrees_off).trans u)
    exact ⟨_, f, w.avoidsPrescribedSet k f (e.subset.trans interior_subset), _, _, _,
      realizes_after_truncation (fun _ => near_chart f c r) vol sp, rfl, rfl, rfl⟩

end Truncate

theorem reduction_to_split : CrossingReduction RealizesSplitTriple :=
  split_reduction reversal_rule Truncate.trim

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
