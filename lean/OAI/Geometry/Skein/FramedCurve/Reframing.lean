import OAI.Geometry.Skein.FramedCurve.CompanionFrame
import OAI.Geometry.Skein.FramedCurve.Winding

/-!
Componentwise reversal and reframing relate compact framings of the same ribbon.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3} {o : Orientation.Field M} {w v u : Frame M}
    {f : Circle → M.X} {s : Set M.X}

/-- Clopen in support. -/
structure ClopenInSupport (w : Frame M) (s : Set M.X) : Prop where
  closed : IsClosed (TangleCategory.support w ∩ s)
  other : IsClosed (TangleCategory.support w \ s)

lemma ClopenInSupport.compl (a : ClopenInSupport w s) : ClopenInSupport w sᶜ :=
  ⟨a.other, by rw [sdiff_compl]; exact a.closed⟩

lemma ClopenInSupport.bySet (a : ClopenInSupport w s) (e : TangleCategory.support w = TangleCategory.support v) :
    ClopenInSupport v s :=
  ⟨e ▸ a.closed, e ▸ a.other⟩

open Classical in
def piecewiseFrame (s : Set M.X) (w v : Frame M) : Frame M :=
  s.piecewise w v

lemma piecewiseFrame_in (s : Set M.X) (w v : Frame M) : EqOn (piecewiseFrame s w v) w s :=
  fun _ m => ite_eq_left m

lemma piecewiseFrame_out (s : Set M.X) (w v : Frame M) : EqOn (piecewiseFrame s w v) v sᶜ :=
  fun _ m => ite_eq_right m

lemma piecewiseFrame_supp : TangleCategory.support (piecewiseFrame s w v) = (TangleCategory.support w ∩ s) ∪ (TangleCategory.support v \ s) := by
  ext x
  simp [TangleCategory.support, piecewiseFrame, Set.piecewise]
  split <;> tauto

lemma piecewiseFrame_same (s) (e : TangleCategory.support w = TangleCategory.support v) :
    TangleCategory.support (piecewiseFrame s w v) = TangleCategory.support v := by
  rw [piecewiseFrame_supp, e, inter_union_sdiff]

lemma CompactFraming.seamed (tw : CompactFraming M w) (tv : CompactFraming M v)
    (a : ClopenInSupport w s) (b : ClopenInSupport v s) :
    CompactFraming M (piecewiseFrame s w v) := by
  constructor
  · intro x
    by_cases m : x ∈ s
    · apply (tw.frameRegularity x).congr
      filter_upwards [a.other.isOpen_compl.mem_nhds (show x ∈ _ from fun j => j.2 m),
                      b.other.isOpen_compl.mem_nhds (show x ∈ _ from fun j => j.2 m)]
        with y n l
      by_cases k : y ∈ s
      · exact (piecewiseFrame_in _ _ _ k).symm
      rw [piecewiseFrame_out _ _ _ k, zero_of_off fun h => n ⟨h, k⟩,
        zero_of_off fun h => l ⟨h, k⟩]
    apply (tv.frameRegularity x).congr
    filter_upwards [a.closed.isOpen_compl.mem_nhds (show x ∈ _ from fun j => m j.2),
                    b.closed.isOpen_compl.mem_nhds (show x ∈ _ from fun j => m j.2)]
      with y n l
    by_cases k : y ∈ s
    · rw [piecewiseFrame_in _ _ _ k, zero_of_off fun h => n ⟨h, k⟩,
        zero_of_off fun h => l ⟨h, k⟩]
    exact (piecewiseFrame_out _ _ _ k).symm
  rw [piecewiseFrame_supp]
  exact (tw.compact.of_isClosed_subset a.closed inter_subset_left).union
    (tv.compact.of_isClosed_subset b.other sdiff_subset)

lemma piecewiseFrame_reverse (s : Set M.X) (w v : Frame M) :
    reverse (piecewiseFrame s w v) = piecewiseFrame s (reverse w) (reverse v) := by
  funext x; simp [reverse, piecewiseFrame, piecewise]; split <;> rfl

def restrictFrame (w : Frame M) (s : Set M.X) := piecewiseFrame s w 0

lemma CompactFraming.restrictFrame (tw : CompactFraming M w) (a : ClopenInSupport w s) :
    CompactFraming M (restrictFrame w s) :=
  tw.seamed (.zero _) a ⟨by simp [TangleCategory.support], by simp [TangleCategory.support]⟩

lemma restrictFrame_supp : TangleCategory.support (restrictFrame w s) = TangleCategory.support w ∩ s := by
  rw [restrictFrame, piecewiseFrame_supp]; simp [TangleCategory.support]

lemma restrictFrame_piecewiseFrame (s : Set M.X) (w v : Frame M) :
    piecewiseFrame s w v = restrictFrame w s + restrictFrame v sᶜ := by
  funext x
  by_cases m : x ∈ s <;> simp [restrictFrame, piecewiseFrame, m]

lemma restrictFrame_sum (s : Set M.X) (w : Frame M) :
    restrictFrame w s + restrictFrame w sᶜ = w := by
  rw [← restrictFrame_piecewiseFrame]; simp [piecewiseFrame]

lemma restrictFrame_disjoint (s : Set M.X) (w v : Frame M) :
    Disjoint (TangleCategory.support (restrictFrame w s)) (TangleCategory.support (restrictFrame v sᶜ)) := by
  rw [restrictFrame_supp, restrictFrame_supp]
  exact Set.disjoint_left.mpr fun _ x y => y.2 x.2

lemma restrictFrame_reverse (s : Set M.X) (w : Frame M) :
    reverse (restrictFrame w s) = restrictFrame (reverse w) s :=
  piecewiseFrame_reverse s w 0 |>.trans (by
    have e : reverse (0 : Frame M) = 0 := by
      funext x
      exact ContinuousLinearMap.comp_zero _
    rw [e]; rfl)

variable [T2Space M.X]

lemma OrientedLoop.wedge (c : OrientedLoop o w f) (t : CompactFraming M w) :
    ClopenInSupport w (range f) := by
  constructor
  · exact t.compact.isClosed.inter (isCompact_range c.ct).isClosed
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
  by_cases m : x ∈ TangleCategory.support w
  · obtain ⟨y, rfl⟩ : x ∈ range f := by_contradiction fun k => hx ⟨m, k⟩
    have e : ∀ᶠ z in 𝓝 (f y), z ∈ TangleCategory.support w → z ∈ range f := by
      rw [← eventually_nhdsWithin_iff, ← c.trace t, eventually_map]
      exact Eventually.of_forall fun _ => mem_range_self _
    filter_upwards [e] with _ g k using k.2 (g k.1)
  filter_upwards [t.compact.isClosed.isOpen_compl.mem_nhds m] with _ g k using g k.1

omit [T2Space M.X] in
lemma OrientedLoop.restrictFrame_supp (c : OrientedLoop o w f) :
    TangleCategory.support (restrictFrame w (range f)) = range f :=
  _root_.OAI.Geometry.Skein.FramedCurve.restrictFrame_supp.trans
    (inter_eq_self_of_subset_right (range_subset_iff.mpr c.mem))

lemma CompactFraming.sweep (o : Orientation.Field M) (tw : CompactFraming M w)
    (P : Frame M → Prop) (R : Frame M → M.X → Prop) (base : P w)
    (step : ∀ v, CompactFraming M v → TangleCategory.support v = TangleCategory.support w → P v →
      ∀ f, OrientedLoop o v f →
      ∃ u, CompactFraming M u ∧ TangleCategory.support u = TangleCategory.support w ∧ P u ∧
        ∀ x, x ∈ range f ∨ R v x → R u x) :
    ∃ u, CompactFraming M u ∧ TangleCategory.support u = TangleCategory.support w ∧ P u ∧ ∀ x ∈ TangleCategory.support w, R u x := by
  have aux (S : Finset (Set M.X))
      (sub : (S : Set _) ⊆ connectedComponentIn (TangleCategory.support w) '' TangleCategory.support w) :
      ∃ u, CompactFraming M u ∧ TangleCategory.support u = TangleCategory.support w ∧ P u ∧
        ∀ K ∈ S, ∀ x ∈ K, R u x := by
    classical
    induction S using Finset.induction with
    | empty => exact ⟨w,tw,rfl,base,by simp⟩
    | @insert K S _ ih =>
      rw [Finset.coe_insert, insert_subset_iff] at sub
      obtain ⟨v, t, e, p, r⟩ := ih sub.2
      obtain ⟨⟨x, m, rfl⟩, _⟩ := sub
      obtain ⟨f, c, b⟩ := t.orientedLoop o (e.symm ▸ m)
      obtain ⟨u, t', e', p', k⟩ := step v t e p f c
      refine ⟨u, t', e', p', ?_⟩
      simp only [Finset.forall_mem_insert]
      exact ⟨fun y n => k y (.inl (by rw [c.component t b, e]; exact n)),
        fun _ i y n => k y (.inr (r _ i y n))⟩

  have fin := tw.closedCurve.curveSet.finite
  obtain ⟨u, t, e, p, r⟩ := aux fin.toFinset (by rw [fin.coe_toFinset])
  exact ⟨u, t, e, p, fun x m =>
    r _ (fin.mem_toFinset.mpr ⟨x, m, rfl⟩) x (mem_connectedComponentIn m)⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3} {o : Orientation.Field M} {w v u : Frame M} {f : Circle → M.X}
    {a : Ribbon M}

lemma SameOrientation.refl (w : Frame M) : SameOrientation w w :=
  ⟨rfl, fun _ => SameNormalOrientation.refl _⟩

lemma SameOrientation.swap (e : SameOrientation w v) : SameOrientation v w :=
  ⟨e.supp.symm, fun _ => SameNormalOrientation.symm (e.same _)⟩

lemma SameOrientation.thenL (e : SameOrientation w v) (d : SameOrientation v u) :
    SameOrientation w u :=
  ⟨e.supp.trans d.supp, fun _ => SameNormalOrientation.trans (e.same _) (d.same _)⟩

def revertAlong (w : Frame M) (f : Circle → M.X) :=
  piecewiseFrame (range f) (reverse w) w

lemma supp_revert : TangleCategory.support (revertAlong w f) = TangleCategory.support w :=
  piecewiseFrame_same _ (supp_reverse _)

lemma compactFraming_revert [T2Space M.X] (tw : CompactFraming M w) (c : OrientedLoop o w f) :
    CompactFraming M (revertAlong w f) :=
  tw.reverse.seamed tw
    ((c.wedge tw).bySet (supp_reverse _).symm) (c.wedge tw)

lemma OrientedLoop.revertAlong_rev (c : OrientedLoop o w f) :
    OrientedLoop o (revertAlong w f) (fun t => f t⁻¹) :=
  c.rev.frame (by rintro _ ⟨_, rfl⟩; exact (piecewiseFrame_in _ _ _ (mem_range_self _)).symm)

lemma Ribbon.CompatibleFrame.revAlong (h : a.CompatibleFrame w) (f) :
    a.CompatibleFrame (revertAlong w f) := by
  refine ⟨supp_revert.trans h.supp, fun x m => ?_⟩
  rw [revertAlong]
  by_cases n : x ∈ range f
  · rw [piecewiseFrame_in _ _ _ n, reverse_apply, flip_fst]
    exact h.good x m
  rw [piecewiseFrame_out _ _ _ n]
  exact h.good x m

inductive ReversalSequence (o : Orientation.Field M) : Frame M → Frame M → Prop
  | refl (w : Frame M) : ReversalSequence o w w
  | tail {w v : Frame M} {f : Circle → M.X} (prev : ReversalSequence o w v) (c : OrientedLoop o v f) :
      ReversalSequence o w (revertAlong v f)

namespace ReversalSequence

lemma compatibleFrame (h : ReversalSequence o w v) (x : a.CompatibleFrame w) :
    a.CompatibleFrame v := by
  induction h with
  | refl => exact x
  | tail _ _ ih => exact ih.revAlong _

variable [T2Space M.X]

lemma compactFraming (h : ReversalSequence o w v) (tw : CompactFraming M w) :
    CompactFraming M v := by
  induction h with
  | refl => exact tw
  | tail _ c ih => exact compactFraming_revert ih c

lemma align (o : Orientation.Field M) (tw : CompactFraming M w) (tv : CompactFraming M v)
    (e : TangleCategory.support w = TangleCategory.support v) :
    ∃ u, ReversalSequence o w u ∧ SameOrientation u v := by
  obtain ⟨u, t, b, h, r⟩ :=
    tw.sweep o (ReversalSequence o w) (fun z x => SameNormalOrientation (z x) (v x))
    (.refl _) (by
      intro z tz b h f c
      rcases orientedLoop_cases o tv c.embeddedArc (fun t => (b.trans e) ▸ c.mem t) with j|j
      · refine ⟨z, tz, b, h, ?_⟩
        rintro x (⟨t,rfl⟩|p)
        · exact (c.head t).sameNormalOrientation (j.head t)
        · exact p
      refine ⟨_, compactFraming_revert tz c, supp_revert.trans b, h.tail c, ?_⟩
      intro x p
      by_cases m : x ∈ range f
      · obtain ⟨t, rfl⟩ := m
        simpa using (c.revertAlong_rev.head t⁻¹).sameNormalOrientation (j.head _)
      rw [revertAlong, piecewiseFrame_out _ _ _ m]
      exact p.resolve_left m)
  refine ⟨u, h, b.trans e, fun x => ?_⟩
  by_cases m : x ∈ TangleCategory.support w
  · exact r x m
  rw [zero_of_off (show x ∉ TangleCategory.support u from b.symm ▸ m), zero_of_off (show x ∉ TangleCategory.support v from e ▸ m)]
  exact SameNormalOrientation.refl _

omit [T2Space M.X] in
lemma force (o : Orientation.Field M) (tw : CompactFraming M w)
    (p : EmbeddedArc M .loop f) (q : ∀ t, f t ∈ TangleCategory.support w) :
    ∃ u, ReversalSequence o w u ∧ OrientedLoop o u f := by
  rcases orientedLoop_cases o tw p q with c|c
  · exact ⟨_, .refl _, c⟩
  exact ⟨_, .tail (.refl w) c, by simpa using c.revertAlong_rev⟩

end ReversalSequence

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

private lemma shrink {S : Set (Skein.Euclidean 2)} (s : S ∈ 𝓝 0) :
    ∃ g : Skein.Euclidean 2 → Skein.Euclidean 2, g 0 = 0 ∧ range g ⊆ S ∧ Injective g ∧
      Manifold.Orientation.PreservesOrientation (Manifold.Collars.euclidean 2).orientation
        (Manifold.Collars.euclidean 2).orientation g ∧
      derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) g 0 = (1 : PlaneEnd) := by
  obtain ⟨r, p, h⟩ := Metric.mem_nhds_iff.mp s
  let E := OpenPartialHomeomorph.univBall (0 : Skein.Euclidean 2) r
  have l (x) : x ∈ E.source := by simp [E]
  have t : E.target = Metric.ball 0 r :=
    OpenPartialHomeomorph.univBall_target _ p
  have D : ∀ x, LocalDiffeoAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) E x := by
    let A : PartialDiffeo (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) :=
      { E with
        contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
        contMDiffOn_invFun := by
          rw [t]
          exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
    exact fun x => localDiffeoAt_partialDiffeo A (l x)
  let L : PlaneEnd := derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) E 0
  have i := inverse_planeEnd (Q := L) (D 0).bij
  have lin (x) : SmoothAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) L.inverse x :=
    smoothAt_id.post _ L.inverse.contDiff _
  have der (x) :
      derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) L.inverse x =
        L.inverse := by
    refine (smoothAt_id.d_post L.inverse (TangleCategory.Euclidean 2).atlas.dim).trans ?_
    rw [d_id]; rfl
  let g := E ∘ L.inverse
  have a (x) : LocalDiffeoAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) g x :=
    (D _).comp ((lin x).localDiffeoAt_inj (by rw [der]; exact i.2.injective) rfl)
  have b :
      derivAt (TangleCategory.Euclidean 2) (TangleCategory.Euclidean 2) g 0 = (1 : PlaneEnd) := by
    refine ((D _).smoothAt.d_comp (lin 0)).trans ?_
    rw [der, map_zero]
    exact DFunLike.ext _ _ (fun x => i.2 x)

  have z : g 0 = 0 := by simp [g,E]
  refine ⟨g, z, range_subset_iff.mpr (fun x => h (t ▸ E.map_source (l _))),
    (show Injective E from fun _ _ => E.injOn (l _) (l _)).comp i.2.injective,
    ?_, b⟩
  refine Manifold.Orientation.PreservesOrientationAt.everywhere (x := (0 : Skein.Euclidean 2)) ?_ a
    (inferInstanceAs (PreconnectedSpace (Skein.Euclidean 2)))
  apply (a _).smoothAt.positive_iff.mpr
  erw [b, z]
  exact OrientedIso.id

abbrev orientedSolidTorus : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := SolidTorusChart
  orientation := solidTorusWindingNumber
  hausdorff := inferInstanceAs (T2Space (Circle × Skein.Euclidean 2))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × Skein.Euclidean 2))

variable {X : Manifold.Collars.OrientedManifold 3}

lemma OrientedLoop.place_solidTorus {w} {f} (c : OrientedLoop X.orientation w f)
    (tw : CompactFraming X.toOpenManifold w) {U} (u : U ∈ 𝓝ˢ (range f)) :
    ∃ P : Manifold.Collars.OrientedEmbedding orientedSolidTorus X, range P.f ⊆ U ∧
      (∀ t, P.f (t, 0) = f t) ∧
      (∀ t, pullFrame SolidTorusChart P.f w (t, 0) = .snd ℝ _ _) := by
  obtain ⟨D, d, e⟩ := c.tubularChart tw
  let K : Set (Circle × Skein.Euclidean 2) := univ ×ˢ {0}
  have h : InjOn D K := by
    rintro ⟨x, v⟩ ⟨_, hv⟩ ⟨y, r⟩ ⟨_, hr⟩
    change v = 0 at hv; change r = 0 at hr
    subst v r; rw [d.center, d.center]; exact fun z => Prod.ext (c.inj z) rfl
  obtain ⟨B, b, i⟩ := immersion_inj_near (A := SolidTorusChart) (B := X.toOpenManifold)
    (show IsCompact K from isCompact_univ.prod isCompact_singleton)
    (by rintro ⟨x, v⟩ ⟨_, hv⟩; change v = 0 at hv; subst v; exact (d.smoothAt_core x).immersionAt) h
  let T := {p | p ∈ B ∧ Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber X.orientation D p ∧ D p ∈ U}

  have l : K ⊆ interior T := by
    rintro ⟨x, v⟩ m
    have : v = 0 := m.2
    subst v
    have q : D (x, 0) ∈ range f := ⟨x, (d.center x).symm⟩
    exact mem_interior_iff_mem_nhds.mpr
      (inter_mem (nhds_le_nhdsSet m b) (inter_mem (d.pos x).eventually
        ((d.smoothAt_core x).continuous (nhds_le_nhdsSet q u))))
  obtain ⟨_, S, _, s, a, k, h⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior l
  obtain ⟨g, z, j, n, p, G⟩ := shrink (s.mem_nhds (k (mem_singleton _)))
  let F : SolidTorusChart.X → SolidTorusChart.X := Prod.map id g
  have r (x) : F (x, 0) = (x, 0) := Prod.ext rfl z
  have m (x) : F x ∈ T :=
    interior_subset (h ⟨a trivial, j (mem_range_self _)⟩)
  have pf :
      Manifold.Orientation.PreservesOrientation solidTorusWindingNumber solidTorusWindingNumber F :=
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).leftProd p
  have y : Injective F := injective_id.prodMap n
  let P : Manifold.Collars.OrientedEmbedding orientedSolidTorus X :=
    ⟨D ∘ F, Manifold.Orientation.positive_of fun x => (pf.pointwise x).comp (m x).2.1,
      fun x t h => y (i (m x).1 (m t).1 h)⟩
  refine ⟨P, range_subset_iff.mpr (fun x => (m x).2.2),
    fun x => (congrArg D (r x)).trans (d.center x), ?_⟩
  intro x

  have sf := LocalDiffeoAt.smoothAt (pf.regular (x, 0))
  refine (sf.pullFrame_comp (LocalDiffeoAt.smoothAt (m _).2.1.regular) w).symm.trans ?_
  rw [pullFrame_eq, r, e]
  have l := (smoothAt_snd (A := smoothCircle) (B := TangleCategory.Euclidean 2)).d_comp sf
  erw [d_snd] at l
  refine l.symm.trans ?_
  refine ((LocalDiffeoAt.smoothAt (p.regular _)).d_comp (smoothAt_snd (A := smoothCircle)
        (B := TangleCategory.Euclidean 2) (z := (x, 0)))).trans ?_
  erw [G, d_snd]
  rfl

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Manifold.Surface Skein TangleCategory
open SeparatingCut.Phases OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {M : OpenManifold 3}

/-- Change as chain of single-loop changes. -/
inductive Reframed (o : Orientation.Field M) : Frame M → Frame M → ℤ → Prop
  | empty {w} : CompactFraming M w → Reframed o w w 0
  | add {w v u k l f} :
    Reframed o w v k → Reframing o f v u l → Reframed o w u (k+l)

variable {o : Orientation.Field M} {w v u : Frame M} {k l : ℤ} {f : Circle → M.X}
    {a b : Ribbon M}

lemma Reframing.reframed (h : Reframing o f w v k) : Reframed o w v k := by
  simpa using Reframed.add (.empty h.before) h

lemma Ribbon.CompatibleFrame.piecewiseFrame (x : a.CompatibleFrame w) (y : a.CompatibleFrame v)
    (s) :
    a.CompatibleFrame (piecewiseFrame s w v) := by
  refine ⟨(piecewiseFrame_same s (x.supp.trans y.supp.symm)).trans y.supp, fun z m => ?_⟩
  by_cases n : z ∈ s
  · rw [piecewiseFrame_in _ _ _ n]; exact x.good z m
  rw [piecewiseFrame_out _ _ _ n]; exact y.good z m

namespace Reframed

lemma before (h : Reframed o w v k) : CompactFraming M w := by
  induction h <;> assumption

lemma after (h : Reframed o w v k) : CompactFraming M v := by
  cases h with
  | empty t => exact t
  | add _ i => exact i.after

lemma like (h : Reframed o w v k) : SameOrientation w v := by
  induction h with
  | empty => exact .refl _
  | add _ i ih => exact ih.thenL i.like

lemma trans (h : Reframed o w v k) (i : Reframed o v u l) : Reframed o w u (k+l) := by
  induction i with
  | empty => rwa [add_zero]
  | add _ j ih => rw [← add_assoc]; exact ih.add j

lemma symm (h : Reframed o w v k) : Reframed o v w (-k) := by
  induction h with
  | empty t => rw [neg_zero]; exact .empty t
  | add _ i ih => rw [neg_add_rev]; exact i.symm.reframed.trans ih

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma exists_relative_twist (o : Orientation.Field M) (tw : CompactFraming M w)
    (tv : CompactFraming M v)
    (e : SameOrientation w v) :
    ∃ k, Reframed o w v k ∧ (∀ a : Ribbon M, a.CompatibleFrame w → a.CompatibleFrame v → k =
        0) := by
  let P (z) := ∃ k, Reframed o w z k ∧
    (∀ a : Ribbon M, a.CompatibleFrame w → a.CompatibleFrame v → a.CompatibleFrame z ∧ k = 0)
  have base : P w := ⟨0, .empty tw, fun _ x _ => ⟨x, rfl⟩⟩
  obtain ⟨z, _, b, ⟨k, h, p⟩, r⟩ := tw.sweep o P (fun z x => z x = v x) base (by
    rintro z tz b ⟨k, h, p⟩ f c
    have d := h.like.swap.thenL e
    have cv := c.like tv d
    let u := piecewiseFrame (range f) v z
    have tu := tv.seamed tz (cv.wedge tv) (c.wedge tz)

    obtain ⟨l, i⟩ := Reframing.exists_twist tz tu c (cv.frame (piecewiseFrame_in _ _ _).symm)
      (piecewiseFrame_out _ _ _).symm
    refine ⟨u, tu, (piecewiseFrame_same _ d.supp.symm).trans b,
      ⟨k+l, h.add i, fun a x y => ?_⟩, fun x m => ?_⟩
    · obtain ⟨j, rfl⟩ := p a x y
      have q := y.piecewiseFrame j (range f)
      exact ⟨q, by rw [i.same_fit j q, zero_add]⟩
    · by_cases n : x ∈ range f
      · exact piecewiseFrame_in _ _ _ n
      exact (piecewiseFrame_out _ _ _ n).trans (m.resolve_left n))
  have eq : z = v := by
    ext1 x
    by_cases m : x ∈ TangleCategory.support w
    · exact r x m
    exact (zero_of_off (b.symm ▸ m)).trans (zero_of_off (e.supp ▸ m)).symm
  exact ⟨k, eq ▸ h, fun a x y => (p a x y).2⟩

end Reframed

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma whole_change (o : Orientation.Field M) (tw : CompactFraming M w) (tv : CompactFraming M v)
    (e : TangleCategory.support w = TangleCategory.support v) :
    ∃ u k, ReversalSequence o w u ∧ Reframed o u v k ∧
      ∀ a : Ribbon M, a.CompatibleFrame w → a.CompatibleFrame v → k = 0 := by
  obtain ⟨u, h, d⟩ := ReversalSequence.align o tw tv e
  obtain ⟨k, i, r⟩ := Reframed.exists_relative_twist o (h.compactFraming tw) tv d
  exact ⟨u, k, h, i, fun _ x y => r _ (h.compatibleFrame x) y⟩

lemma Ribbon.frame_pair (o : Orientation.Field M) (e : a.s = b.s) :
    ∃ k w v, a.CompatibleFrame w ∧ b.CompatibleFrame v ∧ Reframed o w v k := by
  obtain ⟨w, t, x⟩ := a.orient o
  obtain ⟨v, s, y⟩ := b.orient o
  obtain ⟨u, k, h, i, _⟩ := whole_change o t s
    (x.compatibleFrame.supp.trans (e.trans y.compatibleFrame.supp.symm))
  exact ⟨k, u, v, h.compatibleFrame x.compatibleFrame, y.compatibleFrame, i⟩

lemma Ribbon.orient_force (o : Orientation.Field M) (p : EmbeddedArc M .loop f)
    (q : ∀ t, f t ∈ a.s) :
    ∃ w, CompactFraming M w ∧ a.CompatibleFrame w ∧ OrientedLoop o w f := by
  obtain ⟨_, t, x⟩ := a.orient o
  obtain ⟨_, h, c⟩ := ReversalSequence.force o t p (fun _ => x.compatibleFrame.supp.symm ▸ q _)
  exact ⟨_, h.compactFraming t, h.compatibleFrame x.compatibleFrame, c⟩

lemma Ribbon.Twist.frame_pair (h : Ribbon.Twist o a b k) :
    ∃ w v, a.CompatibleFrame w ∧ b.CompatibleFrame v ∧ Reframed o w v k := by
  obtain ⟨e, D, pos, inj, m, off, X, Y, r, s, x, y, ek⟩ := h
  let f : Circle → M.X := fun t => D (t, 0)
  have turr : TubularChart o f D := ⟨fun _ => rfl, pos⟩
  have p : EmbeddedArc M .loop f := ⟨fun _ _ => turr.imm _, inj.injOn⟩
  obtain ⟨w, t, hw, c⟩ := orient_force o p m
  obtain ⟨v, tv, hv, cv⟩ := orient_force (a := b) o p (fun t => e ▸ m t)
  let u := piecewiseFrame (range f) v w
  have tu := tv.seamed t (cv.wedge tv) (c.wedge t)
  obtain ⟨l, i⟩ := Reframing.exists_twist t tu c (cv.frame (piecewiseFrame_in _ _ _).symm)
    (piecewiseFrame_out _ _ _).symm

  have hu : b.CompatibleFrame u := by
    refine ⟨i.like.supp.symm.trans (hw.supp.trans e), fun z n => ?_⟩
    unfold u
    by_cases j : z ∈ range f
    · rw [piecewiseFrame_in _ _ _ j]
      exact hv.good z n
    rw [piecewiseFrame_out _ _ _ j, ← off j]
    exact hw.good z (e.symm ▸ n)
  have cost := i.diff turr
  change FramedCurve.rotation (accent D u) = _ at cost
  rw [hu.spin_determines tu i.axis' turr s y,
    hw.spin_determines t c turr r x] at cost
  have eq : k = l := by rw [ek]; linear_combination - cost
  exact ⟨w, u, hw, hu, eq.symm ▸ i.reframed⟩

end

end OAI.Geometry.Skein.FramedCurve
