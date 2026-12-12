import OAI.Geometry.Skein.Cylinder.DisjointPlacements

/-!
Cylinder fields on disjoint unions restrict to the two summands. Boundary and cylinder extension
respect this decomposition and smooth parameter families.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {k l m n : ℕ} {h : PhaseMode} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X}
  {t : Set Q.X}
variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y Z : Manifold.Collars.OrientedManifold 2}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {D : Set E} {D' : Set F}

variable {A B : OpenManifold 2}

open Manifold.TangentOrientation.AtlasOrientation

theorem point_plus_inl (p : FramedPoints A) (q : FramedPoints B) :
    pullFrame A Sum.inl (p.ends q).w = p.w := by
  classical
  funext x
  apply ContinuousLinearMap.ext; intro v
  change (p.ends q).w (Sum.inl x) ((derivativeEquiv (A.atlas.localDiffeo_inl B.atlas x)) v) = _
  by_cases h : x ∈ p.sites
  · have hh : Sum.inl x ∈ (p.ends q).sites := Finset.inl_mem_disjSum.mpr h
    rw [FramedPoints.w, dite_eq_left hh, FramedPoints.w, dite_eq_left h]
    exact congrArg (p.atSite x h) ((derivativeEquiv (A.atlas.localDiffeo_inl B.atlas
            x)).symm_apply_apply v)
  · have hh : Sum.inl x ∉ (p.ends q).sites := mt Finset.inl_mem_disjSum.mp h
    rw [FramedPoints.w, dite_eq_right hh, FramedPoints.w, dite_eq_right h]; rfl

theorem point_plus_inr (p : FramedPoints A) (q : FramedPoints B) :
    pullFrame B Sum.inr (p.ends q).w = q.w := by
  classical
  funext x
  apply ContinuousLinearMap.ext; intro v
  change (p.ends q).w (Sum.inr x) ((derivativeEquiv (A.atlas.localDiffeo_inr B.atlas x)) v) = _
  by_cases h : x ∈ q.sites
  · have hh : Sum.inr x ∈ (p.ends q).sites := Finset.inr_mem_disjSum.mpr h
    rw [FramedPoints.w, dite_eq_left hh, FramedPoints.w, dite_eq_left h]
    exact congrArg (q.atSite x h) ((derivativeEquiv (A.atlas.localDiffeo_inr B.atlas
            x)).symm_apply_apply v)
  · have hh : Sum.inr x ∉ (p.ends q).sites := mt Finset.inr_mem_disjSum.mp h
    rw [FramedPoints.w, dite_eq_right hh, FramedPoints.w, dite_eq_right h]; rfl

theorem tail_sum {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {g : U ⊕ V → Prop}
    (hl : ∀ᶠ x in cocompact U, g (.inl x)) (hr : ∀ᶠ y in cocompact V, g (.inr y)) :
    ∀ᶠ z in cocompact (U ⊕ V), g z := by
  obtain ⟨K, hk, hi⟩ := mem_cocompact.mp hl
  obtain ⟨L, hL, hj⟩ := mem_cocompact.mp hr
  refine mem_cocompact.mpr ⟨_, (hk.image continuous_inl).union
    (hL.image continuous_inr), ?_⟩
  rintro (x | y) h
  · exact hi (fun e => h (Or.inl ⟨_, e, rfl⟩))
  · exact hj (fun e => h (Or.inr ⟨_, e, rfl⟩))

theorem fiber_const {A : OpenManifold m} {B : OpenManifold n} {f : A.X → B.X} {z : P.X × A.X}
    (hz : z.1 ∈ s) (hf : LocalDiffeoAt A B f z.2) :
    FiberwiseDiffeoAt P A B (fun y => f y.2) s z :=
  ⟨hz, (SmoothAt.comp (A := P.prod A) (f := Prod.snd) hf.smoothAt smoothAt_snd).smoothGermWithin,
      hf⟩

private def ifPhased (h : PhaseMode) {α : Type} [One α] (a : α) : α :=
  match h with
  | .bare => 1
  | .lifted => a

private def sumL (d : Boundary h A) (e : Boundary h B) : (A.sum B).X → LocalPhases :=
  ifPhased h (Sum.elim d.phases e.phases)

private def sumU (d : Boundary h A) (e : Boundary h B) : (A.sum B).X → Circle :=
  ifPhased h (Sum.elim d.phase e.phase)

private theorem sumL_eq (d : Boundary h A) (e : Boundary h B) :
    sumL d e = Sum.elim d.phases e.phases := by
  cases h
  · rw [sumL, Boundary.phases_one, Boundary.phases_one]
    funext z; cases z <;> rfl
  · rfl

private theorem sumU_eq (d : Boundary h A) (e : Boundary h B) :
    sumU d e = Sum.elim d.phase e.phase := by
  cases h
  · rw [sumU, Boundary.u_one, Boundary.u_one]
    funext z; cases z <;> rfl
  · rfl

private abbrev sumField (d : Boundary h A) (e : Boundary h B) : Field (A.sum B) :=
  makeField (d.points.ends e.points).w (sumU d e)

private theorem sum_inl (d : Boundary h A) (e : Boundary h B) :
    gaugePull A Sum.inl 1 (sumField d e) = d.field := by
  rw [sumField, sumU_eq]
  exact Field.ext (point_plus_inl ..) (funext fun _ => div_one _)

private theorem sum_inr (d : Boundary h A) (e : Boundary h B) :
    gaugePull B Sum.inr 1 (sumField d e) = e.field := by
  rw [sumField, sumU_eq]
  exact Field.ext (point_plus_inr ..) (funext fun _ => div_one _)

private theorem phased_sum {d : P.X → Boundary h A} {e : P.X → Boundary h B}
    (hd : BoundaryFamilyOn P s d) (he : BoundaryFamilyOn P s e) :
    let M p := sumL (d p) (e p)
    let a p := sumField (d p) (e p)
    PhasedOn h P (A.sum B) s M a ∧ UniformAtInfinity P s (fun p z => M p z = 1 ∧ a p z = 0) := by
  intro M a
  have hl (x : A.X) : LocalDiffeoAt A (A.sum B) Sum.inl x := A.atlas.localDiffeo_inl B.atlas x
  have hr (x : B.X) : LocalDiffeoAt B (A.sum B) Sum.inr x := A.atlas.localDiffeo_inr B.atlas x
  constructor
  · rintro ⟨p,x|x⟩ hp
    · exact (markedPoint_phased hd (p, x) hp).pushforward (fiber_const hp (hl x))
        (funext fun _ => congrFun (sumL_eq ..) _) (funext fun _ => sum_inl ..)
    · exact (markedPoint_phased he (p, x) hp).pushforward (fiber_const hp (hr x))
        (funext fun _ => congrFun (sumL_eq ..) _) (funext fun _ => sum_inr ..)
  · refine tail_sum (hd.trivialAtInfinity.mono fun x hx p hp => ?_)
      (he.trivialAtInfinity.mono fun x hx p hp => ?_)
    · refine ⟨(congrFun (sumL_eq ..) _).trans (hx p hp).1, ?_⟩
      change sumField (d p) (e p) (Sum.inl x) = (0 : Field (A.sum B)) (Sum.inl x)
      rw [← gaugePull_cancel (g := 1) (hl x).bij.2, gaugePull_zero, sum_inl]
      exact (hx p hp).2
    · refine ⟨(congrFun (sumL_eq ..) _).trans (hx p hp).1, ?_⟩
      change sumField (d p) (e p) (Sum.inr x) = (0 : Field (A.sum B)) (Sum.inr x)
      rw [← gaugePull_cancel (g := 1) (hr x).bij.2, gaugePull_zero, sum_inr]
      exact (hx p hp).2

abbrev oneBase : Set ℝ := {(0 : ℝ)}

theorem phased_slice_base {G : OpenManifold m} {L : G.X → LocalPhases} {a : Field G}
    (ha : PhasedOn h R G oneBase (fun _ => L) (fun _ => a)) :
    RegularBackground h L univ :=
  ha.base.comp (f := fun x => ((0 : ℝ), x))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => rfl)

theorem phased_slice_phaseCondition {G : OpenManifold m} {L : G.X → LocalPhases} {a : Field G}
    (ha : PhasedOn h R G oneBase (fun _ => L) (fun _ => a)) :
    CompatibleField h G L a :=
  fun x => (ha.phaseCondition (_, x) rfl).fiberwise rfl (.of_forall fun _ => rfl)

def disjointUnion (d : Boundary h A) (e : Boundary h B) : Boundary h (A.sum B) where
  points := d.points.ends e.points
  phase := sumU d e
  phases := sumL d e
  regularBackground := phased_slice_base (phased_sum (.const d) (.const e)).1
  compatible := phased_slice_phaseCondition (phased_sum (.const d) (.const e)).1
  trivialAtInfinity := (phased_sum (P := R) (s := oneBase) (.const d) (.const e)).2.mono fun _ hz => hz _ rfl

theorem disjointUnion_L (d : Boundary h A) (e : Boundary h B) :
    (disjointUnion d e).phases = Sum.elim d.phases e.phases :=
  sumL_eq ..

theorem disjointUnion_u (d : Boundary h A) (e : Boundary h B) :
    (disjointUnion d e).phase = Sum.elim d.phase e.phase :=
  sumU_eq ..

theorem disjointUnion_inl (d : Boundary h A) (e : Boundary h B) :
    gaugePull A Sum.inl 1 (disjointUnion d e).field = d.field :=
  sum_inl ..

theorem disjointUnion_inr (d : Boundary h A) (e : Boundary h B) :
    gaugePull B Sum.inr 1 (disjointUnion d e).field = e.field :=
  sum_inr ..

theorem disjointUnion_family {d : P.X → Boundary h A} {e : P.X → Boundary h B}
    (hd : BoundaryFamilyOn P s d) (he : BoundaryFamilyOn P s e) :
    BoundaryFamilyOn P s (fun p => disjointUnion (d p) (e p)) :=
  ⟨(phased_sum hd he).1.base, (phased_sum hd he).1.phaseCondition, (phased_sum hd he).2⟩

structure PieceOf (A B : OpenManifold 2) where
  f : A.X → B.X
  localDiffeoAt (x) : LocalDiffeoAt A B f x
  closed : IsClosedEmbedding f

namespace PieceOf

def points (m : PieceOf A B) (q : FramedPoints B) : FramedPoints A where
  sites := q.sites.preimage m.f m.closed.injective.injOn
  atSite x h := (derivativeEquiv (m.localDiffeoAt x)).trans (q.atSite _ (Finset.mem_preimage.mp h))

theorem points_w (m : PieceOf A B) (q : FramedPoints B) :
    (m.points q).w = pullFrame A m.f q.w := by
  classical
  funext x
  apply ContinuousLinearMap.ext; intro v
  change (m.points q).w x v = q.w (m.f x) _
  by_cases h : m.f x ∈ q.sites
  · have hh : x ∈ (m.points q).sites := (Finset.mem_preimage (hf := m.closed.injective.injOn)).mpr h
    rw [FramedPoints.w, dite_eq_left hh, FramedPoints.w, dite_eq_left h]; rfl
  · have hh : x ∉ (m.points q).sites :=
      mt (Finset.mem_preimage (hf := m.closed.injective.injOn)).mp h
    rw [FramedPoints.w, dite_eq_right hh, FramedPoints.w, dite_eq_right h]; rfl

private theorem rests (m : PieceOf A B) (d : Boundary h B) :
    makeField (m.points d.points).w (d.phase ∘ m.f) = gaugePull A m.f 1 d.field :=
  Field.ext (points_w ..) (funext fun _ => (div_one _).symm)

private theorem phased_markedPoint (m : PieceOf A B) {d : P.X → Boundary h B}
    (hd : BoundaryFamilyOn P s d) :
    let L p := (d p).phases ∘ m.f
    let a p := makeField (m.points (d p).points).w ((d p).phase ∘ m.f)
    PhasedOn h P A s L a ∧ UniformAtInfinity P s (fun p y => L p y = 1 ∧ a p y = 0) := by
  intro L a
  rw [show a = _ from funext fun p => rests m (d p)]
  constructor
  · let F (y : P.X × A.X) := m.f y.2
    have hc : Continuous («over» F) :=
      continuous_fst.prodMk (m.closed.continuous.comp continuous_snd)
    refine PhasedOn.mk (hd.regularBackground.comp hc.continuousOn (fun _ => id)) ?_
    intro z hz
    exact FamilyCompatibleAt.pull (F := F) (G := 1)
      (hd.compatible («over» F z) hz) (area hz) (fiber_const hz (m.localDiffeoAt z.2)).smoothGermWithin
      (mem_of_superset self_mem_nhdsWithin (fun _ => id))
      GaugeAt.refl
      (fun hx => ((d z.1).compatible (F z)).regularFrame.surjective hx |>.comp (m.localDiffeoAt z.2).bij.2)
  · exact (m.closed.tendsto_cocompact.eventually hd.trivialAtInfinity).mono fun x hx p hp =>
      ⟨(hx p hp).1,
        (gaugePull_mono (c := 0) (hx p hp).2).trans (congrFun (gaugePull_zero _) x)⟩

def markedPoint (m : PieceOf A B) (d : Boundary h B) : Boundary h A where
  points := m.points d.points
  phase := d.phase ∘ m.f
  phases := d.phases ∘ m.f
  regularBackground := phased_slice_base (phased_markedPoint m (.const d)).1
  compatible := phased_slice_phaseCondition (phased_markedPoint m (.const d)).1
  trivialAtInfinity := (phased_markedPoint (P := R) (s := oneBase) m (.const d)).2.mono fun _ hz => hz _ rfl

theorem markedPoint_pullField (m : PieceOf A B) (d : Boundary h B) :
    (m.markedPoint d).field = gaugePull A m.f 1 d.field :=
  rests ..

theorem markedPoint_family (m : PieceOf A B) {d : P.X → Boundary h B}
    (hd : BoundaryFamilyOn P s d) :
    BoundaryFamilyOn P s (fun p => m.markedPoint (d p)) :=
  ⟨(phased_markedPoint m hd).1.base, (phased_markedPoint m hd).1.phaseCondition,
      (phased_markedPoint m hd).2⟩

theorem markedPoint_piecewiseSmooth (m : PieceOf A B) {d : D → Boundary h B} (hd : BoundaryPlot d) :
    BoundaryPlot (fun p => m.markedPoint (d p)) := by
  rw [markedPoint_plotFilter] at *
  exact hd.mono fun _ => m.markedPoint_family

end PieceOf

def inl : PieceOf A (A.sum B) where
  f := Sum.inl
  localDiffeoAt := A.atlas.localDiffeo_inl B.atlas
  closed := .inl

def inr : PieceOf B (A.sum B) where
  f := Sum.inr
  localDiffeoAt := A.atlas.localDiffeo_inr B.atlas
  closed := .inr

theorem left_plus (p : FramedPoints A) (q : FramedPoints B) :
    inl.points (p.ends q) = p :=
  spot_ext ((PieceOf.points_w ..).trans (point_plus_inl ..))

theorem right_plus (p : FramedPoints A) (q : FramedPoints B) :
    inr.points (p.ends q) = q :=
  spot_ext ((PieceOf.points_w ..).trans (point_plus_inr ..))

theorem split_plus (p : FramedPoints (A.sum B)) :
    (inl.points p).ends (inr.points p) = p := by
  apply spot_ext
  funext z
  cases z with
  | inl x =>
    have h : LocalDiffeoAt A (A.sum B) Sum.inl x := inl.localDiffeoAt x
    rw [← h.cancel, point_plus_inl, PieceOf.points_w]
    rfl
  | inr x =>
    have h : LocalDiffeoAt B (A.sum B) Sum.inr x := inr.localDiffeoAt x
    rw [← h.cancel, point_plus_inr, PieceOf.points_w]
    rfl

theorem plus_inj {p p' : FramedPoints A} {q q' : FramedPoints B} (e : p.ends q = p'.ends q') :
    p = p' ∧ q = q' := by
  constructor
  · exact (left_plus p q).symm.trans (e.symm ▸ left_plus p' q')
  · exact (right_plus p q).symm.trans (e.symm ▸ right_plus p' q')

theorem left_disjointUnion (d : Boundary h A) (e : Boundary h B) :
    inl.markedPoint (disjointUnion d e) = d :=
  Boundary.ext ((PieceOf.markedPoint_pullField ..).trans (disjointUnion_inl ..))
    (funext fun x => congrFun (disjointUnion_L ..) (Sum.inl x))

theorem right_disjointUnion (d : Boundary h A) (e : Boundary h B) :
    inr.markedPoint (disjointUnion d e) = e :=
  Boundary.ext ((PieceOf.markedPoint_pullField ..).trans (disjointUnion_inr ..))
    (funext fun x => congrFun (disjointUnion_L ..) (Sum.inr x))

theorem span_family {p q : P.X → Configuration Y}
    (hp : BoundaryFamilyOn P s (fun z => unphasedBoundary (p z))) (hq : BoundaryFamilyOn P s
        (fun z => unphasedBoundary (q z))) :
    BackgroundFamilyOn P s (fun z => unphasedBackground Y.cylinder ((p z).ends (q z))) :=
  BackgroundFamilyOn.of_unphased (disjointUnion_family hp hq).spots

theorem span_piecewiseSmooth {p q : D → Configuration Y}
    (hp : BoundaryPlot (fun z => unphasedBoundary (p z))) (hq : BoundaryPlot
        (fun z => unphasedBoundary (q z))) :
    BackgroundPlot (fun z => unphasedBackground Y.cylinder ((p z).ends (q z))) := by
  rw [signature_plotFilter]
  filter_upwards [markedPoint_plotFilter.mp hp, markedPoint_plotFilter.mp hq] with x hp hq
  exact span_family hp hq

theorem cylinder_rise_inl (x : Y.X) (t : OpenUnit) :
    Y.cylinder.body.innerCollar (Sum.inl x, t) = (x, ClosedBand.innerLeft t) :=
  Y.cylinder.body.inner.open_emb.injective (Y.cylinder.body.map_innerCollar (Sum.inl x, t))

theorem cylinder_rise_inr (x : Y.X) (t : OpenUnit) :
    Y.cylinder.body.innerCollar (Sum.inr x, t) = (x, ClosedBand.innerRight t) :=
  Y.cylinder.body.inner.open_emb.injective (Y.cylinder.body.map_innerCollar (Sum.inr x, t))

theorem atInfinity_cylinder {p : Y.cylinder.inside.X → Prop} :
    (∀ᶠ z in atInfinity Y.cylinder, p z) ↔ ∀ᶠ x in cocompact Y.X, ∀ t : Band, p (x, t) := by
  rw [eventually_atInfinity]
  constructor
  · rintro ⟨K, hk, hi⟩
    filter_upwards [(hk.image continuous_fst).compl_mem_cocompact] with x hx t
    exact hi (x, t) (mt (mem_image_of_mem Prod.fst) hx)
  · intro h
    obtain ⟨K, hk, hi⟩ := mem_cocompact.mp h
    exact ⟨K ×ˢ (univ : Set ClosedBand), hk.prod isCompact_univ,
      fun z hz => hi (fun he => hz ⟨he, trivial⟩) z.2⟩

theorem pullField_comp {G : OpenManifold m} {H : OpenManifold n} {I : OpenManifold k}
    {f : G.X → H.X} {g : H.X → I.X} {x : G.X}
    (hf : SmoothAt G H f x) (hg : SmoothAt H I g (f x)) (a : Field I) :
    gaugePull G f 1 (gaugePull H g 1 a) x = gaugePull G (g ∘ f) 1 a x := by
  rw [gaugePull_comp hf hg]
  rw [show ((1 : H.X → Circle) ∘ f) = 1 from rfl, mul_one]

private theorem cylinder_fromBoundary {i : Y.X → Y.cylinder.bd.X}
    (hi : Y.atlas.LocalDiffeo Y.cylinder.bd.atlas i)
    {v : OpenUnit → Band}
    (e : ∀ x t, Y.cylinder.body.innerCollar (i x, t) = (x, v t))
    (a : Field (Inner Y.cylinder)) (b : Field Y.cylinder.bd) (x : Y.X) (t : OpenUnit) :
    MatchesBoundary Y.cylinder b a (i x, t) ↔
    a (x, v t) = gaugePull (cylinder Y) Prod.fst 1 (gaugePull Y.toOpenManifold i 1 b) (x, v t) := by
  let G := Y.toOpenManifold.prod openUnitInterval
  let f : G.X → (CollarDomain Y.cylinder).X := Prod.map i id
  have hf : LocalDiffeoAt G (CollarDomain Y.cylinder) f (x, t) :=
    SmoothStructure.LocalDiffeo.prod hi unitIntervalAtlas.id_local _
  have hr := strip_here Y.cylinder (f (x, t))
  let g := Y.cylinder.body.innerCollar ∘ f
  have hg : LocalDiffeoAt G (cylinder Y) g (x, t) := LocalDiffeoAt.comp (f := f) hr hf
  have j : SmoothAt Y.toOpenManifold Y.cylinder.bd i x :=
    (show LocalDiffeoAt Y.toOpenManifold Y.cylinder.bd i x from hi x).smoothAt
  have rhs : gaugePull (cylinder Y) Prod.fst 1 (gaugePull Y.toOpenManifold i 1 b) =
      gaugePull (cylinder Y) (i ∘ Prod.fst) 1 b :=
    funext fun z => pullField_comp smoothAt_fst (LocalDiffeoAt.smoothAt (hi z.1)) b
  have ej : SmoothAt (cylinder Y) Y.cylinder.bd (i ∘ Prod.fst) (g (x, t)) := by
    rw [show g (x, t) = (x, v t) from e x t]
    exact j.comp smoothAt_fst
  change MatchesBoundary Y.cylinder b a (f (x, t)) ↔ _
  rw [MatchesBoundary, ← gaugePull_cancel (g := 1) hf.bij.2, pullField_comp hf.smoothAt hr.smoothAt,
      pullField_comp hf.smoothAt smoothAt_fst,
    rhs, ← show g (x, t) = _ from e x t, ← gaugePull_cancel (g := 1) hg.bij.2, pullField_comp hg.smoothAt ej]
  rw [show (i ∘ Prod.fst) ∘ g = Prod.fst ∘ f from
    funext fun z => congrArg (i ∘ Prod.fst) (e z.1 z.2)]

theorem fromBoundary_inl (p q : Endpoint h Y) (a : Field (Inner Y.cylinder)) (x : Y.X)
    (t : OpenUnit) :
    MatchesBoundary Y.cylinder (disjointUnion p q).field a (Sum.inl x, t) ↔
    a (x, ClosedBand.innerLeft t) = gaugePull (cylinder Y) Prod.fst 1 p.field
      (x, ClosedBand.innerLeft t) := by
  rw [cylinder_fromBoundary (Y.atlas.localDiffeo_inl Y.atlas) cylinder_rise_inl, disjointUnion_inl]

theorem fromBoundary_inr (p q : Endpoint h Y) (a : Field (Inner Y.cylinder)) (x : Y.X)
    (t : OpenUnit) :
    MatchesBoundary Y.cylinder (disjointUnion p q).field a (Sum.inr x, t) ↔
    a (x, ClosedBand.innerRight t) = gaugePull (cylinder Y) Prod.fst 1 q.field
      (x, ClosedBand.innerRight t) := by
  rw [cylinder_fromBoundary (Y.atlas.localDiffeo_inr Y.atlas) cylinder_rise_inr, disjointUnion_inr]

theorem boundary_cylinder {p : Y.cylinder.bd.X × OpenUnit → Prop} (l r : Y.X → Band → Prop)
    (hl : ∀ x t, p (Sum.inl x, t) ↔ l x (ClosedBand.innerLeft t))
    (hr : ∀ x t, p (Sum.inr x, t) ↔ r x (ClosedBand.innerRight t)) :
    (∀ᶠ z in nearBoundary Y.cylinder, p z) ↔
    (∀ᶠ t in atBot, ∀ x, l x t) ∧ (∀ᶠ t in atTop, ∀ x, r x t) := by
  have : Nonempty Band := ⟨0⟩
  rw [eventually_atBot, eventually_atTop]
  constructor
  · rintro ⟨d, hd⟩
    have d0 := d.2.1; have d1 := d.2.2
    constructor
    · refine ⟨⟨d.val/2 - 1, by constructor <;> linarith⟩, fun t ht x => ?_⟩
      change t.val ≤ d.val/2 - 1 at ht
      let u : OpenUnit := ⟨t.val + 1, by constructor <;> linarith [t.2.1]⟩
      rw [← show ClosedBand.innerLeft u = t from Subtype.ext (add_sub_cancel_right ..), ← hl]
      apply hd
      change t.val + 1 < d.val; linarith
    · refine ⟨⟨1 - d.val/2, by constructor <;> linarith⟩, fun t ht x => ?_⟩
      change 1 - d.val/2 ≤ t.val at ht
      let u : OpenUnit := ⟨1-t.val, by constructor <;> linarith [t.2.2]⟩
      have eq : ClosedBand.innerRight u = t := by
        apply Subtype.ext
        change -(1-t.val-1) = t.val
        ring
      rw [← eq, ← hr]
      apply hd
      change 1-t.val < d.val; linarith
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have a0 := a.2.1; have b1 := b.2.2
    have a1 := a.2.2; have b0 := b.2.1
    refine ⟨⟨min ((a.val+1)/2) ((1-b.val)/2),
      ⟨lt_min (by linarith) (by linarith),(min_le_left ..).trans_lt (by linarith)⟩⟩,?_⟩
    rintro ⟨x|x,t⟩ ht
    · change t.val < min _ _ at ht
      refine (hl x t).mpr (ha _ ?_ x)
      change t.val-1 ≤ a.val
      linarith [(lt_min_iff.mp ht).1]
    · change t.val < min _ _ at ht
      refine (hr x t).mpr (hb _ ?_ x)
      change b.val ≤ -(t.val-1)
      linarith [(lt_min_iff.mp ht).2]

end

end OAI.Geometry.Skein.Cylinder
