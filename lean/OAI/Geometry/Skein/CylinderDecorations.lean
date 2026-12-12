import OAI.Geometry.Skein.Cylinder.BoundaryPrisms
import OAI.Geometry.Skein.Cylinder.DisjointUnion

/-!
Boundary-compatible decorations extend over the infinite cylinder. Restricting to a band identifies
them with cylinder operations, also in parameter families.
-/

/-! Spatial interpretation of edge colors. -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

theorem boundary_collar (e : Cylinder.Boundary h Y) (x : Y.cylinder.bd.X × OpenUnit) :
    e.src.phases (Y.cylinder.body.innerCollar x).1 = (disjointUnion e.src e.tgt).phases x.1 := by
  rw [disjointUnion_L]
  rcases x with ⟨x | x, t⟩
  · rw [cylinder_rise_inl]; rfl
  · rw [cylinder_rise_inr]
    exact congrFun e.same.symm x

def Boundary.signature (e : Cylinder.Boundary h Y) : Background h Y.cylinder where
  boundary := disjointUnion e.src e.tgt
  phases := fun z => e.src.phases z.1
  regularBackground := e.src.regularBackground.comp (f := Prod.fst)
    continuous_fst.continuousOn (mapsTo_univ ..)
  trivialAtInfinity := atInfinity_cylinder.mpr (e.src.trivialAtInfinity.mono fun _ h _ => h.1)
  collar := .of_forall (boundary_collar e)

section
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

theorem BoundaryFamily.signature {e : P.X → Cylinder.Boundary h Y}
    (he : Cylinder.BoundaryFamily P s e) :
    BackgroundFamilyOn P s (fun p => (e p).signature) where
  boundary := disjointUnion_family he.src he.tgt
  regularBackground := he.src.regularBackground.comp (f := fun z : P.X × Y.cylinder.inside.X => (z.1, z.2.1))
    (continuous_fst.prodMk continuous_snd.fst).continuousOn (fun _ => id)
  trivialAtInfinity := atInfinity_cylinder.mpr (he.src.trivialAtInfinity.mono fun _ a _ p hp => (a p hp).1)
  collar := .of_forall fun x p _ => boundary_collar (e p) x

theorem BoundaryFamily.of_signature {e : P.X → Cylinder.Boundary h Y}
    (he : BackgroundFamilyOn P s (fun p => (e p).signature)) : Cylinder.BoundaryFamily P s e := by
  constructor
  · have cs := (inl (A := Y.toOpenManifold) (B := Y.toOpenManifold)).markedPoint_family he.boundary
    unfold Boundary.signature at cs
    simpa only [left_disjointUnion] using cs
  · have cs := (inr (A := Y.toOpenManifold) (B := Y.toOpenManifold)).markedPoint_family he.boundary
    unfold Boundary.signature at cs
    simpa only [right_disjointUnion] using cs

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {s : Set E}

theorem boundary_plotFilter {e : s → Cylinder.Boundary h Y} :
    BoundaryPiecewiseSmooth e ↔ ∀ᶠ p in plotFilter s, Cylinder.BoundaryFamily p.P p.s (e ∘ p.r) :=
  ⟨fun he => ((markedPoint_plotFilter.mp he.src).and (markedPoint_plotFilter.mp he.tgt)).mono fun _
      h => ⟨h.1, h.2⟩,
    fun h => ⟨markedPoint_plotFilter.mpr (h.mono fun _ k => k.src),
      markedPoint_plotFilter.mpr (h.mono fun _ k => k.tgt)⟩⟩

theorem BoundaryPiecewiseSmooth.signature {e : s → Cylinder.Boundary h Y}
    (he : BoundaryPiecewiseSmooth e) :
    BackgroundPlot (fun p => (e p).signature) :=
  signature_plotFilter.mpr ((boundary_plotFilter.mp he).mono fun _ k => k.signature)

theorem BoundaryPiecewiseSmooth.of_signature {e : s → Cylinder.Boundary h Y}
    (he : BackgroundPlot (fun p => (e p).signature)) : BoundaryPiecewiseSmooth e :=
  boundary_plotFilter.mpr ((signature_plotFilter.mp he).mono fun _ k => .of_signature k)

end

theorem Boundary.signature_injective : Injective (Boundary.signature (Y := Y) (h := h)) := by
  intro e e' eq
  have h : disjointUnion e.src e.tgt = disjointUnion e'.src e'.tgt :=
    congrArg Background.boundary eq
  apply Cylinder.Boundary.ext
  · rw [← left_disjointUnion e.src e.tgt, h, left_disjointUnion]
  · rw [← right_disjointUnion e.src e.tgt, h, right_disjointUnion]

theorem Boundary.signature_surjective : Surjective (Boundary.signature (Y := Y) (h := .bare)) := by
  intro b
  exact ⟨.bare
    ((inl (A := Y.toOpenManifold) (B := Y.toOpenManifold)).points b.boundary.points)
    ((inr (A := Y.toOpenManifold) (B := Y.toOpenManifold)).points b.boundary.points),
    Background.unphased_ext (split_plus (A := Y.toOpenManifold) (B := Y.toOpenManifold) b.boundary.points)⟩

def Boundary.signatureEquiv (Y : Manifold.Collars.OrientedManifold 2) :
    Cylinder.Boundary .bare Y ≃ Background .bare Y.cylinder :=
  Equiv.ofBijective _ ⟨signature_injective, signature_surjective⟩

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

namespace Cylinder

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {k m n : ℕ}

abbrev straightR : OpenManifold 1 := { R with X := ℝ }

abbrev infiniteCylinder (Y : Manifold.Collars.OrientedManifold 2) : OpenManifold 3 :=
  Y.toOpenManifold.prod straightR

/-- West and east endpoint conditions, on a definite collar. -/
structure ConstantEnds (e : Cylinder.Boundary h Y) (a : Field (infiniteCylinder Y)) (d : ℝ) :
    Prop where
  west : ∀ z, z.2 ≤ -d → a z = gaugePull (infiniteCylinder Y) Prod.fst 1 e.src.field z
  east : ∀ z, d ≤ z.2 → a z = gaugePull (infiniteCylinder Y) Prod.fst 1 e.tgt.field z

theorem ConstantEnds.mono {e : Cylinder.Boundary h Y} {a : Field (infiniteCylinder Y)} {d d' : ℝ}
    (h : ConstantEnds e a d) (hdd' : d ≤ d') : ConstantEnds e a d' :=
  ⟨fun _ hw => h.west _ (hw.trans (neg_le_neg hdd')), fun _ he => h.east _ (hdd'.trans he)⟩

structure ExtendedDecoration (e : Cylinder.Boundary h Y) where
  field : Field (infiniteCylinder Y)
  phaseCondition : CompatibleField h (infiniteCylinder Y) (e.src.phases ∘ Prod.fst) field
  small : ∀ᶠ y in cocompact Y.X, ∀ x, field (y, x) = 0
  constantEnds : ∃ d, 0 < d ∧ d < 1 ∧ ConstantEnds e field d

structure ExtendedDecorationFamily (P : OpenManifold k) (s : Set P.X)
    {e : P.X → Cylinder.Boundary h Y}
    (a : ∀ p, ExtendedDecoration (e p)) : Prop where
  boundary : Cylinder.BoundaryFamily P s e
  phaseCondition : CompatibleFamily h P (infiniteCylinder Y) s (fun p => (e p).src.phases ∘ Prod.fst) (fun p => (a p).field)
  small : ∀ᶠ y in cocompact Y.X, ∀ p ∈ s, ∀ x, (a p).field (y, x) = 0
  constantEnds : ∃ d, 0 < d ∧ d < 1 ∧ ∀ p ∈ s, ConstantEnds (e p) (a p).field d

variable {P : OpenManifold k} {s : Set P.X}

/-- `CompatibleFamily` of ordinary pull along fixed submersion (at a point). -/
theorem phaseAt_fixed {A : OpenManifold m} {B : OpenManifold n}
    {a : P.X → Field B} {L : P.X → B.X → LocalPhases}
    (ha : CompatibleFamily h P B s L a)
    {f : A.X → B.X} {z : P.X × A.X} (hz : z.1 ∈ s)
    (hf : SmoothAt A B f z.2) (hs : Surjective (derivAt A B f z.2)) :
    FamilyCompatibleAt h P A s (fun p => L p ∘ f) (fun p => gaugePull A f 1 (a p))
      (Prod.fst ⁻¹' s) z := by
  have g := ha («over» (f ∘ Prod.snd) z) hz
  exact g.pull (G := 1) (area hz) (hf.comp smoothAt_snd).smoothGermWithin self_mem_nhdsWithin .refl
    (fun y => (g.regularFrame.surjective hz y).comp hs)

theorem surj_fst {A : OpenManifold m} {B : OpenManifold n} {z} :
    Surjective (derivAt (A.prod B) A Prod.fst z) := by
  rw [d_fst]; exact fun y => ⟨(y, 0), rfl⟩

theorem pullField_blank {A : OpenManifold m} {B : OpenManifold n}
    {a : Field B} {f : A.X → B.X} {x : A.X} (e : a (f x) = 0) :
    gaugePull A f 1 a x = 0 :=
  (gaugePull_mono (c := 0) e).trans (congrFun (gaugePull_zero _) _)

theorem ExtendedDecorationFamily.const {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    ExtendedDecorationFamily P s (fun _ => a) where
  boundary := ⟨.const _, .const _⟩
  phaseCondition := a.phaseCondition.const
  small := a.small.mono fun _ h _ _ => h
  constantEnds := let ⟨d, u, v, t⟩ := a.constantEnds; ⟨d, u, v, fun _ _ => t⟩

def ExtendedDecoration.through (d : PhasedTangle.Boundary h Y.toOpenManifold) :
    ExtendedDecoration (.unit d) where
  field := gaugePull (infiniteCylinder Y) Prod.fst 1 d.field
  phaseCondition z := (d.compatible z.1).pull smoothAt_fst (.of_forall fun _ => trivial) .refl
    (fun y => ((d.compatible z.1).regularFrame.surjective y).comp surj_fst)
  small := d.trivialAtInfinity.mono fun _ t _ => pullField_blank t.2
  constantEnds := ⟨1/2, by norm_num, by norm_num, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ExtendedDecorationFamily.through {d : P.X → PhasedTangle.Boundary h Y.toOpenManifold}
    (hd : BoundaryFamilyOn P s d) :
    ExtendedDecorationFamily P s (fun p => .through (d p)) where
  boundary := ⟨hd, hd⟩
  phaseCondition _ hz := phaseAt_fixed hd.compatible hz smoothAt_fst surj_fst
  small := hd.trivialAtInfinity.mono fun _ t _ hp _ => pullField_blank (t _ hp).2
  constantEnds := ⟨1/2, by norm_num, by norm_num, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Open band inclusion. -/
def bandIncl {Y : Manifold.Collars.OrientedManifold 2} (z : (cylinder Y).X) :
    (infiniteCylinder Y).X :=
  (z.1, z.2.val)

theorem band_here (x : Band) : LocalDiffeoAt openBand R Subtype.val x :=
  localDiffeoAt_val (A := R) ⟨Band, (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))⟩ x

theorem bandIncl_here (z : (cylinder Y).X) :
    LocalDiffeoAt (cylinder Y) (infiniteCylinder Y) bandIncl z :=
  localDiffeoAt_id.prod (band_here _)

theorem ExtendedDecoration.ext {e : Cylinder.Boundary h Y} {a b : ExtendedDecoration e}
    (h : a.field = b.field) :
    a = b := by
  cases a; cases b; congr

theorem ExtendedDecoration.west {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) (z)
    (hz : z.2 ≤ -1) :
    a.field z = gaugePull (infiniteCylinder Y) Prod.fst 1 e.src.field z :=
  let ⟨_, _, v, t⟩ := a.constantEnds
  t.west z (hz.trans (neg_le_neg v.le))

theorem ExtendedDecoration.east {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) (z)
    (hz : 1 ≤ z.2) :
    a.field z = gaugePull (infiniteCylinder Y) Prod.fst 1 e.tgt.field z :=
  let ⟨_, _, v, t⟩ := a.constantEnds
  t.east z (v.le.trans hz)

private theorem fromBoundary_extendedDecoration {e : Cylinder.Boundary h Y}
    {a : ExtendedDecoration e} {d : ℝ}
    (hs : ConstantEnds e a.field d)
    (z : Y.cylinder.bd.X × OpenUnit) (hz : z.2.val ≤ 1 - d) :
    MatchesBoundary Y.cylinder e.signature.boundary.field
      (gaugePull (cylinder Y) bandIncl 1 a.field) z := by
  rcases z with ⟨x|x,t⟩
  · apply (fromBoundary_inl ..).mpr
    exact (gaugePull_mono (hs.west _
      (show t.val - 1 ≤ -d by change t.val ≤ _ at hz; linarith))).trans
        (pullField_comp (bandIncl_here _).smoothAt smoothAt_fst _)
  · apply (fromBoundary_inr ..).mpr
    exact (gaugePull_mono (hs.east _
      (show d ≤ -(t.val - 1) by change t.val ≤ _ at hz; linarith))).trans
        (pullField_comp (bandIncl_here _).smoothAt smoothAt_fst _)

/-- Restrict to the open band. -/
def ExtendedDecoration.act {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    DecoratedTangle e.signature :=
  realize (a := gaugePull (cylinder Y) bandIncl 1 a.field)
    (fun z => (a.phaseCondition (bandIncl z)).pull (bandIncl_here z).smoothAt
        (.of_forall fun _ => trivial)
      .refl (fun y => ((a.phaseCondition _).regularFrame.surjective y).comp (bandIncl_here z).bij.2))
    (atInfinity_cylinder.mpr (a.small.mono fun _ t _ => pullField_blank (t _)))
    (by
      obtain ⟨d, u, v, t⟩ := a.constantEnds
      exact ⟨⟨1-d, by constructor <;> linarith⟩, fun _ hz => fromBoundary_extendedDecoration t _ hz.le⟩)

theorem ExtendedDecorationFamily.act {e : P.X → Cylinder.Boundary h Y}
    {a : ∀ p, ExtendedDecoration (e p)} (ha : ExtendedDecorationFamily P s a) :
    DecoratedTangleFamilyOn P s (fun p => (a p).act) where
  background := ha.boundary.signature
  compatible z hz := phaseAt_fixed ha.phaseCondition hz (bandIncl_here z.2).smoothAt (bandIncl_here z.2).bij.2
  trivialAtInfinity := atInfinity_cylinder.mpr (ha.small.mono fun _ t _ p hp => pullField_blank (t p hp _))
  collar := by
    obtain ⟨d, u, v, t⟩ := ha.constantEnds
    exact ⟨⟨1-d, by constructor <;> linarith⟩, fun _ hz p hp => fromBoundary_extendedDecoration (t p hp) _ hz.le⟩

theorem ExtendedDecoration.act_field {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    a.act.field = gaugePull (cylinder Y) bandIncl 1 a.field := rfl

theorem ExtendedDecoration.act_injective {e : Cylinder.Boundary h Y} :
    Injective (ExtendedDecoration.act (e := e)) := by
  intro a b hab
  refine ExtendedDecoration.ext (funext ?_)
  rintro ⟨y, x⟩
  rcases le_or_gt x (-1) with h|h
  · exact (a.west _ h).trans (b.west _ h).symm
  rcases le_or_gt 1 x with k|k
  · exact (a.east _ k).trans (b.east _ k).symm
  exact (gaugePull_cancel (g := 1) (bandIncl_here (Y := Y) (y, ⟨x, h, k⟩)).bij.2).mp
    (congrFun (congrArg DecoratedTangle.field hab) _)

theorem ExtendedDecoration.act_through (d : PhasedTangle.Boundary h Y.toOpenManifold) :
    (ExtendedDecoration.through d).act.field = gaugePull (cylinder Y) Prod.fst 1 d.field :=
  funext fun _ => pullField_comp (bandIncl_here _).smoothAt smoothAt_fst _

section Extend

variable {e : Cylinder.Boundary h Y}

private def toBand (z : Y.X × ℝ) : (cylinder Y).X :=
  (z.1, if h : -1 < z.2 ∧ z.2 < 1 then ⟨z.2, h⟩ else (0 : Band))

private theorem toBand_val (z : Y.X × ℝ) (hz : z.2 ∈ Band) :
    (toBand z).2.val = z.2 := by simp only [toBand, dite_eq_left (show -1 < z.2 ∧ _ from hz)]

private theorem toBand_left :
    toBand ∘ bandIncl (Y := Y) = id := by
  funext z
  exact Prod.ext rfl (Subtype.ext (toBand_val _ z.2.property))

private theorem toBand_here {z : Y.X × ℝ} (hz : z.2 ∈ Band) :
    LocalDiffeoAt (infiniteCylinder Y) (cylinder Y) toBand z :=
  (bandIncl_here (Y := Y) (z.1, ⟨z.2, hz⟩)).of_left (.of_forall (congrFun toBand_left))

private def extendEnds (a : DecoratedTangle e.signature) : Field (infiniteCylinder Y) :=
  fun z =>
    if z.2 ≤ -1 then gaugePull (infiniteCylinder Y) Prod.fst 1 e.src.field z
    else if 1 ≤ z.2 then gaugePull (infiniteCylinder Y) Prod.fst 1 e.tgt.field z
    else gaugePull (infiniteCylinder Y) toBand 1 a.field z

private theorem extendEnds_mid (a : DecoratedTangle e.signature) {z : Y.X × ℝ} (hz : z.2 ∈ Band) :
    extendEnds a z = gaugePull (infiniteCylinder Y) toBand 1 a.field z := by
  unfold extendEnds; rw [ite_eq_right hz.1.not_ge, ite_eq_right hz.2.not_ge]

private theorem bandIncl_extendEnds (a : DecoratedTangle e.signature) :
    gaugePull (cylinder Y) bandIncl 1 (extendEnds a) = a.field := by
  funext z
  have hz : (bandIncl z).2 ∈ Band := z.2.property
  exact (gaugePull_mono (extendEnds_mid a hz)).trans <|
    (pullField_comp (bandIncl_here z).smoothAt (toBand_here hz).smoothAt _).trans (by rw [toBand_left, gaugePull_id])

private theorem extendEnds_constantEnds (a : DecoratedTangle e.signature) {c : OpenUnit}
    (ha : ∀ z : Y.cylinder.bd.X × OpenUnit, z.2 < c → MatchesBoundary Y.cylinder
        e.signature.boundary.field a.field z) :
    ConstantEnds e (extendEnds a) (1-c.val/2) := by
  have c0 := c.property.1; have c1 := c.property.2
  constructor
  · rintro ⟨y, x⟩ hx
    change x ≤ _ at hx
    rcases le_or_gt x (-1) with h|h
    · unfold extendEnds; rw [ite_eq_left h]
    let u : OpenUnit := ⟨x+1, by constructor <;> linarith⟩
    let z : (cylinder Y).X := (y, ClosedBand.innerLeft u)
    rw [← show bandIncl z = (y, x) from Prod.ext rfl (add_sub_cancel_right ..),
      ← gaugePull_cancel (g := 1) (bandIncl_here z).bij.2, bandIncl_extendEnds,
      pullField_comp (bandIncl_here z).smoothAt smoothAt_fst]
    exact (fromBoundary_inl ..).mp (ha (Sum.inl y, u) (show x+1 < c.val by linarith))
  · rintro ⟨y, x⟩ hx
    change _ ≤ x at hx
    rcases le_or_gt 1 x with h|h
    · unfold extendEnds; rw [ite_eq_right (show ¬x ≤ -1 by linarith), ite_eq_left h]
    let u : OpenUnit := ⟨1-x, by constructor <;> linarith⟩
    let z : (cylinder Y).X := (y, ClosedBand.innerRight u)
    have ez : bandIncl z = (y, x) := Prod.ext rfl (show -(1-x-1) = x by ring)
    rw [← ez, ← gaugePull_cancel (g := 1) (bandIncl_here z).bij.2, bandIncl_extendEnds,
      pullField_comp (bandIncl_here z).smoothAt smoothAt_fst]
    exact (fromBoundary_inr ..).mp (ha (Sum.inr y, u) (show 1-x < c.val by linarith))

end Extend

variable {e : P.X → Cylinder.Boundary h Y} {a : ∀ p, DecoratedTangle (e p).signature}

private theorem extendEndsFamily_constantEnds (ha : DecoratedTangleFamilyOn P s a) :
    ∃ d, 0 < d ∧ d < 1 ∧ ∀ p ∈ s, ConstantEnds (e p) (extendEnds (a p)) d := by
  obtain ⟨c, hc⟩ := ha.collar
  exact ⟨1-c.val/2, by linarith [c.property.2], by linarith [c.property.1],
    fun p hp => extendEnds_constantEnds (a p) (fun z hz => hc z hz p hp)⟩

private theorem extendEndsFamily_small (ha : DecoratedTangleFamilyOn P s a) :
    ∀ᶠ y in cocompact Y.X, ∀ p ∈ s, ∀ x, extendEnds (a p) (y, x) = 0 := by
  have he := BoundaryFamily.of_signature ha.background
  filter_upwards [he.src.trivialAtInfinity, he.tgt.trivialAtInfinity,
      atInfinity_cylinder.mp ha.trivialAtInfinity]
    with y hw he hm p hp x
  unfold extendEnds
  split
  · exact pullField_blank (hw p hp).2
  split
  · exact pullField_blank (he p hp).2
  · exact pullField_blank (hm _ p hp)

private theorem extendEndsFamily_phaseCondition (ha : DecoratedTangleFamilyOn P s a) :
    CompatibleFamily h P (infiniteCylinder Y) s (fun p => (e p).src.phases ∘ Prod.fst)
      (fun p => extendEnds (a p)) := by
  have he := BoundaryFamily.of_signature ha.background
  obtain ⟨d, _, hd, hs⟩ := extendEndsFamily_constantEnds ha
  intro z hz
  have par : ∀ᶠ w in fiberNhds s z, w.1 ∈ s := self_mem_nhdsWithin
  have tw :
      Tendsto (fun w : P.X × (infiniteCylinder Y).X => w.2.2) (fiberNhds s z) (𝓝 (z.2.2 : ℝ)) :=
    continuous_snd.snd.continuousWithinAt
  rcases le_or_gt z.2.2 (-1) with h|h
  · refine (phaseAt_fixed he.src.compatible hz smoothAt_fst surj_fst).congr (area hz) (.refl ..) ?_
    have hz : z.2.2 < -d := h.trans_lt (neg_lt_neg hd)
    filter_upwards [par, tw.eventually (gt_mem_nhds hz)] with w hw hx
    exact ((hs _ hw).west _ hx.le).symm
  rcases le_or_gt 1 z.2.2 with h'|h'
  · refine (phaseAt_fixed he.tgt.compatible hz smoothAt_fst surj_fst).congr (area hz)
      (.of_forall fun w => congrFun (e w.1).same _) ?_
    filter_upwards [par, tw.eventually (lt_mem_nhds (hd.trans_le h'))] with w hw hx
    exact ((hs _ hw).east _ hx.le).symm
  have hz' := toBand_here (Y := Y) (z := z.2) ⟨h, h'⟩
  refine (phaseAt_fixed ha.compatible hz hz'.smoothAt hz'.bij.2).congr (area hz) (.refl ..) ?_
  exact (tw.eventually (eventually_mem_set.mpr (Ioo_mem_nhds h h'))).mono
    fun w hw => (extendEnds_mid (a w.1) hw).symm

end Cylinder

namespace PhasedTangle

open Cylinder
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {k : ℕ} {P : OpenManifold k}
  {s : Set P.X}

def DecoratedTangle.flat {e : Cylinder.Boundary h Y} (a : DecoratedTangle e.signature) :
    ExtendedDecoration e where
  field := extendEnds a
  phaseCondition x := (extendEndsFamily_phaseCondition (P := straightR) (s := univ)
    (.const a) (0, x) trivial).fiberwise trivial (.of_forall fun _ => trivial)
  small := (extendEndsFamily_small (P := straightR) (s := univ)
    (.const a)).mono fun _ t => t 0 trivial
  constantEnds := by
    obtain ⟨d, h, k, l⟩ := extendEndsFamily_constantEnds (P := straightR) (s := univ) (.const a)
    exact ⟨d, h, k, l 0 trivial⟩

theorem DecoratedTangle.flat_decoratedTangle {e : Cylinder.Boundary h Y}
    (a : DecoratedTangle e.signature) :
    a.flat.act = a :=
  DecoratedTangle.ext (bandIncl_extendEnds a)

theorem DecoratedTangleFamilyOn.flat {e : P.X → Cylinder.Boundary h Y}
    {a : ∀ p, DecoratedTangle (e p).signature}
    (ha : DecoratedTangleFamilyOn P s a) : ExtendedDecorationFamily P s (fun p => (a p).flat) :=
  ⟨.of_signature ha.background, extendEndsFamily_phaseCondition ha, extendEndsFamily_small ha,
      extendEndsFamily_constantEnds ha⟩

end PhasedTangle

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {k : ℕ} {P : OpenManifold k}
  {s : Set P.X}

theorem Cylinder.ExtendedDecoration.act_extendedDecoration {e : Cylinder.Boundary h Y}
    (a : Cylinder.ExtendedDecoration e) :
    a.act.flat = a :=
  Cylinder.ExtendedDecoration.act_injective a.act.flat_decoratedTangle

def Cylinder.ExtendedDecoration.equiv (e : Cylinder.Boundary h Y) :
    Cylinder.ExtendedDecoration e ≃ DecoratedTangle e.signature :=
  ⟨Cylinder.ExtendedDecoration.act, DecoratedTangle.flat,
      Cylinder.ExtendedDecoration.act_extendedDecoration, DecoratedTangle.flat_decoratedTangle⟩

theorem Cylinder.extendedDecoration_family {e : P.X → Cylinder.Boundary h Y}
    {a : ∀ p, Cylinder.ExtendedDecoration (e p)} :
    Cylinder.ExtendedDecorationFamily P s a ↔ DecoratedTangleFamilyOn P s (fun p => (a p).act) :=
  ⟨Cylinder.ExtendedDecorationFamily.act,
      fun h => by simpa only [Cylinder.ExtendedDecoration.act_extendedDecoration] using h.flat⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {s : Set E} {t : Set F}

def Cylinder.ExtendedDecorationPiecewiseSmooth {e : s → Cylinder.Boundary h Y}
    (a : ∀ p, Cylinder.ExtendedDecoration (e p)) :
    Prop :=
  DecoratedTanglePlot (fun p => (a p).act)

theorem Cylinder.ExtendedDecorationPiecewiseSmooth.act {e : s → Cylinder.Boundary h Y}
    {a : ∀ p, Cylinder.ExtendedDecoration (e p)}
    (ha : Cylinder.ExtendedDecorationPiecewiseSmooth a) : DecoratedTanglePlot
      (fun p => (a p).act) := ha

theorem PhasedTangle.DecoratedTanglePlot.flat
    {e : s → Cylinder.Boundary h Y} {a : ∀ p, DecoratedTangle (e p).signature}
    (ha : DecoratedTanglePlot a) : Cylinder.ExtendedDecorationPiecewiseSmooth
      (fun p => (a p).flat) := by
  simpa only [Cylinder.ExtendedDecorationPiecewiseSmooth, DecoratedTangle.flat_decoratedTangle]

theorem Cylinder.extendedDecoration_plotFilter {e : s → Cylinder.Boundary h Y}
    {a : ∀ p, Cylinder.ExtendedDecoration (e p)} :
    Cylinder.ExtendedDecorationPiecewiseSmooth a ↔ ∀ᶠ p in Cylinder.plotFilter s,
      Cylinder.ExtendedDecorationFamily p.P p.s (fun x => a (p.r x)) := by
  simp only [Cylinder.ExtendedDecorationPiecewiseSmooth, Cylinder.act_plotFilter,
      Cylinder.extendedDecoration_family]

theorem Cylinder.ExtendedDecorationPiecewiseSmooth.through {d : s → PhasedTangle.Boundary h Y.toOpenManifold}
    (hd : BoundaryPlot d) :
    Cylinder.ExtendedDecorationPiecewiseSmooth (fun p => .through (d p)) :=
  Cylinder.extendedDecoration_plotFilter.mpr ((Cylinder.markedPoint_plotFilter.mp hd).mono fun _
      h => .through h)

end

end OAI.Geometry.Skein
