import OAI.Geometry.ExoticSphere.Holonomy.MotionAndErasure

/-!
A signed embedding transports the centers and signs of framed strands and respects disjoint union.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TangentOrientation Set Function
  Filter _root_.Topology Skein.FramedFamily
open Skein.EnhancedSewing AnnularWords Skein.PhasedTangle
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {S : ι → Manifold.Collars.OrientedManifold 2}
  {T : Manifold.Collars.OrientedManifold 2}
variable {F : ι → ProductChart} {G : ProductChart} {h : PhaseMode}

namespace StrandPlacement
open Skein.TangleCategory

structure TransportsConfiguration (d : ∀ i, FiberEmbedding (S i) T)
    (c : ∀ i, Skein.TangleCategory.Configuration (S i)) (t : Skein.TangleCategory.Configuration T) :
      Prop where
  all (y) : y ∈ t.sites ↔ ∃ i : ι, ∃ x ∈ (c i).sites, (d i).base x = y
  «over» (i) : pullFrame (S i).toOpenManifold (d i).base t.w = (c i).w
  sign (i x) (hx : x ∈ (c i).sites) :
    positiveAt t ((d i).base x) = ((d i).flip ^^ positiveAt (c i) x)

lemma plus {S : Manifold.Collars.OrientedManifold 2} (c : Skein.TangleCategory.Configuration S) (x)
    (hx : x ∈ c.sites) :
    positiveAt c x = true ↔
      map (c.atSite x hx) 2 (S.orientation.field x) = standardOrientation 2 := by
  classical
  rw [positiveAt, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩

lemma sign_pushforward {S : Manifold.Collars.OrientedManifold 2} (f : FiberEmbedding S T)
    (c : Skein.TangleCategory.Configuration S) (t : Skein.TangleCategory.Configuration T) (x)
    (hx : x ∈ c.sites) (hy : f.base x ∈ t.sites)
    (e : t.atSite (f.base x) hy =
      (AtlasOrientation.derivativeEquiv (f.orientation.regular x)).symm.trans (c.atSite x hx)) :
    positiveAt t (f.base x) = (f.flip ^^ positiveAt c x) := by
  apply Bool.eq_iff_iff.mpr
  rw [plus _ _ hy, e, ← map_trans, map_symm,
    ← f.orientation.preserves x, Equiv.symm_apply_apply]
  cases f.flip
  · rw [Bool.false_xor, plus _ _ hx]
    rfl
  rw [Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, plus _ _ hx]
  change map _ 2 (-S.orientation.field x) = _ ↔ _
  rw [Manifold.TangentOrientation.map_neg]
  generalize map (c.atSite x hx) 2 (S.orientation.field x) = o
  exact ⟨fun h g => Module.Ray.ne_neg_self _ (g.trans h.symm),
    fun h => ((Orientation.eq_or_eq_neg (standardOrientation 2) o (by simp)).resolve_left (Ne.symm h)).symm⟩

def Clean (d : ∀ i, FiberEmbedding (S i) T) :=
  Pairwise fun i j => Disjoint (range (d i).base) (range (d j).base)

lemma clean_idx {d : ∀ i, FiberEmbedding (S i) T} (hd : Clean d) {i j} {x y}
    (e : (d i).base x = (d j).base y) : i = j := by
  by_contra n
  exact Set.disjoint_right.mp (hd n) (mem_range_self y) ⟨x, e⟩

lemma transportsConfiguration [Finite ι] (d : ∀ i, FiberEmbedding (S i) T) (hd : Clean d)
    (c : ∀ i, Skein.TangleCategory.Configuration (S i)) :
    ∃ t, TransportsConfiguration d c t := by
  classical
  have fin : {y | ∃ i : ι, ∃ x ∈ (c i).sites, (d i).base x = y}.Finite := by
    rw [ofPred_exists]
    exact finite_iUnion fun i =>
      ((c i).sites.finite_toSet.image (d i).base)
  let s := fin.toFinset
  let a (i : ι) (x) (hx : x ∈ (c i).sites) :=
    (AtlasOrientation.derivativeEquiv ((d i).orientation.regular x)).symm.trans ((c i).atSite x hx)
  have all (y) : y ∈ s ↔ ∃ i : ι, ∃ x ∈ (c i).sites, (d i).base x = y :=
    fin.mem_toFinset
  have framed (y) (hy : y ∈ s) : ∃ v, ∀ i x hx, (d i).base x = y → v = a i x hx := by
    obtain ⟨i, x, hx, rfl⟩ := (all y).mp hy
    refine ⟨a i x hx, fun j y hy e => ?_⟩
    cases clean_idx hd e
    cases (d _).inj e
    rfl

  choose v hv using framed
  let t : Skein.TangleCategory.Configuration T := ⟨s, v⟩
  have spot (i : ι) (x) : (d i).base x ∈ t.sites ↔ x ∈ (c i).sites := by
    rw [all]
    constructor
    · rintro ⟨j, y, hy, e⟩
      cases clean_idx hd e.symm
      rwa [← (d i).inj e]
    · exact fun h => ⟨_, _, h, rfl⟩
  refine ⟨t, all, ?_, fun i x hx =>
    sign_pushforward _ _ _ _ hx ((spot i x).mpr hx) (hv _ _ _ _ _ rfl)⟩
  intro i
  funext x
  rw [pullFrame_eq, FramedPoints.w, FramedPoints.w]
  by_cases hx : x ∈ (c i).sites
  · rw [dite_eq_left hx, dite_eq_left ((spot i x).mpr hx), show t.atSite = v from rfl,
        hv _ _ i x hx rfl]
    exact ContinuousLinearMap.ext fun z =>
      congrArg ((c i).atSite x hx)
        ((AtlasOrientation.derivativeEquiv ((d i).orientation.regular x)).symm_apply_apply z)
  · rw [dite_eq_right hx, dite_eq_right (mt (spot i x).mp hx)]
    rfl

abbrev field (G : ProductChart) (t : Skein.TangleCategory.Configuration G.surface) :=
  pullFrame G.cylinder.inside.toOpenManifold G.down t.w

lemma smooth_down (G : ProductChart) (x) :
    SmoothAt G.cylinder.inside.toOpenManifold G.surface.toOpenManifold G.down x :=
  (LocalDiffeoAt.smoothAt (G.rev.preservesOrientation.regular x)).snd

lemma string_leg {A : ProductChart} (f : FiberEmbedding A.surface G.surface)
    (t : Skein.TangleCategory.Configuration G.surface)
    (c : Skein.TangleCategory.Configuration A.surface)
    (hc : pullFrame A.surface.toOpenManifold f.base t.w = c.w) :
    pullFrame A.cylinder.inside.toOpenManifold (into A G f).f (field G t) = field A c := by
  have e : G.down ∘ (into A G f).f = f.base ∘ A.down := by
    funext x
    change (G.rev.f (G.chart.f _)).2 = _
    rw [G.rev_frame]
    exact f.base_eq (A.rev.f x).1 _
  unfold field
  funext x
  rw [← hc,
    (LocalDiffeoAt.smoothAt ((into A G f).preservesOrientation.regular x)).pullFrame_comp (smooth_down _ _),
    (smooth_down A x).pullFrame_comp (LocalDiffeoAt.smoothAt (f.orientation.regular _)), e]

structure Placement (d : ∀ i, FiberEmbedding (F i).surface G.surface)
    (x : ∀ i, PhasedTangle (nil h (F i).cylinder)) (y : PhasedTangle (nil h G.cylinder)) :
      Prop where
  «over» (i) :
    pullFrame (F i).cylinder.inside.toOpenManifold (into (F i) G (d i)).f y.tangle.w = (x i).tangle.w
  out (z) (hz : z ∉ ⋃ i, range (into (F i) G (d i)).f) : y.tangle.w z = 0

lemma Placement.field_eq {d : ∀ i, FiberEmbedding (F i).surface G.surface}
    {x : ∀ i, PhasedTangle (nil h (F i).cylinder)} {y : PhasedTangle (nil h G.cylinder)}
    (m : StrandPlacement.Placement d x y)
    {c : ∀ i, Skein.TangleCategory.Configuration (F i).surface}
      {t : Skein.TangleCategory.Configuration G.surface}
    (p : TransportsConfiguration d c t)
    (input : ∀ i, (x i).tangle.w = field (F i) (c i)) :
    y.tangle.w = field G t := by
  funext z
  by_cases hz : z ∈ ⋃ i, range (into (F i) G (d i)).f
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.mp hz
    refine (LocalDiffeoAt.cancel ((into (F i) G (d i)).preservesOrientation.regular w)).mp ?_
    rw [m.over, input, string_leg _ _ _ (p.over i)]
  rw [m.out z hz]
  obtain ⟨⟨a, b⟩, rfl⟩ := G.surjective z
  have ho : b ∉ t.sites := by
    intro h
    obtain ⟨i, v, _, e⟩ := (p.all b).mp h
    exact hz <| mem_iUnion.mpr ⟨i,(im_into ..).mpr ⟨v,e⟩⟩
  rw [StrandPlacement.field, pullFrame_eq, ProductChart.down, G.rev_frame, FramedPoints.w,
      dite_eq_right ho]
  rfl

lemma placement_op
    {d : ∀ i, FiberEmbedding (F i).surface G.surface}
    (w : Insertion (fun i => site (nil h (F i).cylinder)) (site (nil h G.cylinder)))
    (legs : ∀ i, w.placements i = into (F i) G (d i))
    (mist : w.insert (fun _ => decoratedTangle Skein.EnhancedSewing.emptyTangle) =
        decoratedTangle Skein.EnhancedSewing.emptyTangle)
    {x : ∀ i, PhasedTangle (nil h (F i).cylinder)} {y : PhasedTangle (nil h G.cylinder)}
    (out : w.insert (fun i => decoratedTangle (x i)) = decoratedTangle y) :
    StrandPlacement.Placement d x y where
  «over» i := by
    change pullFrame _ _ (decoratedTangle y).tangle.w = _
    rw [← legs, ← out, w.underlying_insert]
    exact w.pull_insertRaw _ i
  out z hz := by
    change (decoratedTangle y).tangle.w z =
      (decoratedTangle (Skein.EnhancedSewing.emptyTangle (M := G.cylinder) (h := h))).tangle.w z
    rw [← out, ← mist, w.underlying_insert, w.underlying_insert]
    exact w.insertRaw_eq_off _ _ (by simpa only [mem_compl_iff, legs] using hz)

end StrandPlacement

open StrandPlacement

lemma RealizesWord.placeFamily [Finite ι]
    {x : ∀ i, PhasedTangle (nil h (F i).cylinder)}
    {w : ι → Word h} {pt : ∀ i, Fin (w i).n → (F i).surface.X}
    (hx : ∀ i, RealizesWord (F i) (w i) (pt i) (x i))
    (d : ∀ i, FiberEmbedding (F i).surface G.surface)
    (hd : Clean d)
    {y : PhasedTangle (nil h G.cylinder)}
    (l : Placement d x y)
    {v : Word h} {r : Fin v.n → G.surface.X}
    (mark : ∀ i, Fin (w i).n → Fin v.n)
    (onto : ∀ k, ∃ i j, mark i j = k)
    (points : ∀ i j, r (mark i j) = (d i).base (pt i j))
    (sign : ∀ i j, v.sign (mark i j) = ((d i).flip ^^ (w i).sign j)) :
    RealizesWord G v r y := by
  choose c pew gl using hx
  obtain ⟨t, ht⟩ := transportsConfiguration d hd c
  have spotted (i) (j) : pt i j ∈ (c i).sites :=
    ((pew i).hit _).mpr (mem_range_self j)
  refine ⟨t, ⟨?_, ?_, ?_⟩, l.field_eq ht gl⟩
  · intro k h e
    obtain ⟨i, a, rfl⟩ := onto k
    obtain ⟨j, b, rfl⟩ := onto h
    rw [points, points] at e
    cases clean_idx hd e
    rw [(pew i).inj ((d i).inj e)]
  · intro z
    rw [ht.all]
    constructor
    · rintro ⟨i, x, hx, rfl⟩
      obtain ⟨j, rfl⟩ := ((pew i).hit x).mp hx
      exact ⟨_, points i j⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨i, j, rfl⟩ := onto k
      exact ⟨_, _, spotted i j, (points i j).symm⟩
  · intro k
    obtain ⟨i, j, rfl⟩ := onto k
    rw [sign, points, ht.sign _ _ (spotted i j), (pew i).sign]

variable {A B : ProductChart} {u v : Word h}
variable {x : PhasedTangle (nil h A.cylinder)} {y : PhasedTangle (nil h B.cylinder)}
variable {p : Fin u.n → A.surface.X} {q : Fin v.n → B.surface.X}

lemma RealizesWord.transport_along_embedding
    (hx : RealizesWord A u p x)
    (d : FiberEmbedding A.surface G.surface) (R : PhasedCategories)
    {v : Word h} {r : Fin v.n → G.surface.X}
    (m : Fin u.n ≃ Fin v.n)
    (points : ∀ i, r (m i) = d.base (p i))
    (sign : ∀ i, v.sign (m i) = (d.flip ^^ u.sign i)) :
    RealizesWord G v r ((R.emptyBoundaryOps.one h _ _ (into A G d)).obj x) := by
  let w := R.emptyBoundaryOps.one h _ _ (into A G d)
  exact placeFamily (fun _ : Unit => hx) (fun _ => d) (fun _ _ n => (n rfl).elim)
    (placement_op (phasedUnary w)
      (fun _ => (R.emptyBoundaryOps.unary_supported ..).1)
      (congrArg decoratedTangle (R.emptyBoundaryOps.unary_empty ..))
      rfl)
    (fun _ => m)
    (fun k => ⟨(), m.surjective k⟩)
    (fun _ => points)
    (fun _ => sign)

lemma RealizesWord.shift (hx : RealizesWord A u p x) (d : DirectEmbedding A G)
    (R : PhasedCategories) :
    RealizesWord G u (d.base ∘ p) ((d.unaryOperation R h).obj x) :=
  hx.transport_along_embedding d.toFiberEmbedding R (Equiv.refl _) (fun _ => rfl)
    (fun _ => by rw [d.direct, Bool.false_xor]; rfl)

lemma RealizesWord.join
    (hx : RealizesWord A u p x) (hy : RealizesWord B v q y)
    (e : SplitDirectEmbedding A B G) (R : PhasedCategories) :
    RealizesWord G (u.append v) (Fin.append (e.l.base ∘ p) (e.r.base ∘ q))
      ((e.two R h).obj x y) := by
  let L : Bool → ProductChart := both A B
  let w : Bool → Word h := both u v
  let rope : ∀ i, PhasedTangle (nil h (L i).cylinder) := both x y
  let pt : ∀ i, Fin (w i).n → (L i).surface.X := both p q
  let d : ∀ i, FiberEmbedding (L i).surface G.surface :=
    both e.l.toFiberEmbedding e.r.toFiberEmbedding
  have clean : Clean d := by
    rintro (_|_) (_|_) n
    · exact (n rfl).elim
    · exact e.disjointImages
    · exact e.disjointImages.symm
    · exact (n rfl).elim
  have gl : ∀ i, RealizesWord (L i) (w i) (pt i) (rope i) := both hx hy
  refine placeFamily gl d clean ?_ (both (Fin.castAdd _) (Fin.natAdd _)) ?_ ?_ ?_
  · let a := e.two R h
    obtain ⟨l, r, -⟩ := R.emptyBoundaryOps.binary_supported h _ _ _ e.toCylinderPlacement
    change a.leftEmbedding = into (L false) G (d false) at l
    change a.rightEmbedding = into (L true) G (d true) at r
    refine ⟨?_, ?_⟩
    · rintro (_|_)
      · rw [← l]
        exact a.underlying.innerL x.tangle y.tangle
      · rw [← r]
        exact a.underlying.innerR x.tangle y.tangle
    · intro z hz
      have mist :=
        congrArg (fun b => b.tangle.w z) (R.emptyBoundaryOps.binary_empty h _ _ _ e.toCylinderPlacement)
      have ho : z ∉ range a.leftEmbedding.f ∪ range a.rightEmbedding.f := by
        rw [l, r]
        exact fun h => hz (mem_iUnion.mpr (h.elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)))
      exact (a.underlying.outside _ _ _ _ ho).trans mist
  · exact Fin.addCases (fun i => ⟨false, i, rfl⟩) (fun i => ⟨true, i, rfl⟩)
  · rintro (_|_) i
    · exact Fin.append_left ..
    · exact Fin.append_right ..
  · rintro (_|_) i
    · change Fin.append _ _ _ = (e.l.flip ^^ u.sign i)
      rw [e.l.direct, Bool.false_xor]
      exact Fin.append_left ..
    · change Fin.append _ _ _ = (e.r.flip ^^ v.sign i)
      rw [e.r.direct, Bool.false_xor]
      exact Fin.append_right ..

end Holonomy

end

end OAI.Geometry.ExoticSphere
