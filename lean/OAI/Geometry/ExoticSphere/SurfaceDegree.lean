import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms
import OAI.Geometry.Skein.EulerShift
import OAI.Topology.AlexanderSpanier.ProductEuler

/-!
The surface degree combines label weights with the Euler characteristic. It adds under stacking and
is preserved by insertion.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SurfaceDegree

open Set Function Filter _root_.Topology Manifold.Gluing Skein Skein.TangleCategory
open TopologicalSpace OAI.Topology.AlexanderSpanier

variable {K : BallOperations} {M : Manifold.Collars.CollaredPiece 2} {p : BoundaryPoints M}
  {a b c : Tangle M p}
  {W V : OrientedAmbient}

theorem degree_product {s : Films K a a} (h : ProductFilling s) : degree s = 0 := by
  have e : s.1.exteriorSurface = TangleCategory.support a.w ×ˢ (univ : Set OpenUnit) := by
    rw [s.1.exteriorSurface_openings, h.1, h.2, openings_nil, compl_empty, univ_inter]
    ext x
    exact (supp_fst (B := openUnitInterval) ..).trans
      (and_iff_left (mem_univ _)).symm
  have : ContractibleSpace OpenUnit :=
    (convex_Ioo ..).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
  have k := Euler.prod_hasEuler (tangle_hasEuler a)
    (Homeomorph.contractibleSpace (Homeomorph.Set.univ OpenUnit))
  have z : χ s.1.exteriorSurface = ((TangleCategory.support p.w).ncard : ℤ) / 2 := by rw [e]; exact k.2
  rw [degree, TangleCategory.Filling.degree, h.1, z]
  simp

def weight (l : List (LabelledBall K W)) : Bidegree :=
  (l.map (fun i => i.lbl.g)).sum

theorem degree_eq (b : TangleCategory.Filling K W) :
    b.degree = weight b.list + (0, -χ b.exteriorSurface) := rfl

theorem weight_append (l r : List (LabelledBall K W)) :
    weight (l ++ r) = weight l + weight r := by simp [weight]

theorem weight_cons (i : LabelledBall K W) (l : List (LabelledBall K W)) :
    weight (i :: l) = i.lbl.g + weight l := by simp [weight]

private abbrev mid : OpenUnit := ⟨1/2, by norm_num⟩

theorem range_lower_upper :
    range lower = Iio mid ∧ range upper = Ioi mid := by
  constructor
  · ext t; constructor
    · rintro ⟨u, rfl⟩; change u.val/2 < 1/2; linarith [u.prop.2]
    · intro (h : t.val < 1/2)
      refine ⟨⟨t.val*2, by constructor <;> linarith [t.prop.1]⟩, Subtype.ext ?_⟩
      simp [lower]
  · ext t; constructor
    · rintro ⟨u, rfl⟩; change 1/2 < (1+u.val)/2; linarith [u.prop.1]
    · intro (h : 1/2 < t.val)
      refine ⟨⟨t.val*2-1, by constructor <;> linarith [t.prop.2]⟩, Subtype.ext ?_⟩
      change (1+(t.val*2-1))/2 = t.val; ring

theorem profile_pos {f : OpenUnit → OpenUnit} (w : Manifold.Collars.IncreasingDiffeo)
    (h : ∀ t, (f t).val = w t.val) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation f ∧ IsOpenEmbedding f := by
  have k :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation f := by
    apply Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    rw [show Subtype.val ∘ f = w.fn ∘ Subtype.val from funext h]
    exact Manifold.Orientation.positive_pos_val.comp w.positive
  refine ⟨k, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact k.regular.contMDiff.continuous
  · intro x y e
    exact Subtype.ext (w.inj ((h x).symm.trans ((congrArg Subtype.val e).trans (h y))))
  · exact fun s hs => FramedFamily.LocalDiffeoAt.isOpen_image (A := openUnitInterval)
      (B := openUnitInterval) s hs
      (fun x _ => k.regular x)

theorem lower_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation lower ∧ IsOpenEmbedding lower :=
  profile_pos (Manifold.Collars.IncreasingDiffeo.affine (1/2) 0 (by norm_num)) (by intro t; dsimp [lower, Manifold.Collars.IncreasingDiffeo.affine]; ring)

theorem upper_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.openIntervalOrientation upper ∧ IsOpenEmbedding upper :=
  profile_pos (Manifold.Collars.IncreasingDiffeo.affine (1/2) (1/2) (by norm_num))
    (by intro t; dsimp [upper, Manifold.Collars.IncreasingDiffeo.affine]; ring)

end SurfaceDegree

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SurfaceDegree

open Set Function Filter _root_.Topology Manifold.Gluing Skein Skein.TangleCategory
open TopologicalSpace Skein.EulerShift OAI.Topology.AlexanderSpanier

variable {K : BallOperations} {L : FramedLink} {W : OrientedAmbient}
  {s t : TangleCategory.Filling K W}

def CompatibleShift (K : BallOperations) :=
  ∀ {n : ℕ} {l : Fin n → FramedLink} {L} (D : BallDiagram l L), K.qShift D = ballShift D

theorem surface_sphere {i : LabelledBall K W} (hi : i ∈ s.list) (x : ThreeSphere) :
    i.c x.val ∈ s.exteriorSurface ↔ x ∈ i.lbl.boundaryLink.sheet.support := by
  have m := Metric.sphere_subset_closedBall x.prop
  have h : i.c x.val ∈ s.exterior := (s.exterior_labelledBall hi ⟨_, m, rfl⟩).mpr
    (fun e => ne_of_lt (show dist x.val 0 < 1 from
      (i.c_opening (i.covers m)).mp e) x.prop)
  rw [Filling.exteriorSurface, mem_inter_iff, and_iff_right h, (near_cone s hi m).self_of_nhds]
  rw [← FramedLink.cone_radial i.lbl.boundaryLink 0 x, RadialCoordinates.radial_apply,
      Real.exp_zero, one_smul]

theorem map_eq_of_forall₂ {A B C : Type} {R : A → B → Prop} {l : List A} {m : List B}
    (h : List.Forall₂ R l m) (f : A → C) (g : B → C) (e : ∀ a b, R a b → f a = g b) :
    l.map f = m.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (e _ _ h) ih

theorem iUnion_eq_of_forall₂ {A B X : Type} {R : A → B → Prop} {l : List A} {m : List B}
    (h : List.Forall₂ R l m) (f : A → Set X) (g : B → Set X)
    (e : ∀ a b, R a b → f a = g b) :
    (⋃ a ∈ l, f a) = ⋃ b ∈ m, g b := by
  ext x
  have t : (∃ s ∈ l.map f, x ∈ s) ↔ (∃ s ∈ m.map g, x ∈ s) := by rw [map_eq_of_forall₂ h f g e]
  simpa using t

theorem items_weight {D : BallOperation K L} {f : AmbientSpace → W.X} {l} (h : D.Items f l) :
    weight l = ∑ i, D.g i := by
  unfold weight
  rw [← map_eq_of_forall₂ h D.g, List.finRange, List.map_ofFn, List.sum_ofFn]
  · rfl
  · exact fun _ _ e => (congrArg Label.g e.1).symm

theorem items_gaps {D : BallOperation K L} {f : AmbientSpace → W.X} {l} (h : D.Items f l) :
    openings l = f '' D.d.ballInteriors := by
  rw [openings, ← iUnion_eq_of_forall₂ h (fun i => f '' (D.d.ball i).inside)]

  · simp [PuncturedSurface.ballInteriors, image_iUnion]
  · intro i j e
    rw [EmbeddedBall.inside, InputBall.opening, ← image_comp]
    exact EqOn.image_eq (fun x hx =>
      (e.2 x (Metric.ball_subset_closedBall hx)).self_of_nhds)

theorem holes_subset_disk (D : BallOperation K L) : D.d.ballInteriors ⊆ disk 4 :=
  iUnion_subset fun i => (D.d.ball i).inside_sub.trans (D.d.interior i)

def outer (b : InputBall W) (D : BallOperation K L) : LabelledBall K W :=
  ⟨b, ⟨L, D.degree, D.value⟩⟩

variable {l m r : List (LabelledBall K W)} {b : InputBall W} {D : BallOperation K L}

theorem ball_out (hi : outer b D ∈ s.list) {y : AmbientSpace}
    (hy : y ∈ ballSurface D.d) (ho : y ∉ disk 4) :
    b.c y ∈ s.exteriorSurface :=
  let x : ThreeSphere := ⟨y, le_antisymm hy.2 (not_lt.mp ho)⟩
  (surface_sphere hi x).mpr ((mem_ballSurface_iff D.d x).mp hy)

theorem surface_insert
    (ls : s.list = r ++ (outer b D :: l))
    (lt : t.list = r ++ m ++ l)

    (it : D.Items b.c m)
    (off : EqOn s.w t.w b.openingᶜ)
    (inside : EqOn (pullFrame (TangleCategory.Euclidean 4) b.c t.w) D.d.surface.frame (disk 4)) :
    t.exteriorSurface = s.exteriorSurface ∪ b.c '' ballSurface D.d := by
  have hi : outer b D ∈ s.list := by rw [ls]; simp
  ext x
  by_cases hx : x ∈ b.opening
  swap
  · have e : x ∈ t.exteriorSurface ↔ x ∈ s.exteriorSurface := by
      have k : x ∉ openings m := by
        rw [items_gaps it]
        exact fun ⟨y, hy, h⟩ => hx ⟨y, holes_subset_disk D hy, h⟩
      rw [s.exteriorSurface_openings, t.exteriorSurface_openings, ls, lt, openings_append,
          openings_append, openings_append, openings_cons]
      have e : x ∈ TangleCategory.support s.w ↔ x ∈ TangleCategory.support t.w := by
        change s.w x ≠ 0 ↔ _
        rw [off hx]; rfl
      have k' : x ∉ (outer b D).opening := hx
      simp [k, k', e]
    rw [e, mem_union]
    exact (or_iff_left_of_imp (fun ⟨y, hy, h⟩ =>
      h ▸ ball_out hi hy (fun hv => hx ⟨y, hv, h⟩))).symm
  have sn : x ∉ s.exteriorSurface := fun v => s.exterior_avoids hi v.1 hx
  have dis := s.pair
  rw [ls, pair_append, pair_cons, balls_cons] at dis
  have nr : x ∉ openings r := fun v => disjoint_left.mp dis.2.2 (openings_subset v)
    (.inl (b.opening_subset hx))
  have nl : x ∉ openings l := fun v => disjoint_left.mp dis.2.1.1
    (b.opening_subset hx) (openings_subset v)

  obtain ⟨y, hy, rfl⟩ := hx
  have yc := Metric.ball_subset_closedBall hy
  have image (A : Set AmbientSpace) (hA : A ⊆ closedDisk 4) :
      b.c y ∈ b.c '' A ↔ y ∈ A :=
    ⟨fun ⟨z, hz, e⟩ => b.c.injOn (b.covers (hA hz)) (b.covers yc) e ▸ hz,
      fun hz => ⟨_, hz, rfl⟩⟩
  have q : b.c y ∈ TangleCategory.support t.w ↔ y ∈ D.d.surface.support :=
    by
      have hf : FramedFamily.LocalDiffeoAt (TangleCategory.Euclidean 4) W.toOpenManifold b.c y :=
        (b.pos y (b.covers yc)).choose
      refine (hf.supp_iff (b := t.w)).symm.trans ?_
      change _ ≠ _ ↔ _
      rw [inside hy]
      exact D.d.surface.frame_ne
  rw [mem_union, or_iff_right sn, image (ballSurface D.d) inter_subset_right,
      t.exteriorSurface_openings, lt,
    openings_append, openings_append, items_gaps it, mem_inter_iff, mem_compl_iff, mem_union, mem_union,
    or_iff_right nr, or_iff_left nl,
    image _ ((holes_subset_disk D).trans Metric.ball_subset_closedBall), q]
  exact and_comm.trans (and_iff_left yc).symm

theorem ball_meets (hi : outer b D ∈ s.list) :
    s.exteriorSurface ∩ (b.c '' ballSurface D.d) =
      b.c '' (Subtype.val '' L.sheet.support) := by
  ext x
  constructor
  · rintro ⟨m, y, hy, rfl⟩
    have ho : y ∉ disk 4 := fun hv => s.exterior_avoids hi m.1 ⟨_, hv, rfl⟩
    let z : ThreeSphere := ⟨y, le_antisymm hy.2 (not_lt.mp ho)⟩

    exact ⟨_, ⟨z, (mem_ballSurface_iff D.d z).mp hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨(surface_sphere hi z).mpr hz, _, (mem_ballSurface_iff D.d z).mpr hz, rfl⟩

theorem image_hole (b : InputBall W) {A : Set AmbientSpace} (h : A ⊆ closedDisk 4)
    {n : ℤ} (c : HasEuler A n) : HasEuler (b.c '' A) n :=
  hasEuler_homeomorph (b.c.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
    (h.trans b.covers) rfl) c

theorem hasEuler_ball_union [MetrizableSpace W.X]
    (hs : IsClosed s.exteriorSurface) (rs : FiniteCohomology s.exteriorSurface)
      (hi : outer b D ∈ s.list) :
    HasEuler (s.exteriorSurface ∪ b.c '' ballSurface D.d : Set W.X)
      (χ s.exteriorSurface + χ (ballSurface D.d)) := by
  have hc : IsCompact (b.c '' ballSurface D.d) :=
    D.d.compact_exterior.image_of_continuousOn (b.c.contMDiffOn_toFun.continuousOn.mono
      (inter_subset_right.trans b.covers))
  rw [← sub_zero (χ s.exteriorSurface + _)]
  apply (Euler.cover_closed hs hc.isClosed).union ⟨rs, rfl⟩
    (image_hole b inter_subset_right ⟨ballSurface_finiteCohomology _, rfl⟩)
  rw [ball_meets hi]
  exact image_hole _ (by rintro _ ⟨z, _, rfl⟩; exact Metric.sphere_subset_closedBall z.prop)
    (hasEuler_image IsEmbedding.subtypeVal (Topology.NeighborhoodRetract.euler_link L.sheet L.closed.isCompact))

theorem degree_insert [MetrizableSpace W.X] (q : CompatibleShift K)
    (hs : IsClosed s.exteriorSurface) (rs : FiniteCohomology s.exteriorSurface) (h : s.Insert t) :
    s.degree = t.degree := by
  obtain ⟨r, l, m, b, L, D, ls, lt, it, off, inside⟩ := h
  have hi : outer b D ∈ s.list := by rw [ls]; simp [outer]
  rw [degree_eq, degree_eq, ls, lt, surface_insert ls lt it off inside,
    (hasEuler_ball_union hs rs hi).2]
  simp only [weight_append, weight_cons, items_weight it, BallOperation.degree, outputDegree, q D.d,
      ballShift]
  apply Prod.ext
  · simp only [Prod.fst_add]; abel
  · simp only [Prod.snd_add]; abel

theorem degree_reco (h : List.Forall₂ LabelledBall.Reparametrizes s.list t.list)
    (e : EqOn s.w t.w s.exterior) : s.degree = t.degree := by
  have g : s.exterior = t.exterior :=
    congrArg (·ᶜ) (iUnion_eq_of_forall₂ h _ _ fun _ _ he => he.2.1)
  have v : s.exteriorSurface = t.exteriorSurface := by
    rw [Filling.exteriorSurface, Filling.exteriorSurface, ← g]
    ext x
    exact and_congr_right fun hx => by change s.w x ≠ 0 ↔ _; rw [e hx]; rfl
  have w : weight s.list = weight t.list :=
    congrArg List.sum <| map_eq_of_forall₂ h _ _ (by
      intro a b he
      obtain ⟨_, _, eb⟩ := he.2.2
      have z := congrArg Label.g eb.symm; exact z)
  rw [degree_eq, degree_eq, v, w]

theorem degree_mix {g : Bidegree} {x y : K.Label L g} (ls : s.list = relist l r b x)
    (lt : t.list = relist l r b y) (e : s.w = t.w) :
    s.degree = t.degree := by
  have v : s.exteriorSurface = t.exteriorSurface := by
    simp only [s.exteriorSurface_openings, t.exteriorSurface_openings, ls, lt, e, relist,
        openings_append, openings_cons]
  rw [degree_eq, degree_eq, v]
  simp only [ls, lt, relist, weight_append, weight_cons]

end SurfaceDegree

end

end OAI.Geometry.ExoticSphere
