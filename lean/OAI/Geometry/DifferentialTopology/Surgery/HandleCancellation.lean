import OAI.Geometry.DifferentialTopology.SphereDiffeomorphisms
import OAI.Geometry.DifferentialTopology.Surgery.StandardCrossings

/-!
A pair of framed attachments meeting in standard crossings has composite trace equal to a cylinder
up to boundary identification.
-/

/-! A descent criterion for an open smooth embedding from two pieces. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z W : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]

variable {U : Set X} {V : Set Y}
    {a : X → Z} {b : Y → Z}
    {p : X → W} {q : Y → W}

lemma glue_regular_maps [Nonempty W]
    (uo : IsOpen U) (vo : IsOpen V)
    (c : InjectiveRegularOn a U) (d : InjectiveRegularOn b V)
    (e : InjectiveRegularOn p U) (f : InjectiveRegularOn q V)
    (m : ∀ x ∈ U, ∀ y ∈ V, a x = b y ↔ p x = q y) :
    ∃ k : Z → W, InjectiveRegularOn k (a '' U ∪ b '' V) ∧ EqOn (k ∘ a) p U ∧ EqOn (k ∘ b) q V := by
  have w z : ∃ r, (∀ x ∈ U, a x = z → r = p x) ∧ ∀ y ∈ V, b y = z → r = q y := by
    by_cases i : z ∈ a '' U
    · obtain ⟨x, g, rfl⟩ := i
      exact ⟨_, fun y h eq => congr_arg p (c.inj g h eq.symm),
        fun y h eq => (m _ g _ h).mp eq.symm⟩
    by_cases j : z ∈ b '' V
    · obtain ⟨x, g, rfl⟩ := j
      exact ⟨_, fun y h eq => ((m _ h _ g).mp eq).symm,
        fun y h eq => congr_arg q (d.inj g h eq.symm)⟩
    exact ⟨Classical.choice inferInstance, fun y h eq => (i ⟨y, h, eq⟩).elim,
      fun y h eq => (j ⟨y, h, eq⟩).elim⟩
  choose k h l using w
  have hx : EqOn (k ∘ a) p U := fun x g => h _ x g rfl
  have hy : EqOn (k ∘ b) q V := fun y g => l _ y g rfl
  refine ⟨k, ⟨?_, ?_⟩, hx, hy⟩
  · rintro _ (⟨x,g,rfl⟩ | ⟨y,g,rfl⟩)
    · exact ((e.regularAt _ g).congr (hx.eventuallyEq_of_mem (uo.mem_nhds g))).of_comp
        (c.regularAt _ g)
    · exact ((f.regularAt _ g).congr (hy.eventuallyEq_of_mem (vo.mem_nhds g))).of_comp
        (d.regularAt _ g)
  · rintro _ (⟨x,g,rfl⟩ | ⟨x,g,rfl⟩) _ (⟨y,t,rfl⟩ | ⟨y,t,rfl⟩) z
    · exact congr_arg a (e.inj g t ((hx g).symm.trans (z.trans (hx t))))
    · exact (m _ g _ t).mpr ((hx g).symm.trans (z.trans (hy t)))
    · exact ((m _ t _ g).mpr ((hx t).symm.trans (z.symm.trans (hy g)))).symm
    · exact congr_arg b (f.inj g t ((hy g).symm.trans (z.trans (hy t))))

lemma isDiffeomorphism_of_cover
    (uo : IsOpen U) (vo : IsOpen V)
    (c : InjectiveRegularOn a U) (d : InjectiveRegularOn b V)
    (e : InjectiveRegularOn p U) (f : InjectiveRegularOn q V)
    (m : ∀ x ∈ U, ∀ y ∈ V, a x = b y ↔ p x = q y)
    (g : a '' U ∪ b '' V = univ)
    (h : p '' U ∪ q '' V = univ) [Nonempty W] :
    ∃ k : Z ≃ₜ W, IsDiffeomorphism ⇑k ∧ EqOn (k ∘ a) p U ∧ EqOn (k ∘ b) q V := by
  obtain ⟨k, c, d, e⟩ := glue_regular_maps uo vo c d e f m
  rw [g] at c
  have s : IsDiffeomorphism k := by
    refine ⟨fun z => c.regularAt _ trivial, injOn_univ.mp c.inj, ?_⟩
    rw [← range_eq_univ, ← image_univ, ← g, image_union, ← image_comp,
      ← image_comp, image_congr d, image_congr e, h]
  exact ⟨s.homeomorph, s, d, e⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : EquidimensionalMaps I (q+1) p M} {g : EquidimensionalMaps I (p+1) q M}

structure IdentifiesAttachments {A B I : Type}
    [TopologicalSpace A] [SmoothRetract A]
    [TopologicalSpace B] [SmoothRetract B] {k h : I → ℕ}
    (f : AttachingMaps k h A) (g : AttachingMaps k h B) (U : Set A) (j : A → B) : Prop where
  subset : range (attachingMap f) ⊆ U
  regular : InjectiveRegularOn j U
  intertwines : ∀ z, j (attachingMap f z) = attachingMap g z

abbrev openAttachingRegion (p q : ℕ) (t : ℝ) := {z : AttachingModel p q | ‖z.2‖ < t}

variable {s t : ℝ} [Unique I]

omit [CompactSpace M] [Finite I] in
lemma IdentifiesAttachments.resize
    {Z : Type} [TopologicalSpace Z] [SmoothRetract Z]
    {F : EquidimensionalMaps I p q Z} {G : EquidimensionalMaps I p q M} {j : Z → M} {U}
    (b : F default '' openAttachingRegion p q s ⊆ U)
    (w : InjectiveRegularOn j U)
    (e : EqOn (j ∘ F default) (G default) (openAttachingRegion p q s))
    (h : t ∈ Ioo 0 s) :
    IdentifiesAttachments (resized t F) (resized t G) U j := by
  have n (x : Ball q) : ‖t • x.val‖ < s := by
    rw [norm_smul, Real.norm_of_nonneg h.1.le]; nlinarith [x.le, h.1, h.2]
  refine ⟨range_subset_iff.mpr ?_, w, ?_⟩
  · rintro ⟨i, x, y⟩
    obtain rfl : i = default := Subsingleton.elim _ _
    exact b ⟨(x, _), n y, rfl⟩
  rintro ⟨i, x, y⟩
  obtain rfl : i = default := Subsingleton.elim _ _
  exact @e (x, _) (n y)

omit [CompactSpace M] [Finite I] in
lemma StandardCrossing.identifies_model [Nonempty M]
    (a : FramedAttachment f) (b : FramedAttachment g) (h : StandardCrossing f g s)
    (u : s ≤ 1) (m : t ∈ Ioo 0 s) :
    ∃ U r, IsOpen U ∧
      IdentifiesAttachments (resized t (lowerAttachmentMap I p q)) (resized t f) U r ∧
      IdentifiesAttachments (resized t (upperAttachmentMap I p q)) (resized t g) U r := by
  let a' := FramedAttachment.uniform (I := I) _ (entry_injectiveRegularOn (p := p) (q := q))
  have b' : FramedAttachment (upperAttachmentMap I p q) := by
    refine FramedAttachment.uniform upperChart ?_
    have c : IsDiffeomorphism (@Prod.swap (Sphere (p+1)) (Sphere (q+1))) :=
      ⟨fun _ => (smoothInverseAt_swap _).regularAt, (Equiv.prodComm _ _).bijective⟩
    exact entry_injectiveRegularOn.compWith (c.injectiveRegularOn _) (mapsTo_univ _ _)
  let C := openAttachingRegion (q+1) p s
  let D := openAttachingRegion (p+1) q s
  have o : IsOpen C := isOpen_lt continuous_snd.norm continuous_const
  have d : IsOpen D := isOpen_lt continuous_snd.norm continuous_const
  have c₀ : C ⊆ attachingRegion _ _ := fun _ k => le_trans (le_of_lt k) u
  have d₀ : D ⊆ attachingRegion _ _ := fun _ k => le_trans (le_of_lt k) u
  let l := (a'.attachingRegion_injectiveRegularOn (default : I)).mono c₀
  let v := (b'.attachingRegion_injectiveRegularOn default).mono d₀
  have i : ∀ x ∈ C, ∀ y ∈ D,
      lowerAttachmentMap I p q default x = upperAttachmentMap I p q default y ↔
        f default x = g default y := fun x (h1 : ‖x.2‖ < s) y (h2 : ‖y.2‖ < s) =>
    ((model_standardCrossing (I := I) (s := s)).crossing_eq h1.le h2.le).trans
      (h.crossing_eq h1.le h2.le).symm
  obtain ⟨w, hw, j, k⟩ := glue_regular_maps o d l v
    ((a.attachingRegion_injectiveRegularOn default).mono c₀) ((b.attachingRegion_injectiveRegularOn default).mono d₀) i
  exact ⟨_, w, (l.image o).union (v.image d),
    IdentifiesAttachments.resize subset_union_left hw j m, IdentifiesAttachments.resize subset_union_right hw k m⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X N Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace N] [SmoothRetract N] [CompactSpace N]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h M} {g : AttachingMaps h k X} {c : M → X}

variable {u : Set M} {r : M → N} {d : N → Y}
 {e : AttachingMaps k h N} {l : AttachingMaps h k Y}

namespace IdentifiesAttachments
variable (m : IdentifiesAttachments f e u r)

include m

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma target_subset : range (attachingMap e) ⊆ r '' u := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, m.subset ⟨z, rfl⟩, m.intertwines z⟩

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma mem_attachment_iff {z} (p : z ∈ u) :
    r z ∈ range (attachingMap e) ↔ z ∈ range (attachingMap f) := by
  rw [← show r ∘ attachingMap f = attachingMap e from funext m.intertwines, range_comp]
  exact m.regular.inj.mem_image_iff m.subset p

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma mem_coreExterior_iff {z} (p : z ∈ u) :
    r z ∈ coreExterior e ↔ z ∈ coreExterior f := by
  have k (i) : coreMap e i = r ∘ coreMap f i :=
    funext fun x => (m.intertwines ⟨i, x, 0⟩).symm
  have v : cores e = r '' cores f := by simp [cores,k,range_comp,image_iUnion]
  exact not_congr (show _ by
    rw [v, m.regular.inj.mem_image_iff ((cores_subset_attachingImage _).trans m.subset) p])

omit [CompactSpace M] [CompactSpace N] [Finite I] in
lemma mem_closedExterior_iff {z} (a : FramedAttachment f) (b : FramedAttachment e) (p : z ∈ u) :
    r z ∈ closedExterior e ↔ z ∈ closedExterior f := by
  by_cases n : z ∈ range (attachingMap f)
  · obtain ⟨x, rfl⟩ := n
    rw [m.intertwines, a.attachingMap_mem_closedExterior_iff, b.attachingMap_mem_closedExterior_iff]
  exact iff_of_true ((mem_attachment_or_exterior e _).resolve_left (by rw [m.mem_attachment_iff p];exact n))
    ((mem_attachment_or_exterior f _).resolve_left n)

end IdentifiesAttachments

abbrev transportedRegion (g : AttachingMaps h k X) (f : AttachingMaps k h M)
    (c : M → X) (u : Set M) := c '' (u ∩ coreExterior f) ∪ cores g

namespace FramedSurgery

variable (a : FramedSurgery f g c)
include a

omit [CompactSpace M] [CompactSpace X] [Finite I] in
lemma nest_coreExterior {z} (p : z ∈ coreExterior f) :
    c z ∈ transportedRegion g f c u ↔ z ∈ u := by
  rw [mem_union, a.regular.inj.mem_image_iff inter_subset_right p]
  exact ⟨fun h => (h.resolve_right (a.maps p)).1, fun t => .inl ⟨t, p⟩⟩

omit [CompactSpace M] [CompactSpace X] [Finite I] in
lemma transportedRegion_eq (w : cores f ⊆ u) : transportedRegion g f c u = (c '' uᶜ)ᶜ := by
  have q : uᶜ ⊆ coreExterior f := fun _ y z => y (w z)
  ext x
  by_cases t : x ∈ coreExterior g
  · obtain ⟨y, ty, rfl⟩ := a.bij.surjOn t
    rw [mem_compl_iff, a.nest_coreExterior ty, a.regular.inj.mem_image_iff q ty]
    simp
  refine iff_of_true (.inr (not_not.mp t)) ?_
  rintro ⟨z, d, rfl⟩
  exact t (a.maps (q d))

omit [CompactSpace X] [Finite I] in
lemma isOpen_transportedRegion (w : cores f ⊆ u) (o : IsOpen u) :
    IsOpen (transportedRegion g f c u) := by
  rw [a.transportedRegion_eq w]
  exact (o.isClosed_compl.isCompact.image_of_continuousOn
    (a.regular.cont.mono (fun _ y z => y (w z)))).isClosed.isOpen_compl

omit [CompactSpace M] [CompactSpace X] [CompactSpace N] [CompactSpace Y] [Finite I] in
lemma applies_to_mark {z : AttachingFaces h k} (w : attachingMap g z ∈ coreExterior g) :
    ∃ t, attachingMap f t ∈ coreExterior f ∧ c (attachingMap f t) = attachingMap g z ∧
        ∀ {d : N → Y} {e : AttachingMaps k h N} {l : AttachingMaps h k Y},
          FramedSurgery e l d → d (attachingMap e t) = attachingMap l z := by
  rcases z with ⟨i, x, y⟩
  let t := toAttachingModel (x, y)
  have n :=
    (a.target.mem_coreExterior_iff (i := i) (z := t) (toAttachingModel_attachingRegion _)).mp w
  obtain ⟨j, v⟩ := exists_radial_coords n
  have m : ‖t.2‖ ∈ Ioc (0 : ℝ) 1 := ⟨norm_pos_iff.mpr n, toAttachingModel_attachingRegion _⟩
  refine ⟨indexedFace f i (radialArc j x _) (radial_mem_attachingRegion _ _ m),
    a.source.radialArc_mem _ _ _ m, ?_, ?_⟩
  · rw [attachingMap_indexedFace, a.swaps_radii _ _ _ m]; exact congr_arg (g i) v.symm
  · intro d e l b
    exact (b.swaps_radii _ _ _ m).trans (congr_arg (l i) v.symm)

omit [CompactSpace M] [CompactSpace X] [Finite I] in
lemma transportedRegion_contains (w : range (attachingMap f) ⊆ u) :
    range (attachingMap g) ⊆ transportedRegion g f c u := by
  rintro _ ⟨z, rfl⟩
  by_cases n : attachingMap g z ∈ coreExterior g
  · obtain ⟨t, q, e, _⟩ := a.applies_to_mark (N := M) (Y := X) n
    exact .inl ⟨_, ⟨w ⟨t, rfl⟩, q⟩, e⟩
  exact .inr (not_not.mp n)

end FramedSurgery

omit [CompactSpace N] [CompactSpace Y] in
omit [CompactSpace M] [CompactSpace X] in
/-- Transport a chart through the surgery. -/
lemma IdentifiesAttachments.identifies_transportedRegion [Nonempty M]
    (w : IdentifiesAttachments f e u r)
    (a : FramedSurgery f g c) (b : FramedSurgery e l d) :
    ∃ t : X → Y, IdentifiesAttachments g l (transportedRegion g f c u) t ∧
      (∀ x ∈ u ∩ coreExterior f, t (c x) = d (r x)) ∧
      t '' transportedRegion g f c u = transportedRegion l e d (r '' u) := by
  obtain ⟨n, q, j, _⟩ := a.swap
  let G := u ∩ coreExterior f
  let K := transportedRegion g f c u ∩ coreExterior g
  have v : MapsTo n K G := by
    rintro x ⟨m, k⟩
    obtain ⟨t, g, rfl⟩ := m.resolve_right k
    rwa [j g.2]
  have R : MapsTo (r ∘ n) K (coreExterior e) := by
    intro z h;exact (w.mem_coreExterior_iff (v h).1).mpr (v h).2
  have e₀ : (r ∘ n) '' K = r '' u ∩ coreExterior e := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, m, rfl⟩;exact ⟨⟨_, (v m).1, rfl⟩, R m⟩
    rintro _ ⟨⟨x, m, rfl⟩, k⟩
    have y := (w.mem_coreExterior_iff m).mp k
    exact ⟨_, ⟨(a.nest_coreExterior y).mpr m, a.maps y⟩, congr_arg r (j y)⟩
  have y := a.transportedRegion_contains w.subset
  obtain ⟨t, hy, i, m, t₁⟩ := extend_across_cores a.target b.target y
    (((q.regular.mono inter_subset_right).compWith w.regular (fun _ h => (v h).1)).compWith b.regular R)
    (b.maps.comp R)
    (fun z h => by
      obtain ⟨p, m, h', e₁⟩ := a.applies_to_mark (N := N) (Y := Y) h
      simp [comp_apply, ← h', j m, w.intertwines, e₁ b])
  refine ⟨t, ⟨y, m, hy⟩, fun x u => ?_, ?_⟩
  · rw [i (a.maps u.2), comp_apply, comp_apply, j u.2]
  · rw [t₁, image_comp, e₀]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {p q : ℕ} {I : Type} [Unique I] {m : ℕ}

def commonExteriorChart (p q) : Euclidean q × Euclidean p → SphereProduct p q :=
  Prod.map (sphereSplit q).negateRight.invStereo (sphereSplit p).negateRight.invStereo

lemma injectiveRegularOn_commonExteriorChart : InjectiveRegularOn (commonExteriorChart p q) univ :=
  ⟨fun _ _ => ((sphereSplit q).negateRight.smoothInverseAt_invStereo _).regularAt.prodMap
      ((sphereSplit p).negateRight.smoothInverseAt_invStereo _).regularAt,
    ((sphereSplit q).negateRight.invStereo_inj.prodMap (sphereSplit p).negateRight.invStereo_inj).injOn⟩

omit [Unique I] in
lemma upperAttachmentMap_coreMap (i : I) x :
    coreMap (upperAttachmentMap I p q) i x = (pole q, x) := by
  simp [coreMap, upperAttachmentMap, upperChart]

lemma upperAttachmentMap_coreExterior :
    coreExterior (upperAttachmentMap I p q) = {z | z.1 ≠ pole q} := by
  ext z
  constructor
  · exact fun w e => w (mem_iUnion.mpr
      ⟨default, z.2, (upperAttachmentMap_coreMap default _).trans (Prod.ext e.symm rfl)⟩)
  intro n h
  obtain ⟨i, y, j⟩ := mem_iUnion.mp h
  rw [upperAttachmentMap_coreMap] at j
  exact n (congr_arg Prod.fst j.symm)

lemma range_commonExteriorChart :
    commonExteriorChart p q '' univ = coreExterior (lowerAttachmentMap I p q) ∩
      coreExterior (upperAttachmentMap I p q) := by
  rw [commonExteriorChart, image_univ, lowerAttachmentMap_coreExterior,
      upperAttachmentMap_coreExterior, range_prodMap]
  rw [(sphereSplit q).negateRight.range_invStereo, (sphereSplit p).negateRight.range_invStereo,
    (sphereSplit p).negateRight_negateRight, (sphereSplit q).negateRight_negateRight]
  ext x
  exact and_comm

variable (P : OrthogonalSplit (Euclidean m) (Euclidean (q+1)) (Euclidean p))
  (Q : OrthogonalSplit (Euclidean m) (Euclidean (p+1)) (Euclidean q))

/-- Compare the two model gluings by a diffeomorphism on the common exterior. -/
lemma diffeo_swaps_oppositeTubes
    (n : 1 < m)
    {K : Set (SphereProduct p q)}
    (k : IsCompact K)
    (d : K ⊆ coreExterior (lowerAttachmentMap I p q) ∩ coreExterior (upperAttachmentMap I p q)) :
    ∃ e : Sphere m ≃ₜ Sphere m, IsDiffeomorphism ⇑e ∧
      ∀ z ∈ K, e (oppositeTube P z) = oppositeTube Q z.swap := by
  have b := range_commonExteriorChart (I := I) (p := p) (q := q)
  obtain ⟨a, s, t⟩ :=
    (injectiveRegularOn_commonExteriorChart (p := p) (q := q)).exists_partialHomeomorph isOpen_univ
  have i : K ⊆ a.target := by rwa [← a.image_source_eq_target,s,t,b]
  obtain ⟨r, c⟩ :=
    (k.image_of_continuousOn (a.continuousOn_symm.mono i)).isBounded.subset_closedBall 0
  let D := closedBall (0 : Euclidean q × Euclidean p) (max 0 r)
  have F := (lowerGraph_model (I := I) P).regular
  have G := (upperGraph_model (I := I) Q).regular
  have m (x) :
      commonExteriorChart p q x ∈ coreExterior (lowerAttachmentMap I p q) ∩
        coreExterior (upperAttachmentMap I p q) :=
    b ▸ show commonExteriorChart p q x ∈ commonExteriorChart p q '' univ from ⟨x, trivial, rfl⟩
  have i₀ : 0 ∈ D := mem_closedBall_self (le_max_left _ _)
  have v := (injectiveRegularOn_commonExteriorChart (p := p) (q := q)).mono (subset_univ D)
  obtain ⟨e, h, l⟩ := exists_diffeomorphism_sphere (K := D) (isCompact_closedBall _ _)
    ((convex_closedBall _ _).starConvex i₀) i₀
    (v.compWith F fun x _ => (m x).1)
    (v.compWith G fun x _ => (m x).2)
    (by simpa using n)
  refine ⟨e, h, fun z hz => ?_⟩
  have u := closedBall_subset_closedBall (le_max_right 0 r) (c (mem_image_of_mem _ hz))
  have u' := (l.filter_mono (nhds_le_nhdsSet u)).eq_of_nhds
  simp only [comp_apply, ← t, a.right_inv (i hz)] at u'
  exact u'

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X Y N L T : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace N] [SmoothRetract N] [CompactSpace N]
 [TopologicalSpace L] [SmoothRetract L] [CompactSpace L]
 [TopologicalSpace T] [SmoothRetract T] [CompactSpace T]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : EquidimensionalMaps I (q+1) p M} {g : EquidimensionalMaps I (p+1) q M}
variable {fx : EquidimensionalMaps I p (q+1) X} {gy : EquidimensionalMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

variable {a : EquidimensionalMaps I (q+1) p N} {b : EquidimensionalMaps I (p+1) q N}
variable {ax : EquidimensionalMaps I p (q+1) L} {by₁ : EquidimensionalMaps I q (p+1) T}
 {c : N → L} {d : N → T} {S : Set M} {r : M → N}

omit [CompactSpace X] [Finite I] in
lemma FramedSurgery.closedOverlapAnnulus_open {k h : I → ℕ} {f : AttachingMaps k h M}
    {g : AttachingMaps h k X}
    (a : FramedSurgery f g u) {S : Set M}
    (m : range (attachingMap f) ⊆ S) (e : IsOpen S) :
    IsOpen (transportedRegion g f u S) := a.isOpen_transportedRegion
      ((cores_subset_attachingImage f).trans m) e

variable {e : X ≃ₜ Y}

omit [CompactSpace N] in
omit [CompactSpace M] [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma CompatibleExterior.maps_transportedRegion
    (m : IdentifiesAttachments f a S r) (n : IdentifiesAttachments g b S r)
    (F : FramedSurgery f fx u) (G : FramedSurgery g gy v)
    (w : CompatibleExterior f g u v (.refl _) e) :
    e '' transportedRegion fx f u S = transportedRegion gy g v S := by
  rw [F.transportedRegion_eq ((cores_subset_attachingImage _).trans m.subset),
      G.transportedRegion_eq ((cores_subset_attachingImage _).trans n.subset)]
  have y z (p : z ∉ S) := w z
    ((mem_attachment_or_exterior f _).resolve_left (mt (@m.subset z) p))
    ((mem_attachment_or_exterior g _).resolve_left (mt (@n.subset z) p))
  rw [e.image_compl, ← image_comp,
    image_congr (show EqOn (⇑e ∘ u) v Sᶜ from fun z => y z)]

omit [CompactSpace N] [CompactSpace L] [CompactSpace T] in
omit [CompactSpace X] [CompactSpace Y] in
lemma CompatibleExterior.exists_compatible_diffeomorphism [Nonempty M] [Nonempty T]
    (m : IdentifiesAttachments f a S r) (n : IdentifiesAttachments g b S r) (o : IsOpen S)
    (F : FramedSurgery f fx u) (G : FramedSurgery g gy v)
    (A : FramedSurgery a ax c) (B : FramedSurgery b by₁ d)
    (h : IsDiffeomorphism ⇑e) (w : CompatibleExterior f g u v (.refl _) e) :
    ∃ t : L ≃ₜ T, IsDiffeomorphism ⇑t ∧ CompatibleExterior a b c d (.refl _) t := by
  obtain ⟨p, i, u', pat⟩ := m.identifies_transportedRegion F A
  obtain ⟨t, j, v', rat⟩ := n.identifies_transportedRegion G B
  let U := transportedRegion fx f u S
  let Tm := r '' S
  let V := (range (attachingMap a))ᶜ ∩ (range (attachingMap b))ᶜ
  have k : e '' U = transportedRegion gy g v S := w.maps_transportedRegion m n F G
  have y z (n : z ∈ V) :=
    And.intro ((mem_attachment_or_exterior a _).resolve_left n.1)
      ((mem_attachment_or_exterior b _).resolve_left n.2)
  have idc : InjectiveRegularOn p U := i.regular
  have idd : InjectiveRegularOn (t ∘ e) U :=
    (h.injectiveRegularOn _).compWith j.regular (k ▸ mapsTo_image _ _)
  have put : (t ∘ e) '' U = transportedRegion by₁ b d Tm := by rw [image_comp,k,rat]
  have vt {z} (d : z ∉ Tm) : z ∈ V :=
    ⟨fun j => d (m.target_subset j), fun j => d (n.target_subset j)⟩
  have lift {z} (top : z ∈ Tm) (j : z ∈ closedExterior a) (l : z ∈ closedExterior b) :
      ∃ x ∈ U, p x = c z ∧ (t ∘ e) x = d z := by
    obtain ⟨z, o, rfl⟩ := top
    have r1 := (m.mem_closedExterior_iff F.source A.source o).mp j
    have r2 := (n.mem_closedExterior_iff G.source B.source o).mp l
    exact ⟨u z, .inl ⟨z, ⟨o, closedExterior_subset_coreExterior f r1⟩, rfl⟩,
        u' z ⟨o, closedExterior_subset_coreExterior f r1⟩,
      (congr_arg t (w z r1 r2)).trans (v' z ⟨o, closedExterior_subset_coreExterior g r2⟩)⟩
  have q x (g : x ∈ U) z (w : z ∈ V) :
      p x = c z ↔ (t ∘ e) x = d z := by
    obtain ⟨i, j⟩ := y z w
    by_cases n : z ∈ Tm
    · obtain ⟨x', u, a, b⟩ := lift n i j
      rw [← a, ← b, idc.inj.eq_iff g u, idd.inj.eq_iff g u]
    refine iff_of_false (fun h => n ?_) (fun h => n ?_)
    · exact (A.nest_coreExterior (closedExterior_subset_coreExterior a i)).mp (pat ▸ ⟨x, g, h⟩)
    · exact (B.nest_coreExterior (closedExterior_subset_coreExterior b j)).mp (put ▸ ⟨x, g, h⟩)
  obtain ⟨s, h, r, w⟩ := isDiffeomorphism_of_cover (F.closedOverlapAnnulus_open m.subset o)
    ((A.source.continuousInjection.isClosedEmbedding.isClosed_range).isOpen_compl.inter
      (B.source.continuousInjection.isClosedEmbedding.isClosed_range).isOpen_compl)
    idc (A.regular.mono fun z h => closedExterior_subset_coreExterior a (y z h).1)
    idd (B.regular.mono fun z h => closedExterior_subset_coreExterior b (y z h).2) q
    (eq_univ_iff_forall.mpr fun x => by
      rw [pat, A.transportedRegion_eq ((cores_subset_attachingImage _).trans m.target_subset)]
      by_cases z : x ∈ c '' (r '' S)ᶜ
      · exact .inr (image_mono (show (r '' S)ᶜ ⊆ V from fun _ h => vt h) z)
      exact .inl z)
    (eq_univ_iff_forall.mpr fun x => by
      rw [put, B.transportedRegion_eq ((cores_subset_attachingImage _).trans n.target_subset)]
      by_cases z : x ∈ d '' Tmᶜ
      · exact .inr (image_mono (show Tmᶜ ⊆ V from fun _ h => vt h) z)
      exact .inl z)
  refine ⟨s, h, fun z j l => ?_⟩
  change s (c z) = d z
  by_cases n : z ∈ Tm
  · obtain ⟨x, j, a, b⟩ := lift n j l
    rw [← a, ← b]
    exact r j
  exact w (vt n)

def CompositeIsCylinder (a : CospanClass L N) (b : CospanClass N T) :=
  ∃ e : L ≃ₜ T, IsDiffeomorphism ⇑e ∧ a •• b = (graphClass e).withCylinder

omit [CompactSpace X] [CompactSpace Y] in
lemma StandardCaps.composite_isCylinder [Unique I] [Nonempty M] [Nonempty T]
    (m : IdentifiesAttachments f a S r) (n : IdentifiesAttachments g b S r) (o : IsOpen S)
    (F : FramedSurgery f fx u) (G : FramedSurgery g gy v)
    (A : FramedSurgery a ax c) (B : FramedSurgery b by₁ d)
    (h : IsDiffeomorphism ⇑e) (w : CompatibleExterior f g u v (.refl _) e)
    {z} (t : StandardCaps f g z) (v : 0 < z) :
    CompositeIsCylinder A.trace.withCylinder.reverse B.trace.withCylinder := by
  have y : StandardCaps a (castAttachingMaps (Homeomorph.refl _) b) z := by
    intro i j x y z w
    refine .trans ?_ (t i j x y z w)
    unfold castAttachingMaps
    rw [show attachingMap _ _ = _ from (m.intertwines ⟨i, y, z⟩).symm]
    exact Iff.trans (show _ ↔ r (attachingMap f _) = r (attachingMap g ⟨j, x, w⟩) by
      rw [n.intertwines]; rfl) (m.regular.inj.eq_iff (m.subset ⟨_, rfl⟩) (n.subset ⟨_, rfl⟩))
  obtain ⟨l, p, r⟩ := w.exists_compatible_diffeomorphism m n o F G A B h
  refine ⟨l, p, ?_⟩
  have e := (y.composite_eq_graph v A B).2 l r
  rw [withCylinder_glue A.cylinderCommutes.rev] at e
  simpa only [Homeomorph.refl_symm, graphClass_id, identityClass_comp,
      A.cylinderCommutes.withCylinder_reverse] using e

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {p q : ℕ} {I : Type} [Unique I]
 {f : EquidimensionalMaps I (q+1) p M} {g : EquidimensionalMaps I (p+1) q M}
variable {fx : EquidimensionalMaps I p (q+1) X} {gy : EquidimensionalMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

variable {t : ℝ} {m : ℕ}

lemma compatible_resizedCaps
    (P : OrthogonalSplit (Euclidean m) (Euclidean (q+1)) (Euclidean p))
    (Q : OrthogonalSplit (Euclidean m) (Euclidean (p+1)) (Euclidean q))
    (n : 1 < m)
    (r : t ∈ Ioc (0 : ℝ) 1) :
    ∃ e : Sphere m ≃ₜ Sphere m, IsDiffeomorphism ⇑e ∧
      CompatibleExterior (resized t (lowerAttachmentMap I p q))
        (resized t (upperAttachmentMap I p q))
        (oppositeTube P) (oppositeTube Q ∘ Prod.swap) (.refl _) e := by
  have a := ((lowerGraph_model (I := I) P).resize r)
  have b := ((upperGraph_model (I := I) Q).resize r)
  obtain ⟨e, v, g⟩ :=
    diffeo_swaps_oppositeTubes P Q n (a.source.isClosed_closedExterior.inter
        b.source.isClosed_closedExterior).isCompact (I := I)
    (fun z w => by rw [← resized_coreExterior t (f := lowerAttachmentMap I p q), ← resized_coreExterior t (f := upperAttachmentMap I p q)]; exact ⟨closedExterior_subset_coreExterior _ w.1, closedExterior_subset_coreExterior _ w.2⟩)
  exact ⟨e, v, fun z c d => g z ⟨c, d⟩⟩

abbrev upperSplit (p q) : OrthogonalSplit (Euclidean (p+q+1)) (Euclidean (q+1)) (Euclidean p) :=
  orthogonalSplitOfFinrank (by simp; omega)

abbrev lowerSplit (p q) : OrthogonalSplit (Euclidean (p+q+1)) (Euclidean (p+1)) (Euclidean q) :=
  orthogonalSplitOfFinrank (by simp; omega)

variable [Nonempty Y]

lemma cancels_model {S} {r}
    (u : IdentifiesAttachments (resized t (lowerAttachmentMap I p q)) f S r)
    (v : IdentifiesAttachments (resized t (upperAttachmentMap I p q)) g S r)
    (o : IsOpen S)
    {d : M → X} {z : M → Y}
    (a : FramedSurgery f fx d)
    (b : FramedSurgery g gy z)
    (n : 0 < p+q)
    (m : t ∈ Ioc (0 : ℝ) 1) :
    CompositeIsCylinder a.trace.withCylinder.reverse b.trace.withCylinder := by
  let P := upperSplit p q
  let Q := lowerSplit p q
  obtain ⟨e, i, h⟩ := compatible_resizedCaps (I := I) P Q (by omega) m
  have : Nonempty (Sphere (q+1)) := ⟨pole q⟩
  have : Nonempty (Sphere (p+1)) := ⟨pole p⟩
  exact (model_standardCrossing.standardCaps_resize m).composite_isCylinder u v o
    ((lowerGraph_model (I := I) P).resize m)
    ((upperGraph_model (I := I) Q).resize m) a b i h m.1

/-- Smooth cancellation of a single geometrically cancelling pair. -/
lemma SingleCrossings.cancels [Nonempty M] {l r}
    (h : SingleCrossings f g (.refl _) l r)
    (n : 0 < p+q)
    (a : FramedSurgery f fx u)
    (b : FramedSurgery g gy v) :
    CompositeIsCylinder a.trace.withCylinder.reverse b.trace.withCylinder := by
  obtain ⟨f, g, F, fx, gy, u, v, c, d, ch, dh⟩ := h.closedUnitDisk a b
  obtain ⟨s, q, w⟩ := exists_pos_of_eventually F
  obtain ⟨t, m⟩ := nonempty_Ioo.mpr q.1
  have k : t ∈ Ioc (0 : ℝ) 1 := ⟨m.1, m.2.le.trans q.2⟩
  change StandardCrossing f g s at w
  obtain ⟨_, _, o, F, G⟩ := w.identifies_model c.source d.source q.2 m
  have y := cancels_model F G o (c.resize k) (d.resize k) n k
  rwa [c.trace_resized k, d.trace_resized k, ch, dh] at y

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]

variable {I J D : Type} [Finite I] [Finite J] [Finite D]
variable {p q : ℕ} {f : EquidimensionalMaps I p q X} {g : EquidimensionalMaps I q p Y}
    {c : X → Y}

def sumConstEuclidean (J D : Type) (p) :
    ∀ i, Euclidean ((constantIndex J p ✣ constantIndex D p) i) ≃ₗᵢ[ℝ] Euclidean p
  | .inl _ => .refl ..
  | .inr _ => .refl ..

def restrictIndices {I J : Type}
    (w : J → I) (f : EquidimensionalMaps I p q X) : EquidimensionalMaps J p q X :=
  fun j => f (w j)

def splitAttachments (u : J ⊕ D ≃ I) (f : EquidimensionalMaps I p q X) :=
  sumAttachments (restrictIndices (u ∘ .inl) f) (restrictIndices (u ∘ .inr) f)

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [Finite I] [Finite J] [Finite D] in
lemma splitAttachments_eq (u : J ⊕ D ≃ I) (f : EquidimensionalMaps I p q X) :
    splitAttachments u f = reindexFrames u (sumConstEuclidean J D p) (sumConstEuclidean J D q) f :=
  funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

omit [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.split_indices (u : J ⊕ D ≃ I) (b : FramedSurgery f g c) :
    FramedSurgery (splitAttachments u f) (splitAttachments u g) c := by
  rw [splitAttachments_eq, splitAttachments_eq];apply b.reindexFrames

lemma FramedSurgery.torusPatch_trace (u : J ⊕ D ≃ I) (b : FramedSurgery f g c) :
    (b.split_indices u).trace = b.trace := by
  have h := b.trace_reindexFrames (e := u) (sumConstEuclidean J D p) (sumConstEuclidean J D q)
  suffices t :
      ∃a : FramedSurgery (splitAttachments u f) (splitAttachments u g) c, a.trace =
        b.trace from t.choose_spec
  rw [splitAttachments_eq, splitAttachments_eq]
  exact ⟨_, h⟩

abbrev otherIndices (x : I) := ({x} : Set I)ᶜ

def isolateIndex (x : I) : Unit ⊕ otherIndices x ≃ I := by
  classical
  exact (Equiv.sumCongr (Equiv.Set.singleton x).symm (.refl ↥(otherIndices x))).trans
    (Equiv.Set.sumCompl _)

def isolateLast (x : I) : otherIndices x ⊕ Unit ≃ I := (Equiv.sumComm ..).trans (isolateIndex x)

lemma card_otherIndices (x : I) :
    Nat.card (otherIndices x) < Nat.card I := by
  rw [← Nat.card_congr (isolateLast x), Nat.card_sum]; simp

def repeatIndex (f : EquidimensionalMaps I p q X) (x : I) :
    EquidimensionalMaps Unit p q X := fun _ => f x

variable [Nonempty X]

lemma FramedSurgery.split_single (x : I) (b : FramedSurgery f g c)
    (n : 0 < q) :
    ∃ A : CompactManifold, ∃ r : EquidimensionalMaps Unit q p A, ∃ d, ∃ a :
      FramedSurgery (repeatIndex f x) r d,
    ∃ t : CospanClass A Y, SurgeryTrace (constantIndex (otherIndices x) p)
      (constantIndex (otherIndices x) q) t ∧
      b.trace.withCylinder = a.trace.withCylinder •• t := by
  obtain ⟨A, _, _, a, _, _, w, _, _, h⟩ :=
    (b.split_indices (isolateIndex x)).split_first (fun _ => n)
  exact ⟨A, _, _, a, _, w.surgeryTrace, (congr_arg CospanClass.withCylinder
        ((b.torusPatch_trace (isolateIndex x)).symm.trans h)).trans
      (a.cylinderCommutes.withCylinder_comp _)⟩

lemma FramedSurgery.compose_reversed (x : I) (b : FramedSurgery f g c)
    (n : 0 < q) :
    ∃ A : CompactManifold, ∃ r : EquidimensionalMaps Unit q p Y, ∃ f' :
      EquidimensionalMaps Unit p q A,
    ∃ d, ∃ a : FramedSurgery r f' d,
    ∃ t : CospanClass X A, SurgeryTrace (constantIndex (otherIndices x) p)
      (constantIndex (otherIndices x) q) t ∧
      b.trace.withCylinder = t •• a.trace.withCylinder.reverse := by
  obtain ⟨A, _, _, v, _, _, w, _, _, h⟩ :=
    (b.split_indices (isolateLast x)).split_first (fun _ => n)
  obtain ⟨_, a, i, _, _⟩ := w.rev
  refine ⟨A, _, _, _, a, _, v.surgeryTrace, ?_⟩
  rw [i, ← w.cylinderCommutes.withCylinder_reverse, CospanClass.reverse_reverse]
  exact (congr_arg CospanClass.withCylinder ((b.torusPatch_trace (isolateLast x)).symm.trans
        h)).trans (v.cylinderCommutes.withCylinder_comp _)

end

end OAI.Geometry.DifferentialTopology.Surgery
