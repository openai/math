import OAI.Geometry.Skein.BallGerm.GermComposition

/-!
A change of boundary data transports labeled germs and induces a linear equivalence of skein
modules, with an explicit formula on generators.
-/

/-! Covariance through a placement, and lifting an edit in its range. -/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}

variable {D : BoundaryCondition h W}

variable {e : Manifold.Collars.OrientedEmbedding U W} {g : U.X → Circle}
variable {l r : List (LabeledGerm K W)} {s t : List (LabeledGerm K U)}
variable {i : LabeledBall K U} {j : LabeledBall K W}

private lemma disk_mem_nhds : disk 4 ∈ 𝓝 (0 : AmbientSpace) :=
  Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)

lemma LabeledGerm.map_injective {f : U.X → W.X} (hf : Injective f) :
    Injective (LabeledGerm.map (K := K) (U := U) W f) := by
  rintro ⟨b, x⟩ ⟨c, y⟩ e
  obtain ⟨_, rfl⟩ := ChartGerm.surj b
  obtain ⟨_, rfl⟩ := ChartGerm.surj c
  have be := congrArg LabeledGerm.chartGerm e
  have le := congrArg LabeledGerm.label e
  exact LabeledGerm.ext (ChartGerm.mk_eq.mpr ((ChartGerm.mk_eq.mp be).mono fun _ h => hf h)) le

lemma toGerm_labeledGerm {f : U.X → W.X} (hf : i.Reparametrization f j) :
    LabeledGerm.map W f (toGerm i) = toGerm j :=
  LabeledGerm.ext (ChartGerm.mk_eq.mpr (hf.2 0 (Metric.mem_closedBall_self zero_le_one))) hf.1

lemma inputGerms_map {f : U.X → W.X} (hf : i.Reparametrization f j) {L : FramedLink}
    (d : BallOperation K L) :
    (inputGerms i d).map (LabeledGerm.map W f) = inputGerms j d := by
  unfold inputGerms
  rw [List.map_map]
  refine List.map_congr_left fun n _ => LabeledGerm.ext (ChartGerm.mk_eq.mpr ?_) rfl
  filter_upwards [disk_mem_nhds] with x hx
  exact hf.chart (Metric.ball_subset_closedBall
    (d.d.interior n ⟨_, Metric.ball_subset_closedBall hx, rfl⟩))

variable {w : Frame W.toOpenManifold}

private lemma placed_cone (h : i.Reparametrization e.f j) :
    Cone i (pullFrame U.toOpenManifold e.f w) ↔ Cone j w :=
  cone_iff h fun x _ => (place_here e x).smoothAt

private lemma placed_eq (h : i.Reparametrization e.f j) {z : Frame (TangleCategory.Euclidean 4)} :
    EqOn (pullFrame (TangleCategory.Euclidean 4) i.c (pullFrame U.toOpenManifold e.f w)) z
      (disk 4) ↔
      EqOn (pullFrame (TangleCategory.Euclidean 4) j.c w) z (disk 4) := by
  have e : EqOn (pullFrame (TangleCategory.Euclidean 4) i.c (pullFrame U.toOpenManifold e.f w))
      (pullFrame (TangleCategory.Euclidean 4) j.c w) (disk 4) :=
    fun _ hx => (labeledBall_back h (fun x _ => (place_here e x).smoothAt) w
      (Metric.ball_subset_closedBall hx)).eq_of_nhds
  exact ⟨e.symm.trans, e.trans⟩

lemma BallEdit.map (h : i.Reparametrization e.f j)
    (m : BallEdit i (pullFrame U.toOpenManifold e.f w) s) :
    BallEdit j w (s.map (LabeledGerm.map W e.f)) := by
  cases m with
  | plug L d p q =>
    rw [inputGerms_map h d]
    exact .plug L d (h.1.symm.trans p) ((placed_eq h).mp q)
  | reparam i' p q =>
    have h' := by_postLabeledBall e i'
    rw [List.map_cons, toGerm_labeledGerm h']
    exact .reparam _ ((reparam_iff e.inj h h').mp p) ((placed_cone h').mp q)

lemma BallEdit.lift (h : i.Reparametrization e.f j) (m : BallEdit j w l) :
    ∃ s, s.map (LabeledGerm.map W e.f) = l ∧ BallEdit i (pullFrame U.toOpenManifold e.f w) s := by
  cases m with
  | plug L d p q =>
    exact ⟨_, inputGerms_map h d, .plug L d (h.1.trans p) ((placed_eq h).mpr q)⟩
  | reparam j' p q =>
    have hm : j'.body ⊆ range e.f := by rw [← p.1,← h.body]; exact image_subset_range ..
    obtain ⟨_, h'⟩ := lift_labeledBall e j' hm
    refine ⟨_, ?_, .reparam _ ((reparam_iff e.inj h h').mpr p) ((placed_cone h').mpr q)⟩
    rw [List.map_cons, toGerm_labeledGerm h']
    rfl

structure FramePlacement (e : Manifold.Collars.OrientedEmbedding U W) (l r : List (LabeledGerm K W))
    (a : GermDiagram K U) (b : GermDiagram K W) :
    Prop where
  frame : pullFrame U.toOpenManifold e.f b.w = a.w
  labeledGerms : b.labeledGerms = l ++ a.labeledGerms.map (LabeledGerm.map W e.f) ++ r

variable {a a₁ a₂ : GermDiagram K U} {b b₁ b₂ : GermDiagram K W}

lemma Placed.framePlacement (p : Placed e.f g l r a b) : FramePlacement e l r a b :=
  ⟨congrArg Field.frame p.field, p.labeledGerms⟩

private abbrev west (e : Manifold.Collars.OrientedEmbedding U W) (l : List (LabeledGerm K W))
    (s : List (LabeledGerm K U)) :=
  l ++ s.map (LabeledGerm.map W e.f)

private abbrev east (e : Manifold.Collars.OrientedEmbedding U W) (r : List (LabeledGerm K W))
    (t : List (LabeledGerm K U)) :=
  t.map (LabeledGerm.map W e.f) ++ r

private lemma disjointOutside (d : Disjoint (range e.f) (centers (l ++ r))) :
    Disjoint (range e.f) (centers l) ∧ Disjoint (range e.f) (centers r) := by
  rwa [centers_append, disjoint_union_right] at d

private lemma isolatedBall_iff
    (p : FramePlacement e l r a b)
    (d : Disjoint (range e.f) (centers (l ++ r))) (kt : i.Reparametrization e.f j) :
    IsolatedBall a s i t ↔ IsolatedBall b (west e l s) j (east e r t) := by
  have ep :
      b.labeledGerms = west e l s ++ toGerm j :: east e r t ↔ a.labeledGerms =
        s ++ toGerm i :: t := by
    rw [p.labeledGerms,
      show west e l s ++ toGerm j :: east e r t = l ++
        (s ++ toGerm i :: t).map (LabeledGerm.map W e.f) ++ r from by
          simp only [west, east, List.map_append, List.map_cons, toGerm_labeledGerm kt,
            List.append_assoc, List.cons_append]]
    exact ⟨fun h => List.map_injective_iff.mpr (LabeledGerm.map_injective e.inj)
      (List.append_cancel_left (List.append_cancel_right h)),
      fun h => by rw [h]⟩
  have ec : Cone i a.w ↔ Cone j b.w := by rw [← p.frame]; exact placed_cone kt
  have di :
      Disjoint j.body (centers (west e l s ++ east e r t)) ↔ Disjoint i.body
        (centers (s ++ t)) := by
    obtain ⟨dl, dr⟩ := disjointOutside d
    rw [← kt.body,
      show west e l s ++ east e r t = l ++ ((s ++ t).map (LabeledGerm.map W e.f) ++ r) by
        simp [west, east, List.append_assoc],
      centers_append, centers_append, centers_map,
      disjoint_union_right, disjoint_union_right, disjoint_image_iff e.inj]
    exact ⟨fun h => h.2.1, fun h =>
      ⟨dl.mono_left (image_subset_range ..), h, dr.mono_left (image_subset_range ..)⟩⟩
  exact ⟨fun h => ⟨ep.mpr h.labeledGerms, di.mpr h.disjointCenters, ec.mp h.cone⟩,
    fun h => ⟨ep.mp h.labeledGerms, di.mp h.disjointCenters, ec.mpr h.cone⟩⟩

private lemma localReplacement_map
    (p₁ : FramePlacement e l r a₁ b₁) (kt : i.Reparametrization e.f j)
    (ha : LocalReplacement a s i t a₁) (he : EqOn b.field b₁.field j.openingᶜ) :
    LocalReplacement b (west e l s) j (east e r t) b₁ := by
  obtain ⟨-, m, em, q⟩ := ha
  rw [← p₁.frame] at q
  refine ⟨he, _, ?_, q.map kt⟩
  simp only [west, east, p₁.labeledGerms, em, List.map_append, List.append_assoc]

variable {α β : ℂ} {kt : InputBall (fillingAmbient U)}

lemma Edit.push
    (ha : Edit a kt α β a₁ a₂)
    (p : FramePlacement e l r a b)
    (d : Disjoint (range e.f) (centers (l ++ r)))
    (p₁ : FramePlacement e l r a₁ b₁) (p₂ : FramePlacement e l r a₂ b₂)
    (he₁ : EqOn b.field b₁.field (e.f '' kt.opening)ᶜ)
    (he₂ : EqOn b.field b₂.field (e.f '' kt.opening)ᶜ) :
    Edit b (postHole e kt) α β b₁ b₂ := by

  obtain ⟨_, _, _, _, _, _, hp, hp₁, hp₂⟩ := ha
  refine ⟨_, _, _, _, _, _, (isolatedBall_iff p d (by_postLabeledBall ..)).mp hp,
    localReplacement_map p₁ (by_postLabeledBall ..) hp₁ ?_,
    localReplacement_map p₂ (by_postLabeledBall ..) hp₂ ?_⟩
  · unfold InputBall.opening at he₁; rw [← image_comp] at he₁; exact he₁
  · unfold InputBall.opening at he₂; rw [← image_comp] at he₂; exact he₂

lemma Edit.off (ha : Edit a kt α β a₁ a₂) :
    EqOn a.field a₁.field kt.openingᶜ ∧ EqOn a.field a₂.field kt.openingᶜ := by
  obtain ⟨_, _, _, _, _, _, _, h₁, h₂⟩ := ha
  exact ⟨h₁.1, h₂.1⟩

lemma Edit.center (ha : Edit a kt α β a₁ a₂) : kt.c 0 ∈ a.centers := by
  obtain ⟨_, _, _, _, _, _, hp, _⟩ := ha
  rw [GermDiagram.centers, hp.labeledGerms, centers_append, centers_cons]
  exact .inr (.inl rfl)

lemma Edit.centers (ha : Edit a kt α β a₁ a₂) :
    a.centers \ kt.opening ⊆ a₁.centers ∧ a.centers \ kt.opening ⊆ a₂.centers := by
  obtain ⟨s, t, _, _, _, _, hp, ⟨_, _, e, _⟩, ⟨_, _, f, _⟩⟩ := ha
  have k : a.centers \ kt.opening ⊆ BallGerm.centers s ∪ BallGerm.centers t := by
    rw [GermDiagram.centers, hp.labeledGerms, centers_append, centers_cons]
    rintro x ⟨h, hx⟩
    rcases h with h|rfl|h
    · exact .inl h
    · exact (hx ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩).elim
    · exact .inr h
  simp only [GermDiagram.centers, e, f, centers_append]
  exact ⟨k.trans (union_subset_union subset_union_left Subset.rfl),
         k.trans (union_subset_union subset_union_left Subset.rfl)⟩

lemma LabeledGerm.fits_reflect {p : LabeledGerm K U} (h : (LabeledGerm.map W e.f p).Fits w) :
    p.Fits (pullFrame U.toOpenManifold e.f w) := by
  obtain ⟨c, hc⟩ := ChartGerm.surj p.chartGerm
  have m : ChartGerm.mk (e.f ∘ c) = (LabeledGerm.map W e.f p).chartGerm := by
    change _ = p.chartGerm.map _
    rw [← hc]; rfl
  obtain ⟨hp, hq⟩ := h.repr m
  have pos := (e.preservesOrientation.pointwise (c 0)).of_comp_left e.inj hp
  exact ⟨c, hc, pos, ((LocalDiffeoAt.smoothAt pos.regular).pullFrame_near
        (place_here e _).smoothAt w).trans hq⟩

lemma Placed.dot (p : Placed e.f g l r a b)
    (d : Disjoint (range e.f) (BallGerm.centers (l ++ r))) (x) :
    e.f x ∈ b.centers ↔ x ∈ a.centers := by
  obtain ⟨dl, dr⟩ := disjointOutside d
  rw [p.centers, mem_union, mem_union,
    or_iff_left (disjoint_left.mp dr (mem_range_self x)),
    or_iff_right (disjoint_left.mp dl (mem_range_self x))]
  exact e.inj.mem_set_image

lemma admissible_reflect {L : U.X → LocalPhases} {M : W.X → LocalPhases}
    (hg : GaugeOn h L (M ∘ e.f) g univ)
    (d : Disjoint (range e.f) (centers (l ++ r)))
    (p : Placed e.f g l r a b) (hb : Admissible h M b) :
    Admissible h L a where

  fits i hi := by
    rw [← p.framePlacement.frame]
    exact LabeledGerm.fits_reflect (hb.fits _ (p.labeledGerms.symm ▸ List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, hi, rfl⟩))))
  distinctCenters := by
    have hp : DistinctCenters b.labeledGerms := hb.distinctCenters
    rw [p.labeledGerms] at hp
    have hm := (apart_append.mp (apart_append.mp hp).1).2.1
    rw [DistinctCenters, mapped_centers] at hm
    exact hm.of_map _
  bare k := by
    funext x
    have eq : a.u x = b.u (e.f x) / g x := congrArg Fiber.phase (congrFun p.field.symm x)
    rw [eq, hb.bare k, hg.unphased k (mem_univ x)]
    exact div_one _
  phaseCompatible x hx := by
    have m := hb.phaseCompatible _ (mt (p.dot d x).mp hx)
    rw [← p.field]
    exact m.pull (place_here e x).smoothAt (Eventually.of_forall fun _ => trivial)
      (hg.loc trivial) (fun h => (m.regularFrame.surjective h).comp (place_here e x).bij.2)

private lemma position {X : Type} {p : X} {l r m s t : List X}
    (e : l ++ m ++ r = s ++ p :: t)
    (hl : p ∉ l) (hr : p ∉ r) :
    ∃ u v, s = l ++ u ∧ t = v ++ r ∧ m = u ++ p :: v := by
  induction l generalizing s with
  | cons a l ih =>
    cases s with
    | nil =>
      exact (hl (List.mem_cons.mpr (.inl (List.cons.inj e).1.symm))).elim
    | cons b s =>
      obtain ⟨rfl, em⟩ := List.cons.inj e
      obtain ⟨u, v, rfl, et, em⟩ := ih em (fun h => hl (List.mem_cons.mpr (.inr h)))
      exact ⟨u, v, rfl, et, em⟩
  | nil =>
    rw [List.nil_append] at e
    rcases List.append_eq_append_iff.mp e with ⟨_,_,rfl⟩|⟨k,rfl,er⟩
    · exact (hr (List.mem_append_right _ (List.mem_cons_self ..))).elim
    cases k with
    | nil =>
      rw [List.nil_append] at er
      subst r; exact (hr (List.mem_cons_self ..)).elim
    | cons a k =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj er
      exact ⟨s, k, rfl, rfl, rfl⟩

private lemma lift_isolatedBall {l' r' : List (LabeledGerm K W)}
    (p : FramePlacement e l r a b)
    (d : Disjoint (range e.f) (centers (l ++ r))) (kt : i.Reparametrization e.f j)
    (h : IsolatedBall b l' j r') :
    ∃ s t, IsolatedBall a s i t ∧ l' = west e l s ∧ r' = east e r t := by

  obtain ⟨dl, dr⟩ := disjointOutside d
  have ht : (toGerm j).center ∈ range e.f := by
    rw [← toGerm_labeledGerm kt, LabeledGerm.center_map]; exact mem_range_self _
  obtain ⟨u, v, rfl, rfl, em⟩ := position (p.labeledGerms.symm.trans h.labeledGerms)
    (fun h => disjoint_left.mp dl ht ⟨_, h, rfl⟩)
    (fun h => disjoint_left.mp dr ht ⟨_, h, rfl⟩)
  obtain ⟨s, k, -, rfl, ek⟩ := List.map_eq_append_iff.mp em
  obtain ⟨_, t, -, -, rfl⟩ := List.map_eq_cons_iff.mp ek
  exact ⟨s, t, (isolatedBall_iff p d kt).mpr h, rfl, rfl⟩

private lemma lift_localReplacement (kt : i.Reparametrization e.f j) (p : Placed e.f g l r a b)
    (h : LocalReplacement b (west e l s) j (east e r t) b₁) :
    ∃ a₁, Placed e.f g l r a₁ b₁ ∧ LocalReplacement a s i t a₁ := by
  obtain ⟨he, _, eb, m⟩ := h
  obtain ⟨k, rfl, m'⟩ := m.lift kt
  refine ⟨⟨gaugePull U.toOpenManifold e.f g b₁.field, s ++ k ++ t⟩, ⟨rfl, ?_⟩,
    ?_, k, rfl, m'⟩
  · simp only [eb, west, east, List.map_append, List.append_assoc]
  · intro x hx
    rw [← p.field]
    apply gaugePull_mono
    apply he
    rw [← kt.opening]
    exact mt e.inj.mem_set_image.mp hx

lemma Edit.lift {hole : InputBall (fillingAmbient W)}
    (p : Placed e.f g l r a b)
    (d : Disjoint (range e.f) (BallGerm.centers (l ++ r)))
    (h : Edit b hole α β b₁ b₂)
    (small : hole.body ⊆ range e.f) :
    ∃ kt : InputBall (fillingAmbient U), e.f (kt.c 0) = hole.c 0 ∧
      ∃ a₁ a₂, Edit a kt α β a₁ a₂ ∧
        Placed e.f g l r a₁ b₁ ∧ Placed e.f g l r a₂ b₂ := by
  obtain ⟨kt, eq⟩ := lift_hole e hole small
  refine ⟨kt, (eq _ (Metric.mem_closedBall_self zero_le_one)).eq_of_nhds, ?_⟩
  obtain ⟨_, _, _, _, x, y, hp, h₁, h₂⟩ := h

  obtain ⟨s, t, hp', rfl, rfl⟩ :=
    lift_isolatedBall p.framePlacement d (i := labeledBall kt (α • x + β • y)) ⟨rfl, eq⟩ hp
  obtain ⟨a₁, p₁, f₁⟩ :=
    lift_localReplacement (i := labeledBall kt x) (j := labeledBall hole x) ⟨rfl, eq⟩ p h₁
  obtain ⟨a₂, p₂, f₂⟩ :=
    lift_localReplacement (i := labeledBall kt y) (j := labeledBall hole y) ⟨rfl, eq⟩ p h₂
  exact ⟨_, _, ⟨_, _, _, _, _, _, hp', f₁, f₂⟩, p₁, p₂⟩

lemma Edit.tail_eq (ha : Edit a kt α β a₁ a₂) :
    a.field =ᶠ[cocompact U.X] a₁.field ∧ a.field =ᶠ[cocompact U.X] a₂.field :=
  let h := mem_of_superset kt.compact_body.compl_mem_cocompact
    (compl_subset_compl.mpr kt.opening_subset)
  ⟨mem_of_superset h ha.off.1, mem_of_superset h ha.off.2⟩

variable {A : BoundaryCondition h U} {F : BallGerm.Generator K A → BallGerm.Generator K D}

lemma InducedByPlacement.edit (hf : InducedByPlacement e F) {a a₁ a₂ : BallGerm.Generator K A}
    (h : Edit a.val kt α β a₁.val a₂.val) :
    Edit (F a).val (postHole e kt) α β (F a₁).val (F a₂).val := by
  obtain ⟨_, _, _, _, d, p⟩ := hf.spec
  exact h.push (p a).framePlacement d (p a₁).framePlacement (p a₂).framePlacement
    ((p a).off (p a₁) (hf.out ..) h.off.1)
    ((p a).off (p a₂) (hf.out ..) h.off.2)

lemma InducedByPlacement.lift (hf : InducedByPlacement e F)
    {a : BallGerm.Generator K A} {b₁ b₂ : BallGerm.Generator K D} {hole : InputBall (fillingAmbient W)}
    (h : Edit (F a).val hole α β b₁.val b₂.val)
    (small : hole.body ⊆ range e.f) :
    ∃ kt : InputBall (fillingAmbient U), e.f (kt.c 0) = hole.c 0 ∧
      ∃ a₁ a₂ : BallGerm.Generator K A, Edit a.val kt α β a₁.val a₂.val ∧ F a₁ = b₁ ∧ F a₂ =
        b₂ := by
  obtain ⟨_, _, _, hg, d, p⟩ := hf.spec
  obtain ⟨kt, hk, a₁, a₂, h', p₁, p₂⟩ := h.lift (p a) d small
  let u₁ : BallGerm.Generator K A :=
    ⟨a₁, admissible_reflect hg d p₁ b₁.prop.1, A.change a.prop.2 h'.tail_eq.1⟩
  let u₂ : BallGerm.Generator K A :=
    ⟨a₂, admissible_reflect hg d p₂ b₂.prop.1, A.change a.prop.2 h'.tail_eq.2⟩
  have i := compl_subset_compl.mpr (hole.opening_subset.trans small)
  exact ⟨_, hk, u₁, u₂, h',
    Subtype.ext ((p u₁).unique p₁ ((hf.out u₁ a).trans (h.off.1.mono i))),
    Subtype.ext ((p u₂).unique p₂ ((hf.out u₂ a).trans (h.off.2.mono i)))⟩

lemma InducedByPlacement.swap (hf : InducedByPlacement e F) {a a₁ : BallGerm.Generator K A}
    (h : Swap a.val α a₁.val) : Swap (F a).val α (F a₁).val := by
  obtain ⟨_, l, r, _, _, p⟩ := hf.spec
  obtain ⟨hp, s, t, i, j, h₀, h₁, rfl⟩ := h
  refine ⟨?_, west e l s, east e r t, LabeledGerm.map W e.f i, LabeledGerm.map W e.f j, ?_, ?_, rfl⟩
  · funext y
    by_cases hy : y ∈ range e.f
    · obtain ⟨x, rfl⟩ := hy
      exact ((p a).eq_at (p a₁) x).mpr (congrFun hp x)
    exact hf.out _ _ hy
  · rw [(p a).labeledGerms, h₀]; simp [west, east]
  · rw [(p a₁).labeledGerms, h₁]; simp [west, east]

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {f : BallGerm.Generator K D → Z}

lemma InducedByPlacement.isotopyAndSwapInvariant (hf : InducedByPlacement e F)
    (hs : IsotopyAndSwapInvariant f) :
    IsotopyAndSwapInvariant (f ∘ F) :=
  ⟨fun h => hs.motion (hf.motion h), fun h => hs.swap (hf.swap h)⟩

lemma InducedByPlacement.respectsEditsAt (hf : InducedByPlacement e F) {a} {x : U.X}
    (ht : RespectsEditsAt f (F a) (e.f x)) :
    RespectsEditsAt (f ∘ F) a x :=
  fun _ _ _ _ _ hx h => ht (congrArg e.f hx) (hf.edit h)

lemma InducedByPlacement.respectsRelations (hf : InducedByPlacement e F)
    (hs : RespectsRelations f) :
    RespectsRelations (f ∘ F) :=
  ⟨hf.isotopyAndSwapInvariant hs.toIsotopyAndSwapInvariant, fun h => hs.edit (hf.edit h)⟩

def InducedByPlacement.linear (hf : InducedByPlacement e F) :
    BallGerm.SkeinModule K A →ₗ[ℂ] BallGerm.SkeinModule K D :=
  (hf.respectsRelations classOf_respectsRelations).lift

lemma InducedByPlacement.linear_classOf (hf : InducedByPlacement e F) (x) :
    hf.linear (classOf x) = classOf (F x) :=
  (hf.respectsRelations classOf_respectsRelations).lift_classOf x

structure BoundaryEquiv (A : BoundaryCondition h U) (D : BoundaryCondition h W)
    (e : Manifold.Collars.OrientedEmbedding U W) (g : U.X → Circle) :
    Prop where
  onto : Surjective e.f
  gaugeCompatible : GaugeOn h A.L (D.L ∘ e.f) g univ
  ends (v) : D.ends v ↔ A.ends (gaugePull U.toOpenManifold e.f g v)

abbrev PlacementOnly (e : Manifold.Collars.OrientedEmbedding U W) (g : U.X → Circle)
    (a : GermDiagram K U) (b : GermDiagram K W) :=
  Placed e.f g [] [] a b

lemma FramePlacement.placementOnly_degree (p : FramePlacement e [] [] a b) (ho : Surjective e.f) :
    a.degree = b.degree := by
  have eq : e.f '' TangleCategory.support a.w = TangleCategory.support b.w := by
    ext y
    obtain ⟨x, rfl⟩ := ho y
    rw [← p.frame, e.inj.mem_set_image]
    exact (place_here e x).supp_iff
  have hc :
      Topology.AlexanderSpanier.χ (TangleCategory.support a.w) = Topology.AlexanderSpanier.χ (TangleCategory.support b.w) := by
    rw [← eq]
    exact Topology.AlexanderSpanier.Complex.euler_equiv (Topology.AlexanderSpanier.homeomorphEquiv
        (R := ℚ)
      (e.embedding.isEmbedding.homeomorphImage _))
  unfold GermDiagram.degree
  rw [hc, p.labeledGerms, List.nil_append, List.append_nil, List.map_map]; rfl

lemma PlacementOnly.labeledGerms_eq (p : PlacementOnly e g a b) :
    b.labeledGerms = a.labeledGerms.map (LabeledGerm.map W e.f) := by
  rw [p.labeledGerms, List.append_nil, List.nil_append]

lemma PlacementOnly.target (p : PlacementOnly e g a b) (q : PlacementOnly e g a b₁)
    (ho : Surjective e.f) :
    b = b₁ :=
  p.unique q fun y hy => (hy (ho y)).elim

lemma PlacementOnly.source (p : PlacementOnly e g a b) (q : PlacementOnly e g a₁ b) : a = a₁ :=
  GermDiagram.ext (p.field.symm.trans q.field)
    (List.map_injective_iff.mpr (LabeledGerm.map_injective e.inj)
        (p.labeledGerms_eq.symm.trans q.labeledGerms_eq))

private lemma no_disjointOutside :
    Disjoint (range e.f) (centers (([] : List (LabeledGerm K W)) ++ [])) := by
  simp [centers_nil]

lemma placementOnly_inducedByPlacement (ho : Surjective e.f) (hg : GaugeOn h A.L (D.L ∘ e.f) g univ)
    (p : ∀ a, PlacementOnly e g a.val (F a).val) : InducedByPlacement e F :=
  ⟨⟨_, _, _, hg, no_disjointOutside, p⟩, fun _ _ y hy => (hy (ho y)).elim⟩

namespace BoundaryEquiv

variable (m : BoundaryEquiv A D e g)
include m

lemma target_exists (a : BallGerm.Generator K A) :
    ∃ b : BallGerm.Generator K D, PlacementOnly e g a.val b.val := by
  obtain ⟨b, p, _⟩ := exists_placed e g [] [] a.val 0
  have ht : DiagramFamily h R univ (fun _ => D.L) (fun _ => b) :=
    a.prop.1.const.map (.const m.gaugeCompatible) (fun _ _ => p.field)
      (fun _ _ => PlacementOnly.labeledGerms_eq p)
      (fun _ _ y hy => (hy (m.onto y)).elim)

  have he : D.ends b.field := by rw [m.ends,p.field]; exact a.prop.2
  exact ⟨⟨_, ht.admissible (0 : ℝ) trivial, he⟩, p⟩

lemma source_exists (b : BallGerm.Generator K D) :
    ∃ a : BallGerm.Generator K A, PlacementOnly e g a.val b.val := by
  let f := (Equiv.ofBijective e.f ⟨e.inj, m.onto⟩).symm
  let a : GermDiagram K U :=
    ⟨gaugePull U.toOpenManifold e.f g b.val.field, b.val.labeledGerms.map (LabeledGerm.map U f)⟩
  have p : PlacementOnly e g a b.val := by
    refine ⟨rfl, ?_⟩
    rw [List.append_nil, List.nil_append]
    unfold a; dsimp only
    rw [List.map_map, ← LabeledGerm.map_comp (V := U),
      show e.f ∘ f = id from funext f.left_inv, LabeledGerm.map_id, List.map_id]
  exact ⟨⟨_, admissible_reflect m.gaugeCompatible no_disjointOutside p b.prop.1,
        (m.ends _).mp b.prop.2⟩, p⟩

def generator : BallGerm.Generator K A ≃ BallGerm.Generator K D where
  toFun a := (m.target_exists a).choose
  invFun b := (m.source_exists b).choose
  left_inv a := Subtype.ext ((m.source_exists _).choose_spec.source (m.target_exists a).choose_spec)
  right_inv b := Subtype.ext ((m.target_exists _).choose_spec.target (m.source_exists b).choose_spec m.onto)

lemma matched (a : BallGerm.Generator K A) : PlacementOnly e g a.val (m.generator a).val :=
  (m.target_exists a).choose_spec

lemma inducedByPlacement : InducedByPlacement e (m.generator (K := K)) :=
  placementOnly_inducedByPlacement m.onto m.gaugeCompatible m.matched

private lemma inducedByPlacement_symm : ∃ f, InducedByPlacement f (m.generator (K := K)).symm := by
  let h := Equiv.ofBijective e.f ⟨e.inj, m.onto⟩
  let f : Manifold.Collars.OrientedEmbedding W U :=
    ⟨h.symm, e.preservesOrientation.inverse h.left_inv m.onto, h.symm.injective⟩
  have hg :=
    (m.gaugeCompatible.inv.comp (v := univ) f.embedding.continuous.continuousOn (mapsTo_univ ..))
  rw [show (D.L ∘ e.f) ∘ f.f = D.L from funext fun _ => congrArg D.L (h.right_inv _)] at hg
  refine ⟨f, placementOnly_inducedByPlacement h.symm.surjective hg ?_⟩
  intro b
  obtain ⟨a, rfl⟩ := m.generator.surjective b
  rw [Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · funext y; obtain ⟨x, rfl⟩ := m.onto y
    exact (gaugePull_inverse (i := f.f) (place_here e x)
      (EventuallyEq.of_eq (funext h.left_inv))).mp (congrFun (m.matched a).field x)
  · rw [List.append_nil, List.nil_append, (m.matched a).labeledGerms_eq,
      List.map_map, ← LabeledGerm.map_comp (V := W),
      show f.f ∘ e.f = id from funext h.left_inv, LabeledGerm.map_id, List.map_id]

def skeinModule : BallGerm.SkeinModule K A ≃ₗ[ℂ] BallGerm.SkeinModule K D :=
  LinearEquiv.ofLinearMap m.inducedByPlacement.linear m.inducedByPlacement_symm.choose_spec.linear
    (skeinModule_ext fun a => by rw [LinearMap.comp_apply, InducedByPlacement.linear_classOf, InducedByPlacement.linear_classOf, Equiv.apply_symm_apply]; rfl)
    (skeinModule_ext fun a => by rw [LinearMap.comp_apply, InducedByPlacement.linear_classOf, InducedByPlacement.linear_classOf, Equiv.symm_apply_apply]; rfl)

lemma skeinModule_classOf (a : BallGerm.Generator K A) :
    m.skeinModule (classOf a) = classOf (m.generator a) :=
  m.inducedByPlacement.linear_classOf a

lemma skeinModule_placementOnly (a : BallGerm.Generator K A) (b : BallGerm.Generator K D)
    (p : PlacementOnly e g a.val b.val) :
    m.skeinModule (classOf a) = classOf b := by
  rw [skeinModule_classOf]
  exact congrArg classOf (Subtype.ext ((m.matched a).target p m.onto))

lemma degree_generator (a : BallGerm.Generator K A) : (m.generator a).val.degree = a.val.degree :=
  ((m.matched a).framePlacement.placementOnly_degree m.onto).symm

end BoundaryEquiv

end

end OAI.Geometry.Skein.BallGerm
