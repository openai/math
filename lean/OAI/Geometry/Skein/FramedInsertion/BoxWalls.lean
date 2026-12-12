import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.FramedInsertion.BoundaryCharts

/-!
Local coordinates on the walls of a moving box control transversality of the sampled frames.
-/

namespace OAI.Geometry.Skein.FramedInsertion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein TangleCategory FramedFamily PhasedTangle WeightedTangle

namespace DiskCylinders

abbrev Sheet := (Manifold.Collars.euclidean 2).toOpenManifold

abbrev cap := Metric.closedBall (0 : Plane) 1

abbrev interval := Icc (-1 : ℝ) 1

abbrev ends (u : ℝ) := u = -1 ∨ u = 1

abbrev K : Set PortCoordinates := cap ×ˢ DiskCylinders.interval

abbrev Box := Inner Manifold.Collars.planeCylinder

abbrev Faces := Manifold.Collars.planeCylinder.bd

abbrev StripM := Faces.prod LineM

theorem compactK : IsCompact K :=
  (isCompact_closedBall _ _).prod isCompact_Icc

abbrev interiorCoords (z : Box.X) : PortCoordinates := (z.1.val, z.2.val)

theorem interiorCoords_inj : Injective interiorCoords := fun _ _ e =>
  Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

theorem interiorCoords_mem (z) : interiorCoords z ∈ K :=
  ⟨Metric.ball_subset_closedBall z.1.prop, Ioo_subset_Icc_self z.2.prop⟩

theorem nonempty : Nonempty Box.X :=
  ⟨⟨⟨(0 : Plane), Metric.mem_ball_self (x := (0 : Plane)) zero_lt_one⟩,
        ⟨0, neg_one_lt_zero, zero_lt_one⟩⟩⟩

lemma plate_localDiffeoAt (x : Manifold.Collars.planeDisk.X) :
    LocalDiffeoAt Manifold.Collars.planeDisk.toOpenManifold Sheet Subtype.val x :=
  localDiffeoAt_val (A := Sheet) (show TopologicalSpace.Opens Plane from ⟨Metric.ball 0 1,
        Metric.isOpen_ball⟩) x

lemma interiorCoords_localDiffeoAt (z : Box.X) : LocalDiffeoAt Box PortSpace interiorCoords z :=
  (plate_localDiffeoAt z.1).prod (localDiffeoAt_val (A := LineM) ⟨Band, isOpen_Ioo⟩ z.2)

def cast (x : Faces.X) : Plane := Sum.elim Subtype.val Subtype.val x

/-- Extended collar, including negative depths. -/
def shift (z : StripM.X) : PortCoordinates :=
  (cast z.1, Sum.elim (fun _ => z.2 - 1) (fun _ => -(z.2 - 1)) z.1)

abbrev face (x : Faces.X) : PortCoordinates := shift (x, 0)

private theorem cancel {i j k : ℕ} {A : OpenManifold i} {B : OpenManifold j} {C : OpenManifold k}
    {f : A.X → B.X} {g : B.X → C.X} {x}
    (h : LocalDiffeoAt A B f x) (k : LocalDiffeoAt A C (g ∘ f) x) : LocalDiffeoAt B C g (f x) :=
  ((show LocalDiffeoAt A C (g ∘ f) (h.inv (f x)) from h.at_inv.symm ▸ k).comp
      h.localDiffeoAt_inv).congr
    (h.right.mono fun _ e => congrArg g e)

private lemma west (x : Manifold.Collars.planeDisk.X) :
    LocalDiffeoAt Manifold.Collars.planeDisk.toOpenManifold Faces Sum.inl x :=
  Manifold.Collars.planeDisk.atlas.localDiffeo_inl Manifold.Collars.planeDisk.atlas x

private lemma east (x : Manifold.Collars.planeDisk.X) :
    LocalDiffeoAt Manifold.Collars.planeDisk.toOpenManifold Faces Sum.inr x :=
  Manifold.Collars.planeDisk.atlas.localDiffeo_inr Manifold.Collars.planeDisk.atlas x

lemma cast_localDiffeoAt : ∀ x, LocalDiffeoAt Faces Sheet cast x := by
  rintro (x|x)
  · exact cancel (west x) (plate_localDiffeoAt x)
  · exact cancel (east x) (plate_localDiffeoAt x)

private lemma shift_left (x : ℝ) : LocalDiffeoAt LineM LineM (fun y => y-1) x :=
  localDiffeoAt_diffeo (A := LineM) (B := LineM)
    { toFun := fun y : ℝ => y - 1
      invFun := fun y : ℝ => y + 1
      left_inv := fun _ => sub_add_cancel _ _
      right_inv := fun _ => add_sub_cancel_right _ _
      contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)
      contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const) } x

lemma line_neg (x : ℝ) : LocalDiffeoAt LineM LineM Neg.neg x :=
  localDiffeoAt_diffeo (A := LineM) (B := LineM) (ContinuousLinearEquiv.neg ℝ).toDiffeomorph x

lemma shift_localDiffeoAt : ∀ z, LocalDiffeoAt StripM PortSpace shift z := by
  rintro ⟨x|x,t⟩
  · exact cancel (A := Manifold.Collars.planeDisk.toOpenManifold.prod LineM) (x := (x, t))
      (B := StripM) (f := Prod.map Sum.inl id) ((west x).prod (localDiffeoAt_id (A := LineM) (x := t)))
      ((plate_localDiffeoAt x).prod (shift_left t))
  · exact cancel (A := Manifold.Collars.planeDisk.toOpenManifold.prod LineM) (x := (x, t))
      (B := StripM) (f := Prod.map Sum.inr id) ((east x).prod (localDiffeoAt_id (A := LineM) (x := t)))
      ((plate_localDiffeoAt x).prod ((line_neg _).comp (shift_left t)))

lemma cast_lt : ∀ x, ‖cast x‖ < 1 := by
  rintro (x|x) <;> exact mem_ball_zero_iff.mp x.prop

lemma face_ends : ∀ x, ends (face x).2 := by
  rintro (x|x)
  · exact .inl (zero_sub _)
  · exact .inr ((congrArg Neg.neg (zero_sub _)).trans (neg_neg _))

lemma face_mem (x) : face x ∈ K :=
  ⟨mem_closedBall_zero_iff.mpr (cast_lt x).le, by rcases face_ends x with h|h <;> rw [h] <;> constructor <;> norm_num⟩

def lateralBoundary (z : PortCoordinates) : Prop := ‖z.1‖ = 1 ∧ z.2 ∈ DiskCylinders.interval

lemma lateralBoundary_mem {z} (h : lateralBoundary z) : z ∈ K :=
  ⟨mem_closedBall_zero_iff.mpr h.1.le, h.2⟩

lemma pieces {z} (h : z ∈ K) : z ∈ range interiorCoords ∨ lateralBoundary z ∨ z ∈ range face := by
  rcases (mem_closedBall_zero_iff.mp h.1).eq_or_lt with hs|ht
  · exact .inr (.inl ⟨hs, h.2⟩)
  let x : Manifold.Collars.planeDisk.X := ⟨z.1, mem_ball_zero_iff.mpr ht⟩
  rcases h.2.1.eq_or_lt with u|u
  · exact .inr (.inr ⟨.inl x, Prod.ext rfl ((zero_sub _).trans u)⟩)
  rcases h.2.2.eq_or_lt with v|v
  · exact .inr (.inr ⟨.inr x, Prod.ext rfl
      (((congrArg Neg.neg (zero_sub _)).trans (neg_neg _)).trans v.symm)⟩)
  exact .inl ⟨(x, ⟨z.2, u, v⟩), rfl⟩

abbrev inset (z : (CollarDomain Manifold.Collars.planeCylinder).X) : StripM.X := (z.1, z.2.val)

lemma inset_localDiffeoAt (z) :
    LocalDiffeoAt (CollarDomain Manifold.Collars.planeCylinder) StripM inset z :=
  localDiffeoAt_id.prod (localDiffeoAt_val (A := LineM) ⟨OpenUnit, isOpen_Ioo⟩ z.2)

lemma interiorCoords_rise :
    interiorCoords ∘ Manifold.Collars.planeCylinder.body.innerCollar = shift ∘ inset := by
  apply funext
  rintro ⟨x|x,t⟩
  · rw [comp_apply, Cylinder.cylinder_rise_inl]; rfl
  · rw [comp_apply, Cylinder.cylinder_rise_inr]; rfl

lemma shift_miss {z : StripM.X} (hz : z.2 ≤ 0) : shift z ∉ range interiorCoords := by
  rintro ⟨⟨y, u⟩, e⟩
  have a := u.prop
  change -1 < u.val ∧ u.val < 1 at a
  rcases z with ⟨(x|x),t⟩
  · have : u.val = t - 1 := congrArg Prod.snd e
    linarith
  · have : u.val = -(t - 1) := congrArg Prod.snd e
    linarith

variable {X : Type} {s : Set X} {W : X → Frame PortSpace} {p : X}

structure VanishesNearSide (s : Set X) (W : X → Frame PortSpace) : Prop where
  side : ∀ z, lateralBoundary z → ∀ᶠ z' in 𝓝 z, ∀ p ∈ s, W p z' = 0
  ends : ∀ z : PortCoordinates, ‖z.1‖ < 1 → ends z.2 →
    ∃ T : Frame Sheet, ∀ᶠ z' in 𝓝 z, ∀ p ∈ s, W p z' = pullFrame PortSpace Prod.fst T z'

abbrev frameEq (W : X → Frame PortSpace) (T : Frame Sheet) (p : X) (y : Plane) (u : ℝ) :=
  W p (y, u) = pullFrame PortSpace Prod.fst T (y, u)

abbrev boundaryFrame (w : Frame PortSpace) := pullFrame Faces face w

abbrev core (w : Frame PortSpace) := pullFrame Box interiorCoords w

lemma face_smoothAt (x) : SmoothAt Faces PortSpace face x :=
  (shift_localDiffeoAt _).smoothAt.comp (smoothAt_id.pair (smoothAt_const _))

lemma tube {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {L : Set B} {x : A} (hL : IsCompact L) (p : A × B → Prop)
    (h : ∀ y ∈ L, ∀ᶠ z in 𝓝 (x, y), p z) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ L, p (a, y) := by
  have s : {x} ×ˢ L ⊆ interior {z | p z} := by
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨u, _, ou, _, xu, sub, k⟩ :=
    generalized_tube_lemma isCompact_singleton hL isOpen_interior s
  filter_upwards [ou.mem_nhds (xu (mem_singleton x))]
    with a ha y hy using interior_subset (k ⟨ha, sub hy⟩)

lemma compact_plate {R : Plane → Prop} (h : ∀ y : Plane, ‖y‖ = 1 → ∀ᶠ z in 𝓝 y, R z) :
    ∀ᶠ x in cocompact Manifold.Collars.planeDisk.X, R x.val := by
  let L := cap \ interior {y | R y}
  have c : IsCompact L := (isCompact_closedBall _ _).diff isOpen_interior
  have sub : L ⊆ range (Subtype.val : Manifold.Collars.planeDisk.X → Plane) := by
    rintro y ⟨hy, hj⟩
    rcases (mem_closedBall_zero_iff.mp hy).eq_or_lt with e|e
    · exact (hj (mem_interior_iff_mem_nhds.mpr (h y e))).elim
    · exact ⟨⟨y, mem_ball_zero_iff.mpr e⟩, rfl⟩
  have ck : IsCompact ((Subtype.val : Manifold.Collars.planeDisk.X → Plane) ⁻¹' L) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset sub])
  filter_upwards [ck.compl_mem_cocompact] with x hx
  exact by_contradiction fun hr =>
    hx ⟨Metric.ball_subset_closedBall x.prop,mt (@interior_subset _ _ {y | R y} x.val) hr⟩

lemma blank_pullFrame {i j : ℕ} {A : OpenManifold i} {B : OpenManifold j} {f : A.X → B.X}
    {w : Frame B} {x : A.X} (h : w (f x) = 0) : pullFrame A f w x = 0 :=
  pullFrame_mono (b' := 0) h

lemma VanishesNearSide.side_uniform (h : VanishesNearSide s W) :
    ∀ᶠ x in cocompact Manifold.Collars.planeDisk.X, ∀ u ∈ DiskCylinders.interval, ∀ p ∈ s,
      W p (x.val, u) = 0 :=
  compact_plate (R := fun y => ∀ u ∈ DiskCylinders.interval, ∀ p ∈ s, W p (y, u) = 0)
    (fun _ hy => tube isCompact_Icc (fun z => ∀ p ∈ s, W p z = 0)
      (fun _ hu => h.side _ ⟨hy, hu⟩))

lemma VanishesNearSide.small (h : VanishesNearSide s W) :
    ∀ᶠ z in atInfinity Manifold.Collars.planeCylinder, ∀ p ∈ s, core (W p) z = 0 :=
  Cylinder.atInfinity_cylinder.mpr (h.side_uniform.mono fun _ j t p hp =>
    blank_pullFrame (j _ (Ioo_subset_Icc_self t.prop) p hp))

lemma VanishesNearSide.boundaryFrame_small (h : VanishesNearSide s W) :
    ∀ᶠ x in cocompact Faces.X, ∀ p ∈ s, boundaryFrame (W p) x = 0 := by
  obtain ⟨L, c, sub⟩ := mem_cocompact.mp h.side_uniform
  refine mem_of_superset
    (((c.image continuous_inl).union (c.image continuous_inr)).compl_mem_cocompact) ?_
  rintro (x|x) hx p hp
  · exact blank_pullFrame (sub (show x ∉ L from fun j => hx (.inl ⟨_, j, rfl⟩))
      _ (face_mem (Sum.inl x)).2 p hp)
  · exact blank_pullFrame (sub (show x ∉ L from fun j => hx (.inr ⟨_, j, rfl⟩))
      _ (face_mem (Sum.inr x)).2 p hp)

lemma VanishesNearSide.exists_localEndFrame {z : PortCoordinates} (h : VanishesNearSide s W)
    (hy : z.1 ∈ cap) (hu : DiskCylinders.ends z.2) :
    ∃ T : Frame Sheet, ∀ᶠ z' in 𝓝 z, ∀ p ∈ s, W p z' = pullFrame PortSpace Prod.fst T z' := by
  rcases (mem_closedBall_zero_iff.mp hy).eq_or_lt with r|r
  · have : z.2 ∈ interval := by rcases hu with e|e <;> rw [e] <;> constructor <;> norm_num
    exact ⟨0, h.side z ⟨r, this⟩⟩
  · exact h.ends z r hu

lemma VanishesNearSide.exists_endFrame (h : VanishesNearSide s W) {u} (hu : DiskCylinders.ends u) :
    ∀ᶠ v in 𝓝 u, ∀ y ∈ cap, ∃ T, ∀ p ∈ s,
       frameEq W T p y u ∧ frameEq W T p y v := by
  refine tube (isCompact_closedBall _ _) (fun z =>
    ∃ T, ∀ p ∈ s, frameEq W T p z.2 u ∧ frameEq W T p z.2 z.1) ?_
  intro y hy
  obtain ⟨T, tp⟩ := h.exists_localEndFrame (z := (y, u)) hy hu
  filter_upwards [((continuous_snd.prodMk continuous_const).tendsto (u, y)).eventually tp,
    ((continuous_snd.prodMk continuous_fst).tendsto (u, y)).eventually tp]
      with z i j using ⟨T, fun p hp => ⟨i p hp, j p hp⟩⟩

lemma VanishesNearSide.face_fresh (h : VanishesNearSide s W) :
    ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x, ∃ T, ∀ p ∈ s,
      W p (face x) = pullFrame PortSpace Prod.fst T (face x) ∧
      W p (shift (x, d)) = pullFrame PortSpace Prod.fst T (shift (x, d)) := by
  have l : DiskCylinders.ends (0 - 1) := .inl (zero_sub _)
  have r : DiskCylinders.ends (-(0 - 1)) := .inr (by norm_num)
  have L : Continuous (fun z : ℝ => z - 1) := continuous_id.sub continuous_const
  filter_upwards [(L.tendsto 0).eventually (h.exists_endFrame l),
    (L.neg.tendsto 0).eventually (h.exists_endFrame r)] with d i j x
  have m : cast x ∈ cap := (face_mem x).1
  rcases x with x|x
  · exact i _ m
  · exact j _ m

def Germ (s : Set X) (W : X → Frame PortSpace) (β : Frame Faces) :=
  ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x p, p ∈ s →
    pullFrame StripM shift (W p) (x, d) = pullFrame StripM Prod.fst β (x, d)

lemma VanishesNearSide.germ (h : VanishesNearSide s W) (hp : p ∈ s) :
    Germ s W (boundaryFrame (W p)) := by
  refine h.face_fresh.mono ?_
  intro d hd x q hq
  obtain ⟨T, i⟩ := hd x
  have m : boundaryFrame (W p) x = pullFrame Faces cast T x :=
    (pullFrame_mono (i p hp).1).trans ((face_smoothAt x).pullFrame_comp smoothAt_fst T)
  refine (pullFrame_mono (i q hq).2).trans ?_
  erw [(shift_localDiffeoAt _).smoothAt.pullFrame_comp smoothAt_fst,
    show Prod.fst ∘ shift = cast ∘ Prod.fst from rfl,
    ← smoothAt_fst.pullFrame_comp (cast_localDiffeoAt _).smoothAt]
  exact pullFrame_mono m.symm

private lemma fst_surj {i j : ℕ} {A : OpenManifold i} {B : OpenManifold j} {z} :
    Surjective (derivAt (A.prod B) A Prod.fst z) := by
  rw [d_fst]
  exact fun y => ⟨(y, 0), rfl⟩

lemma t_depth :
    Tendsto (fun z => z.2.val) (nearBoundary Manifold.Collars.planeCylinder) (𝓝 (0 : ℝ)) := by
  intro u hu
  obtain ⟨r, r0, sub⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨d, d0, hd⟩ := exists_between (lt_min r0 zero_lt_one)
  refine ⟨⟨d, d0, (lt_min_iff.mp hd).2⟩, fun z hz => sub ?_⟩
  change z.2.val < d at hz
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos z.2.prop.1]
  exact hz.trans (lt_min_iff.mp hd).1

lemma Germ.collar {β} (h : Germ s W β) :
    ∀ᶠ z in nearBoundary Manifold.Collars.planeCylinder, ∀ p ∈ s,
      pullFrame (CollarDomain Manifold.Collars.planeCylinder)
        Manifold.Collars.planeCylinder.body.innerCollar (core (W p)) z =
      pullFrame (CollarDomain Manifold.Collars.planeCylinder) Prod.fst β z := by
  filter_upwards [t_depth.eventually h] with z hz p hp
  unfold core
  erw [(strip_here Manifold.Collars.planeCylinder _).smoothAt.pullFrame_comp
      (interiorCoords_localDiffeoAt _).smoothAt, interiorCoords_rise,
    ← (inset_localDiffeoAt z).smoothAt.pullFrame_comp (shift_localDiffeoAt _).smoothAt]
  exact (pullFrame_mono (hz z.1 p hp)).trans ((inset_localDiffeoAt z).smoothAt.pullFrame_comp
      smoothAt_fst β)

structure AgreesAtBoundary (s : Set X) (W : X → Frame PortSpace)
    (t : WeightedTangle.Boundary Manifold.Collars.planeCylinder) :
    Prop where
  vanishesNearSide : VanishesNearSide s W
  germ : Germ s W (BoundaryFrame t)

private lemma shallower (d : OpenUnit) : ∃ t, t < d := by
  obtain ⟨t, t0, td⟩ := exists_between d.prop.1
  exact ⟨⟨t, t0, td.trans d.prop.2⟩, td⟩

variable {t : WeightedTangle.Boundary Manifold.Collars.planeCylinder}

lemma VanishesNearSide.agreesAtBoundary_sample (h : VanishesNearSide s W) (hp : p ∈ s)
    (a : DecoratedTangle t) (sample : core (W p) =ᶠ[cocompact Box.X] frame a) :
    AgreesAtBoundary s W t := by
  have g := h.germ hp
  suffices boundaryFrame (W p) = BoundaryFrame t from ⟨h, this ▸ g⟩
  have e :
      ∀ᶠ z in nearBoundary Manifold.Collars.planeCylinder, boundaryFrame (W p) z.1 =
        BoundaryFrame t z.1 := by
    filter_upwards [g.collar, a.collar,
        (nearBoundary_tends Manifold.Collars.planeCylinder).eventually sample]
      with z r k m using (cancel_d (A := CollarDomain Manifold.Collars.planeCylinder) (B := Faces) (x := z) fst_surj).mp
        ((r p hp).symm.trans ((pullFrame_mono m).trans (MatchesBoundary.sep.mp k).1))
  obtain ⟨d, hd⟩ := e
  obtain ⟨u, hu⟩ := shallower d
  exact funext fun x => hd (x, u) hu

lemma AgreesAtBoundary.agreesAtInfinity (h : AgreesAtBoundary s W t) :
    AgreesAtInfinity s t (fun p => core (W p)) := by
  intro a
  apply off_compact Manifold.Collars.planeCylinder
  · filter_upwards [h.vanishesNearSide.small, a.trivialAtInfinity] with z w k p hp
      using (w p hp).trans (congrArg Fiber.frame k).symm
  · filter_upwards [h.germ.collar, a.collar] with z hz k p hp
      using (strip_here Manifold.Collars.planeCylinder z).cancel.mp
        ((hz p hp).trans (MatchesBoundary.sep.mp k).1.symm)

lemma AgreesAtBoundary.act (h : AgreesAtBoundary s W t) (hp : p ∈ s)
    (n : ∀ z, RegularFrameAt Box (core (W p)) z) :
    ∃ a : DecoratedTangle t, frame a = core (W p) :=
  ⟨realize (a := makeField (core (W p)) 1) (fun z => ⟨n z, fun _ => rfl, by simp⟩)
      (h.vanishesNearSide.small.mono fun _ i => Fiber.ext (i p hp) rfl)
      (h.germ.collar.mono fun z i =>
        MatchesBoundary.sep.mpr ⟨i p hp, (congrFun t.boundary.u_one z.1).symm⟩), rfl⟩

private lemma regularAt_fst {i j : ℕ} {A : OpenManifold i} {B : OpenManifold j} {w : Frame A}
    {x : A.X} {y : B.X}
    (h : RegularFrameAt (A.prod B) (pullFrame (A.prod B) Prod.fst w) (x, y)) :
      RegularFrameAt A w x := by
  let dec := pullFrame (A.prod B) Prod.fst w
  let f := fun z : A.X => (z, y)
  have s z : SmoothAt A (A.prod B) f z := smoothAt_id.pair (smoothAt_const _)
  have e : pullFrame A f dec = w :=
    funext fun z => ((s z).pullFrame_comp smoothAt_fst w).trans (congrFun (pullFrame_id w) z)
  change RegularFrameAt (A.prod B) dec (f x) at h
  have k : RegularFrameAt A (pullFrame A f dec) x := h.pull (s x) (fun m => by
    rw [e]
    intro v
    obtain ⟨u, hu⟩ := h.surjective m v
    exact ⟨derivAt (A.prod B) A Prod.fst (f x) u, hu⟩)
  exact e ▸ k

lemma Germ.regular_boundary {β} (h : Germ s W β) (hp : p ∈ s)
    (n : ∀ z, RegularFrameAt Box (core (W p)) z) (x) : RegularFrameAt Faces β x := by
  obtain ⟨d, hd⟩ := h.collar
  obtain ⟨y, hy⟩ := shallower d
  let z := (x, y)
  apply regularAt_fst (B := openUnitInterval) (y := y)
  let f := Manifold.Collars.planeCylinder.body.innerCollar
  have j := strip_here Manifold.Collars.planeCylinder z
  have k :
      RegularFrameAt (CollarDomain Manifold.Collars.planeCylinder)
        (pullFrame (CollarDomain Manifold.Collars.planeCylinder) f (core (W p))) z :=
    (n _).pull j.smoothAt (fun m => ((n _).surjective m).comp j.bij.2)
  apply k.congr
  filter_upwards [(continuous_snd.tendsto z).eventually (gt_mem_nhds hy)] with z' hz'
  exact hd z' hz' p hp

lemma VanishesNearSide.exists_boundaryLabels (h : VanishesNearSide s W) (hp : p ∈ s)
    (n : ∀ z, RegularFrameAt Box (core (W p)) z) :
    ∃ t : WeightedTangle.Boundary Manifold.Collars.planeCylinder, AgreesAtBoundary s W t := by
  have g := h.germ hp
  have k := g.regular_boundary hp n
  obtain ⟨_, c, sub⟩ := mem_cocompact.mp h.boundaryFrame_small
  have cm : IsCompact (TangleCategory.support (boundaryFrame (W p))) :=
    c.of_isClosed_subset (closed_of_regularFrameAt k)
      (fun _ hot => by_contradiction fun m => hot (sub m p hp))
  obtain ⟨a, ha⟩ := mk_spot k cm
  rw [← ha] at g
  exact ⟨unphasedBackground Manifold.Collars.planeCylinder a, h, g⟩

end DiskCylinders

end

end OAI.Geometry.Skein.FramedInsertion
