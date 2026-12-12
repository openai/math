import OAI.Algebra.KoszulUnshuffle
import OAI.Geometry.ExoticSphere.SurfaceDegree
import OAI.Geometry.Skein.BallGerm.BoundaryChange
import OAI.Geometry.Skein.BallGerm.NestedBalls

/-!
Homogeneous local relations give a grading on the skein quotient. Projection onto each degree is
computed on representatives.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {D : BoundaryCondition h W}

open EulerShift

section
variable {L : W.X → LocalPhases} {a b c : GermDiagram K W}
    {kt : InputBall (fillingAmbient W)} {l r : List (LabeledBall K W)} {i : LabeledBall K W}

lemma localReplacement_grading
    (shift : ExoticSphere.SurfaceDegree.CompatibleShift K) (rr : ReparamRefl K)
    (p : TangleCategory.Filling K (fillingAmbient W))
    (hp : p.list = l ++ i :: r) (wp : p.w = a.w)
    (cp : IsClosed p.exteriorSurface) (rp : Topology.AlexanderSpanier.FiniteCohomology
        p.exteriorSurface)
    (hb : Admissible h L b)
    (h : LocalReplacement a (l.map toGerm) i (r.map toGerm) b) :
    p.degree = b.degree := by
  obtain ⟨e, _, pin, refit⟩ := h
  have ew : EqOn p.w b.w i.openingᶜ := by
    rw [wp]; exact fun _ hx => congrArg Fiber.frame (e hx)
  have ht := CompatibleBalls.of_filling p
  rw [hp] at ht
  cases refit with
  | plug j d el state =>
    have s := NestedBalls.items i d
    have ht' := ht.replace ew (NestedBalls.compatibleBalls i d state)
      ((NestedBalls.inside i s).trans i.opening_subset)
    have m : Realizes b (ht'.toFilling hb.regularOffCenters) :=
      ⟨rfl, by
        change (l ++ _ ++ r).map toGerm = _
        rw [List.map_append, List.map_append, NestedBalls.toGerms i s, pin]⟩
    have : TopologicalSpace.MetrizableSpace (fillingAmbient W).X := ExoticSphere.SurfaceDegree.metrizable W
    rw [m.degree]
    exact ExoticSphere.SurfaceDegree.degree_insert shift cp rp
      ⟨l, r, _, i.toInputBall, j, d, by rw [← el]; exact hp, rfl, s, ew, state⟩
  | reparam j h cone =>
    have ep : p.exterior ⊆ i.openingᶜ :=
      p.exterior_avoids (by simp [hp])
    have ht' := ht.replace ew (CompatibleBalls.single.mpr cone)
      (by simp [balls_cons, balls_nil, h.1])
    rw [List.append_assoc, List.singleton_append] at ht'
    have m : Realizes b (ht'.toFilling hb.regularOffCenters) :=
      ⟨rfl, by
        change (l ++ _).map toGerm = _
        simp [pin]⟩
    rw [m.degree]
    exact ExoticSphere.SurfaceDegree.degree_reco (by rw [hp]; exact rr.middle h) (ew.mono ep)

lemma localReplacement_degree
    (shift : ExoticSphere.SurfaceDegree.CompatibleShift K) (rr : ReparamRefl K)
    (ha : Admissible h L a) (ra : Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a.w))
    (hb : Admissible h L b)
    {J : FramedLink} {g : Bidegree} {x y : K.Label J g}
    {l r : List (LabeledGerm K W)}
    (p : IsolatedBall a l (labeledBall kt x) r)
    (f : LocalReplacement a l (labeledBall kt y) r b) :
    a.degree = b.degree := by
  obtain ⟨l, r, h, rfl, rfl⟩ := p.compatibleBalls ha
  have i : Realizes a (h.toFilling ha.regularOffCenters) :=
    ⟨rfl, by
      change (l ++ _).map toGerm = _
      rw [p.labeledGerms, List.map_append, List.map_cons]⟩
  have u : CompatibleBalls a.w (l ++ labeledBall kt y :: r) :=
    CompatibleBalls.middle.mpr ((CompatibleBalls.middle (i := labeledBall kt x)).mp h)
  have eq :
      (h.toFilling ha.regularOffCenters).exteriorSurface =
        (u.toFilling ha.regularOffCenters).exteriorSurface := by
    rw [Filling.exteriorSurface_openings, Filling.exteriorSurface_openings]
    change (openings (l ++ _ :: _))ᶜ ∩ _ = (openings (l ++ _ :: _))ᶜ ∩ _
    rw [openings_append, openings_cons, openings_append, openings_cons]
    rfl
  rw [i.degree]
  exact (ExoticSphere.SurfaceDegree.degree_mix (x := x) (y := y) (l := l) (r := r) (b := kt)
      (s := h.toFilling ha.regularOffCenters) (t := u.toFilling ha.regularOffCenters) rfl rfl
      rfl).trans
    (localReplacement_grading shift rr (u.toFilling ha.regularOffCenters) rfl rfl
      (eq ▸ i.closed ha) (eq ▸ i.admissibleSupport_iff.mp ra) hb f)

lemma Edit.degree
    (shift : ExoticSphere.SurfaceDegree.CompatibleShift K) (rr : ReparamRefl K)
    (ha : Admissible h L a) (ra : Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a.w))
    (hb : Admissible h L b) (hc : Admissible h L c)
    {α β} (e : Edit a kt α β b c) :
    a.degree = b.degree ∧ a.degree = c.degree :=
  let ⟨_, _, _, _, _, _, p, f, g⟩ := e
  ⟨localReplacement_degree shift rr ha ra hb p f, localReplacement_degree shift rr ha ra hc p g⟩

end

structure HomogeneousRelations (K : BallOperations) (D : BoundaryCondition h W) : Prop where
  motion (a b : BallGerm.Generator K D) : Motion h D.L a.val b.val → a.val.degree = b.val.degree
  edit (a b c : BallGerm.Generator K D) (kt α β) :
    Edit a.val kt α β b.val c.val → a.val.degree = b.val.degree ∧ a.val.degree = c.val.degree

lemma homogeneousRelations_of_ready [IsotopyAndCompression]
    (shift : ExoticSphere.SurfaceDegree.CompatibleShift K) (rr : ReparamRefl K)
    (ready : ∀ a : BallGerm.Generator K D, Topology.AlexanderSpanier.FiniteCohomology
        (TangleCategory.support a.val.w)) : HomogeneousRelations K D :=
  ⟨fun _ _ m => m.degree, fun a b c _ _ _ =>
    Edit.degree shift rr a.property.1 (ready a) b.property.1 c.property.1⟩

lemma skeinModule_sums {motive : BallGerm.SkeinModule K D → Prop} (x : BallGerm.SkeinModule K D)
    (onGenerator : ∀ (a : BallGerm.Generator K D) (t : ℂ), motive (t • classOf a))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  rw [← one_smul ℂ x]
  generalize (1 : ℂ) = t
  induction x using skeinModule_induction generalizing t with
  | onGenerator => exact onGenerator ..
  | zero => rwa [smul_zero]
  | add _ _ hx hy => rw [smul_add]; exact add _ _ (hx _) (hy _)
  | smul _ _ hx => rw [smul_smul]; exact hx _

namespace HomogeneousRelations
open OAI.Algebra.BigradedComplex
variable (d : HomogeneousRelations K D)

include d

lemma filter_ok (g : Bidegree) :
    BallGerm.RespectsRelations (fun a : BallGerm.Generator K D => if a.val.degree =
        g then classOf a else 0) where
  motion m := by rw [d.motion _ _ m,classOf_respectsRelations.motion m]
  swap s := by
    rw [s.signedPermutation.degree, classOf_respectsRelations.swap s]
    split; rfl; rw [smul_zero]
  edit e := by
    rw [← (d.edit _ _ _ _ _ _ e).1, ← (d.edit _ _ _ _ _ _ e).2, classOf_respectsRelations.edit e]
    split; rfl; rw [smul_zero, smul_zero, add_zero]

def part (g : Bidegree) := (d.filter_ok g).lift

lemma part_classOf (g : Bidegree) (a : BallGerm.Generator K D) :
    d.part g (classOf a) = if a.val.degree = g then classOf a else 0 :=
  (d.filter_ok g).lift_classOf a

lemma range_part (g : Bidegree) : LinearMap.range (d.part g) = layer K D g := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using skeinModule_induction with
    | onGenerator a =>
      rw [part_classOf]; split
      · rename_i e; exact Submodule.subset_span ⟨a, e, rfl⟩
      · exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, e, rfl⟩
    exact ⟨_, (d.part_classOf _ _).trans (ite_eq_left e)⟩

def levels (offset : Bidegree) : Grading ℂ (BallGerm.SkeinModule K D) where
  proj i := d.part (i - offset)
  proj_idempotent i x := by
    induction x using skeinModule_induction with
    | onGenerator a =>
      rw [part_classOf]; split
      · rename_i e; rw [part_classOf, ite_eq_left e]
      · rw [map_zero]
    | zero => simp
    | add => simp only [map_add, *]
    | smul => simp only [map_smul, *]
  proj_orthogonal i j x ne := by
    induction x using skeinModule_induction with
    | onGenerator a =>
      rw [part_classOf]; split
      · rename_i e; rw [part_classOf, e, ite_eq_right (by simpa using Ne.symm ne)]
      · rw [map_zero]
    | zero => simp
    | add => simp [*]
    | smul => simp [*]
  spans p a b x := by
    apply skeinModule_sums
    · intro t u
      apply b (t.val.degree + offset)
      rw [map_smul, part_classOf, add_sub_cancel_right, ite_eq_left rfl]
    · exact b 0 _ (map_zero _)
    · exact fun _ _ hx hy => a hx hy

lemma levels_H (offset i : Bidegree) :
    (d.levels offset).component i = layer K D (i-offset) := d.range_part _

lemma levels_classOf (offset : Bidegree) (a : BallGerm.Generator K D) :
    classOf a ∈ (d.levels offset).component (a.val.degree + offset) := by
  rw [d.levels_H, add_sub_cancel_right]
  exact Submodule.subset_span ⟨_, rfl, rfl⟩

end HomogeneousRelations

variable {e : Manifold.Collars.OrientedEmbedding U W} {l r : List (LabeledGerm K W)}
  {a a' : GermDiagram K U} {b b' : GermDiagram K W}

lemma FramePlacement.support (p : FramePlacement e l r a b) :
    e.f ⁻¹' TangleCategory.support b.w = TangleCategory.support a.w := by
  rw [← p.frame]
  exact Set.ext fun x => (place_here e x).supp_iff.symm

lemma framePlacement_delta
    (p : FramePlacement e l r a b) (p' : FramePlacement e l r a' b')
    (ra : Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a.w))
      (ra' : Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a'.w))
    (lb : IsLocallyClosed (TangleCategory.support b.w)) (lb' : IsLocallyClosed (TangleCategory.support b'.w))
    (rb : Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support b.w))
    {C : Set W.X} (hC : IsClosed C) (ic : C ⊆ range e.f)
    (eq : EqOn b.w b'.w Cᶜ) :
    Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support b'.w) ∧ b.degree - b'.degree = a.degree -
      a'.degree := by
  have := ExoticSphere.SurfaceDegree.metrizable W
  have h := Topology.AlexanderSpanier.Euler.delta e.embedding hC ic lb lb'
    (Set.ext fun x => and_congr_left fun hx => by
      change b.w x ≠ 0 ↔ b'.w x ≠ 0; rw [eq hx])
    ⟨rb, rfl⟩ (a := Topology.AlexanderSpanier.χ (TangleCategory.support a.w)) (b := Topology.AlexanderSpanier.χ (TangleCategory.support a'.w))
    (by rw [p.support]; exact ⟨ra, rfl⟩)
    (by rw [p'.support]; exact ⟨ra', rfl⟩)
  refine ⟨h.1, ?_⟩
  unfold GermDiagram.degree
  rw [h.2, p.labeledGerms, p'.labeledGerms]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, LabeledGerm.map]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sub]
    abel
  · simp only [Prod.snd_add, Prod.snd_sub]
    abel

lemma framePlacement_agree_off
    (p : FramePlacement e l r a b) (p' : FramePlacement e l r a' b')
    (off : EqOn b.w b'.w (range e.f)ᶜ)
    {C : Set W.X} (eq : EqOn a.w a'.w (e.f ⁻¹' Cᶜ)) :
    EqOn b.w b'.w Cᶜ := by
  rw [← p.frame, ← p'.frame] at eq
  intro x hx
  by_cases hr : x ∈ range e.f
  · obtain ⟨x, rfl⟩ := hr
    exact (place_here e x).cancel.mp (eq hx)
  exact off hr

end

end OAI.Geometry.Skein.BallGerm
