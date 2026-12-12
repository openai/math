import OAI.Algebra.KoszulUnshuffle
import OAI.Geometry.Skein.BallGerm.BoundaryChange
import OAI.Geometry.Skein.BallGerm.GaugeDeformation
import OAI.Geometry.Skein.BallGerm.MovingPoints

/-!
Signed permutations, motion and shrinking generate relations on diagram evaluations. Respect for
these relations can be checked on local replacements.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {D : BoundaryCondition h W}

variable {a b c a' : BallGerm.Generator K D}
variable {kt : InputBall (fillingAmbient W)} {α β s : ℂ}

open SeparatingCut

private lemma blocks_via {X : Type} {d : X → ℤ} {l r : List X}
    (p : SignedPerm d l r s) (f : X → List X)
    (eq : ∀ x, SeparatingCut.weight d (f x) = d x) :
    SignedPerm d (l.flatMap f) (r.flatMap f) s := by
  induction p with
  | refl => exact .refl _
  | trans _ _ h k => exact h.trans k
  | swap p x y q =>
    simp only [List.flatMap_append, List.flatMap_cons]
    rw [← eq x, ← eq y, ← List.append_assoc (f x), ← List.append_assoc (f y)]
    exact ((SignedPerm.block ..).suffixWith _).prefixWith _

private lemma via_replace {X : Type} {d : X → ℤ} {l r m l' r' : List X} {x : X}
    (p : SignedPerm d (l ++ x :: r) (l' ++ x :: r') s) (n : (l ++ x :: r).Nodup)
    (e : SeparatingCut.weight d m = d x) :
    SignedPerm d (l ++ m ++ r) (l' ++ m ++ r') s := by
  classical
  let f (y : X) := if y = x then m else [y]

  have nf (p : List X) (h : x ∉ p) : p.flatMap f = p := by
    induction p with
    | nil => rfl
    | cons y p ih =>
      simp only [List.mem_cons, not_or] at h
      rw [List.flatMap_cons, ih h.2, show f y = [y] from ite_eq_right (Ne.symm h.1)]
      rfl
  have eq (l r : List X) (n : (l ++ x :: r).Nodup) :
      (l ++ x :: r).flatMap f = l ++ m ++ r := by
    obtain ⟨-, nr, j⟩ := List.nodup_append.mp n
    rw [List.flatMap_append, List.flatMap_cons, nf l
      (fun h => j _ h x (List.mem_cons_self ..) rfl),
      nf r (List.nodup_cons.mp nr).1,
      show f x = m from ite_eq_left rfl, List.append_assoc]
  rw [← eq _ _ n, ← eq _ _ (p.perm.nodup_iff.mp n)]
  apply blocks_via p
  intro y
  by_cases h : y = x
  · rw [h, show f x = m from ite_eq_left rfl, e]
  · simp [f, h, SeparatingCut.weight]

lemma BallEdit.gradeZ {w : Frame W.toOpenManifold} {i : LabeledBall K W} {m}
    (p : BallEdit i w m) :
    SeparatingCut.weight LabeledGerm.gradeZ m = i.lbl.g.1 := by
  cases p with
  | plug L d he _ =>
    rw [he, SeparatingCut.weight, inputGerms, List.map_map, List.finRange,
        List.map_ofFn, List.sum_ofFn]
    change ∑ j, (d.g j).1 = d.degree.1
    simp [BallOperation.degree, outputDegree, Prod.fst_sum]
  | reparam j hr _ =>
    obtain ⟨_, _, _, _, e⟩ := hr
    simp [SeparatingCut.weight, LabeledGerm.gradeZ, toGerm, e]

private lemma localReplacement_signedPermutation {l l' r r' : List (LabeledGerm K W)}
    {x : LabeledGerm K W} {i : LabeledBall K W}
    (pp : SignedPerm LabeledGerm.gradeZ (l ++ x :: r) (l' ++ x :: r') s)
    (n : (l ++ x :: r).Nodup)
    (pe : a.val.field = a'.val.field)
    (eg : i.lbl.g.1 = x.gradeZ)
    (t : LocalReplacement a.val l i r b.val) :
    ∃ b' : BallGerm.Generator K D, LocalReplacement a'.val l' i r' b'.val ∧
      SignedPermutation b.val s b'.val := by
  obtain ⟨off, m, eb, refit⟩ := t
  let B : GermDiagram K W := ⟨b.val.field, l' ++ m ++ r'⟩
  have e : SignedPermutation b.val s B :=
    ⟨rfl, eb.symm ▸ via_replace pp n (refit.gradeZ.trans eg)⟩
  exact ⟨SignedPermutation.generator b e, ⟨by rw [← pe]; exact off, _, rfl, refit⟩, e⟩

lemma Edit.signedPermutation (t : Edit a.val kt α β b.val c.val)
    (p : SignedPermutation a.val s a'.val) :
    ∃ b' c' : BallGerm.Generator K D, Edit a'.val kt α β b'.val c'.val ∧
      SignedPermutation b.val s b'.val ∧ SignedPermutation c.val s c'.val := by
  obtain ⟨l, r, _, _, _, _, hp, hb, hc⟩ := t
  obtain ⟨pe, pp⟩ := p
  have n := List.Nodup.of_map _ a.prop.1.distinctCenters
  rw [hp.labeledGerms] at pp n
  obtain ⟨l', r', p'⟩ := List.mem_iff_append.mp
    (pp.perm.subset (List.mem_append_right _ (List.mem_cons_self ..)))

  rw [p'] at pp
  obtain ⟨b', hb', pb⟩ := localReplacement_signedPermutation pp n pe rfl hb
  obtain ⟨c', hc', pc⟩ := localReplacement_signedPermutation pp n pe rfl hc
  refine ⟨b', c', ⟨_, _, _, _, _, _, ⟨p', ?_, ?_⟩, hb', hc'⟩, pb, pc⟩
  · have perm : (l ++ r).Perm (l' ++ r') :=
      (List.perm_middle.symm.trans (pp.perm.trans List.perm_middle)).cons_inv
    refine hp.disjointCenters.mono_right ?_
    rintro _ ⟨_, hi, rfl⟩
    exact ⟨_, perm.symm.subset hi, rfl⟩
  · rw [← show a.val.w = a'.val.w from congrArg Field.frame pe]; exact hp.cone

lemma FollowsIsotopy.framePlacement {L : W.X → LocalPhases} {f : AmbientIsotopy W}
    {c : ℝ → GermDiagram K W}
    (hc : FollowsIsotopy h L c f) (t) : FramePlacement (f.e t) [] [] (c 0) (c t) :=
  ⟨hc.frame t, by rw [List.append_nil, List.nil_append]; exact hc.labeledGerms t⟩

lemma Edit.ambientIsotopy (t : Edit a.val kt α β b.val c.val)
    {f : AmbientIsotopy W} {d : ℝ → GermDiagram K W}
    (m : FollowsIsotopy h D.L d f) (e : d 0 = a.val) :
    ∃ b' c' : BallGerm.Generator K D, Edit (d 1) (postHole (f.e 1) kt) α β b'.val c'.val ∧
      Motion h D.L b.val b'.val ∧ Motion h D.L c.val c'.val := by
  obtain ⟨g, start, shine, small⟩ := f.gauge D.base
  have rope : IsotopyGauge h D.L f g := ⟨start, shine, small⟩
  obtain ⟨v, ev, mv, offv⟩ := rope.keep m b.prop.1 kt.open_opening (by rw [e]; exact t.centers.1)
    (by rw [e]; exact t.off.1)
  obtain ⟨w, ew, mw, offw⟩ := rope.keep m c.prop.1 kt.open_opening (by rw [e]; exact t.centers.2)
    (by rw [e]; exact t.off.2)
  have mb : Motion h D.L b.val (v 1) := ev ▸ mv.motion
  have mc : Motion h D.L c.val (w 1) := ew ▸ mw.motion

  refine ⟨⟨_, mb.last, D.change b.prop.2 mb.tail_eq⟩,
    ⟨_, mc.last, D.change c.prop.2 mc.tail_eq⟩, ?_, mb, mc⟩
  rw [← e, ← ev, ← ew] at t
  exact t.push (m.framePlacement 1) (by simp [centers_nil]) (mv.framePlacement 1)
    (mw.framePlacement 1)
    (offv 1) (offw 1)

private lemma coneFamily {z : GermDiagram K W}
    (t : Edit a.val kt α β b.val c.val)
    (m : Relation.ReflTransGen (AmbientMotion h D.L) a.val z) :
    Motion h D.L a.val z ∧
      ∃ (kt' : InputBall (fillingAmbient W)) (b' c' : BallGerm.Generator K D), Edit z kt' α β b'.val c'.val ∧
        Motion h D.L b.val b'.val ∧ Motion h D.L c.val c'.val := by
  induction m with
  | refl =>
    exact ⟨.refl a.prop.1, _, b, c, t, .refl b.prop.1, .refl c.prop.1⟩
  | @tail x y _ h ih =>
    obtain ⟨ma, _, _, _, t', mb, mc⟩ := ih
    let a' : BallGerm.Generator K D := ⟨x, ma.last, D.change a.prop.2 ma.tail_eq⟩
    obtain ⟨_, _, m, e, rfl⟩ := h
    obtain ⟨_, _, t'', nb, nc⟩ := Edit.ambientIsotopy (a := a') t' m e
    exact ⟨ma.trans (e ▸ m.motion), _, _, _, t'', mb.trans nb, mc.trans nc⟩

lemma Edit.motion [IsotopyAndCompression] (t : Edit a.val kt α β b.val c.val)
    (m : Motion h D.L a.val a'.val) :
    ∃ kt', ∃ b' c' : BallGerm.Generator K D, Edit a'.val kt' α β b'.val c'.val ∧
      Motion h D.L b.val b'.val ∧ Motion h D.L c.val c'.val :=
  (coneFamily t (IsotopyAndCompression.isotopy _ _ _ _ _ _ m)).2

lemma Edit.shrink [IsotopyAndCompression] (t : Edit a.val kt α β b.val c.val)
    {S : Set W.X} (hs : S ∈ 𝓝 (kt.c 0)) :
    ∃ kt' : InputBall (fillingAmbient W), kt'.c 0 = kt.c 0 ∧ kt'.body ⊆ S ∧
      ∃ b' c' : BallGerm.Generator K D, Edit a.val kt' α β b'.val c'.val ∧
        Motion h D.L b.val b'.val ∧ Motion h D.L c.val c'.val := by
  have te := t
  obtain ⟨_, _, _, _, _, _, hp, _⟩ := te
  obtain ⟨f, hS, pins, frame⟩ := IsotopyAndCompression.compression _ _ _ _ _ _ _ _ a.prop.1 hp S hs
  have m : FollowsIsotopy h D.L (fun _ => a.val) f :=
    ⟨a.prop.1.const, Eventually.of_forall fun _ _ => rfl, pins, frame⟩

  refine ⟨_, ?_, ?_, t.ambientIsotopy m rfl⟩
  · obtain ⟨p, hp, e⟩ := t.center
    have hm : a.val.labeledGerms.map (LabeledGerm.map W (f.e 1).f) = a.val.labeledGerms.map id :=
      (pins 1).symm.trans (List.map_id _).symm
    change (f.e 1).f (kt.c 0) = _
    rw [e, ← LabeledGerm.center_map (V := W) (f.e 1).f p, List.map_inj_left.mp hm p hp]
    rfl
  · rintro _ ⟨_, hx, rfl⟩
    exact hS ⟨_, hx, rfl⟩

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {f : BallGerm.Generator K D → Z}

lemma respectsEdits_of (h : ∀ t ∈ a.val.centers, RespectsEditsAt f a t) : RespectsEdits f a :=
  fun _ _ _ _ _ _ _ he => h _ he.center rfl he

lemma respectsEdits_nil (f : BallGerm.Generator K D → Z) (h : a.val.labeledGerms = []) :
    RespectsEdits f a :=
  respectsEdits_of (by rw [GermDiagram.centers, h, centers_nil]; intro t ht; cases ht)

lemma RespectsEditsAt.signedPermutation (hf : IsotopyAndSwapInvariant f) {x}
    (ha : RespectsEditsAt f a x)
    (p : SignedPermutation a.val s a'.val) :
    RespectsEditsAt f a' x := by
  intro b c kt α β hx t
  obtain ⟨_, _, t', pb, pc⟩ := t.signedPermutation p.symm
  rw [hf.signedPermutation p.symm, hf.signedPermutation pb, hf.signedPermutation pc,
    ha hx t', smul_add, smul_comm s α, smul_comm s β]

lemma RespectsEdits.signedPermutation (hf : IsotopyAndSwapInvariant f) (ha : RespectsEdits f a)
    (p : SignedPermutation a.val s a'.val) :
    RespectsEdits f a' :=
  fun _ => (ha _).signedPermutation hf p

lemma RespectsEdits.motion [IsotopyAndCompression] (hf : IsotopyAndSwapInvariant f)
    (ha : RespectsEdits f a)
    (m : Motion h D.L a.val a'.val) :
    RespectsEdits f a' := by
  intro x b c kt α β _ t
  obtain ⟨_, _, _, t', mb, mc⟩ := t.motion m.symm
  rw [← hf.motion m, hf.motion mb, hf.motion mc]
  exact ha _ rfl t'

lemma InducedByPlacement.respectsEditsAt_iff [IsotopyAndCompression] {A : BoundaryCondition h U}
    {e : Manifold.Collars.OrientedEmbedding U W}
    {F : BallGerm.Generator K A → BallGerm.Generator K D} (lay : InducedByPlacement e F)
      (hf : IsotopyAndSwapInvariant f)
    {a : BallGerm.Generator K A} {x : U.X} :
    RespectsEditsAt (f ∘ F) a x ↔ RespectsEditsAt f (F a) (e.f x) := by
  refine ⟨?_, lay.respectsEditsAt⟩
  intro ha b c kt α β hx t
  have hs : range e.f ∈ 𝓝 (kt.c 0) :=
    e.embedding.isOpen_range.mem_nhds (hx.symm ▸ mem_range_self x)
  obtain ⟨_, hk, hi, _, _, t', mb, mc⟩ := t.shrink hs
  obtain ⟨_, eq, _, _, t'', rfl, rfl⟩ := lay.lift t' hi
  rw [hf.motion mb, hf.motion mc]
  exact ha (e.inj (eq.trans (hk.trans hx))) t''

variable {Z' : Type*} [AddCommGroup Z'] [Module ℂ Z']

lemma RespectsEditsAt.linear {x} (ha : RespectsEditsAt f a x) (g : Z →ₗ[ℂ] Z') :
    RespectsEditsAt (g ∘ f) a x := by
  intro _ _ _ _ _ hx t
  simp only [comp_apply]
  rw [ha hx t, map_add, map_smul, map_smul]

end

end OAI.Geometry.Skein.BallGerm
