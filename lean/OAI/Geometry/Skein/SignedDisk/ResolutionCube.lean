import OAI.Geometry.Skein.SignedDisk.MovieMap.Juxtaposition
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.Evaluation

/-!
Concatenation, shuffling and the oriented coloring assemble coherent comparisons for the resolution
cubes of words.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Word)
open TangleMovie

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor (mapCohomology₂)

section
variable {a b c d g h i j k : BoundaryDegree} {t : Base}
  (l : i = a+d) (m : k = b+g) (r : j = c+h)
  {u₁ v₁ : WebComplexes t a b} {u₂ v₂ : WebComplexes t b c} {u₃ v₃ : WebComplexes t d g}
    {u₄ v₄ : WebComplexes t g h}

lemma interchange_h
    (f₁ : (WebComplexes t a b).cohomology u₁ v₁) (f₂ : (WebComplexes t b c).cohomology u₂ v₂)
    (f₃ : (WebComplexes t d g).cohomology u₃ v₃) (f₄ : (WebComplexes t g h).cohomology u₄ v₄)
    {q} (hc : Morita.Homogeneous (0, q) f₃) :
    transportH (ResolutionCube.interchange l m r u₁ u₂ u₃ u₄)
      (ResolutionCube.interchange l m r v₁ v₂ v₃ v₄)
      (mapCohomology₂ (sideFunctor l r t) (mapCohomology₂ (stackFunctor t) f₁ f₂)
          (mapCohomology₂ (stackFunctor t) f₃ f₄)) =
      mapCohomology₂ (stackFunctor t) (mapCohomology₂ (sideFunctor l m t) f₁ f₃)
        (mapCohomology₂ (sideFunctor m r t) f₂ f₄) := by
  obtain ⟨s₁, h₁⟩ := rep f₁
  obtain ⟨s₂, h₂'⟩ := rep f₂
  obtain ⟨s₃, gs₃, h₃⟩ := rep_homogeneous hc
  obtain ⟨s₄, h₄⟩ := rep f₄

  refine transportH_slide _ _
    (.binary _ (.binary _ h₁ h₂') (.binary _ h₃ h₄))
    (.binary _ (.binary _ h₁ h₃) (.binary _ h₂' h₄)) ?_
  clear h₂'
  induction s₂ using ((WebComplexes t b c).homComplex ..).cx.toGrading.induction with
  | A _ _ h h' => simp only [map_add,LinearMap.add_apply,h,h']
  | H p f hf =>
    rw [ResolutionCube.interchange_nat l m r _ _ _ _ (show Homogeneous p f from hf) gs₃,
      show koszulSign p (0, q) = 1 by simp [koszulSign], one_smul]

end

namespace CubeStructure

variable {P : BoundaryModel} (D : CubeStructure P)
  {A B C A' B' C' L M R : OrientedBoundary}
  {x x' : Word A B} {y y' : Word A' B'} {z z' : Word L M} {l l' : List Bool}
  {u u' : Word B C} {v v' : Word B' C'} {w w' : Word M R} {n n' : List Bool}

local notation "edgeL " s:max => P.fit (Merge.left (Shuffle.merge s))
local notation "edgeR " s:max => P.fit (Merge.right (Shuffle.merge s))

lemma shuffleLayout_cat (s : Shuffle x y z l) (t : Shuffle u v w n) :
    (sideMap (edgeL s) (edgeR t) (D.stackIso x u) (D.stackIso y v)).trans (D.shuffleIso (s.cat t)) =
      (ResolutionCube.interchange (edgeL s) (edgeR s) (edgeR t)
        (D.cube x) (D.cube u) (D.cube y) (D.cube v)).trans
        ((stackMap (D.shuffleIso s) (D.shuffleIso t)).trans (D.stackIso z w)) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h⟩ :
      ∃ a b c d : List ℕ, a.length = width x ∧ b.length = width u ∧
        c.length = width y ∧ d.length = width v ∧
        ((a++b)++(c++d)).Nodup := by
    exact ⟨List.range' 1 (width x), List.range' (1 + width x) (width u),
      List.range' (1 + width x + width u) (width y),
      List.range' (1 + width x + width u + width y) (width v),
      by simp, by simp, by simp, by simp, by rw [List.append_assoc]; simp; exact List.nodup_range' ..⟩
  obtain ⟨_, hs⟩ := s.select ha hc
  obtain ⟨_, ht⟩ := t.select hb hd

  refine RespectsFrame.unique
    (.trans (.side _ _ (D.respectsFrame_cat x u ha hb) (D.respectsFrame_cat y v hc hd))
      (D.respectsFrame_shuffleLayout _ (hs.append ht)))
    (.trans (.interchange ..)
      (.trans (.stack (D.respectsFrame_shuffleLayout s hs) (D.respectsFrame_shuffleLayout t ht))
        (D.respectsFrame_cat z w (hs.widths s).2.2 (ht.widths t).2.2))) ?_
  simpa only [LabeledFrame.side_names, LabeledFrame.stack_names, D.names _ _ ha, D.names _ _ hb,
    D.names _ _ hc, D.names _ _ hd] using h

lemma byX_eq {x x' : Word A B} {u u' : Word B C}
    (f : D.cubeHom x x') (h : D.cubeHom u u') :
    D.byX f h = transportH (D.stackIso x u) (D.stackIso x' u')
      (mapCohomology₂ (stackFunctor _) f h) := rfl

lemma byY_eq (s : Shuffle x y z l) (s' : Shuffle x' y' z' l')
    (f : D.cubeHom x x') (g : D.cubeHom y y') :
    D.byY s s' f g = transportH (D.shuffleIso s) (D.shuffleIso s')
      (mapCohomology₂ (sideFunctor (edgeL s) (edgeR s) _) f g) := rfl

theorem byY_byX
    (s : Shuffle x y z l) (s' : Shuffle x' y' z' l')
    (t : Shuffle u v w n) (t' : Shuffle u' v' w' n')
    (f : D.cubeHom x x') (g : D.cubeHom y y')
    (h : D.cubeHom u u') (k : D.cubeHom v v')
    {q} (ng : Morita.Homogeneous (0, q) g) :
    D.byY (s.cat t) (s'.cat t') (D.byX f h) (D.byX g k) =
      D.byX (D.byY s s' f g) (D.byY t t' h k) := by
  rw [byY_eq, byX_eq, byX_eq, ← transportH_binary, ← transportH_trans,
    shuffleLayout_cat, shuffleLayout_cat, transportH_trans, interchange_h _ _ _ _ _ _ _ ng,
    transportH_trans, transportH_binary, byX_eq, byY_eq, byY_eq]

lemma pivot_of {x x' : Word A B}
    {f : D.cubeHom x x'} {a} (h : Represents a f) :
    D.read.pivot x x' f = D.read.toMatrix x x' a (Equivariant.positiveState _)
      (Equivariant.positiveState _) := by
  obtain ⟨_, rfl⟩ := h
  exact D.read.pivot_cl ..

lemma pivot_unit (x : Word A B) :
    D.read.pivot x x ((P.complexes A B).one _) = 1 := by
  unfold Morita.BundledCategory.one Morita.IndexedCategory.one
  rw [D.read.pivot_cl, D.read.map_one]
  exact Matrix.one_apply_eq _

lemma pivot_byX (f : D.cubeHom x x') (h : D.cubeHom u u') :
    D.read.pivot _ _ (D.byX f h) = D.read.pivot x x' f * D.read.pivot u u' h := by
  obtain ⟨_, hf⟩ := rep f
  obtain ⟨_, hh⟩ := rep h
  rw [byX_eq, D.pivot_of ((hf.binary (stackFunctor _) hh).change (D.stackIso _ _) (D.stackIso _ _)),
      D.pivot_of hf, D.pivot_of hh]
  exact D.plus_cat ..

lemma pivot_byY (s : Shuffle x y z l) (s' : Shuffle x' y' z' l')
    (f : D.cubeHom x x') (g : D.cubeHom y y') :
    D.read.pivot _ _ (D.byY s s' f g) =
      D.read.pivot x x' f * D.read.pivot y y' g := by
  obtain ⟨_, hf⟩ := rep f
  obtain ⟨_, hg⟩ := rep g
  rw [byY_eq, D.pivot_of ((hf.binary (sideFunctor _ _ _) hg).change (D.shuffleIso s)
        (D.shuffleIso s')),
    D.pivot_of hf, D.pivot_of hg]
  exact D.plus_shuffleLayout ..

def coherence (D : CubeStructure ResolutionCube.rowModel) : Coherence D.dictionary where
  toShuffleIso := D.shuffleCoherence
  pivot_id := D.pivot_unit
  pivot_stack := by
    intros
    erw [stackLayoutIso_eq]
    exact D.pivot_byX ..
  pivot_side := by
    intros
    erw [sideLayoutIso_eq]
    exact D.pivot_byY ..
  interchange := by
    intros
    rename_i h
    erw [sideLayoutIso_eq, sideLayoutIso_eq, sideLayoutIso_eq, stackLayoutIso_eq, stackLayoutIso_eq,
        stackLayoutIso_eq]
    exact D.byY_byX _ _ _ _ _ _ _ _ h

end CubeStructure

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

variable {x : Word A B} {y : Word C D} {z : Word L M} {b : List Bool}

abbrev ShuffleLayout (s : Shuffle x y z b) :=
  ChainIso (orientedModel.complexes L M)
    (juxtapose (fit s.merge.left) (fit s.merge.right) (cube x) (cube y)) (cube z)

def RespectsShuffle (s : Shuffle x y z b) (F : ShuffleLayout s) :=
  ∀ p q r, Select b p q r →
    RespectsFrame ((labeling x p).side (labeling y q) (fit s.merge.left) (fit s.merge.right))
      (labeling z r) F

private lemma shuffleLayout_ex (s : Shuffle x y z b) : ∃ F, RespectsShuffle s F := by
  induction s with
  | nil m =>
    exact ⟨sideThrough (fit m) .formal, fun _ _ _ a => by
      cases a; exact RespectsFrame.sideThrough ..⟩
  | @consLowerEmbedding A B C P Q L K M s t x y z b m k o d ih =>
    obtain ⟨F, f⟩ := ih
    have h : LowerEmbedding s P t := ⟨m, d.merge.left, k, o⟩
    refine ⟨(sideMap (fit m) (fit d.merge.right) (.refl _ (ResolutionCube.stack (stepComplex s)
            (cube x)))
      (ResolutionCube.stackLeftUnitor (cube y)).symm).trans
      ((ResolutionCube.interchange _ (fit d.merge.left) _ _ _ _ _).trans (stackMap h.lay F)), fun p q r a => ?_⟩
    cases a with
    | @lowerEmbedding _ p q r n a =>
      exact (RespectsFrame.side _ _ (RespectsFrame.refl ((labeledFrameStep s n).stack
              (labeling x p)))
        (RespectsFrame.stackLeftUnitor (labeling y q)).symm).trans
        ((RespectsFrame.interchange ..).trans ((h.sealed n).stack (f p q r a)))
  | @consUpperEmbedding A B P Q R L K M s t x y z b m k o d ih =>
    obtain ⟨F, f⟩ := ih
    have h : UpperEmbedding A s t := ⟨m, d.merge.left, k, o⟩
    refine ⟨(sideMap (fit m) (fit d.merge.right) (ResolutionCube.stackLeftUnitor (cube x)).symm
      (.refl _ (ResolutionCube.stack (stepComplex s) (cube y)))).trans
      ((ResolutionCube.interchange _ (fit d.merge.left) _ _ _ _ _).trans (stackMap h.lay F)), fun p q r a => ?_⟩
    cases a with
    | @upperEmbedding _ p q r n a =>
      exact (RespectsFrame.side _ _ (RespectsFrame.stackLeftUnitor (labeling x p)).symm
        (RespectsFrame.refl ((labeledFrameStep s n).stack (labeling y q)))).trans
        ((RespectsFrame.interchange ..).trans ((h.sealed n).stack (f p q r a)))

def shuffleLayout (s : Shuffle x y z b) : ShuffleLayout s := (shuffleLayout_ex s).choose

lemma shuffleLayout_respectsFrame (s : Shuffle x y z b) : RespectsShuffle s (shuffleLayout s) :=
  (shuffleLayout_ex s).choose_spec

open TangleMovie.Equivariant

def orientedColor (x : Word A B) : (resolutionWeb x (Equivariant.orientedVertex x)).BinaryColoring :=
  vertexColor x (positiveState x)

def consColor (s : Step A B) (x : Word B C) :
    ((face s (ResolutionCube.orientedVertex s)).stack (resolutionWeb x
          (Equivariant.orientedVertex x))).BinaryColoring := orientedColor (.cons s x)

private lemma cast_eq {α : Type*} {ι : Type*} (b : α → ι) {β : ι → Type*}
    (f : ∀ a, β (b a)) {a a' : α} (h : a = a') (e : b a = b a') :
    cast (congrArg β e) (f a) = f a' := by subst a; rfl

open Lee.BasedTangle in
lemma front_consColor (s : Step A B) (x : Word B C) :
    WebSector.leftColors (consColor s x) = orientedStepColor s :=
  (splitVertexColor_parts s x (positiveState _)).1.trans
    (cast_eq Sigma.fst (β := fun i => (face s i).BinaryColoring) (stepComplexVertexColor s)
      (show headVertex s x (positiveState _) = Equivariant.positiveStep s from first_glueStates ..) rfl)

open Lee.BasedTangle in
lemma back_consColor (s : Step A B) (x : Word B C) :
    WebSector.rightColors (consColor s x) = orientedColor x :=
  (splitVertexColor_parts s x (positiveState _)).2.trans
    (cast_eq Sigma.fst (β := fun i => (resolutionWeb x i).BinaryColoring) (vertexColor x)
      (show tailVertex s x (positiveState _) = positiveState x from second_glueStates ..) rfl)

open Lee.BasedTangle in
lemma orientedColor_W (x : Word A B) : leftBoundary (orientedColor x) = orientedBoundaryColors A :=
  (reindexColors_LeftColors ..).trans (congrArg List.ofFn
      ((Lee.Diagram.colorVector A.n).eq_symm_apply.mp x.basedComplex.left))

open Lee.BasedTangle in
lemma orientedColor_E (x : Word A B) : rightBoundary (orientedColor x) = orientedBoundaryColors B :=
  (reindexColors_RightColors ..).trans (congrArg List.ofFn
      ((Lee.Diagram.colorVector B.n).eq_symm_apply.mp x.basedComplex.right))

lemma orientedColor_oriented (x : Word A B) : Oriented (orientedColor x) := by
  induction x with
  | nil A =>
    exact oriented_through (consistent_degreeOfBoundary A (orientedColor_W _))
  | cons s x ih =>
    change Oriented (consColor s x)
    exact oriented_stack (by rw [front_consColor]; exact oriented_orientedStepColor s)
      (by rw [back_consColor]; exact ih)

abbrev OrientedColoring.cube (x : Word A B) :
    OrientedColoring (resolutionWeb x (Equivariant.orientedVertex x)) :=
  ⟨orientedColor x, orientedColor_W x, orientedColor_E x, orientedColor_oriented x⟩

abbrev orientedLabels (x : Word A B) (p : List ℕ) :=
  (labeling x p).stepLabel (Equivariant.orientedVertex x)

abbrev orientedCode (x : Word A B) (p : List ℕ) :=
  (labeling x p).code (Equivariant.orientedVertex x) (orientedColor x)

abbrev shiftedCode (x : Word A B) (p : List ℕ) (h : ℤ) :=
  (labeling x p).code (Equivariant.orientedVertex x) (toggle h (orientedColor x))

lemma orientedLabels_cons (s : Step A B) (x : Word B C) (n p) :
    orientedLabels (.cons s x) (n::p) = (labeledFrameStep s n).stepLabel
      (ResolutionCube.orientedVertex s) ++ orientedLabels x p := rfl

lemma orientedCode_cons (s : Step A B) (x : Word B C) (n p) :
    orientedCode (.cons s x) (n::p) = (labeledFrameStep s n).code (ResolutionCube.orientedVertex s)
      (orientedStepColor s) ++ orientedCode x p := by
  rw [orientedCode, orientedCode, ← front_consColor s x, ← back_consColor s x]; rfl

lemma shiftedCode_cons (s : Step A B) (x : Word B C) (n p h) :
    shiftedCode (.cons s x) (n::p) h =
      (labeledFrameStep s n).code (ResolutionCube.orientedVertex s)
        (toggle h (orientedStepColor s)) ++ shiftedCode x p h := by
  rw [shiftedCode, shiftedCode, ← front_consColor s x, ← back_consColor s x, toggle, toggle, toggle,
    ← leftColors_colorMap, ← rightColors_colorMap]
  rfl

lemma Shuffle.orientedLabels_orientedCode (d : Shuffle x y z b) {p q r} (a : Select b p q r) :
    (orientedLabels x p ++ orientedLabels y q).Perm (orientedLabels z r) ∧
      (orientedCode x p ++ shiftedCode y q (degreeOfBoundary A).charge).Perm
        (orientedCode z r) := by
  induction d generalizing p q r with
  | nil => cases a; exact ⟨.refl _, .refl _⟩
  | @consLowerEmbedding A B C P Q L K M s t x y z b m k o d ih =>
    cases a with
    | lowerEmbedding n a =>
      have h : LowerEmbedding s P t := ⟨m, d.merge.left, k, o⟩
      rw [orientedLabels_cons, orientedLabels_cons, orientedCode_cons, orientedCode_cons,
          List.append_assoc,
        List.append_assoc, step_height s, stepLabel_orientedVertex k h.m, h.orientedVertex_code]
      exact ⟨(ih a).1.append_left _, (ih a).2.append_left _⟩
  | @consUpperEmbedding A B P Q R L K M s t x y z b m k o d ih =>
    cases a with
    | upperEmbedding n a =>
      have h : UpperEmbedding A s t := ⟨m, d.merge.left, k, o⟩
      rw [orientedLabels_cons, orientedLabels_cons, shiftedCode_cons, orientedCode_cons,
          stepLabel_orientedVertex k h.m, h.orientedVertex_code]
      have move {α : Type} (l r p t : List α) (h : (l++r).Perm t) :
          (l++(p++r)).Perm (p++t) :=
        List.append_assoc l p r ▸
          (List.perm_append_comm.append_right r).trans
            ((List.append_assoc _ _ _).symm ▸ h.append_left p)
      exact ⟨move _ _ _ _ (ih a).1, move _ _ _ _ (ih a).2⟩

def Unshifted (l : List StepLabel) := ∀ g ∈ l, g.degree.1 = 0

lemma unshifted_append {l r} (h : Unshifted l) (k : Unshifted r) : Unshifted (l ++ r) :=
  fun _ m => (List.mem_append.mp m).elim (h _) (k _)

lemma unshifted_orientedLabels (x : Word A B) (p) : Unshifted (orientedLabels x p) := by
  induction x generalizing p with
  | nil => change Unshifted []; simp [Unshifted]
  | cons s x ih =>
    change Unshifted ([⟨_, ResolutionCube.shift s (ResolutionCube.orientedVertex s), _⟩] ++
        orientedLabels x p.tail)
    refine unshifted_append ?_ (ih _)
    intro g m
    rw [List.mem_singleton] at m
    rw [m]
    exact s.orientationData.degree_baseState

lemma inversionWeight_zero {l} (h : Unshifted l) : StepLabel.inversionWeight l = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have e : StepLabel.inversion g = fun _ => 0 := funext fun t => by
      simp [StepLabel.inversion, h g (by simp)]
    rw [StepLabel.inversionWeight, ih (fun g m => h g (List.mem_cons_of_mem _ m))]
    simp [StepLabel.crossWeight, e, List.map_const']

lemma unshifted_sign {l r} (h : Unshifted l) (k : Unshifted r) : StepLabel.sign l r = 1 := by
  simp [StepLabel.sign, inversionWeight_zero h, inversionWeight_zero k,
      Algebra.BigradedComplex.sign]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

/-! Binding the cube at a word concatenation. -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

open Lee Lee.Complexes
open TangleMovie TangleMovie.Equivariant

private lemma stackLayout_ex (x : Word A B) (y : Word B C) :
    ∃ F : ChainIso (orientedModel.complexes A C) (ResolutionCube.stack (cube x) (cube y))
      (cube (x.cat y)),
      ∀ p q : List ℕ, p.length = width x →
        RespectsFrame ((labeling x p).stack (labeling y q)) (labeling (x.cat y) (p++q)) F := by
  induction x with
  | nil =>
    refine ⟨ResolutionCube.stackLeftUnitor (cube y), fun p q h => ?_⟩
    simp at h
    subst p
    exact RespectsFrame.stackLeftUnitor (labeling y q)
  | cons s x ih =>
    obtain ⟨F, f⟩ := ih y
    refine ⟨(ResolutionCube.stackAssoc (stepComplex s) (cube x) (cube y)).trans
      (stackMap (.refl _ _) F), fun p q h => ?_⟩
    cases p with
    | nil => simp at h
    | cons n p =>
      simp at h
      exact (RespectsFrame.stackAssoc (labeledFrameStep s n) (labeling x p) (labeling y q)).trans
        ((RespectsFrame.refl _).stack (f p q h))

def stackLayoutX (x : Word A B) (y : Word B C) := (stackLayout_ex x y).choose

lemma stackLayout_respectsFrame (x : Word A B) (y : Word B C) {p : List ℕ} (q : List ℕ)
    (h : p.length = width x) :
    RespectsFrame ((labeling x p).stack (labeling y q)) (labeling (x.cat y) (p++q))
      (stackLayoutX x y) :=
  (stackLayout_ex x y).choose_spec p q h

open Lee.BasedTangle Lee.Diagram

private def tags {α : Type} (tagsAt : ℕ → LocalState → List α) :
    List LocalState → List ℕ → List α
  | [],_ => []
  | j::js,p => tagsAt (p.headD 0) j ++ tags tagsAt js p.tail

private lemma tags_append {α} (r : ℕ → LocalState → List α)
    (v w) (p q) (l : p.length = List.length v) :
    tags r (v ++ w) (p ++ q) = tags r v p ++ tags r w q := by
  induction v generalizing p with
  | nil =>
    simp at l
    simp [tags, l]
  | cons j v ih =>
    cases p with
    | nil => simp at l
    | cons a p =>
      simp at l
      simp [tags, ih p l]

private def stepLabels (n : ℕ) (p : LocalState) :=
  (labeledFrameStep p.step n).stepLabel p.state.1

private def stepCode (n : ℕ) (p : LocalState) :=
  (labeledFrameStep p.step n).code p.state.1 (stepComplexVertexColor p.step p.state)

lemma steps_length (x : Word A B) (i) :
    (x.localStates i).length = width x := by
  induction x with
  | nil => rfl
  | cons s x ih => simp [Word.localStates,ih]

private lemma index_stepLabel (x : Word A B) (p) (i : x.State) :
    (labeling x p).stepLabel i.1 = tags stepLabels (x.localStates i) p := by
  induction x generalizing p with
  | nil => rfl
  | cons s x ih =>
    exact congrArg ((labeledFrameStep s (p.headD 0)).stepLabel (headVertex s x i).1 ++ ·)
      (ih p.tail (tailVertex s x i))

private lemma index_code (x : Word A B) (p) (i : x.State) :
    (labeling x p).code i.1 (vertexColor x i) = tags stepCode (x.localStates i) p := by
  induction x generalizing p with
  | nil => rfl
  | cons s x ih =>
    change (labeledFrameStep s (p.headD 0)).code (headVertex s x i).1
      (WebSector.leftColors (splitVertexColor s x i)) ++
      (labeling x p.tail).code (tailVertex s x i).1 (WebSector.rightColors (splitVertexColor s x i)) = _
    rw [(splitVertexColor_parts ..).1, (splitVertexColor_parts ..).2, ih]
    rfl

lemma leftColors_vertexColor (x : Word A B) (i : x.State) :
    leftBoundary (vertexColor x i) = WebSector.boundaryList (BasedTangle.leftColors i) :=
      reindexColors_LeftColors ..

lemma rightColors_vertexColor (x : Word A B) (i : x.State) :
    rightBoundary (vertexColor x i) = WebSector.boundaryList (BasedTangle.rightColors i) :=
      reindexColors_RightColors ..

variable (x : Word A B) (y : Word B C)

lemma vertexColor_shared (i : (x.cat y).State) :
    rightBoundary (vertexColor x (x.firstState y i)) = leftBoundary
      (vertexColor y (x.secondState y i)) := by
  rw [rightColors_vertexColor, leftColors_vertexColor, x.shared y i]

def xVertexColor (i : (x.cat y).State) :=
  glueColors _ _ (vertexColor_shared x y i)

lemma stackPoint (i : (x.cat y).State) {p : List ℕ} (q : List ℕ) (l : p.length = width x) :
    LabelsAgree ((labeling x p).stack (labeling y q)) (labeling (x.cat y) (p ++ q))
      ((x.firstState y i).1, (x.secondState y i).1) i.1 (xVertexColor x y i)
        (vertexColor (x.cat y) i) := by
  have d := (x.pair_components y i).2.2
  have g : (labeling (x.cat y) (p++q)).stepLabel i.1 =
      (labeling x p).stepLabel (x.firstState y i).1 ++ (labeling y q).stepLabel (x.secondState y i).1 := by
    rw [index_stepLabel, d, tags_append _ _ _ _ _ (by rw [steps_length, l]),
      index_stepLabel, index_stepLabel]
  constructor
  · exact List.Perm.of_eq g.symm
  · rw [g]; exact StepLabel.sign_self _
  · change leftBoundary (xVertexColor x y i) = leftBoundary (vertexColor (x.cat y) i)
    rw [leftBoundary_stack,xVertexColor,leftColors_glueColors,leftColors_vertexColor,leftColors_vertexColor,x.first y i]
  · apply List.Perm.of_eq
    change (labeling x p).code (x.firstState y i).1 (WebSector.leftColors (xVertexColor x y i)) ++
      (labeling y q).code (x.secondState y i).1 (WebSector.rightColors (xVertexColor x y i)) =
      (labeling (x.cat y) (p ++ q)).code i.1 (vertexColor (x.cat y) i)
    rw [xVertexColor, leftColors_glueColors, rightColors_glueColors, index_code, index_code,
        index_code, d,
      tags_append _ _ _ _ _ (by rw [steps_length,l])]

lemma labels_two (n m : ℕ) :
    ∃ p q : List ℕ, p.length = n ∧ q.length = m ∧ (p++q).Nodup := by
  let l := List.range (n+m)
  exact ⟨l.take n,l.drop n,by simp [l],by simp [l],
    by rw [List.take_append_drop]; exact List.nodup_range⟩

lemma labels_x :
    ∃ p q : List ℕ, p.length = width x ∧
      ((labeling x p).stack (labeling y q)).names.Nodup := by
  obtain ⟨p, q, h, k, d⟩ := labels_two (width x) (width y)
  exact ⟨p, q, h, by rw [LabeledFrame.stack_names, index_names _ _ h, index_names _ _ k]; exact d⟩

variable (u : Word A B) (v : Word B C)

lemma stackLayout_eval (f : (orientedModel.complexes A C).homComplex
      (ResolutionCube.stack (cube x) (cube y)) (ResolutionCube.stack (cube u) (cube v)))
    (j : (u.cat v).State) (i : (x.cat y).State) :
    ResolutionCube.evalMatrix _ _ (change (stackLayoutX x y) (stackLayoutX u v) f) j i =
      blockMatrix (stackFrame (cubeFrame x) (cubeFrame y)) (stackFrame (cubeFrame u) (cubeFrame v))
        ((u.firstState v j).1, (u.secondState v j).1) ((x.firstState y i).1,
            (x.secondState y i).1) f
        (xVertexColor u v j) (xVertexColor x y i) := by
  obtain ⟨p, q, h, d⟩ := labels_x x y
  obtain ⟨r, s, k, e⟩ := labels_x u v
  exact (stackLayout_respectsFrame x y q h).eval_blockMatrix (stackLayout_respectsFrame u v s k) d e
    (stackPoint _ _ i _ h) (stackPoint _ _ j _ k) _

lemma stackLayout_paste (f : cubeMaps x u) (g : cubeMaps y v) {d} (h : Homogeneous d g) :
    normalizedMatrix _ _ (change (stackLayoutX x y) (stackLayoutX u v)
        (map (stackFunctor _) (f ⊗₀ g))) =
      gradedTensor d.1 (normalizedMatrix x u f) (normalizedMatrix y v g) := by
  apply toOrdinary_injective
  rw [toOrdinary_gradedTensor, evalMatrix_normalizedMatrix, evalMatrix_normalizedMatrix,
      evalMatrix_normalizedMatrix]
  ext j i
  rw [stackLayout_eval, blockMatrix_X _ _ _ _ _ _ _ h, Matrix.smul_apply, stackMatrix_entry,
      xVertexColor, xVertexColor,
    leftColors_glueColors, leftColors_glueColors, rightColors_glueColors, rightColors_glueColors]
  rfl

lemma add_change {S : Morita.BundledCategory} {a b c d : S}
    (p : ChainIso S a c) (q : ChainIso S b d) (f g : S.homComplex a b) :
    change p q (f+g) = change p q f + change p q g := by simp [change]

lemma stackLayout_plus (f : cubeMaps x u) (g : cubeMaps y v) :
    normalizedMatrix _ _ (change (stackLayoutX x y) (stackLayoutX u v)
        (map (stackFunctor _) (f ⊗₀ g)))
      (positiveState _) (positiveState _) =
      normalizedMatrix x u f (positiveState _) (positiveState _) * normalizedMatrix y v g
        (positiveState _) (positiveState _) := by
  induction g using (cubeMaps y v).cx.toGrading.induction with
  | H d g h =>
    rw [stackLayout_paste _ _ _ _ _ _ h, gradedTensor, Matrix.of_apply, positiveState_left,
        positiveState_left, positiveState_right, positiveState_right,
      height_orientedVertex, mul_zero, χ_zero, one_mul]
  | A =>
    simp only [map_add, Matrix.add_apply, mul_add, add_change, *]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

open TangleMovie.Equivariant

variable {x u : Word A B} {y v : Word C D} {z w : Word L M} {b b' : List Bool}
  (s : Shuffle x y z b) (t : Shuffle u v w b')

abbrev yOrientedColoring :=
  (OrientedColoring.cube x).side (OrientedColoring.cube y) s.merge.left s.merge.right

lemma sidePoint {p q r} (a : Select b p q r) :
    LabelsAgree
      ((labeling x p).side (labeling y q) (fit s.merge.left) (fit s.merge.right))
      (labeling z r)
      (Equivariant.orientedVertex x, Equivariant.orientedVertex y) (Equivariant.orientedVertex z)
        (yOrientedColoring s).webColoring (orientedColor z) := by
  obtain ⟨h, k⟩ := s.orientedLabels_orientedCode a
  constructor
  · exact h
  · exact unshifted_sign (unshifted_append (unshifted_orientedLabels x p)
        (unshifted_orientedLabels y q)) (unshifted_orientedLabels z r)
  · exact (yOrientedColoring s).leftColors.trans (orientedColor_W z).symm
  · let j := pairColors (fit s.merge.left) (fit s.merge.right)
        (orientedColor x) (toggle (degreeOfBoundary A).charge (orientedColor y))
    change ((labeling x p).code (Equivariant.orientedVertex x) (lo j) ++
      (labeling y q).code (Equivariant.orientedVertex y) (hi j)).Perm (orientedCode z r)
    unfold j
    rw [lo_pairColors, hi_pairColors]
    exact k

lemma labels_y :
    ∃ p q r, Select b p q r ∧
      ((labeling x p).side (labeling y q) (fit s.merge.left) (fit s.merge.right)).names.Nodup := by
  obtain ⟨p, q, h, k, d⟩ := labels_two (width x) (width y)
  obtain ⟨r, a⟩ := s.select h k
  exact ⟨p, q, r, a, by rw [LabeledFrame.side_names, index_names _ _ h, index_names _ _ k]; exact d⟩

lemma shuffleLayout_eval (f : (orientedModel.complexes L M).homComplex
    (juxtapose (fit s.merge.left) (fit s.merge.right) (cube x) (cube y))
    (juxtapose (fit s.merge.left) (fit s.merge.right) (cube u) (cube v))) :
    normalizedMatrix z w (change (shuffleLayout s) (shuffleLayout t) f) (positiveState w)
      (positiveState z) =
      blockMatrix (sideFrame (fit s.merge.left) (fit s.merge.right) (cubeFrame x) (cubeFrame y))
        (sideFrame (fit s.merge.left) (fit s.merge.right) (cubeFrame u) (cubeFrame v))
        (Equivariant.orientedVertex u, Equivariant.orientedVertex v) (Equivariant.orientedVertex x,
            Equivariant.orientedVertex y) f (yOrientedColoring t).webColoring
          (yOrientedColoring s).webColoring := by
  rw [normalizedMatrix_plus]
  obtain ⟨_, _, _, a, d⟩ := labels_y s
  obtain ⟨_, _, _, a', d'⟩ := labels_y t
  exact (shuffleLayout_respectsFrame s _ _ _ a).eval_blockMatrix
    (shuffleLayout_respectsFrame t _ _ _ a') d d'
    (sidePoint s a) (sidePoint t a') _

lemma lo_yOrientedColoring : lo (yOrientedColoring s).webColoring = orientedColor x := lo_pairColors ..

lemma hi_yOrientedColoring :
    hi (yOrientedColoring s).webColoring = toggle (degreeOfBoundary A).charge (orientedColor y) :=
  hi_pairColors ..

lemma shuffleLayout_plus (f : cubeMaps x u) (g : cubeMaps y v) :
    normalizedMatrix z w (change (shuffleLayout s) (shuffleLayout t)
      (map (sideFunctor (fit s.merge.left) (fit s.merge.right) _) (f ⊗₀ g)))
      (positiveState w) (positiveState z) =
      normalizedMatrix x u f (positiveState u) (positiveState x) * normalizedMatrix y v g
        (positiveState v) (positiveState y) := by
  induction g using (cubeMaps y v).cx.toGrading.induction with
  | A => simp only [map_add, Matrix.add_apply, add_change, mul_add, *]
  | H i g h =>
    have cross1 : koszulSign i (vertexDegree x (Equivariant.orientedVertex x)) = 1 := by
      simp [koszulSign, height_orientedVertex]
    rw [shuffleLayout_eval, blockMatrix_Y _ _ _ _ _ _ _ _ _ h, cross1, one_smul, sideMatrix_entry,
      lo_yOrientedColoring, lo_yOrientedColoring, hi_yOrientedColoring, hi_yOrientedColoring, mul_left_comm, normalizedMatrix_plus, normalizedMatrix_plus]
    exact congrArg (_ * ·)
      ((orientedColor_oriented y).evalAt (orientedColor_oriented v)
        (blockMatrix_loc (cubeFrame y) (cubeFrame v) _ _ h).2 (degreeOfBoundary A).charge)

def orientedModelStructureData : CubeStructure orientedModel where
  cube := cube
  read := evaluation _ _
  unitIso A := .refl _ (unitComplex .formal (degreeOfBoundary A))
  stackIso := stackLayoutX
  shuffleIso := shuffleLayout
  labeling := labeling
  names := index_names
  respectsFrame_nil A := RespectsFrame.refl (LabeledFrame.through .formal (degreeOfBoundary A))
  respectsFrame_cat x y _ _ h _ := stackLayout_respectsFrame x y _ h
  respectsFrame_shuffleLayout s _ _ _ a := shuffleLayout_respectsFrame s _ _ _ a
  paste x u y v _ _ f g h := stackLayout_paste x y u v f g h
  plus_cat x u y v f g := stackLayout_plus x y u v f g
  plus_shuffleLayout s t f g := shuffleLayout_plus s t f g

def structureData : CubeStructure rowModel :=
  rowModel_orientedModel.symm ▸ orientedModelStructureData

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

open Lee.Diagram (Position)

structure SingleWeb {a b : BoundaryDegree} (u : WebComplexes .formal a b) (k : ℕ)
    (g : SmoothingType) where
  web : Web a b
  layout : ChainIso (WebComplexes .formal a b) u (webObject .formal web)
  hasSmoothingType : HasSmoothingType k g web.diagram

structure TurnLayouts {P : BoundaryModel} (H : CubeStructure P) where
  cup : ∀ {n} (i : Position n) (x y' h),
    SingleWeb (H.cube (.cons (.cup i x y' h) (.nil _))) i.val .cup
  cap : ∀ {n} (i : Position n) (x y' h),
    SingleWeb (H.cube (.cons (.cap i x y' h) (.nil _))) i.val .cap

def orientedModelTurnLayouts : TurnLayouts orientedModelStructureData where
  cup i x y h :=
    let s := Step.cup i x y h
    ⟨face s (orientedVertex s), ResolutionCube.stackRightUnitor (stepComplex s), hasSmoothingType_face s (orientedVertex s)⟩
  cap i x y h :=
    let s := Step.cap i x y h
    ⟨face s (orientedVertex s), ResolutionCube.stackRightUnitor (stepComplex s), hasSmoothingType_face s (orientedVertex s)⟩

def turnLayouts : TurnLayouts structureData :=
  transport rowModel_orientedModel.symm orientedModelStructureData orientedModelTurnLayouts
where
  transport {P P' : BoundaryModel} (e : P = P') (H : CubeStructure P)
      (t : TurnLayouts H) : TurnLayouts (e ▸ H : CubeStructure P') := by subst P'; exact t

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

def resolutionCubes : WordModel webSectors := ResolutionCube.structureData.dictionary

namespace ResolutionCube

def coherence : Coherence resolutionCubes := structureData.coherence

end ResolutionCube

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

def movieMaps : MovieEvaluation resolutionCubes :=
  MovieMap.movies ResolutionCube.coherence

end

end OAI.Geometry.Skein.SignedDisk
