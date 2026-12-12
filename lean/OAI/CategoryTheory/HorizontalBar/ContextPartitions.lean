import OAI.CategoryTheory.DG.SplitFamily
import OAI.Geometry.ExoticSphere.SlotAction.PlacementSquare

/-!
Embeddings of colored contexts give insertion and projection maps. Complementary embeddings split
the value of a diagram into two tensor factors.
-/

/-! ## Partitions of contexts -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory DG OAI.Geometry.ExoticSphere.SlotAction
attribute [local instance] asGrammar

universe u v
variable {C D : Type}

structure ContextEmbedding (x y : ContextPresentation C) where
  atCell : x.ι → y.ι
  injective : Function.Injective atCell
  preservesColor (i) : y.color (atCell i) = x.color i

variable {x y z : ContextPresentation C} [LinearGrammar C] [LinearGrammar D]

namespace ContextEmbedding

omit [LinearGrammar C] in
theorem ext {e f : ContextEmbedding x y} (h : ∀ i, e.atCell i = f.atCell i) : e = f := by
  cases e; cases f; congr; exact funext h

def identity (x : ContextPresentation C) : ContextEmbedding x x :=
  ⟨id, Function.injective_id, fun _ => rfl⟩

def seq (e : ContextEmbedding x y) (f : ContextEmbedding y z) : ContextEmbedding x z :=
  ⟨_, f.injective.comp e.injective, fun _ => (f.preservesColor _).trans (e.preservesColor _)⟩

variable (e : ContextEmbedding x y)

def insert : x.toInputs ⟶ y.toInputs :=
  Inputs.inject _ _ _ e.injective e.preservesColor

def select : y.toInputs ⟶ x.toInputs :=
  Inputs.pick _ _ _ e.injective e.preservesColor

theorem total : Inputs.Total e.insert := Inputs.total_inject _ _ _

theorem select_identity : (identity x).select = 𝟙 _ := Inputs.pick_id _

theorem select_seq (f : ContextEmbedding y z) :
    f.select ≫ e.select = (e.seq f).select :=
  Inputs.pick_comp ..

@[reassoc]
theorem insert_select : e.insert ≫ e.select = 𝟙 _ :=
  Inputs.inject_pick ..

open OAI.Geometry.ExoticSphere.SlotAction.LinearGrammar

lemma term_insert (i) :
    e.insert.term (e.atCell i) =
      ascribe (var _ i) _ (e.preservesColor i).symm :=
  Inputs.term_inject ..

lemma used_here (i : x.ι) :
    i ∈ used (e.insert.term (e.atCell i)) := by
  simp [e.term_insert]

lemma test_used {i j} (h : i ∈ used (e.insert.term j)) :
    j = e.atCell i :=
  e.insert.disjointInputs h (e.used_here i)

lemma insert_unique (f : x.toInputs ⟶ y.toInputs)
    (p : ∀ i, f.term (e.atCell i) =
         ascribe (var _ i) _ (e.preservesColor i).symm) : f = e.insert := by
  apply Inputs.hom_ext
  intro j
  by_cases h : j ∈ Set.range e.atCell
  · obtain ⟨i, rfl⟩ := h
    rw [p, e.term_insert]
  apply Eq.trans (b := vac _ _)
  · rw [← used_empty]
    refine Set.eq_empty_of_forall_notMem fun i q => ?_
    exact h ⟨i, f.disjointInputs (by simp [p]) q⟩
  · symm
    rw [← used_empty]
    exact Set.eq_empty_of_forall_notMem fun i q => h ⟨i, (e.test_used q).symm⟩

lemma eq_insert_of_comp_select (f : x.toInputs ⟶ y.toInputs)
    (h : f ≫ e.select = 𝟙 _) : f = e.insert := by
  refine e.insert_unique _ fun i => ?_
  have q := congrArg (fun g : x.toInputs ⟶ x.toInputs => g.term i) h
  dsimp only [select] at q
  rw [Inputs.term_comp_pick, Inputs.term_id] at q
  rw [← q, Inputs.chase_ascribe, ascribe_refl]

lemma insert_identity : (identity x).insert = 𝟙 _ :=
  ((identity x).eq_insert_of_comp_select _ (by rw [select_identity, Category.id_comp])).symm

lemma insert_seq (f : ContextEmbedding y z) :
    e.insert ≫ f.insert = (e.seq f).insert :=
  eq_insert_of_comp_select _ _ (by rw [←select_seq, Category.assoc, f.insert_select_assoc, e.insert_select])

lemma insert_of_surj (surj : Function.Surjective e.atCell) :
    e.select ≫ e.insert = 𝟙 _ := by
  apply Inputs.hom_ext
  intro j
  obtain ⟨i, rfl⟩ := surj j
  rw [Inputs.term_comp, e.term_insert, sub_ascribe, var_sub, select, Inputs.term_pick,
    Inputs.chase_ascribe, ascribe_refl, Inputs.term_id]

lemma restrictTerm {w : ContextPresentation C} (g : y.toInputs ⟶ w.toInputs)
    (h : Inputs.usedInputs g ⊆ Set.range e.atCell) :
    e.select ≫ e.insert ≫ g = g := by
  rw [← Category.assoc]
  apply Inputs.hom_ext
  intro j
  rw [Inputs.term_comp]
  apply sub_vars
  intro i k
  obtain ⟨a, rfl⟩ := h ⟨j, k⟩
  rw [Inputs.term_comp, e.term_insert, sub_ascribe, var_sub, select, Inputs.term_pick,
    Inputs.chase_ascribe, ascribe_refl]

lemma support_insert_test {w : ContextPresentation C} (g : y.toInputs ⟶ w.toInputs)
    (i : x.ι) (h : e.atCell i ∈ Inputs.usedInputs g) :
    i ∈ Inputs.usedInputs (e.insert ≫ g) := by
  rw [Inputs.usedInputs_comp]
  exact ⟨_, h, e.used_here i⟩

lemma support_select : Inputs.usedInputs e.select = Set.range e.atCell :=
  Inputs.usedInputs_pick ..

def proj : y.ctx ⟶ x.ctx :=
  y.contextMap x e.select

lemma proj_seq (f : ContextEmbedding y z) : f.proj ≫ e.proj = (e.seq f).proj := by
  rw [proj, proj, ← ContextPresentation.contextMap_comp, e.select_seq]; rfl

lemma proj_identity : (identity x).proj = 𝟙 _ := by
  rw [proj, select_identity, ContextPresentation.contextMap_id]

lemma live_proj (i : y.ι) :
    y.key i ∈ DG.live e.proj ↔ i ∈ Set.range e.atCell := by
  rw [proj, ContextPresentation.live_contextMap, e.support_select]

lemma isProjection : ProjectionUpToIso e.proj := by
  rw [proj, select, ContextPresentation.contextMap_pick]
  exact TermContext.projectionUpToIso_select ..

def post (p : C → D) : ContextEmbedding (x.post p) (y.post p) :=
  ⟨_, e.injective, fun _ => congrArg p (e.preservesColor _)⟩

variable {p : C → D}

lemma select_post (r : ChangeOfColors p) :
    r.arrow e.select = (e.post p).select :=
  r.arrow_pick ..

lemma insert_post (r : ChangeOfColors p) :
    r.arrow e.insert = (e.post p).insert := by
  refine (e.post p).eq_insert_of_comp_select (r.arrow e.insert) ?_
  rw [← e.select_post r, ← r.arrow_comp, e.insert_select, r.arrow_var]

lemma proj_post (r : ChangeOfColors p) :
    r.rename.functor.map e.proj = (e.post p).proj := by
  rw [proj, ← ContextPresentation.contextMap_post, e.select_post]
  rfl

end ContextEmbedding

structure ContextPartition (x a b : ContextPresentation C) where
  left : ContextEmbedding a x
  right : ContextEmbedding b x
  covers : Set.range right.atCell = (Set.range left.atCell)ᶜ

namespace ContextPartition

variable {a b c d ab bc : ContextPresentation C} (h : ContextPartition x a b)

def flip : ContextPartition x b a :=
  ⟨h.right, h.left, by rw [h.covers, compl_compl]⟩

lemma complementary : Complementary h.left.proj h.right.proj := by
  unfold Complementary
  ext i
  obtain ⟨j, rfl⟩ := x.key.surjective i
  erw [Set.mem_compl_iff, h.left.live_proj, h.right.live_proj, h.covers]
  rfl

lemma divided :
    Inputs.usedInputs (h.right.insert ≫ h.left.select) = ∅ := by
  rw [Inputs.usedInputs_comp, h.left.support_select]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro i ⟨j, hj, w⟩
  have e : j ∈ Set.range h.right.atCell := ⟨i, (h.right.test_used w).symm⟩
  rw [h.covers] at e
  exact e hj

lemma restrict (g : x.toInputs ⟶ c.toInputs)
    (r : Inputs.usedInputs (h.right.insert ≫ g) = ∅) :
    h.left.select ≫ h.left.insert ≫ g = g := by
  apply h.left.restrictTerm
  intro i ki
  by_contra n
  have e : i ∈ Set.range h.right.atCell := by rw [h.covers]; exact n
  obtain ⟨j, rfl⟩ := e
  exact (r ▸ h.right.support_insert_test _ j ki : j ∈ (∅ : Set b.ι))

lemma respects_left (k : ContextPartition y c d)
    {f : x.toInputs ⟶ y.toInputs} {i : a.toInputs ⟶ c.toInputs} {j : b.toInputs ⟶ d.toInputs}
    (l : h.left.insert ≫ f = i ≫ k.left.insert)
    (r : h.right.insert ≫ f = j ≫ k.right.insert) :
    f ≫ k.left.select = h.left.select ≫ i := by
  have e : Inputs.usedInputs (h.right.insert ≫ f ≫ k.left.select) = ∅ := by
    rw [← Category.assoc, r, Category.assoc, Inputs.usedInputs_comp, k.divided]
    simp
  rw [← h.restrict _ e, ← Category.assoc h.left.insert, l, Category.assoc,
    ContextEmbedding.insert_select, Category.comp_id]

end ContextPartition

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] [SymmetricCategory W]
variable (X : SplitDiagram (TermContext C) W)

namespace ContextEmbedding

def send (e : ContextEmbedding x y) : X.obj x.ctx ⟶ X.obj y.ctx :=
  X.totalMap x y e.total

lemma send_seq (e : ContextEmbedding x y) (f : ContextEmbedding y z) :
    e.send X ≫ f.send X = (e.seq f).send X := by
  rw [send, send, send, X.totalMap_comp]
  exact X.totalMap_congr _ _ _ _ (e.insert_seq f)

lemma send_identity : (identity x).send X = 𝟙 _ := by
  rw [send, ← X.totalMap_id x]
  exact X.totalMap_congr _ _ _ _ insert_identity

lemma send_iso (e : ContextEmbedding x y) (surj : Function.Surjective e.atCell) :
    IsIso (e.send X) := by
  have g : Inputs.Total e.select := Inputs.total_pick _ _ _ surj
  refine ⟨X.totalMap y x g, ?_, ?_⟩
  · rw [send, X.totalMap_comp, ← X.totalMap_id x]
    exact X.totalMap_congr _ _ _ _ e.insert_select
  · rw [send, X.totalMap_comp, ← X.totalMap_id y]
    exact X.totalMap_congr _ _ _ _ (e.insert_of_surj surj)

end ContextEmbedding

namespace ContextPartition

variable {a b c d ab bc : ContextPresentation C} (h : ContextPartition x a b)

def splitMap : X.obj x.ctx ⟶ X.obj a.ctx ⊗ X.obj b.ctx :=
  X.fork h.complementary

lemma weakEq [Relative W] (s : X.Segal) : WeakEq (h.splitMap X) :=
  s.fork _ h.left.isProjection h.right.isProjection

lemma splitMap_flip :
    h.flip.splitMap X = h.splitMap X ≫ (β_ _ _).hom :=
  X.fork_flip h.complementary

lemma natural (k : ContextPartition y c d)
    {f : x.toInputs ⟶ y.toInputs} {i : a.toInputs ⟶ c.toInputs} {j : b.toInputs ⟶ d.toInputs}
    (sf : Inputs.Total f) (si : Inputs.Total i) (sj : Inputs.Total j)
    (l : h.left.insert ≫ f = i ≫ k.left.insert)
    (r : h.right.insert ≫ f = j ≫ k.right.insert) :
    X.totalMap x y sf ≫ k.splitMap X = h.splitMap X ≫ (X.totalMap a c si ⊗ₘ X.totalMap b d sj) := by
  apply X.fork_natural
  · rw [ContextEmbedding.proj, ContextEmbedding.proj, ← ContextPresentation.contextMap_comp,
        ← ContextPresentation.contextMap_comp, h.respects_left k l r]
  · have p : f ≫ k.right.select = h.right.select ≫ j :=
      h.flip.respects_left k.flip r l
    rw [ContextEmbedding.proj, ContextEmbedding.proj, ← ContextPresentation.contextMap_comp,
        ← ContextPresentation.contextMap_comp, p]

lemma triple (p : ContextPartition x ab c) (q : ContextPartition ab a b)
    (r : ContextPartition x a bc) (s : ContextPartition bc b c)
    (ea : q.left.seq p.left = r.left)
    (eb : q.right.seq p.left = s.left.seq r.right)
    (ec : p.right = s.right.seq r.right) :
    p.splitMap X ≫ q.splitMap X ▷ _ ≫ (α_ _ _ _).hom =
      r.splitMap X ≫ _ ◁ s.splitMap X := by
  apply X.fork_coassoc
  · rw [ContextEmbedding.proj_seq, ea]
  · rw [ContextEmbedding.proj_seq, ContextEmbedding.proj_seq, eb]
  · rw [ContextEmbedding.proj_seq, ec]

lemma twist {ac : ContextPresentation C}
    (p : ContextPartition x ab c) (q : ContextPartition ab a b)
    (r : ContextPartition x ac b) (s : ContextPartition ac a c)
    (ea : q.left.seq p.left = s.left.seq r.left)
    (eb : q.right.seq p.left = r.right)
    (ec : p.right = s.right.seq r.left) :
    p.splitMap X ≫ q.splitMap X ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (β_ _ _).hom =
      r.splitMap X ≫ s.splitMap X ▷ _ ≫ (α_ _ _ _).hom := by
  apply SplitFamily.distinguish X
  intro F T
  simp only [LaxLabels.map_comp, splitMap, SplitFamily.cut, Category.id_comp, LaxLabels.tensor_r,
    LaxLabels.tensor_l, LaxLabels.assoc, LaxLabels.flip, ContextEmbedding.proj_seq, ea, eb, ec]

lemma quad {ac bd cd : ContextPresentation C}
    (p : ContextPartition x ab cd) (p₁ : ContextPartition ab a b) (p₂ : ContextPartition cd c d)
    (q : ContextPartition x ac bd) (q₁ : ContextPartition ac a c) (q₂ : ContextPartition bd b d)
    (ea : p₁.left.seq p.left = q₁.left.seq q.left)
    (eb : p₁.right.seq p.left = q₂.left.seq q.right)
    (ec : p₂.left.seq p.right = q₁.right.seq q.left)
    (ed : p₂.right.seq p.right = q₂.right.seq q.right) :
    p.splitMap X ≫ (p₁.splitMap X ⊗ₘ p₂.splitMap X) ≫ tensorμ _ _ _ _ =
      q.splitMap X ≫ (q₁.splitMap X ⊗ₘ q₂.splitMap X) := by
  apply X.fork_cross <;> simp only [ContextEmbedding.proj_seq, ea, eb, ec, ed]

def post (p : C → D) : ContextPartition (x.post p) (a.post p) (b.post p) where
  left := h.left.post p
  right := h.right.post p
  covers := h.covers

lemma post_splitMap {p : C → D} (r : ChangeOfColors p) (Y : SplitDiagram (TermContext D) W) :
    h.splitMap (r.rename.preservesSlots.toPreservesCuts.pullObj Y) = (h.post p).splitMap Y := by
  rw [splitMap, splitMap, PreservesCuts.pull_fork]
  exact Y.fork_congr _ _ (h.left.proj_post r) (h.right.proj_post r)

lemma empty_right (q : ContextPartition x x a)
    (eq : q.left = ContextEmbedding.identity x) (hx : IsEmpty (DG.Slot a.ctx)) :
    q.splitMap X = (ρ_ _).inv ≫ _ ◁ (X.unit hx).inv := by
  apply SplitFamily.distinguish X
  intro F T
  rw [LaxLabels.map_comp, LaxLabels.tensor_right, LaxLabels.tensor_l, splitMap, SplitFamily.cut,
    Category.id_comp, Category.id_comp, eq, ContextEmbedding.proj_identity,
    ← T.unit q.right.proj hx, LaxLabels.map_hom_inv]

lemma empty_left (q : ContextPartition x a x)
    (eq : q.right = ContextEmbedding.identity x) (hx : IsEmpty (DG.Slot a.ctx)) :
    q.splitMap X = (λ_ _).inv ≫ (X.unit hx).inv ▷ _ := by
  apply SplitFamily.distinguish X
  intro F T
  rw [LaxLabels.map_comp, LaxLabels.tensor_left, LaxLabels.tensor_r, splitMap, SplitFamily.cut,
    Category.id_comp, Category.id_comp, eq, ContextEmbedding.proj_identity,
    ← T.unit q.left.proj hx, LaxLabels.map_hom_inv]

end ContextPartition

def ContextEmbedding.empty (x : ContextPresentation C) : ContextEmbedding .nil x :=
  ⟨Empty.elim, fun {i} => i.elim, fun i => i.elim⟩

lemma emptyContext : IsEmpty (DG.Slot (ContextPresentation.nil (C := C)).ctx) :=
  inferInstanceAs (IsEmpty (Fin 0))

def contextUnit (x : ContextPresentation C) : 𝟙_ W ⟶ X.obj x.ctx :=
  (X.unit emptyContext).inv ≫ (ContextEmbedding.empty x).send X

namespace ContextPartition

variable {a b c d : ContextPresentation C} (h : ContextPartition x a b)

def all (x : ContextPresentation C) : ContextPartition x x .nil where
  left := .identity _
  right := .empty x
  covers := by
    change Set.range Empty.elim = (Set.range id : Set x.ι)ᶜ
    simp
    infer_instance

lemma natural_send (k : ContextPartition y c d)
    (f : ContextEmbedding x y) (i : ContextEmbedding a c) (j : ContextEmbedding b d)
    (l : h.left.seq f = i.seq k.left)
    (r : h.right.seq f = j.seq k.right) :
    f.send X ≫ k.splitMap X = h.splitMap X ≫ (i.send X ⊗ₘ j.send X) := by
  apply h.natural
  · rw [ContextEmbedding.insert_seq, ContextEmbedding.insert_seq, l]
  · rw [ContextEmbedding.insert_seq, ContextEmbedding.insert_seq, r]

@[reassoc]
lemma send_left :
    h.left.send X ≫ h.splitMap X = (ρ_ _).inv ≫ _ ◁ contextUnit X b := by
  rw [(all a).natural_send X h _ (.identity _) (.empty _) rfl
      (ContextEmbedding.ext fun i => i.elim),
    ContextEmbedding.send_identity, (all a).empty_right X rfl emptyContext, Category.assoc,
    id_tensorHom, ← whiskerLeft_comp]
  rfl

@[reassoc]
lemma send_right :
    h.right.send X ≫ h.splitMap X = (λ_ _).inv ≫ contextUnit X a ▷ _ := by
  rw [(all b).flip.natural_send X h _ (.empty _) (.identity _)
      (ContextEmbedding.ext fun i => i.elim) rfl,
    ContextEmbedding.send_identity, (all b).flip.empty_left X rfl emptyContext, Category.assoc,
    tensorHom_id, ← comp_whiskerRight]
  rfl

end ContextPartition

end

end OAI.CategoryTheory.HorizontalBar
