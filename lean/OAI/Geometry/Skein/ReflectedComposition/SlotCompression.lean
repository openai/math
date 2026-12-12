import OAI.CategoryTheory.DG.DiagramRecursion
import OAI.Geometry.Skein.ReflectedComposition.FixedDiagrams

/-!
An operation constant on the fibers of a surjective active map with trivial geometry factors through
that map by compressing its ordered rectangles.
-/

/-! ## `VerticalPlain` criteria for recursion at center -/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

variable {x y : BoundaryIndex h Y m}

/-- Sheets zero. -/
def ZeroLog (f : x ⟶ y) := ∀ j, (word f j).phaseLog = 0

structure TrivialGeometry (f : x ⟶ y) : Prop where
  zeroLog : ZeroLog f
  identityPlacement (j) : IdentityPlacementAt f j

def Vertical (f : x ⟶ y) := ∃ e, f.base = eqToHom e

/-- Vertical and plain. -/
structure VerticalPlain (f : x ⟶ y) : Prop extends TrivialGeometry f where
  vertical : Vertical f

lemma ZeroLog.phaseData {f : x ⟶ y} (h : ZeroLog f) (j) :
    phaseData f j = ⟨y.base.unop, input y j, 0⟩ := by
  unfold ReflectedComposition.phaseData; rw [h]

lemma TrivialGeometry.passes {f : x ⟶ y} (h : TrivialGeometry f) (i j τ) :
    Passes f i j τ ↔ slotMap f i = some j ∧ τ = RectLabel.unit y.base.unop (input x i) := by
  constructor
  · exact fun w => ⟨w.wire, h.identityPlacement j i τ w⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨τ, w⟩ := (passes_wire ..).mp w
    rwa [← h.identityPlacement j i τ w]

lemma index_rev (x : FixedDiagrams h Y) (i : Pos x.val) :
    input x.val i.rev = input x.val i := by
  change (invert (color x.val i.rev)).i = _
  exact congrArg IndexedBoundary.i ((fixed_obj _).mp x.fixed i)

lemma TrivialGeometry.fixed {x y : FixedDiagrams h Y} {f : x.val ⟶ y.val}
    (hf : TrivialGeometry f)
    (w : ∀ i : Pos x.val, slotMap f i.rev = (slotMap f i).map Fin.rev) :
    eqToHom x.fixed ≫ f = (reflectBoundaries h Y .unspaced).map f ≫ eqToHom y.fixed := by
  rw [fixed_iff]
  constructor
  · intro i j τ
    rw [hf.passes, hf.passes, w, index_rev]
    refine and_congr ?_ ?_
    · cases slotMap f i <;> simp
    · constructor
      · intro e; rw [← RectLabel.rev_rev τ, e, RectLabel.rev_unit]
      · intro e; rw [e, RectLabel.rev_unit]
  intro j; rw [hf.zeroLog.phaseData, hf.zeroLog.phaseData, index_rev]
  exact congrArg (PhaseDataRectLabel.mk _ _) (map_zero reverseLog)

lemma TrivialGeometry.reflect_of_subsingleton_target {x y : FixedDiagrams h Y} {f : x.val ⟶ y.val} (hf : TrivialGeometry f)
    (a : Active f) (s : Subsingleton (Pos y.val)) :
    eqToHom x.fixed ≫ f = (reflectBoundaries h Y .unspaced).map f ≫ eqToHom y.fixed := by
  apply hf.fixed
  intro i
  obtain ⟨j, w⟩ := a i
  obtain ⟨k, q⟩ := a i.rev
  rw [w, q, Option.map_some, s.elim k _]

open OAI.CategoryTheory.DG.RepLift

structure ArityRecursion (h) (Y : I → Manifold.Collars.OrientedManifold 2) where
  recursion : Recursion (ActiveCat (FixedDiagrams h Y))
  wellFounded : recursion.RespectsProjections
  /-- Surjective wire merging one pair. -/
  contractRule {x y : ActiveCat (FixedDiagrams h Y)} (f : x ⟶ y) :
    VerticalPlain f.underlying.val →
    len x.underlying.val = len y.underlying.val + 1 →
    (∀ j, ∃ i, slotMap f.underlying.val i = some j) →
    recursion.PullClosure f
  /-- Injective wire inserting one slot. -/
  insertRule {x y : ActiveCat (FixedDiagrams h Y)} (f : x ⟶ y) :
    VerticalPlain f.underlying.val →
    len y.underlying.val = len x.underlying.val + 1 →
    Function.Injective (slotMap f.underlying.val) →
    recursion.PushClosure f

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
variable {p : Topology.Prismᵒᵖ} {P : Topology.Prism} {x y z : BoundaryIndex h Y m}

def Onto (f : x ⟶ y) : Prop := ∀ j, ∃ i, slotMap f i = some j

lemma onto_projects {p : x ⟶ y} (hp : Projects p) : Onto p :=
  fun j => (HasProjections.proj_inert hp j).exists

lemma Onto.comp {f : x ⟶ y} {g : y ⟶ z} (hf : Onto f) (hg : Onto g) : Onto (f ≫ g) := by
  intro k
  obtain ⟨j, q⟩ := hg k
  obtain ⟨i, w⟩ := hf j
  exact ⟨i, by rw [slotMap_comp, w]; exact q⟩

lemma onto_of_comp {f : x ⟶ y} {g : y ⟶ z} (h : Onto (f ≫ g)) : Onto g := by
  intro k
  obtain ⟨i, w⟩ := h k
  rw [slotMap_comp, Option.bind_eq_some_iff] at w
  obtain ⟨j, _, q⟩ := w
  exact ⟨j, q⟩

lemma Onto.active {f : x ⟶ y} {g : y ⟶ z} (hf : Onto f) (h : Active (f ≫ g)) : Active g := by
  intro j
  obtain ⟨i, w⟩ := hf j
  obtain ⟨k, q⟩ := h i
  rw [slotMap_comp, w] at q
  exact ⟨k, q⟩

lemma base_comp (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).base = f.base ≫ g.base := rfl

lemma Vertical.eq {f : x ⟶ y} (h : Vertical f) (e : x.base = y.base) :
    f.base = eqToHom e := h.choose_spec

lemma Vertical.unique {f g : x ⟶ y} (h : Vertical f) (k : Vertical g) :
    f.base = g.base := h.choose_spec.trans k.choose_spec.symm

lemma Vertical.comp {f : x ⟶ y} {g : y ⟶ z} (hf : Vertical f) (hg : Vertical g) :
    Vertical (f ≫ g) := by
  obtain ⟨e, we⟩ := hf
  obtain ⟨d, wd⟩ := hg
  exact ⟨e.trans d, by rw [base_comp, we, wd, eqToHom_trans]⟩

lemma Vertical.down {f : x ⟶ y} {g : y ⟶ z} (hf : Vertical f) (h : Vertical (f ≫ g)) :
    Vertical g := by
  obtain ⟨e, we⟩ := hf
  obtain ⟨d, wd⟩ := h
  refine ⟨e.symm.trans d, (cancel_epi (eqToHom e)).mp ?_⟩
  rw [eqToHom_trans, ← we, ← base_comp, wd]

lemma ZeroLog.pull {f : x ⟶ y} (hf : ZeroLog f) (r : P ⟶ y.base.unop) (j) :
    ((word f j).pull r).phaseLog = 0 := by
  change pullLog r (word f j).phaseLog = 0
  rw [hf, map_zero]

lemma ZeroLog.transmit {f : x ⟶ y} (hf : ZeroLog f) (g : y ⟶ z) (k) :
    (word (f ≫ g) k).phaseLog = (word g k).phaseLog := by
  change (word g k).phaseLog + InputRect.sumLogs (word g k).tiles
    (fun j => ((word f j).pull g.base.unop).phaseLog) = _
  rw [funext (hf.pull _), InputRect.sumLogs_zero, add_zero]

lemma ZeroLog.transmit_phaseData {f : x ⟶ y} (hf : ZeroLog f) (g : y ⟶ z) (k) :
    ReflectedComposition.phaseData (f ≫ g) k = ReflectedComposition.phaseData g k :=
  congrArg (PhaseDataRectLabel.mk _ (input z k)) (hf.transmit g k)

lemma ZeroLog.comp {f : x ⟶ y} {g : y ⟶ z} (hf : ZeroLog f) (hg : ZeroLog g) :
    ZeroLog (f ≫ g) :=
  fun k => (hf.transmit g k).trans (hg k)

lemma pulled_unit {Q : Topology.Prism} (r : P ⟶ Q) {i j : I} {d : RectPrism Q (Y i) (Y j)}
    (h : RectLabel.mk (Y := Y) Q i j d = RectLabel.unit Q i) :
    RectLabel.mk (Y := Y) P i j (d.pull r) = RectLabel.unit P i := by
  cases h; rfl

lemma IdentityPlacementAt.pull {f : x ⟶ y} {j} (hf : IdentityPlacementAt f j)
    (r : P ⟶ y.base.unop) :
    IdentityPlacementTags (a := input x) (b := input y j) ((word f j).pull r).tiles := by
  rintro i τ ⟨d, s, rfl⟩
  obtain ⟨⟨k, e⟩, t, eq⟩ := List.mem_map.mp s
  cases eq
  exact pulled_unit r (hf k _ ⟨_, t, rfl⟩)

lemma TrivialGeometry.unitDecoration {f : x ⟶ y} (hf : TrivialGeometry f) (g : y ⟶ z) (i k τ) :
    Passes (f ≫ g) i k τ ↔ ∃ j, slotMap f i = some j ∧ Passes g j k τ := by
  refine (rectLabel_sub_left (a := input y)
    (fun j => ((word f j).pull g.base.unop).tiles)
    (fun j => (hf.identityPlacement j).pull _) _ _).trans ?_
  refine exists_congr fun j => and_congr ?_ Iff.rfl
  change i ∈ ((word f j).pull g.base.unop).used ↔ _
  rw [Composition.used_pull, wire_word]

lemma TrivialGeometry.transfer {f : x ⟶ y} (hf : TrivialGeometry f) (g : y ⟶ z) {i j}
    (w : slotMap f i = some j)
    (k τ) :
    Passes (f ≫ g) i k τ ↔ Passes g j k τ := by
  rw [hf.unitDecoration, w]
  simp

lemma TrivialGeometry.parallel {f : x ⟶ y} (hf : TrivialGeometry f) {i j}
    (w : slotMap f i = some j) :
    input y j = input x i := by
  obtain ⟨τ, d, s, rfl⟩ := (passes_wire ..).mp w
  exact congrArg RectLabel.j (hf.identityPlacement j i _ ⟨_, s, rfl⟩)

lemma TrivialGeometry.comp {f : x ⟶ y} {g : y ⟶ z} (hf : TrivialGeometry f)
    (hg : TrivialGeometry g) :
    TrivialGeometry (f ≫ g) where
  zeroLog := hf.zeroLog.comp hg.zeroLog
  identityPlacement k i τ s := by
    obtain ⟨j, w, t⟩ := (hf.unitDecoration ..).mp s
    rw [← hf.parallel w]
    exact hg.identityPlacement k j τ t

lemma TrivialGeometry.down {f : x ⟶ y} {g : y ⟶ z} (hf : TrivialGeometry f) (sf : Onto f)
    (h : TrivialGeometry (f ≫ g)) :
    TrivialGeometry g where
  zeroLog k := (hf.zeroLog.transmit g k).symm.trans (h.zeroLog k)
  identityPlacement k j τ s := by
    obtain ⟨i, w⟩ := sf j
    rw [hf.parallel w]
    exact h.identityPlacement k i τ ((hf.transfer g w k τ).mpr s)

lemma TrivialGeometry.eq {f g : x ⟶ y} (hf : TrivialGeometry f) (hg : TrivialGeometry g)
    (b : f.base = g.base) (w : ∀ i, slotMap f i = slotMap g i) : f = g :=
  passes_ext b (fun i j τ => by rw [hf.passes, hg.passes, w])
    (fun j => by rw [hf.zeroLog.phaseData, hg.zeroLog.phaseData])

lemma trivialGeometry_of_slices {f : x ⟶ y} (h : ∀ j, TrivialGeometry (f ≫ slice y j)) :
    TrivialGeometry f where
  zeroLog j := by rw [← word_comp_slice f j 0]; exact (h j).zeroLog (0 : Fin 1)
  identityPlacement j := by
    unfold IdentityPlacementAt
    rw [← word_comp_slice f j 0]
    exact (h j).identityPlacement (0 : Fin 1)

lemma VerticalPlain.comp {f : x ⟶ y} {g : y ⟶ z} (hf : VerticalPlain f) (hg : VerticalPlain g) :
    VerticalPlain (f ≫ g) :=
  ⟨hf.toTrivialGeometry.comp hg.toTrivialGeometry, hf.vertical.comp hg.vertical⟩

lemma VerticalPlain.down {f : x ⟶ y} {g : y ⟶ z} (hf : VerticalPlain f) (sf : Onto f)
    (h : VerticalPlain (f ≫ g)) :
    VerticalPlain g :=
  ⟨hf.toTrivialGeometry.down sf h.toTrivialGeometry, hf.vertical.down h.vertical⟩

lemma VerticalPlain.eq {f g : x ⟶ y} (hf : VerticalPlain f) (hg : VerticalPlain g)
    (w : ∀ i, slotMap f i = slotMap g i) : f = g :=
  hf.toTrivialGeometry.eq hg.toTrivialGeometry (hf.vertical.unique hg.vertical) w

lemma VerticalPlain.epi {p : x ⟶ y} (hp : VerticalPlain p) (sp : Onto p) : Epi p := by
  constructor
  intro z f g h
  apply passes_ext
  · obtain ⟨e, b⟩ := hp.vertical
    apply (cancel_epi (eqToHom e)).mp
    rw [← b, ← base_comp, ← base_comp, h]
  · intro j k τ
    obtain ⟨i, w⟩ := sp j
    rw [← hp.toTrivialGeometry.transfer f w, ← hp.toTrivialGeometry.transfer g w, h]
  · intro k; rw [← hp.zeroLog.transmit_phaseData f, ← hp.zeroLog.transmit_phaseData g, h]

private lemma identityPlacement_proj {u v : TermContext (IndexedBoundary h m Y p)} {f : u ⟶ v}
    (hf : TermContext.Proj u f)
    (j : v.Pos) :
    IdentityPlacementTags (a := inputs u) (b := inputs v j) (IndexedBoundary.read
        (f.term j)).tiles ∧
      (IndexedBoundary.read (f.term j)).phaseLog = 0 := by
  obtain ⟨r, _⟩ := hf
  exact identityPlacement_var (r j) rfl

lemma verticalPlain_proj {p : x ⟶ y} (hp : Projects p) : VerticalPlain p := by
  obtain ⟨p, hp⟩ := hp
  exact ⟨⟨fun j => (identityPlacement_proj hp j).2, fun j => (identityPlacement_proj hp j).1⟩, rfl,
      rfl⟩

lemma verticalPlain_id (x : BoundaryIndex h Y m) : VerticalPlain (𝟙 x) :=
  verticalPlain_proj (proj_id x)

end

end OAI.Geometry.Skein.ReflectedComposition

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}

section Walk
variable {A B V : Type*}
  {s t : A → V} {s' t' : B → V} {x y z w : V} {l : List A}

private lemma ends_unique (p : ComposableAlong s t x l y) (q : ComposableAlong s t z l w)
    (ne : l ≠ []) :
    x = z ∧ y = w := by
  cases l
  · cases ne rfl
  · have e := p.1.trans q.1.symm
    subst z
    exact ⟨rfl, p.right_unique q⟩

private lemma walk_reflected (f : A → List B) (ne : ∀ i, f i ≠ [])
    (parts : ∀ i, ComposableAlong s' t' (s i) (f i) (t i))
    (h : ComposableAlong s' t' x (l.flatMap f) y) :
    ComposableAlong s t x l y := by
  induction l generalizing x with
  | nil => exact h
  | cons i l ih =>
    rw [List.flatMap_cons, ComposableAlong.append_iff] at h
    obtain ⟨u, p, q⟩ := h
    obtain ⟨rfl, rfl⟩ := ends_unique p (parts i) (ne i)
    exact ⟨rfl, ih q⟩

end Walk

variable {P : Topology.Prism}

section Take
variable {ι κ : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Z : κ → Manifold.Collars.OrientedManifold 2} {B : Manifold.Collars.OrientedManifold 2}
  {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h B P} {c : ∀ j, BoundaryPrism h (Z j) P}

private def promoted
    (l : List (InputRect P Z B)) (fit : InputRect.Fit m l)
    (g : ∀ j, Composition m a (c j)) (dry : ∀ j, (g j).phaseLog = 0)
    (ne : ∀ j, (g j).tiles ≠ [])
    (t : Composition m a b)
    (e : InputRect.sub l (fun j => (g j).tiles) = t.tiles) :
    Composition m c b where
  tiles := l
  phaseLog := t.phaseLog
  fit := fit
  composableAlong := by
    have w := t.composableAlong
    rw [← e] at w
    refine walk_reflected _ ?_ ?_ w
    · exact fun u h => ne u.i (List.map_eq_nil_iff.mp h)
    intro u
    exact (g u.i).composableAlong.map u.box.placementPrism.endpointFamily (InputRect.post u.box)
      (fun v _ => InputRect.endpointFamily_post ..) (fun v _ => InputRect.endpointFamily_post ..)
  valid := t.valid
  phase_eq p y := by
    rw [t.phase_eq, Composition.phases_sub l g, e, funext dry, InputRect.sumLogs_zero]
    simp

end Take

private def RectLabel.Belongs (P : Topology.Prism) (i k : I) (τ : RectLabel Y) : Prop :=
  ∃ (d : RectPrism P (Y i) (Y k)), τ = ⟨P, i, k, d⟩ ∧ d.height = 1

private lemma layout {ι : Type} [LinearOrder ι] [Fintype ι] (a : ι → I) (b : I)
    (g : ι → RectLabel Y → Prop) (belongs : ∀ i τ, g i τ → RectLabel.Belongs P (a i) b τ)
    (unique : ∀ i τ τ', g i τ → g i τ' → τ = τ') :
    ∃ l : List (InputRect P (Y ∘ a) (Y b)),
      (InputRect.order l).Pairwise (· < ·) ∧ InputRect.Fit .unspaced l ∧
      ∀ i τ, RectLabel.At l i τ ↔ g i τ := by
  classical
  let T := { i // ∃ τ, g i τ }
  have : ∀ i : T, ∃ d, g i.val ⟨P, a i.val, b, d⟩ ∧ d.height = 1 := by
    intro i
    obtain ⟨τ, h⟩ := i.property
    obtain ⟨d, rfl, e⟩ := belongs _ _ h
    exact ⟨d, h, e⟩
  choose d hd height using this
  let tile (i : T) : InputRect P (Y ∘ a) (Y b) := ⟨i.val, d i⟩
  let l := Finset.univ.sort (α := T)
  have pw : (InputRect.order (l.map tile)).Pairwise (· < ·) := by
    rw [InputRect.order, List.map_map, List.pairwise_map]
    exact Finset.sortedLT_sort _ |>.pairwise
  refine ⟨l.map tile, pw, ⟨pw.imp (fun h => h.ne), by rintro ⟨⟩, ?_⟩, ?_⟩
  · intro _ t h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact height i
  intro i τ
  constructor
  · rintro ⟨c, h, rfl⟩
    obtain ⟨j, _, e⟩ := List.mem_map.mp h
    cases e; exact hd j
  · intro h
    let j : T := ⟨i, τ, h⟩
    exact ⟨d j, List.mem_map_of_mem (f := tile) (show j ∈ l from by simp [l]),
      unique _ _ _ h (hd j)⟩

variable {x y z : UnspacedBoundaries h Y}

private lemma Passes.belongs {f : x ⟶ y} {i k τ} (h : Passes f i k τ) :
    RectLabel.Belongs y.base.unop (input x i) (input y k) τ := by
  obtain ⟨d, s, rfl⟩ := h
  exact ⟨d, rfl, (word f k).fit.unspaced rfl _ s⟩

lemma Passes.rev_rectLabel {f : x ⟶ y} {i k τ} (h : Passes f i k τ) :
    τ.rev = τ := by
  obtain ⟨d, rfl, e⟩ := h.belongs
  exact congrArg (RectLabel.mk _ _ _) (RectPrism.ext rfl
    ((congrArg flipHeight e).trans (flipHeight_one.trans e.symm)))

def Uniform (p : x ⟶ y) (f : x ⟶ z) : Prop :=
  ∀ i i', slotMap p i = slotMap p i' → ∀ k τ, Passes f i k τ → Passes f i' k τ

private def DescendedRect (p : x ⟶ y) (f : x ⟶ z) (k : Pos z) (j : Pos y) (τ : RectLabel Y) :=
  ∃ i, slotMap p i = some j ∧ Passes f i k τ

private lemma uniform_layout {p : x ⟶ y} (hp : TrivialGeometry p) {f : x ⟶ z} (u : Uniform p f)
    (k : Pos z) :
    ∃ l : List (InputRect z.base.unop (Y ∘ input y) (Y (input z k))),
      (InputRect.order l).Pairwise (· < ·) ∧ InputRect.Fit .unspaced l ∧
      ∀ j τ, RectLabel.At l j τ ↔ DescendedRect p f k j τ := by
  apply layout
  · rintro j τ ⟨i, w, s⟩
    rw [hp.parallel w]
    exact s.belongs
  · rintro j τ τ' ⟨i, w, s⟩ ⟨i', w', s'⟩
    exact s.unique (u _ _ (w'.trans w.symm) _ _ s')

private lemma descendedRect_lt {p : x ⟶ y} {f : x ⟶ z} (u : Uniform p f) {k k' : Pos z} (h : k < k')
    {j j' τ τ'} (dj : DescendedRect p f k j τ) (dj' : DescendedRect p f k' j' τ') : j < j' := by
  obtain ⟨i, w, s⟩ := dj
  obtain ⟨i', w', s'⟩ := dj'
  rcases lt_trichotomy j j' with lt|e|gt
  · exact lt
  · subst j'
    cases (wire_lt f (u _ _ (w.trans w'.symm) _ _ s).wire s'.wire h).false
  · cases (wire_lt p w' w gt).not_gt (wire_lt f s.wire s'.wire h)

private lemma uniform_equiv {p : x ⟶ y} (ap : Active p) {f : x ⟶ z} (u : Uniform p f)
    (i k τ) :
    (∃ j, slotMap p i = some j ∧ DescendedRect p f k j τ) ↔ Passes f i k τ := by
  constructor
  · rintro ⟨j, w, i', w', s⟩
    exact u _ _ (w'.trans w.symm) _ _ s
  · intro s
    obtain ⟨j, w⟩ := ap i
    exact ⟨j, w, i, w, s⟩

private lemma sub_ordered (p : x ⟶ y) (r : P ⟶ y.base.unop)
    {B : Manifold.Collars.OrientedManifold 2} (l : List (InputRect P (Y ∘ input y) B))
      (hl : (InputRect.order l).Pairwise (· < ·)) :
    (InputRect.order (InputRect.sub l (fun j => ((word p j).pull r).tiles))).Pairwise (· < ·) := by
  rw [InputRect.order_sub]
  change ((InputRect.order l).flatMap (fun j => ((word p j).pull r).order)).Pairwise _
  rw [funext (fun j => (word p j).order_pull r), List.pairwise_flatMap]
  exact ⟨fun j _ => word_ordered p j, hl.imp (fun h i m i' m' =>
    wire_lt p ((wire_word ..).mpr m) ((wire_word ..).mpr m') h)⟩

lemma Onto.ne {p : x ⟶ y} (sp : Onto p) (r : P ⟶ y.base.unop) (j) :
    ((word p j).pull r).tiles ≠ [] := by
  obtain ⟨i, w⟩ := sp j
  have : i ∈ ((word p j).pull r).used := by
    rw [Composition.used_pull, ← wire_word]
    exact w
  rw [Composition.used] at this
  intro e
  rw [e] at this; cases this

private lemma compress_slot {p : x ⟶ y} (hp : TrivialGeometry p) (ap : Active p) (sp : Onto p)
    {f : x ⟶ z} (u : Uniform p f)
    (r : y.base ⟶ z.base) (e : p.base ≫ r = f.base) (k : Pos z) :
    ∃ t : Composition .unspaced (fun j => (color y j).x.pull r.unop) (color z k).x,
      t.order.Pairwise (· < ·) ∧ t.phaseLog = (word f k).phaseLog ∧
      ∀ j τ, RectLabel.At (a := input y) (b := input z k) t.tiles j τ ↔
        DescendedRect p f k j τ := by
  -- Rewrite the base arrow now.
  obtain ⟨a, n⟩ := f
  change p.base ≫ r = a at e
  subst a
  let f : x ⟶ z := ⟨_, n⟩
  obtain ⟨l, pw, fit, tag⟩ := uniform_layout hp u k
  have recover : InputRect.sub l (fun j => ((word p j).pull r.unop).tiles) = (word f k).tiles := by
    apply rectLabel_ext (a := input x) (sub_ordered p r.unop l pw) (word_ordered f k)
    intro i τ
    refine (rectLabel_sub_left (a := input y) _ (fun j => (hp.identityPlacement j).pull r.unop) i
        τ).trans ?_
    change _ ↔ Passes f i k τ
    refine Iff.trans (exists_congr fun j => and_congr ?_ (tag j τ)) (uniform_equiv ap u i k τ)
    change i ∈ ((word p j).pull r.unop).used ↔ _
    rw [Composition.used_pull, wire_word]
  exact ⟨promoted l fit (fun j => (word p j).pull r.unop) (hp.zeroLog.pull _)
    (sp.ne _) (word f k) recover, pw, rfl, tag⟩

lemma TrivialGeometry.compress {p : x ⟶ y} (hp : TrivialGeometry p) (ap : Active p) (sp : Onto p)
    {f : x ⟶ z} (u : Uniform p f)
    (r : y.base ⟶ z.base) (e : p.base ≫ r = f.base) :
    ∃ g : y ⟶ z, g.base = r ∧ p ≫ g = f := by
  choose t pw dry tag using compress_slot hp ap sp u r e
  have back k j (h : j ∈ (t k).used) : ∃ τ, DescendedRect p f k j τ := by
    obtain ⟨τ, s⟩ := (rectLabel_used (a := input y) _).mp h
    exact ⟨τ, (tag k j τ).mp s⟩
  let measure : OrderedOperations y z r := ⟨t, pw, fun h _ m _ m' =>
    descendedRect_lt u h (back _ _ m).choose_spec (back _ _ m').choose_spec⟩
  refine ⟨measure.arrow, rfl, passes_ext e ?_ ?_⟩
  · intro i k τ
    rw [hp.unitDecoration, ← uniform_equiv ap u i k τ]
    exact exists_congr fun j => and_congr Iff.rfl (tag k j τ)
  · intro k
    rw [hp.zeroLog.transmit_phaseData]
    exact congrArg (PhaseDataRectLabel.mk _ (input z k)) (dry k)

lemma VerticalPlain.factor {p : x ⟶ y} (hp : VerticalPlain p) (ap : Active p) (sp : Onto p)
    {f : x ⟶ z} (u : Uniform p f) :
    ∃ g : y ⟶ z, p ≫ g = f := by
  obtain ⟨e, w⟩ := hp.vertical
  obtain ⟨g, _, q⟩ := hp.toTrivialGeometry.compress ap sp u (eqToHom e.symm ≫ f.base)
    (by rw [w, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
  exact ⟨g, q⟩

end

end OAI.Geometry.Skein.ReflectedComposition
