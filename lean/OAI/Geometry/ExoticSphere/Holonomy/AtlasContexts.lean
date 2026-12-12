import OAI.CategoryTheory.DG.IndexedSubstitution
import OAI.CategoryTheory.DG.Pointing
import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.ExoticSphere.Holonomy.LocalSystems
import OAI.Geometry.Skein.Cylinder.DisjointPlacements

/-!
Families of disjoint embeddings define contexts over an atlas. Integration means extending the
diagram from disk contexts with invariance under changes of prism.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Skein.Cylinder OAI.CategoryTheory.DG
open Set Function Opposite
open _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

structure EmbeddingFamily (P : Topology.Prism) (F G : ProductChart) where
  embedding : P → FiberEmbedding F.surface G.surface
  smooth : PlacementPiecewiseSmooth (fun x => (embedding x).place)
  flip : Bool := false
  bit (x : P) : (embedding x).flip = flip

namespace EmbeddingFamily
variable {P Q : Topology.Prism} {F G H : ProductChart}

def constFamily (P : Topology.Prism) {F G : ProductChart} (f : FiberEmbedding F.surface G.surface) :
    EmbeddingFamily P F G where
  embedding _ := f
  smooth := .const _
  flip := f.flip
  bit _ := rfl

abbrev fix (P : Topology.Prism) (p : DirectEmbedding F G) : EmbeddingFamily P F G :=
  constFamily P p.toFiberEmbedding

abbrev refl (P : Topology.Prism) (F : ProductChart) := fix P (DirectEmbedding.refl F)

def comp (p : EmbeddingFamily P F G) (q : EmbeddingFamily P G H) : EmbeddingFamily P F H where
  embedding x := (p.embedding x).comp (q.embedding x)
  smooth := p.smooth.thenP q.smooth
  flip := p.flip ^^ q.flip
  bit x := congrArg₂ Bool.xor (p.bit x) (q.bit x)

def pull (p : EmbeddingFamily P F G) (r : Q ⟶ P) : EmbeddingFamily Q F G where
  embedding x := p.embedding (r x)
  smooth := p.smooth.reindex (Topology.Prism.piecewiseLinear r)
  flip := p.flip
  bit x := p.bit (r x)

lemma ext {p q : EmbeddingFamily P F G} (e : ∀ x, p.embedding x = q.embedding x) : p = q := by
  have e₁ := funext e
  have e₂ : p.flip = q.flip := by
    rw [← p.bit P.point, e, q.bit]
  cases p; cases q; cases e₁; cases e₂; rfl

lemma refl_compose (p : EmbeddingFamily P F G) : (refl P F).comp p = p :=
  ext fun _ => FiberEmbedding.refl_compose _

lemma compose_refl (p : EmbeddingFamily P F G) : p.comp (refl P G) = p :=
  ext fun _ => FiberEmbedding.compose_refl _

lemma compose_assoc {K : ProductChart} (p : EmbeddingFamily P F G) (q : EmbeddingFamily P G H)
    (r : EmbeddingFamily P H K) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  ext fun _ => FiberEmbedding.compose_assoc ..

def directEmbedding (p : EmbeddingFamily P F G) (h : p.flip = false) (x : P) :
    DirectEmbedding F G :=
  ⟨p.embedding x, (p.bit x).trans h⟩

abbrev base (p : EmbeddingFamily P F G) (x : P) := (p.embedding x).base

def DisjointImages (p : EmbeddingFamily P F H) (q : EmbeddingFamily P G H) : Prop :=
  ∀ x, Disjoint (range (p.base x)) (range (q.base x))

lemma DisjointImages.before {p : EmbeddingFamily P F H} {q : EmbeddingFamily P G H}
    (h : DisjointImages p q)
    {F' G' : ProductChart} (a : EmbeddingFamily P F' F) (b : EmbeddingFamily P G' G) :
    DisjointImages (a.comp p) (b.comp q) :=
  fun x => by refine (h x).mono ?_ ?_
              · rintro _ ⟨y, rfl⟩; exact ⟨a.base x y, rfl⟩
              · rintro _ ⟨y, rfl⟩; exact ⟨b.base x y, rfl⟩

lemma DisjointImages.postcomp {p : EmbeddingFamily P F H} {q : EmbeddingFamily P G H}
    (h : DisjointImages p q)
    {K : ProductChart} (r : EmbeddingFamily P H K) : DisjointImages (p.comp r) (q.comp r) := by
  intro x
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨z, e⟩
  exact Set.disjoint_left.mp (h x) ⟨y, rfl⟩ ⟨z, (r.embedding x).inj e⟩

end EmbeddingFamily

structure DisjointFamily (P : Topology.Prism) (gust : Bool) {ι : Type} (F : ι → ProductChart)
    (G : ProductChart) where
  support : Set ι
  atVar (i : ι) : i ∈ support → EmbeddingFamily P (F i) G
  disjointImages {i j : ι} (h : i ≠ j) (hi hj) : (atVar i hi).DisjointImages (atVar j hj)
  ok (i hi) : gust = false → (atVar i hi).flip = false

namespace DisjointFamily
variable {P Q : Topology.Prism} {g : Bool}
  {ι κ μ : Type} {F : ι → ProductChart} {G : κ → ProductChart} {H : μ → ProductChart}
    {K : ProductChart}

lemma ext {s t : DisjointFamily P g F K} (u : ∀ i, i ∈ s.support ↔ i ∈ t.support)
    (a : ∀ i hi hi', s.atVar i hi = t.atVar i hi') : s = t := by
  cases s; cases t; cases Set.ext u
  cases funext fun i => funext fun hi => a i hi hi
  rfl

def pull (s : DisjointFamily P g F K) (r : Q ⟶ P) : DisjointFamily Q g F K where
  support := s.support
  atVar i hi := (s.atVar i hi).pull r
  disjointImages h hi hj x := s.disjointImages h hi hj (r x)
  ok := s.ok

def full (v : ∀ i, EmbeddingFamily P (F i) K) (a : Pairwise fun i j => (v i).DisjointImages (v j))
    (b : ∀ i, g = false → (v i).flip = false) : DisjointFamily P g F K where
  support := univ
  atVar i _ := v i
  disjointImages h _ _ := a h
  ok i _ := b i

def nil (P : Topology.Prism) (g : Bool) (F : ι → ProductChart) (K : ProductChart) :
    DisjointFamily P g F K where
  support := ∅
  atVar _ hi := hi.elim
  disjointImages _ hi := hi.elim
  ok _ hi := hi.elim

def single (i : ι) (b : EmbeddingFamily P (F i) K) (o : g = false → b.flip = false) :
    DisjointFamily P g F K where
  support := {i}
  atVar j hj := (show j = i from hj).symm ▸ b
  disjointImages {j _} ne hj hj' := (ne ((show j = i from hj).trans (Eq.symm hj'))).elim
  ok j hj := by
    change j = i at hj
    cases hj; exact o

abbrev var (F : ι → ProductChart) (i : ι) : DisjointFamily P g F (F i) :=
  single i (.refl ..) fun _ => rfl

def restrictInputs (s : DisjointFamily P g F K) (r : κ → ι) (hr : Injective r) :
    DisjointFamily P g (F ∘ r) K where
  support := r ⁻¹' s.support
  atVar i hi := s.atVar (r i) hi
  disjointImages ne := s.disjointImages (hr.ne ne)
  ok i := s.ok (r i)

abbrev Clear (v : ∀ j, DisjointFamily P g F (G j)) :=
  DisjointSupports (fun j => (v j).support)

def sub (s : DisjointFamily P g G K) (v : ∀ j, DisjointFamily P g F (G j)) (_a : Clear v) :
    DisjointFamily P g F K where
  support := {i | ∃ j ∈ s.support, i ∈ (v j).support}
  atVar i h := ((v (Exists.choose h)).atVar i (Exists.choose_spec h).2).comp
    (s.atVar _ (Exists.choose_spec h).1)
  disjointImages {i i'} ne _ _ := by
    suffices ∀ j j' hj hj' hi hi',
      (((v j).atVar i hi).comp (s.atVar j hj)).DisjointImages
      (((v j').atVar i' hi').comp (s.atVar j' hj'))
        from this _ _ _ _ _ _
    intro j j' hj hj' hi hi'
    by_cases e : j = j'
    · subst j'; exact ((v j).disjointImages ne hi hi').postcomp _
    · exact (s.disjointImages e hj hj').before _ _
  ok i h e := by
    change (((v _).atVar i _).flip ^^ (s.atVar _ _).flip) = false
    rw [s.ok _ _ e, Bool.xor_false]
    exact (v _).ok _ _ e

lemma at_sub {s : DisjointFamily P g G K} {v : ∀ j, DisjointFamily P g F (G j)} {a : Clear v}
    {j : κ} (hj : j ∈ s.support) {i : ι} (hi : i ∈ (v j).support)
    (m : i ∈ (s.sub v a).support) :
    (s.sub v a).atVar i m = ((v j).atVar i hi).comp (s.atVar j hj) := by
  cases a hi (Exists.choose_spec m).2
  rfl

lemma var_sub (j : κ) (v : ∀ j, DisjointFamily P g F (G j)) (a) :
    (var G j).sub v a = v j := by
  refine ext (fun i => ?_) fun i m hi => ?_
  · exact ⟨fun ⟨_, (e : _ = j), hi⟩ => e ▸ hi, fun hi => ⟨j, rfl, hi⟩⟩
  · rw [at_sub (s := var G j) (j := j) rfl hi]
    exact EmbeddingFamily.compose_refl _

lemma sub_vars (s : DisjointFamily P g F K) (a) :
    s.sub (var F) a = s := by
  refine ext (fun i => ?_) fun i m hi => ?_
  · exact ⟨fun ⟨_, hj, (e : i = _)⟩ => e.symm ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  · rw [at_sub hi rfl]
    exact EmbeddingFamily.refl_compose _

lemma sub_sub (s : DisjointFamily P g H K) (w : ∀ k, DisjointFamily P g G (H k))
    (b) (v : ∀ j, DisjointFamily P g F (G j)) (a c) :
    (s.sub w b).sub v a = s.sub (fun k => (w k).sub v a) c := by
  refine ext (fun i => ⟨?_, ?_⟩) fun i m n => ?_
  · exact fun ⟨j, ⟨k, hk, hj⟩, hi⟩ => ⟨k, hk, j, hj, hi⟩
  · exact fun ⟨k, hk, j, hj, hi⟩ => ⟨j, ⟨k, hk, hj⟩, hi⟩
  · obtain ⟨j, mj, hi⟩ := m
    obtain ⟨k, hk, hj⟩ := mj
    rw [at_sub (s := s.sub w b) (j := j) ⟨k, hk, hj⟩ hi, at_sub hk hj,
      at_sub (v := fun k => (w k).sub v a) hk (show i ∈ ((w k).sub v a).support from ⟨j, hj, hi⟩)]
    rw [at_sub hj hi, EmbeddingFamily.compose_assoc]

lemma existsUnique_restriction (s : DisjointFamily P g F K) (r : κ → ι) (hr : Injective r)
    (h : s.support ⊆ range r) (a) :
    ∃! t : DisjointFamily P g (F ∘ r) K, t.sub (fun j => var F (r j)) a = s := by
  refine ⟨s.restrictInputs r hr, ?_, ?_⟩
  · refine ext (fun i => ⟨fun ⟨j, hj, (e : i = _)⟩ => e.symm ▸ hj, ?_⟩) fun i m hi => ?_
    · intro hi; obtain ⟨j, rfl⟩ := h hi; exact ⟨j, hi, rfl⟩
    · obtain ⟨j, rfl⟩ := h hi
      rw [at_sub (s := s.restrictInputs r hr) (j := j) hi rfl]
      exact EmbeddingFamily.refl_compose _
  · rintro t rfl
    refine ext (fun j => ⟨fun hj => ⟨j, hj, rfl⟩, ?_⟩) fun j hj m => ?_
    · exact fun ⟨_, hj, e⟩ => (hr e).symm ▸ hj
    · exact ((at_sub (a := a) hj rfl m).trans (EmbeddingFamily.refl_compose _)).symm

lemma var_pull (F : ι → ProductChart) (i : ι) (r : Q ⟶ P) :
    (var (g := g) F i).pull r = var F i := by
  refine ext (fun _ => Iff.rfl) fun j _ hj => ?_
  cases (show j = i from hj)
  rfl

lemma sub_pull (s : DisjointFamily P g G K) (v : ∀ j, DisjointFamily P g F (G j)) (a)
    (r : Q ⟶ P) :
    (s.sub v a).pull r = (s.pull r).sub (fun j => (v j).pull r) a := rfl

end DisjointFamily

structure Atlas where
  Label : Type
  productChart : Label → ProductChart

def Atlas.Decomposable (A : Atlas) : Prop :=
  ∀ l : A.Label, (A.productChart l).Decomposable

abbrev singletonAtlas (F : ProductChart) : Atlas := ⟨Unit, fun _ => F⟩

abbrev diskAtlas : Atlas := singletonAtlas disk

abbrev annulusAtlas : Atlas := singletonAtlas torus

lemma diskAtlas_decomposable : diskAtlas.Decomposable := fun _ => disk_decomposable

structure OptionalIndex (I : Type) where
  present : Bool
  get : present = true → I

abbrev Atlas.withDisk (A : Atlas) : Atlas where
  Label := OptionalIndex A.Label
  productChart k := if e : k.present = true then A.productChart (k.get e) else disk

abbrev Atlas.Key (A : Atlas) := false = true → A.Label

def Atlas.base (A : Atlas) : A.Key := by intro e; cases e

def Atlas.start {A : Atlas} (k : A.Key) : A.withDisk.Label := ⟨false, k⟩

def Atlas.send (A : Atlas) (l : A.Label) : A.withDisk.Label := ⟨true, fun _ => l⟩

theorem Atlas.Decomposable.withDisk {A : Atlas} (h : A.Decomposable) : A.withDisk.Decomposable := by
  rintro ⟨_|_,_⟩
  · exact disk_decomposable
  · exact h _

def AtlasLabels (A : Atlas) (_gust : Bool) (_p : Topology.Prismᵒᵖ) : Type := A.Label

variable {A : Atlas} {g : Bool} {p : Topology.Prismᵒᵖ}

instance : SubstitutionSystem.{0} (AtlasLabels A g p) where
  Term x l := DisjointFamily p.unop g (fun i => A.productChart (x.color i)) (A.productChart l)
  used s := s.support
  var _ i := DisjointFamily.var _ i
  sub := DisjointFamily.sub
  used_var _ _ := rfl
  used_sub _ _ _ := rfl
  var_sub := DisjointFamily.var_sub
  sub_vars := DisjointFamily.sub_vars
  sub_sub := DisjointFamily.sub_sub
  restrictSupport _ {_} r hr _ t h _ := DisjointFamily.existsUnique_restriction t r hr h _

instance : IndexedSubstitution (AtlasLabels A g) where
  carry _ l := l
  rename r := {
    term s := DisjointFamily.pull s r.unop
    support _ := rfl
    variable_eq _ _ := DisjointFamily.var_pull ..
    substitution _ _ _ _ := DisjointFamily.sub_pull ..
  }
  id_act _ := rfl
  comp_act _ _ := rfl

abbrev AtlasContexts (A : Atlas) (gust : Bool := false) := TotalContext (AtlasLabels A gust)

namespace AtlasContexts
variable {x y z : AtlasContexts A g} {P Q : Topology.Prism}

abbrev prism (x : AtlasContexts A g) : Topology.Prism := x.base.unop

abbrev Pos (x : AtlasContexts A g) := x.fiber.Pos

abbrev label (x : AtlasContexts A g) : x.Pos → A.Label := x.fiber.color

abbrev productChart (x : AtlasContexts A g) (i : x.Pos) : ProductChart := A.productChart (x.label i)

abbrev list (P : Topology.Prism) {n : ℕ} (l : Fin n → A.Label) : AtlasContexts A g := ⟨op P, n, l⟩

abbrev emptyContext (A : Atlas) (g) (P : Topology.Prism) : AtlasContexts A g :=
  list P (fun i : Fin 0 => Fin.elim0 i)

abbrev one (P : Topology.Prism) (l : A.Label) : AtlasContexts A g :=
  list P (fun _ : Fin 1 => l)

abbrev path (f : x ⟶ y) : y.prism ⟶ x.prism := f.base.unop

abbrev disjointFamily (f : x ⟶ y) (j : y.Pos) :
    DisjointFamily y.prism g x.productChart (y.productChart j) :=
  f.fiber.term j

lemma clear_of_atlasMap (f : x ⟶ y) : DisjointFamily.Clear (disjointFamily f) := f.fiber.apart

abbrev hits (f : x ⟶ y) (i : x.Pos) (j : y.Pos) := i ∈ (disjointFamily f j).support

abbrev embeddingFamily (f : x ⟶ y) {i j} (h : hits f i j) :=
  (disjointFamily f j).atVar i h

lemma wire_eq_some_iff_hits (f : x ⟶ y) (i : x.Pos) (j : y.Pos) :
    slotMap f i = some j ↔ hits f i j :=
  TermContext.slotMap_some_iff f.fiber i j

lemma active_iff (f : x ⟶ y) : Active f ↔ ∀ i, ∃ j, hits f i j :=
  TermContext.active_iff f.fiber

lemma ext {f k : x ⟶ y} (p : path f = path k) (s : ∀ j, disjointFamily f j = disjointFamily k j) :
    f = k :=
  Grothendieck.ext (Quiver.Hom.unop_inj p) (by simpa using TermContext.hom_ext s)

abbrev morphism (r : y.prism ⟶ x.prism)
    (v : ∀ j : y.Pos, DisjointFamily y.prism g x.productChart (y.productChart j))
      (a : DisjointFamily.Clear v) :
    x ⟶ y := ⟨r.op, v, a⟩

lemma hits_comp (f : x ⟶ y) (k : y ⟶ z) (i : x.Pos) (j : z.Pos) :
    hits (f ≫ k) i j ↔ ∃ l, hits k l j ∧ hits f i l :=
  Iff.rfl

lemma embeddingFamily_comp {f : x ⟶ y} {k : y ⟶ z} {i l j}
    (hf : hits f i l) (hk : hits k l j) :
    embeddingFamily (f ≫ k) (i := i) (j := j) ⟨l, hk, hf⟩ =
      ((embeddingFamily f hf).pull (path k)).comp (embeddingFamily k hk) :=
  DisjointFamily.at_sub (v := fun i => (disjointFamily f i).pull (path k)) (s := disjointFamily k j)
    (a := clear_of_atlasMap f) hk hf _

variable {n : ℕ}

abbrev pickTo (x : AtlasContexts A g) (r : Fin n → x.Pos) : AtlasContexts A g :=
  list x.prism (x.label ∘ r)

abbrev restrictSlots (x : AtlasContexts A g) (r : Fin n → x.Pos) (h : Injective r) :
    x ⟶ x.pickTo r :=
  (Grothendieck.fiberInclusion _ _).map (x.fiber.pick r h)

lemma live_pick (x : AtlasContexts A g) (r : Fin n → x.Pos) (hr : Injective r) :
    live (x.restrictSlots r hr) = range r :=
  (Grothendieck.live_fiberInclusion ..).trans (TermContext.pick_live ..)

lemma projects_pick (x : AtlasContexts A g) (r : Fin n → x.Pos) (hr : StrictMono r) :
    Projects (x.restrictSlots r hr.injective) := Grothendieck.Proj.mk _
      (TermContext.projects_pick r hr)

@[elab_as_elim]
lemma projections {motive : ∀ (y : AtlasContexts A g) (f : x ⟶ y), Projects f → Prop}
    (pick : ∀ {n} (r : Fin n → x.Pos) (hr : StrictMono r),
      motive _ _ (projects_pick x r hr)) {f : x ⟶ y} (hf : Projects f) :
    motive y f hf := by
  rcases hf with ⟨_, ⟨_, hr⟩⟩
  exact pick _ hr

abbrev atP (x : AtlasContexts A g) (P : Topology.Prism) : AtlasContexts A g :=
  list P x.label

abbrev step (x : AtlasContexts A g) (r : P ⟶ x.prism) : x ⟶ x.atP P :=
  Grothendieck.lift _ r.op _

lemma active_step (x : AtlasContexts A g) (r : P ⟶ x.prism) : Active (x.step r) :=
  (active_iff _).mpr fun i => ⟨i, rfl⟩

lemma disjointFamily_step_comp (x : AtlasContexts A g) (r : P ⟶ x.prism) (k : x.atP P ⟶ y)
    (j : y.Pos) :
    disjointFamily (x.step r ≫ k) j = disjointFamily k j := by
  have e :
      (fun i => (disjointFamily (x.step r) i).pull (path k)) = DisjointFamily.var x.productChart :=
    funext fun i => DisjointFamily.var_pull ..
  have aux (v : ∀ i, DisjointFamily y.prism g x.productChart (x.productChart i))
      (a : DisjointFamily.Clear v)
      (he : v = DisjointFamily.var x.productChart) :
      (disjointFamily k j).sub v a = disjointFamily k j := by
    subst v; exact DisjointFamily.sub_vars ..
  exact aux _ (clear_of_atlasMap (x.step r)) e

lemma disjointFamily_comp_step (f : x ⟶ y) (r : P ⟶ y.prism) (j : y.Pos) :
    disjointFamily (f ≫ y.step r) j = (disjointFamily f j).pull r :=
  DisjointFamily.var_sub j (fun i => (disjointFamily f i).pull r) (clear_of_atlasMap f)

lemma step_step (x : AtlasContexts A g) (r : P ⟶ x.prism) (s : Q ⟶ P) :
    x.step r ≫ (x.atP P).step s = x.step (s ≫ r) :=
  ext rfl (disjointFamily_step_comp x r ((x.atP P).step s))

/-- Unary-output arrow (all arities). -/
abbrev merge (x : AtlasContexts A g) (l : A.Label)
    (s : DisjointFamily x.prism g x.productChart (A.productChart l)) : x ⟶ one x.prism l :=
  morphism (𝟙 _) (fun _ => s) (fun _ _ _ _ _ => Subsingleton.elim ..)

structure PlacementMorphism (x y : AtlasContexts A g) where
  path : y.prism ⟶ x.prism
  send : x.Pos → y.Pos
  embeddingFamily (i : x.Pos) : EmbeddingFamily y.prism (x.productChart i) (y.productChart (send i))
  disjointImages {i i' : x.Pos} {j : y.Pos} (ne : i ≠ i')
    (e : send i = j) (e' : send i' = j) :
    EmbeddingFamily.DisjointImages (e ▸ embeddingFamily i : EmbeddingFamily y.prism (x.productChart i) (y.productChart j)) (e' ▸ embeddingFamily i')
  ok (i) : g = false → (embeddingFamily i).flip = false

namespace PlacementMorphism

def disjointFamily (s : PlacementMorphism x y) (j : y.Pos) :
    DisjointFamily y.prism g x.productChart (y.productChart j) where
  support := {i | s.send i = j}
  atVar i h := (show s.send i = j from h) ▸ s.embeddingFamily i
  disjointImages ne e e' := s.disjointImages ne e e'
  ok i e := by cases (show s.send i = j from e); exact s.ok i

def move (s : PlacementMorphism x y) : x ⟶ y :=
  morphism s.path s.disjointFamily (fun _ _ _ h k => Eq.trans (Eq.symm h) k)

theorem active (s : PlacementMorphism x y) : Active s.move :=
  (active_iff _).mpr fun i => ⟨s.send i, rfl⟩

lemma ext_move {s : PlacementMorphism x y} {f : x ⟶ y}
    (p : AtlasContexts.path f = s.path)
    (h : ∀ i, hits f i (s.send i))
    (b : ∀ i, AtlasContexts.embeddingFamily f (h i) = s.embeddingFamily i) : f = s.move := by
  refine ext p fun j => DisjointFamily.ext (fun i => ⟨fun k => clear_of_atlasMap f (h i) k, ?_⟩) ?_
  · rintro (e : s.send i = j)
    subst j; exact h i
  · rintro i _ (e : s.send i = j)
    subst j; exact b i

/-- Composition of active placement data. -/
def seq (s : PlacementMorphism x y) (t : PlacementMorphism y z) : PlacementMorphism x z where
  path := t.path ≫ s.path
  send := t.send ∘ s.send
  embeddingFamily i := ((s.embeddingFamily i).pull t.path).comp (t.embeddingFamily (s.send i))
  disjointImages {i i'} {j} ne e e' := by

    have h k (r : t.send (s.send k) = j) :
        ∃ w : hits (s.move ≫ t.move) k j, AtlasContexts.embeddingFamily _ w =
          (r ▸ ((s.embeddingFamily k).pull t.path).comp (t.embeddingFamily (s.send k))) := by
      cases r
      exact ⟨_, embeddingFamily_comp (show hits s.move k (s.send k) from rfl)
        (show hits t.move _ _ from rfl)⟩
    obtain ⟨w, hw⟩ := h i e
    obtain ⟨w', hw'⟩ := h i' e'
    rw [← hw, ← hw']
    exact (AtlasContexts.disjointFamily _ _).disjointImages ne w w'
  ok i g0 := congrArg₂ Bool.xor (s.ok i g0) (t.ok _ g0)

lemma move_seq (s : PlacementMorphism x y) (t : PlacementMorphism y z) :
    s.move ≫ t.move = (s.seq t).move :=
  ext_move rfl (fun i => ⟨s.send i, rfl, rfl⟩)
    (fun i => embeddingFamily_comp (show hits s.move i (s.send i) from rfl)
      (show hits t.move _ _ from rfl))

end PlacementMorphism
end AtlasContexts

variable (A : Atlas) (g : Bool) {I : Type} (r : I → A.Label)

abbrev Atlas.pull : Atlas := ⟨I, fun i => A.productChart (r i)⟩

def reindexContexts :
    IndexedSubstitution.Map (AtlasLabels (A.pull r) g) (AtlasLabels A g) (𝟭 _) where
  send _ := r
  map _ := {
    term s := s
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

abbrev includeAtlasContexts : AtlasContexts (A.pull r) g ⥤ AtlasContexts A g :=
  (reindexContexts A g r).totalMap

def includeFF : (includeAtlasContexts A g r).FullyFaithful where
  preimage f := ⟨f.base, (f.fiber.term), f.fiber.apart⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem inclusion_strictOnSlots : StrictOnSlots (includeAtlasContexts A g r) :=
  (reindexContexts ..).strictOnSlots

abbrev morningAtlasContexts (A : Atlas) (k : A.Key) (g : Bool := false) :
    AtlasContexts diskAtlas g ⥤ AtlasContexts A.withDisk g :=
  includeAtlasContexts A.withDisk g (fun _ => Atlas.start k)

lemma diskInclusion_strictOnSlots (k : A.Key) : StrictOnSlots (morningAtlasContexts A k g) :=
  inclusion_strictOnSlots ..

def OptionalIndex.map {K : Type} (r : I → K) (x : OptionalIndex I) : OptionalIndex K :=
  ⟨x.present, fun e => r (x.get e)⟩

abbrev baseAtlasContexts : AtlasContexts (A.pull r).withDisk g ⥤ AtlasContexts A.withDisk g :=
  includeAtlasContexts A.withDisk g (OptionalIndex.map r)

lemma Atlas.key_eq (k k' : A.Key) : k = k' :=
  funext fun h => by cases h

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

namespace AtlasContexts

variable {A : Atlas} {g : Bool}

abbrev emptyPoint (A : Atlas) (g : Bool := false) : AtlasContexts A g :=
  emptyContext A g Topology.Prism.unit

lemma emptyPoint_empty : IsEmpty (Slot (emptyPoint A g)) :=
  inferInstanceAs (IsEmpty (Fin 0))

def fromEmpty (x : AtlasContexts A g) : emptyPoint A g ⟶ x :=
  morphism (Topology.Prism.const _ Topology.Prism.unit.point) (fun _ => DisjointFamily.nil ..)
    (by intro _ _ i; exact Fin.elim0 i)

lemma eq_fromEmpty {x : AtlasContexts A g} (f : emptyPoint A g ⟶ x) : f = fromEmpty x :=
  ext (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)
    (fun _ => DisjointFamily.ext (fun i => Fin.elim0 i) fun i => Fin.elim0 i)

lemma active_fromEmpty (x : AtlasContexts A g) : Active (fromEmpty x) :=
  fun i => Fin.elim0 i

instance : HasInitialNullary (AtlasContexts A g) :=
  .of_unique_hom emptyPoint_empty fromEmpty (fun _ => eq_fromEmpty)

end AtlasContexts
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [Relative C] {A : Atlas}

abbrev AtlasContexts.singleContext (A : Atlas) (i : A.Label) : AtlasContexts A :=
  one Topology.Prism.unit i

abbrev diskInclusionData (A : Atlas) : SplitPrismAction (AtlasContexts A) :=
  Grothendieck.splitPrismAction (IndexedSubstitution.indexedCat (AtlasLabels A false))

abbrev contextEnvironment (A : Atlas) := (diskInclusionData A).activeCat

lemma real_contextEnvironment (A : Atlas) : (contextEnvironment A).CompatibleJoin :=
  (diskInclusionData A).real_activeCat

lemma here_iff (X : ActiveCat (AtlasContexts A) ⥤ C) :
    (contextEnvironment A).IsLocal X ↔ Grothendieck.ActiveLocal X := by
  have flat :
      Grothendieck.GeneratedAtPoint (IndexedSubstitution.indexedCat (AtlasLabels A false)) := by
    intro p a
    exact ⟨⟨_, a.color⟩, (Topology.Prism.const _ Topology.Prism.unit.point).op, ⟨Iso.refl _⟩⟩
  exact ⟨flat.activeLocal, Grothendieck.ActiveLocal.isLocal⟩

theorem includeDisk (A : Atlas) (k : A.Key) : PreservesCuts (morningAtlasContexts A k) :=
  (diskInclusion_strictOnSlots A false k).preservesSlots.toPreservesCuts

abbrev DiskInclusion (A : Atlas) := (includeDisk A A.base).activeCat

def ExtendedFromDisk (A : Atlas) (X : ActiveCat (AtlasContexts A.withDisk) ⥤ C) : Prop :=
  (contextEnvironment A.withDisk).ReflectedLan (DiskInclusion A) (Y := X) (𝟙 _)

theorem extendedFromDisk_iff (k : A.Key) (X : ActiveCat (AtlasContexts A.withDisk) ⥤ C) :
    ExtendedFromDisk A X ↔ (contextEnvironment A.withDisk).ReflectedLan (includeDisk A k).activeCat
      (Y := X) (𝟙 _) := by
  cases A.key_eq A.base k; rfl

theorem reindexContexts_commutes {I : Type} (r : I → A.Label) :
    (contextEnvironment (A.pull r)).Commutes (contextEnvironment A)
      (inclusion_strictOnSlots A false r).preservesSlots.toPreservesCuts.activeCat :=
  SplitPrismAction.commutes_activeCat (reindexContexts A false r).change.commutes_prismAction _

theorem includeDisk_commutes (A : Atlas) (k : A.Key) :
    (contextEnvironment diskAtlas).Commutes (contextEnvironment A.withDisk)
      (includeDisk A k).activeCat :=
  reindexContexts_commutes (A := A.withDisk) (fun _ => Atlas.start k)

theorem restrictAtlas (A : Atlas) {I : Type} (r : I → A.Label) :
    PreservesCuts (baseAtlasContexts A false r) :=
  (inclusion_strictOnSlots _ _ _).preservesSlots.toPreservesCuts

def reindexContexts_envFF {I : Type} (A : Atlas) (r : I → A.Label) :
    (inclusion_strictOnSlots A false r).preservesSlots.toPreservesCuts.activeCat.FullyFaithful where
  preimage f := ⟨(includeFF A false r).preimage f.underlying,
    (AtlasContexts.active_iff _).mpr ((AtlasContexts.active_iff _).mp f.active)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

def includeDisk_envFF (A : Atlas) (k : A.Key) :
    (includeDisk A k).activeCat.FullyFaithful :=
  reindexContexts_envFF A.withDisk (fun _ : Unit => Atlas.start k)

end Holonomy

end

end OAI.Geometry.ExoticSphere
