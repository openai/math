import OAI.CategoryTheory.DG.ActiveFactorization
import OAI.Geometry.ExoticSphere.Holonomy.MarkedLifts
import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels

/-!
Finite lists of nonempty disk words label placements. Restriction and phase erasure act on these
lists.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG
open Skein.EnhancedSewing AnnularWords

set_option backward.isDefEq.respectTransparency false

structure DiskWords (h : PhaseMode) where
  n : ℕ
  word : Fin n → nonemptyWord h

abbrev diskWordContext (h : PhaseMode) (s : DiskWords h) : AtlasContexts diskAtlas :=
  .list Topology.Prism.unit (fun _ : Fin s.n => ())

abbrev diskTuple (h : PhaseMode) := (includeContexts diskAtlas_decomposable false).obj ∘ diskWordContext h

structure PlacedLabels (h : PhaseMode) (x : SurfaceContexts) where
  s : DiskWords h
  f : diskTuple h s ⟶ x
  active : Active f

variable {h : PhaseMode} {x y z : SurfaceContexts}

namespace DiskWords

variable (s t : DiskWords h)

abbrev Pos (s : DiskWords h) := Fin s.n

def nil (h : PhaseMode) : DiskWords h := ⟨0, Fin.elim0⟩

def one (b : nonemptyWord h) : DiskWords h := ⟨1, fun _ => b⟩

def append : DiskWords h :=
  ⟨s.n+t.n, Fin.append s.word t.word⟩

def restrictSlots {n : ℕ} (r : Fin n → s.Pos) : DiskWords h :=
  ⟨n, s.word ∘ r⟩

structure Subsequence (s t : DiskWords h) where
  index : t.Pos → s.Pos
  mono : StrictMono index
  words (i) : s.word (index i) = t.word i

def pickSubsequence {n} (r : Fin n → s.Pos) (hr : StrictMono r) :
    Subsequence s (s.restrictSlots r) := ⟨r, hr, fun _ => rfl⟩

def inclLeft : Subsequence (s.append t) s :=
  ⟨Fin.castAdd _, fun _ _ h => h, Fin.append_left s.word t.word⟩

def inclRight : Subsequence (s.append t) t :=
  ⟨Fin.natAdd _, fun _ _ h => Nat.add_lt_add_left h _, Fin.append_right s.word t.word⟩

variable {s t u : DiskWords h}

structure Partition (p : Subsequence s t) (q : Subsequence s u) : Prop where
  compl : Set.range q.index = (Set.range p.index)ᶜ

lemma partition (s t : DiskWords h) : Partition (inclLeft s t) (inclRight s t) where
  compl := by
    ext i
    change (∃ b, Fin.natAdd s.n b = i) ↔ ¬ ∃ a, Fin.castAdd t.n a = i
    have d (a : Fin s.n) (b : Fin t.n) : Fin.castAdd t.n a ≠ Fin.natAdd s.n b := by
      intro e
      have : a.1 = s.n + b.1 := congrArg Fin.val e
      omega
    refine Fin.addCases (fun a => iff_of_false ?_ ?_) (fun b => iff_of_true ?_ ?_) i
    · exact fun ⟨b, e⟩ => d a b e.symm
    · exact fun h => h ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · exact fun ⟨a, e⟩ => d a b e

namespace Subsequence

def refl (s : DiskWords h) : Subsequence s s :=
  ⟨id, strictMono_id, fun _ => rfl⟩

def thenDo (p : Subsequence s t) (q : Subsequence t u) : Subsequence s u :=
  ⟨p.index ∘ q.index, p.mono.comp q.mono, fun i => (p.words _).trans (q.words i)⟩

variable (p : Subsequence s t)

abbrev arrow : diskWordContext h s ⟶ diskWordContext h t :=
  AtlasContexts.restrictSlots _ p.index p.mono.injective

abbrev underlyingMap : diskTuple h s ⟶ diskTuple h t :=
  (includeContexts diskAtlas_decomposable false).map p.arrow

theorem projects : Projects p.arrow :=
  AtlasContexts.projects_pick (diskWordContext h s) p.index p.mono

theorem proj : Projects p.underlyingMap := (atlasInclusion _).projects p.projects

theorem live_arrow : live p.arrow = Set.range p.index :=
  AtlasContexts.live_pick ..

theorem live_drop : live p.underlyingMap = Set.range p.index :=

  (Grothendieck.live_fiberInclusion ..).trans (TermContext.pick_live _ p.mono.injective)

lemma hits_wire (a : s.Pos) (i : t.Pos) :
    slotMap p.underlyingMap a = some i ↔ a = p.index i :=
  TermContext.slotMap_some_iff p.underlyingMap.fiber a i

lemma comp_arrow (q : Subsequence t u) : p.arrow ≫ q.arrow = (p.thenDo q).arrow := by
  change (Grothendieck.fiberInclusion ..).map _ ≫ (Grothendieck.fiberInclusion ..).map _ = _
  rw [← Functor.map_comp, TermContext.pick_comp_pick]
  rfl

lemma comp_drop (q : Subsequence t u) :
    p.underlyingMap ≫ q.underlyingMap = (p.thenDo q).underlyingMap := by
  rw [underlyingMap, underlyingMap, ← Functor.map_comp, p.comp_arrow]

lemma unique {q : Subsequence s t} (e : p.underlyingMap = q.underlyingMap) : p = q := by
  have d : p.index = q.index := by
    funext i
    apply (q.hits_wire _ _).mp
    rw [← e]; exact (p.hits_wire _ _).mpr rfl
  cases p; cases q; cases d; rfl

lemma eq_of_thin {q : Subsequence s u} (e : live p.underlyingMap = live q.underlyingMap) :
    t = u := by
  obtain ⟨d, eq⟩ := HasProjections.proj_unique p.proj q.proj e
  obtain ⟨n, b⟩ := t
  obtain ⟨m, c⟩ := u
  cases (show n = m from congrArg (fun z : SurfaceContexts => z.fiber.len) d)
  rw [eqToHom_refl, comp_id] at eq
  cases show b = c from funext fun i => by
    have ri : p.index i = q.index i := (q.hits_wire _ _).mp
      (eq ▸ ((p.hits_wire _ _).mpr rfl))
    exact (p.words i).symm.trans ((congrArg s.word ri).trans (q.words i))
  rfl

end Subsequence

variable {p : Subsequence s t} {q : Subsequence s u}

theorem Partition.arrow (c : Partition p q) : Cuts p.arrow q.arrow where
  fst := p.projects
  snd := q.projects
  compl := by rw [p.live_arrow,q.live_arrow]; exact c.compl

theorem Partition.drop (c : Partition p q) : Cuts p.underlyingMap q.underlyingMap where
  fst := p.proj
  snd := q.proj
  compl := by rw [p.live_drop,q.live_drop]; exact c.compl

end DiskWords

namespace PlacedLabels
open DiskWords

def root (s : DiskWords h) : PlacedLabels h (diskTuple h s) :=
  ⟨s, 𝟙 _, Active.id _⟩

def push (a : PlacedLabels h x) {f : x ⟶ y} (g : Active f) : PlacedLabels h y :=
  ⟨a.s, a.f ≫ f, a.active.comp g⟩

def Sends (g : x ⟶ y) (a : PlacedLabels h x) (b : PlacedLabels h y) : Prop :=
  ∃ p : Subsequence a.s b.s, a.f ≫ g = p.underlyingMap ≫ b.f

lemma Sends.comp {f : x ⟶ y} {g : y ⟶ z}
    {a : PlacedLabels h x} {b : PlacedLabels h y} {c : PlacedLabels h z}
    (s : PlacedLabels.Sends f a b) (t : PlacedLabels.Sends g b c) :
    PlacedLabels.Sends (f ≫ g) a c := by
  obtain ⟨p, h⟩ := s; obtain ⟨q, k⟩ := t
  refine ⟨p.thenDo q, ?_⟩
  rw [← assoc, h, assoc, k, ← assoc, p.comp_drop]

lemma unique {a b : PlacedLabels h x} {s : DiskWords h}
    (p : Subsequence s a.s) (q : Subsequence s b.s)
    (e : p.underlyingMap ≫ a.f = q.underlyingMap ≫ b.f) : a = b := by
  have d : live p.underlyingMap = live q.underlyingMap := by
    rw [← a.active.live_comp, e, b.active.live_comp]
  obtain ⟨_, f, _⟩ := a; obtain ⟨_, g, _⟩ := b
  cases p.eq_of_thin d
  obtain ⟨_, k⟩ := HasProjections.proj_unique p.proj q.proj d
  rw [eqToHom_refl, comp_id] at k
  cases p.unique k
  have := HasProjections.proj_epi p.proj
  cases show f = g from (cancel_epi p.underlyingMap).mp e
  rfl

lemma factors {s : DiskWords h} (g : diskTuple h s ⟶ x) :
    ∃ a : PlacedLabels h x, ∃ p : Subsequence s a.s, g = p.underlyingMap ≫ a.f := by
  obtain ⟨_, _, f, ⟨_, ⟨r, hr⟩⟩, hf, e⟩ := HasProjections.factor g
  exact ⟨⟨s.restrictSlots r, f, hf⟩, s.pickSubsequence r hr, e.symm⟩

def image (g : x ⟶ y) (a : PlacedLabels h x) : PlacedLabels h y :=
  (factors (a.f ≫ g)).choose

lemma sent (g : x ⟶ y) (a : PlacedLabels h x) : PlacedLabels.Sends g a (image g a) :=
  (factors _).choose_spec

lemma image_eq {g : x ⟶ y} {a : PlacedLabels h x} {b : PlacedLabels h y}
    (s : PlacedLabels.Sends g a b) :
    image g a = b := by
  obtain ⟨p, e⟩ := sent g a; obtain ⟨q, f⟩ := s
  exact unique p q (e.symm.trans f)

lemma image_active {g : x ⟶ y} (hg : Active g) (a : PlacedLabels h x) :
    image g a = push a hg :=
  image_eq ⟨.refl _, (id_comp _).symm⟩

lemma image_id (a : PlacedLabels h x) : image (𝟙 _) a = a :=
  image_eq ⟨.refl _, (comp_id _).trans (id_comp _).symm⟩

lemma image_comp (f : x ⟶ y) (g : y ⟶ z) (a : PlacedLabels h x) :
    image (f ≫ g) a = image g (image f a) :=
  image_eq ((sent f a).comp (sent g _))

lemma image_drop {s t : DiskWords h} (p : Subsequence s t) :
    image p.underlyingMap (root s) = root t :=
  image_eq ⟨p, (id_comp _).trans (comp_id _).symm⟩

lemma cut_fork {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) {a : PlacedLabels h x} {b : PlacedLabels h y} {d : PlacedLabels h z}
    {i : Subsequence a.s b.s} {j : Subsequence a.s d.s}
    (e : a.f ≫ p = i.underlyingMap ≫ b.f)
    (f : a.f ≫ q = j.underlyingMap ≫ d.f) :
    Partition i j := by
  have h := a.active.comp_live_compl c.compl
  rw [e, f, b.active.live_comp, d.active.live_comp, i.live_drop, j.live_drop] at h
  exact ⟨h⟩

end PlacedLabels

section
universe u v
variable {D : Topology.Prismᵒᵖ → Type u} [∀ p, SubstitutionSystem.{v} (D p)] [IndexedSubstitution D]
  {x a b y : TotalContext D}

/-- Two-cut join from unit prism. -/
lemma graft (hy : y.base.unop = Topology.Prism.unit)
    {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {f : y ⟶ a} {g : y ⟶ b} (s : Complementary f g) :
    ∃ t : y ⟶ x, Active t ∧ t ≫ p = f ∧ t ≫ q = g := by
  obtain ⟨P, X⟩ := x
  obtain ⟨Q, Y⟩ := y
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, cm⟩ := c
  obtain ⟨r, f⟩ := f
  obtain ⟨r', g⟩ := g
  have e : r = r' := by
    apply Quiver.Hom.unop_inj
    apply Topology.Prism.ext
    have : Subsingleton (Q.unop : Type) := by rw [hy]; exact ⟨Topology.Prism.unit_eq⟩
    exact fun _ => Subsingleton.elim ..
  subst r'
  rw [Grothendieck.live_fiberInclusion, Grothendieck.live_fiberInclusion] at cm
  have d : Cuts p q := ⟨hp, hq, cm⟩
  have s' : Complementary f g := s
  obtain ⟨t, ht, hf, hg⟩ := TermContext.glue_cut d s'
  have e (Z : TermContext (D P)) (u : ((IndexedSubstitution.indexedCat D).act r).obj Y ⟶ Z) :=
    Grothendieck.factor _ (⟨r, u⟩ : (⟨Q, Y⟩ : TotalContext D) ⟶ ⟨P, Z⟩)
  let a' : (⟨Q, Y⟩ : TotalContext D) ⟶ ⟨P, X⟩ := ⟨r, t⟩
  refine ⟨a', ht, ?_, ?_⟩
  · rw [← Grothendieck.factor _ a', assoc, ← Functor.map_comp, hf]
    exact e _ f
  · rw [← Grothendieck.factor _ a', assoc, ← Functor.map_comp, hg]
    exact e _ g

end

namespace PlacedLabels

open DiskWords

lemma cut_surj {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    (a : PlacedLabels h y) (b : PlacedLabels h z) :
    ∃ u : PlacedLabels h x, image p u = a ∧ image q u = b := by
  have d := (DiskWords.partition a.s b.s).drop.complementary.post a.active b.active
  obtain ⟨t, ht, hl, hr⟩ := graft rfl c d
  exact ⟨⟨_, t, ht⟩, image_eq ⟨_, hl⟩, image_eq ⟨_, hr⟩⟩

end PlacedLabels

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG Skein.EnhancedSewing AnnularWords _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

variable {h : PhaseMode} {x y z : SurfaceContexts}

namespace PlacedLabels

def ofEmptySlots (e : IsEmpty (Slot x)) (h : PhaseMode) : PlacedLabels h x where
  s := .nil h
  f := ⟨(Topology.Prism.const _ Topology.Prism.unit.point).op, fun i => (e.false i).elim, by intro i; exact (e.false i).elim⟩
  active i := Fin.elim0 i

theorem barren_eq (e : IsEmpty (Slot x)) (a : PlacedLabels h x) :
    a = ofEmptySlots e h := by
  have g (s : DiskWords h) (f g : diskTuple h s ⟶ x) : f = g := by
    obtain ⟨b, φ, _⟩ := f
    obtain ⟨c, ψ, _⟩ := g
    cases show b = c from Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)
    cases show φ = ψ from funext fun i => (e.false i).elim
    rfl
  refine unique (DiskWords.Subsequence.refl _) ?_ (g a.s ..)
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

open MonoidalCategory

def labelDiagram (h : PhaseMode) : SplitDiagram SurfaceContexts Type where
  obj := PlacedLabels h
  map hf := ↾(fun a => a.push hf)
  map_id x := by
    ext a
    exact (image_active (.id _) a).symm.trans (image_id a)

  map_comp hf hg := by
    ext a
    change a.push (hf.comp hg) = (a.push hf).push hg
    rw [← image_active, ← image_active, ← image_active, image_comp]
  unit e := {
    hom := ↾(fun _ => ())
    inv := ↾(fun _ => ofEmptySlots e h)
    hom_inv_id := by ext a; exact (barren_eq e a).symm
    inv_hom_id := rfl
  }
  unit_natural _ _ _ := rfl
  split {x a b p q} _ := ↾(fun z => (image p z, image q z))
  natural _ _ hf hl hr i j := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Prod.ext
    · change image _ (s.push hf) = (image _ s).push hl
      rw [← image_active, ← image_active, ← image_comp, ← image_comp, i]
    · change image _ (s.push hf) = (image _ s).push hr
      rw [← image_active, ← image_active, ← image_comp, ← image_comp, j]
  flip _ := rfl
  cons _ eq _ := by
    subst eq
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext rfl (image_id a)
  coassoc {x a b c ab bc i j p q r s l h} _ _ _ _ e f g := by
    apply ConcreteCategory.hom_ext
    intro t
    change (image p (image i t), image q (image i t), image h t) =
      (image l t, image r (image j t), image s (image j t))
    simp only [← image_comp, e, f, g]

end PlacedLabels

abbrev toBare (b : nonemptyWord h) : nonemptyWord .bare := ⟨b.1.erase, b.2⟩

abbrev DiskWords.erase (s : DiskWords h) : DiskWords .bare :=
  ⟨s.n, fun i => toBare (s.word i)⟩

abbrev DiskWords.Subsequence.erase {s t : DiskWords h} (p : DiskWords.Subsequence s t) :
    DiskWords.Subsequence s.erase t.erase :=
  ⟨p.index, p.mono, fun i => congrArg toBare (p.words i)⟩

namespace PlacedLabels

abbrev erase (a : PlacedLabels h x) : PlacedLabels .bare x :=
  ⟨a.s.erase, a.f, a.active⟩

lemma image_erase (f : x ⟶ y) (a : PlacedLabels h x) :
    image f a.erase = (image f a).erase := by
  obtain ⟨p, e⟩ := sent f a
  exact image_eq ⟨p.erase, e⟩

def forgetPhase (h : PhaseMode) : labelDiagram h ⟶ labelDiagram .bare where
  app _ := ↾erase
  natural _ := rfl
  unit _ := rfl
  split _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (image_erase _ a) (image_erase _ a)

end PlacedLabels

end Holonomy

end

end OAI.Geometry.ExoticSphere
