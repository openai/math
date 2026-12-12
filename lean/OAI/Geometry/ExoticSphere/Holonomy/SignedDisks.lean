import OAI.Geometry.ExoticSphere.Holonomy.WordPartitions
import OAI.RepresentationTheory.MixedTensor.Contractions

/-!
Track the induced signs and column indices of placed words when an embedding restricts or partitions
the configuration.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

def DiskWords.normalizedSigns (s : DiskWords h) (d : s.Tag) : s.Tag :=
  fun i => if (s.w i).weight = 0 then false else d i

lemma DiskComparison.nom_direct (s : DiskWords h) : s.normalizedSigns s.direct = s.direct := by
  funext i; unfold DiskWords.normalizedSigns; split <;> rfl

lemma DiskComparison.nom_lit (s : DiskWords .lifted) (d : s.Tag) :
    s.normalizedSigns d = s.direct := by
  funext i; exact ite_eq_left ((s.w i).balanced rfl)

abbrev DiskComparison.eraseWords (s : DiskWords h) : DiskWords .bare :=
  ⟨s.n, fun i => ⟨⟨(s.w i).toSigns, fun e => by cases e⟩, (s.word i).2⟩⟩

abbrev DiskComparison.erasePlacement (a : PlacedLabels h x) : PlacedLabels .bare x :=
  ⟨eraseWords a.s, a.f, a.active⟩

structure DiskComparison.SignedDisks (h : PhaseMode) where
  words : DiskWords h
  signs : words.Tag

namespace DiskComparison.SignedDisks
variable (x : SignedDisks h)

abbrev cols := (x.words.text x.signs).cols

abbrev arr (y : SignedDisks h) := Matrix y.cols x.cols ℂ

abbrev erase : SignedDisks .bare := ⟨eraseWords x.words, x.signs⟩

abbrev neg : SignedDisks h := ⟨x.words, fun i => !(x.signs i)⟩

abbrev actual := x.words.text x.signs

abbrev nominalWord := x.words.text (x.words.normalizedSigns x.signs)

structure Partition (x l r : SignedDisks h) where
  p : DiskWords.Subsequence x.words l.words
  q : DiskWords.Subsequence x.words r.words
  fork : DiskWords.Partition p q
  lp (i) : x.signs (p.index i) = l.signs i
  rq (i) : x.signs (q.index i) = r.signs i

namespace Partition
variable {x l r : SignedDisks h} (c : Partition x l r)

abbrev left (i : x.cols) : l.cols :=
  i ∘ c.p.column x.words.orderedBlocks l.words.orderedBlocks

abbrev right (i : x.cols) : r.cols :=
  i ∘ c.q.column x.words.orderedBlocks r.words.orderedBlocks

def Paired {y a b : SignedDisks h} (d : Partition y a b)
    (u : x.arr y) (v : l.arr a) (w : r.arr b) : Prop :=
  ∀ (i : y.cols) (j : x.cols),
    u i j = v (d.left i) (c.left j) * w (d.right i) (c.right j)

end Partition

end DiskComparison.SignedDisks

open DiskComparison.SignedDisks

structure DiskComparison.Correction
    (P : RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism) where
  send {h : PhaseMode} (x y : SignedDisks h) : x.arr y ≃ₗ[ℂ] x.arr y
  one {h : PhaseMode} (x : SignedDisks h) : send x x 1 = 1
  mul {h : PhaseMode} (x y z : SignedDisks h) (v : y.arr z) (u : x.arr y) :
    send x z (v * u) = send y z v * send x y u
  iff_mem {h : PhaseMode} (x y : SignedDisks h) (u : x.arr y) :
    Intertwines x.nominalWord y.nominalWord (send x y u) ↔
      Intertwines x.actual y.actual u
  direct {h : PhaseMode} (x y : SignedDisks h) (u : x.arr y) :
    x.signs = x.words.direct → y.signs = y.words.direct → send x y u = u
  erase {h : PhaseMode} (x y : SignedDisks h) (u : x.arr y) :
    send x.erase y.erase u = send x y u
  motionCompatible (x y : SignedDisks .lifted) (u : x.arr y) (hu : Intertwines x.actual y.actual u) :
    send x.neg y.neg (P.transform (x := x.actual) (y := y.actual) u hu) = send x y u
  paired {h : PhaseMode} {x l r y a b : SignedDisks h} {c : Partition x l r} {d : Partition y a b}
      {u : x.arr y} {v : l.arr a} {w : r.arr b} :
    c.Paired d u v w → c.Paired d (send x y u) (send l a v) (send r b w)

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

open SurfaceContexts

lemma wire_comp {f : x ⟶ y} {g : y ⟶ z} {i j k}
    (r : slotMap f i = some j) (q : slotMap g j = some k) :
    slotMap (f ≫ g) i = some k := by
  rw [slotMap_comp, r, Option.bind_some, q]

lemma embeddingFamily_comp_of_slotMap {f : x ⟶ y} {g : y ⟶ z} {i j k}
    (r : slotMap f i = some j) (q : slotMap g j = some k) :
    embeddingFamily (f ≫ g) (wire_comp r q) =
      ((embeddingFamily f r).pull g.base.unop).comp (embeddingFamily g q) :=
  DisjointFamily.at_sub (s := disjointFamily g k) (v := fun j => (disjointFamily f j).pull
      g.base.unop)
    (a := f.fiber.apart) (hits q) (hits r) _

lemma embeddingFamily_congr {f g : x ⟶ y} (e : f = g) {i j}
    (r : slotMap f i = some j) (q : slotMap g i = some j) :
    embeddingFamily f r = embeddingFamily g q := by
  cases e; rfl

def NoReflections (f : x ⟶ y) : Prop :=
  ∀ ⦃i j⦄ (r : slotMap f i = some j), (embeddingFamily f r).flip = false

lemma noReflectionsProj {f : x ⟶ y} (pf : Projects f) : NoReflections f := by
  rcases pf with ⟨_, ⟨k, _⟩⟩
  intro i j e
  cases show i = k j from hits e
  rfl

lemma noReflectionsUp {A : Atlas} (s : A.Decomposable) {x y : AtlasContexts A} (f : x ⟶ y) :
    NoReflections ((includeContexts s false).map f) :=
  fun {i j} r => (AtlasContexts.disjointFamily f j).ok i (hits r) rfl

section
variable (a : PlacedLabels h x)

def loc (i : a.s.Pos) : Slot x := (a.active i).choose

lemma ping (i : a.s.Pos) : slotMap a.f i = some (loc a i) :=
  (a.active i).choose_spec

def signs (i : a.s.Pos) : Bool := (embeddingFamily _ (ping a i)).flip

lemma signs_eq {i j} (r : slotMap a.f i = some j) :
    signs a i = (embeddingFamily _ r).flip := by
  cases Option.some.inj (r.symm.trans (ping a i)); rfl

lemma root_loc (s : DiskWords h) (i : s.Pos) : loc (.root s) i = i :=
  Option.some.inj ((ping (.root s) i).symm.trans (slotMap_id (x := diskTuple h s) i))

lemma root_signs (s : DiskWords h) : signs (.root s) = fun _ => false :=
  funext fun i => (signs_eq (.root s) (slotMap_id (x := diskTuple h s) i)).trans (by rfl)

lemma push_loc {f : x ⟶ y} (g : Active f) (i : a.s.Pos) :
    slotMap f (loc a i) = some (loc (a.push g) i) := by
  have e := ping (a.push g) i
  change slotMap (a.f ≫ f) i = _ at e
  rwa [slotMap_comp, ping, Option.bind_some] at e

lemma push_sign {f : x ⟶ y} (g : Active f) (i : a.s.Pos) :
    signs (a.push g) i = (signs a i ^^ (embeddingFamily f (push_loc a g i)).flip) :=
  congrArg EmbeddingFamily.flip (embeddingFamily_comp_of_slotMap (ping a i) (push_loc a g i))

lemma push_noReflections {f : x ⟶ y} (g : Active f) (l : NoReflections f) :
    signs (a.push g) = signs a := by
  funext i
  rw [push_sign, l, Bool.xor_false]

end

structure Subconfiguration (f : x ⟶ y) (a : PlacedLabels h x) (b : PlacedLabels h y) where
  indices : DiskWords.Subsequence a.s b.s
  comm : a.f ≫ f = indices.underlyingMap ≫ b.f

def imageTrace (f : x ⟶ y) (a : PlacedLabels h x) :
    Subconfiguration f a (PlacedLabels.image f a) :=
  ⟨(PlacedLabels.sent f a).choose, (PlacedLabels.sent f a).choose_spec⟩

def carry {f : x ⟶ y} (g : Active f) (a : PlacedLabels h x) :
    Subconfiguration f a (a.push g) :=
  ⟨.refl _, (id_comp _).symm⟩

namespace Subconfiguration
variable {f : x ⟶ y} {a : PlacedLabels h x} {b : PlacedLabels h y}
  (p : Subconfiguration f a b)

include p in
lemma eq : PlacedLabels.image f a = b := PlacedLabels.image_eq ⟨p.indices, p.comm⟩

lemma drop (i : b.s.Pos) :
    slotMap p.indices.underlyingMap (p.indices.index i) = some i :=
  (p.indices.hits_wire _ _).mpr rfl

lemma wire_at_location (i : b.s.Pos) :
    slotMap f (loc a (p.indices.index i)) = some (loc b i) := by
  have e := wire_comp (p.drop i) (ping b i)
  rwa [← p.comm, slotMap_comp, ping, Option.bind_some] at e

lemma full (j : a.s.Pos) (h : slotMap f (loc a j) ≠ none) :
    j ∈ Set.range p.indices.index := by
  rw [← p.indices.live_drop]
  obtain ⟨_, e⟩ := Option.ne_none_iff_exists.mp h
  have k : j ∈ live (a.f ≫ f) := ⟨_, wire_comp (ping a j) e.symm⟩
  rwa [p.comm, b.active.live_comp] at k

lemma embeddingFamily_comp_at_location (i : b.s.Pos) :
    ((embeddingFamily a.f (ping a (p.indices.index i))).pull f.base.unop).comp
      (embeddingFamily f (p.wire_at_location i)) = embeddingFamily b.f (ping b i) := by
  rw [← embeddingFamily_comp_of_slotMap]
  refine (embeddingFamily_congr p.comm _ (wire_comp (p.drop i) (ping b i))).trans ?_
  rw [embeddingFamily_comp_of_slotMap (p.drop i) (ping b i)]
  exact EmbeddingFamily.refl_compose (embeddingFamily _ (ping b i))

lemma noReflections (l : NoReflections f) (i : b.s.Pos) :
    signs a (p.indices.index i) = signs b i := by
  have e := congrArg EmbeddingFamily.flip (p.embeddingFamily_comp_at_location i)
  change (_ ^^ _) = _ at e
  rwa [l, Bool.xor_false] at e

lemma fork {g : x ⟶ z} {d : PlacedLabels h z}
    (q : Subconfiguration g a d) (c : Cuts f g) :
    DiskWords.Partition p.indices q.indices :=
  PlacedLabels.cut_fork c p.comm q.comm

end Subconfiguration

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

def signedWords (a : PlacedLabels h x) : SignedDisks h := ⟨a.s, signs a⟩

def label (a : PlacedLabels h x) : LabelledWord h (Slot x) :=
  a.s.fiber (a.s.normalizedSigns (signs a)) (loc a)

abbrev placementPattern (a : PlacedLabels h x) :
    a.s.PlacedWordPattern (a.s.normalizedSigns (signs a)) (loc a) (label a) :=
  a.s.placedWordPattern _ _

lemma label_root (s : DiskWords h) :
    label (.root s) = s.fiber s.direct (fun i => i) := by
  have sc : signs (.root s) = s.direct := root_signs s
  have loc_eq : loc (.root s) = fun i => i := funext (root_loc s)
  change s.fiber (s.normalizedSigns _) _ = _
  rw [sc, nom_direct, loc_eq]
  rfl

namespace Subconfiguration
variable {f : x ⟶ y} {a : PlacedLabels h x} {b : PlacedLabels h y}
  (p : Subconfiguration f a b)

lemma label_eq (g : NoReflections f ∨ h = .lifted) (i : b.s.Pos) :
    a.s.normalizedSigns (signs a) (p.indices.index i) = b.s.normalizedSigns (signs b) i := by
  rcases g with g | rfl
  · rw [DiskWords.normalizedSigns, p.indices.word i, p.noReflections g]
    rfl
  · rw [nom_lit, nom_lit]

def piece (g : NoReflections f ∨ h = .lifted) :
    (label a).Subword (slotMap f) (label b) :=
  DiskWords.PlacedWordPattern.piece (placementPattern a) (placementPattern b)
    p.indices (p.label_eq g) (slotMap f) p.wire_at_location p.full

def partition {g : x ⟶ z} {d : PlacedLabels h z}
    (q : Subconfiguration g a d) (c : Cuts f g) :
    SignedDisks.Partition (signedWords a) (signedWords b) (signedWords d) where
  p := p.indices
  q := q.indices
  fork := p.fork q c
  lp := p.noReflections (noReflectionsProj c.fst)
  rq := q.noReflections (noReflectionsProj c.snd)

end Subconfiguration

lemma carry_idx {f : x ⟶ y} (g : Active f) (l : NoReflections f ∨ h = .lifted)
    (a : PlacedLabels h x) (i : (label a).cols) :
    ((carry g a).piece l).col i = i := by
  change i ∘ (DiskWords.Subsequence.refl _).column a.s.orderedBlocks a.s.orderedBlocks = _
  funext t
  obtain ⟨j, b, rfl⟩ := a.s.orderedBlocks.covers t
  rw [Function.comp_apply, DiskWords.Subsequence.column_pin]
  rfl

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere
