import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import OAI.CategoryTheory.DG.CyclicBarStrings
import OAI.Geometry.Manifold.Gluing.ClosedSpan

/-!
Finite ordered sets of cut levels carry labels on their slots. Surjectivity on labels gives a
contraction for finite diagrams in the associated comma category.
-/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category
open Set Function

universe u v w

@[ext]
structure CutScale where
  n : ℕ
  height : Fin (n + 1) → Band
  rising : StrictMono height

namespace CutScale

abbrev Pos (s : CutScale) := Fin (s.n + 1)

abbrev Gap (s : CutScale) := Fin s.n

abbrev top (s : CutScale) := Fin.last s.n

variable {s t u : CutScale}

structure Hom (s t : CutScale) where
  atPos : t.Pos → s.Pos
  equal (i : t.Pos) : s.height (atPos i) = t.height i

instance : Subsingleton (Hom s t) where
  allEq := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    have : f = g := funext fun i => s.rising.injective ((hf i).trans (hg i).symm)
    cases this
    rfl

instance : SmallCategory CutScale where
  Hom := Hom
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨f.atPos ∘ g.atPos, fun i => (f.equal _).trans (g.equal i)⟩

instance : Quiver.IsThin CutScale := fun _ _ => inferInstanceAs (Subsingleton (Hom ..))

lemma Hom.strict (f : s ⟶ t) : StrictMono f.atPos :=
  fun _ _ h => s.rising.lt_iff_lt.mp (by rw [f.equal, f.equal]; exact t.rising h)

lemma Hom.subset (f : s ⟶ t) : range t.height ⊆ range s.height := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, f.equal i⟩

def ofSubset (h : range t.height ⊆ range s.height) : s ⟶ t where
  atPos i := (h (mem_range_self i)).choose
  equal i := (h (mem_range_self i)).choose_spec

def one (r : Band) : CutScale where
  n := 0
  height _ := r
  rising := fun i j h => (h.ne (Subsingleton.elim (α := Fin 1) i j)).elim

def cons (r : Band) (s : CutScale) (h : r < s.height 0) : CutScale where
  n := s.n + 1
  height := Fin.cases r s.height
  rising := by
    intro i j hij
    cases j using Fin.cases with
    | zero => exact (hij.not_ge (Fin.zero_le i)).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact h.trans_le (s.rising.monotone (Fin.zero_le j))
      | succ i => exact s.rising (Fin.succ_lt_succ_iff.mp hij)

section
variable {r : Band} {hs : r < s.height 0} {ht : r < t.height 0}

def drop : cons r s hs ⟶ s := ⟨Fin.succ, fun _ => rfl⟩

def head : cons r s hs ⟶ one r := ⟨fun _ => 0, fun _ => rfl⟩

def consMap (f : s ⟶ t) : cons r s hs ⟶ cons r t ht where
  atPos := Fin.cases 0 (fun i => (f.atPos i).succ)
  equal i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact f.equal i

end

/-- Any finite nonempty set forms a scale. -/
lemma exists_range_eq (S : Set Band) (hf : S.Finite) (hn : S.Nonempty) :
    ∃ s : CutScale, range s.height = S := by
  classical
  let T := hf.toFinset
  have hpos : 0 < T.card := Finset.card_pos.mpr (by simpa [T] using hn)
  let e := T.orderIsoOfFin (show T.card = T.card - 1 + 1 by omega)
  refine ⟨⟨_, Subtype.val ∘ e, fun _ _ h => e.strictMono h⟩, ?_⟩
  change range (Subtype.val ∘ e) = S
  rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_val]
  exact hf.coe_toFinset

lemma exists_union (s t : CutScale) :
    ∃ u : CutScale, range u.height = range s.height ∪ range t.height :=
  exists_range_eq _ ((finite_range _).union (finite_range _))
    ((range_nonempty _).mono subset_union_left)

end CutScale

@[ext]
structure LabeledScale (V : Type u) where
  cutScale : CutScale
  label : cutScale.Pos → V

namespace LabeledScale
variable {V : Type u} {W : Type v} {U : Type w}
variable {l m n : LabeledScale V}

structure Hom (l m : LabeledScale V) where
  drop : l.cutScale ⟶ m.cutScale
  preservesLabel (i : m.cutScale.Pos) : l.label (drop.atPos i) = m.label i

instance : Subsingleton (Hom l m) where
  allEq := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    cases Subsingleton.elim f g
    rfl

instance : Category.{0} (LabeledScale V) where
  Hom := Hom
  id l := ⟨𝟙 l.cutScale, fun _ => rfl⟩
  comp f g := ⟨f.drop ≫ g.drop, fun i => (f.preservesLabel _).trans (g.preservesLabel i)⟩

instance : Quiver.IsThin (LabeledScale V) := fun _ _ => inferInstanceAs (Subsingleton (Hom ..))

/-- Scale projection. -/
def size (V : Type u) : LabeledScale V ⥤ CutScale where
  obj := cutScale
  map f := f.drop

def map (f : V → W) : LabeledScale V ⥤ LabeledScale W where
  obj l := ⟨l.cutScale, f ∘ l.label⟩
  map g := ⟨g.drop, fun i => congrArg f (g.preservesLabel i)⟩

def forgetHeights (l : LabeledScale V) : VertexString V :=
  ⟨l.cutScale.n, l.label⟩

/-- Forget level heights. -/
def forget (V : Type u) : LabeledScale V ⥤ VertexString V where
  obj := forgetHeights
  map f := ⟨f.drop.atPos, f.drop.strict.monotone, f.preservesLabel⟩

def one (r : Band) (v : V) : LabeledScale V :=
  ⟨CutScale.one r, fun _ => v⟩

def cons (r : Band) (v : V) (l : LabeledScale V) (h : r < l.cutScale.height 0) : LabeledScale V :=
  ⟨CutScale.cons r l.cutScale h, Fin.cases v l.label⟩

variable {r : Band} {v : V} {hl : r < l.cutScale.height 0} {hm : r < m.cutScale.height 0}

def drop : cons r v l hl ⟶ l :=
  ⟨CutScale.drop (hs := hl), fun _ => rfl⟩

def head : cons r v l hl ⟶ one r v :=
  ⟨CutScale.head (s := l.cutScale) (hs := hl), fun _ => rfl⟩

def consMap (f : l ⟶ m) : cons r v l hl ⟶ cons r v m hm where
  drop := CutScale.consMap (r := r) (hs := hl) (ht := hm) f.drop
  preservesLabel i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact f.preservesLabel i

end LabeledScale

namespace CutScale

def constant {V : Type u} (v : V) : CutScale ⥤ LabeledScale V where
  obj s := ⟨s, fun _ => v⟩
  map f := ⟨f, fun _ => rfl⟩

lemma size_constant {V : Type u} [Subsingleton V] (v : V) :
    LabeledScale.size V ⋙ constant v = 𝟭 _ := by
  refine CategoryTheory.Functor.ext ?_ (by intros; exact Subsingleton.elim _ _)
  intro l
  change (⟨l.cutScale, fun _ => v⟩ : LabeledScale V) = ⟨l.cutScale, l.label⟩
  congr 1
  exact Subsingleton.elim _ _

end CutScale

namespace LabeledScale

open _root_.CategoryTheory.Functor

namespace Prepend

variable {V W : Type} {f : V → W} {v : V} {l : VertexString W}

abbrev Comma (f : V → W) (l : VertexString W) :=
  StructuredArrow l (map f ⋙ forget W)

def base (h : l.color 0 = f v) (r : Band) : Comma f l :=
  StructuredArrow.mk (Y := one r v)
    ⟨fun _ => 0, monotone_const, fun _ => h⟩

variable {P Q : Comma f l} {r : Band}

def add (h : l.color 0 = f v) (p : r < P.right.cutScale.height 0) : Comma f l :=
  StructuredArrow.mk (Y := cons r v P.right p) {
    atPos := Fin.cases 0 P.hom.atPos
    mono := by
      intro i j hij
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact ((Fin.succ_pos i).not_ge hij).elim
        | succ j => exact P.hom.mono (Fin.succ_le_succ_iff.mp hij)
    preservesColor i := by
      cases i using Fin.cases with
      | zero => exact h
      | succ i => exact P.hom.preservesColor i
  }

variable {h : l.color 0 = f v} {p : r < P.right.cutScale.height 0}
  {q : r < Q.right.cutScale.height 0}

def addMap (g : P ⟶ Q) : add (P := P) h p ⟶ add (P := Q) h q :=
  StructuredArrow.homMk (consMap (hl := p) (hm := q) g.right) (by
    apply VertexString.hom_ext
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrArg (fun k : l ⟶ (map f ⋙ forget W).obj Q.right => k.atPos i)
        (StructuredArrow.w g))

def omitHead : add (P := P) h p ⟶ P :=
  StructuredArrow.homMk (drop (hl := p)) (VertexString.hom_ext fun _ => rfl)

def omitTail : add (P := P) h p ⟶ base h r :=
  StructuredArrow.homMk (head (hl := p)) (VertexString.hom_ext fun _ => rfl)

lemma thin (a b : P ⟶ Q) : a = b :=
  StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

end Prepend

open Prepend

lemma contractComma {V W : Type} {f : V → W} (hf : Surjective f)
    (l : VertexString W)
    {I : Type} [SmallCategory I] [Finite I]
    (X : I ⥤ StructuredArrow l (map f ⋙ forget W)) :
    ∃ Y : I ⥤ StructuredArrow l (map f ⋙ forget W),
      Nonempty (Y ⟶ X) ∧ ∃ b, Nonempty (Y ⟶ (CategoryTheory.Functor.const I).obj b) := by
  obtain ⟨v, h⟩ := hf (l.color 0)
  obtain ⟨r, hr⟩ : ∃ r : Band, ∀ i, r < (X.obj i).right.cutScale.height 0 := by
    obtain ⟨a, ha⟩ :
        BddBelow (range fun i => (X.obj i).right.cutScale.height 0) :=
      (finite_range _).bddBelow
    obtain ⟨r, hr⟩ := exists_lt a
    exact ⟨r, fun i => hr.trans_le (ha (mem_range_self i))⟩
  exact ⟨{
    obj i := add (P := X.obj i) h.symm (hr i)
    map g := addMap (X.map g)
    map_id _ := thin ..
    map_comp _ _ := thin ..
  }, ⟨⟨fun i => omitHead (P := X.obj i) (h := h.symm) (p := hr i),
        fun _ _ _ => thin ..⟩⟩,
      base h.symm r, ⟨⟨fun i => omitTail (P := X.obj i) (h := h.symm) (p := hr i),
        fun _ _ _ => thin ..⟩⟩⟩

end LabeledScale

end

end OAI.Geometry.Skein.CollaredCut
