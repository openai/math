module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits
open SharedCat

universe v v' u u'
variable {ι G : Type}

namespace Aster
variable (A : Aster ι G)

/-- Append the leaves in `s`, with windows prescribed by `w`.
(It also works with old leaves in `s`, in which case their windows are
overwritten.) -/
def put (w : ι → G → Window) (s : Finset ι) : Aster ι G where
  root := A.root
  face := if s.card = 0 then A.face else (A.grow s).face
  root_mem := by
    split
    · exact A.root_mem
    · exact (A.grow s).root_mem
  wind := if s.card = 0 then A.wind else (A.shrink w s).wind

variable (w : ι → G → Window) (s : Finset ι)

@[simp] lemma put_empty : A.put w ∅ = A := rfl
@[simp] lemma put_root : (A.put w s).root = A.root := rfl

lemma put_eq : A.put w s = (A.grow s).shrink w s := by
  by_cases h : s.card = 0
  · simp [Finset.card_eq_zero.mp h]
  · unfold put; simp only [_root_.ite_eq_right h]; rfl

@[simp] lemma mem_put (i) : i ∈ (A.put w s).face ↔ i ∈ A.face ∨ i ∈ s := by
  simp [put_eq]

lemma put_face [DecidableEq ι] : (A.put w s).face = A.face ∪ s := by
  ext; simp

lemma put_wind [DecidableEq ι] (i) :
    (A.put w s).wind i = if i ∈ s then w i else A.wind i := by
  simp only [put_eq, shrink_wind, grow_wind]

lemma put_mono [Group G] {t} (h : s ⊆ t) (dj : Disjoint A.face t) : A.put w s ≤ A.put w t := by
  classical
  refine le_root (by rw [put_face, put_face]; exact Finset.union_subset_union le_rfl h) rfl ?_
  intro i hi
  rw [put_wind, put_wind]
  rcases (mem_put ..).mp hi.1 with ha | hs
  · have ht : i ∉ t := Finset.disjoint_left.mp dj ha
    rw [_root_.ite_eq_right ht, _root_.ite_eq_right (mt (@h i) ht)]
  · rw [_root_.ite_eq_left hs, _root_.ite_eq_left (h hs)]

end Aster

/-- A test of appending distinct new leaves, with all corners admissible. -/
structure Insertion (p : Aster ι G → Prop) (J : Finset ι) where
  base : Aster ι G
  w : ι → G → Window
  disjoint : Disjoint base.face J
  good : ∀ s, s ⊆ J → p (base.put w s)

/-- A test of shrinking on existing leaves. Only entries of `w` on `J` will be
used; set other entries to `base.wind` or zero. -/
structure Shrinking (p : Aster ι G → Prop) (J : Finset ι) where
  base : Aster ι G
  w : ι → G → Window
  leaf : ∀ i ∈ J, base.Leaf i
  le : w ≤ base.wind
  good : ∀ s, s ⊆ J → p (base.shrink w s)

variable {p q : Aster ι G → Prop} {J : Finset ι}

/-- A constant-colour supercritical window test. We will only require
the insertion hypothesis for windows of this kind. -/
def BigWind (ℓ bw : ℝ) (w : G → Window) : Prop :=
  Super ℓ bw w ∧ ∀ g h, w g = w h

namespace Insertion

variable (e : Insertion p J)

lemma good_base : p e.base := e.good ∅ (Finset.empty_subset _)

def Large (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ i ∈ J, BigWind ℓ (bw i) (e.w i)

def relax (h : p ≤ q) : Insertion q J :=
  {e with good := fun s le => h _ (e.good s le)}

variable [Group G] {C : Type u} [Category.{v} C]

def stars : Subsets J ⥤ Subtype p where
  obj s := ⟨_,e.good s.val s.property⟩
  map {_ t} f := homOfLE (e.base.put_mono e.w _ (leOfHom f)
    (e.disjoint.mono_right t.property))

def diagram (X : Subtype p ⥤ C) : Subsets J ⥤ C :=
  e.stars ⋙ X

end Insertion

namespace Shrinking

variable (e : Shrinking p J)

lemma good_base : p e.base := by simpa using e.good ∅ (Finset.empty_subset _)

def relax (h : p ≤ q) : Shrinking q J :=
  {e with good := fun s le => h _ (e.good s le)}

variable [Group G] {C : Type u} [Category.{v} C]

def stars : Subsets J ⥤ Subtype p where
  obj s := ⟨_,e.good s.val s.property⟩
  map f := homOfLE (e.base.shrink_mono e.le (leOfHom f))

def diagram (X : Subtype p ⥤ C) : Subsets J ⥤ C :=
  e.stars ⋙ X

end Shrinking

variable [Group G] {C : Type u} [Category.{v} C]

/-- All shrinkages are epic. -/
def EpicShrink (X : Subtype p ⥤ C) : Prop :=
  ∀ ⦃A B⦄ (f : A ⟶ B), A.val.face = B.val.face → A.val.root = B.val.root → Epi (X.map f)

variable [Abelian C] [LinearOrder ι]

/-- Shrinking test: concentration at the bottom. -/
def AcyclicShrink (X : Subtype p ⥤ C) : Prop :=
  ∀ ⦃J⦄ (e : Shrinking p J) (n : ℤ), 0 < n →
    ((cubeFr J).cochain (e.diagram X)).ExactAt n

/-- Insertion test: concentration at the top. -/
def AcyclicInsert (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ ⦃J⦄ (e : Insertion p J), e.Large ℓ bw → ∀ n : ℤ, n < J.card →
    ((cubeFr J).cochain (e.diagram X)).ExactAt n

/-- Short-system hypotheses used in the abelian theorems.
`ℓ` and `bw` parametrize required insertion tests. -/
structure Tests12 (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop
    extends Subdivision X where
  shrink : AcyclicShrink X
  insert : AcyclicInsert X ℓ bw

/-- Long-system hypotheses used in the abelian theorems. -/
structure Tests13 (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop
    extends Subdivision X where
  epic : EpicShrink X
  insert : AcyclicInsert X ℓ bw

omit [Group G] in
lemma BigWind.mono {ℓ ℓ' bw bw'} {w : G → Window}
    (h : BigWind ℓ bw w) (l : ℓ ≤ ℓ') (b : bw' ≤ bw) : BigWind ℓ' bw' w := by
  obtain ⟨⟨short,r,⟨h₁,h₂⟩,k⟩,c⟩ := h
  exact ⟨⟨short.mono l,r,⟨h₁.trans_le l,b.trans_lt h₂⟩,k⟩,c⟩

variable {X : Subtype q ⥤ C} {ℓ ℓ' : ℝ} {bw bw' : ι → ℝ}

lemma AcyclicInsert.weaken (h : AcyclicInsert X ℓ bw) (l : ℓ' ≤ ℓ) (b : bw ≤ bw') :
    AcyclicInsert X ℓ' bw' :=
  fun _ e he => h e (fun i hi => (he i hi).mono l (b i))

lemma AcyclicShrink.restrict (k : AcyclicShrink X) (h : p ≤ q) :
    AcyclicShrink ((restrict h).obj X) :=
  fun _ e => k (e.relax h)

lemma AcyclicInsert.restrict (k : AcyclicInsert X ℓ bw) (h : p ≤ q) :
    AcyclicInsert ((restrict h).obj X) ℓ bw :=
  fun _ e => k (e.relax h)

section
omit [Abelian C] [LinearOrder ι]

lemma Subdivision.restrict (k : Subdivision X) (h : p ≤ q) :
    Subdivision ((restrict h).obj X) where
  empty A := k.empty ⟨_,h _ A.property⟩
  pullback c e := k.pullback c ⟨h _ e.parent,h _ e.left,h _ e.right,h _ e.meet⟩

lemma EpicShrink.restrict (k : EpicShrink X) (h : p ≤ q) :
    EpicShrink ((restrict h).obj X) := by
  intro A B f
  exact k (A:=⟨_,h _ A.property⟩) (B:=⟨_,h _ B.property⟩)
    (homOfLE (leOfHom f))

end

lemma Tests12.restrict (k : Tests12 X ℓ bw) (h : p ≤ q) :
    Tests12 ((restrict h).obj X) ℓ bw :=
  ⟨k.toSubdivision.restrict h,k.shrink.restrict h,k.insert.restrict h⟩

lemma Tests13.restrict (k : Tests13 X ℓ bw) (h : p ≤ q) :
    Tests13 ((restrict h).obj X) ℓ bw :=
  ⟨k.toSubdivision.restrict h,k.epic.restrict h,k.insert.restrict h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
