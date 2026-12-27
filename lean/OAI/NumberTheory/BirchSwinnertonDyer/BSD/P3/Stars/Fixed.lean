module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes

/-!
# Fixed-root tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

omit [Group G] in
section

def Fixed (p : Aster ι G → Prop) (i : ι) (A : Aster ι G) : Prop :=
  p A ∧ A.root = i

lemma fixed_le (p : Aster ι G → Prop) (i) : Fixed p i ≤ p :=
  fun _ h => h.1

lemma Fixed.mono (h : p ≤ q) (i) : Fixed p i ≤ Fixed q i :=
  fun _ ha => ⟨h _ ha.1,ha.2⟩

variable {J : Finset ι}

def Shrinking.fixed (e : Shrinking p J) : Shrinking (Fixed p e.base.root) J :=
  {e with good := fun s le => ⟨e.good s le,rfl⟩}

def Insertion.fixed (e : Insertion p J) : Insertion (Fixed p e.base.root) J :=
  {e with good := fun s le => ⟨e.good s le,rfl⟩}

lemma BinaryCut.Within.fixed {c : BinaryCut ι G} (h : c.Within p) :
    c.Within (Fixed p c.parent.root) :=
  ⟨⟨h.parent,rfl⟩,⟨h.left,rfl⟩,⟨h.right,rfl⟩,⟨h.meet,rfl⟩⟩

end

/-- System at a fixed root. -/
def atRoot (X : Subtype p ⥤ C) (i : ι) : Subtype (Fixed p i) ⥤ C :=
  (restrict (fixed_le p i)).obj X

variable {X : Subtype p ⥤ C}

lemma Subdivision.of_fixed (h : ∀ i, Subdivision (atRoot X i)) : Subdivision X where
  empty A := (h A.val.root).empty ⟨_,A.property,rfl⟩
  pullback c u := (h c.parent.root).pullback c u.fixed

lemma EpicShrink.of_fixed (h : ∀ i, EpicShrink (atRoot X i)) : EpicShrink X := by
  intro A B f a r
  exact h A.val.root (A:=⟨_,A.property,rfl⟩) (B:=⟨_,B.property,r.symm⟩)
    (homOfLE (leOfHom f)) a r

variable [Abelian C] [LinearOrder ι] {ℓ : ℝ} {bw : ι → ℝ}

lemma AcyclicShrink.of_fixed (h : ∀ i, AcyclicShrink (atRoot X i)) :
    AcyclicShrink X :=
  fun _ e => h e.base.root e.fixed

lemma AcyclicInsert.of_fixed (h : ∀ i, AcyclicInsert (atRoot X i) ℓ bw) :
    AcyclicInsert X ℓ bw :=
  fun _ e => h e.base.root e.fixed

lemma Tests12.of_fixed (h : ∀ i, Tests12 (atRoot X i) ℓ bw) : Tests12 X ℓ bw :=
  ⟨.of_fixed (fun i => (h i).toSubdivision),
   .of_fixed (fun i => (h i).shrink),
   .of_fixed (fun i => (h i).insert)⟩

lemma Tests13.of_fixed (h : ∀ i, Tests13 (atRoot X i) ℓ bw) : Tests13 X ℓ bw :=
  ⟨.of_fixed (fun i => (h i).toSubdivision),
   .of_fixed (fun i => (h i).epic),
   .of_fixed (fun i => (h i).insert)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
