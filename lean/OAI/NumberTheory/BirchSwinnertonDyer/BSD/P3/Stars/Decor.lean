module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TintCells


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


open SharedCat
variable [Preadditive C]

/-- Marked arrows (e.g., equivariance). -/
structure Decor (X : Subtype p ⥤ C) where
  mark (A B : Subtype p) : AddSubgroup (X.obj A ⟶ X.obj B)
  map_mem {A B} (f : A ⟶ B) : X.map f ∈ mark A B
  comp_mem {A B C f g} : f ∈ mark A B → g ∈ mark B C → f ≫ g ∈ mark A C

namespace Decor

variable {X : Subtype p ⥤ C} (d : Decor X)

lemma id_mem (A) : 𝟙 _ ∈ d.mark A A := by simpa using d.map_mem (𝟙 A)

/-- Detection of marking locally on subdivision of the target. -/
def Detects : Prop :=
  ∀ (c : BinaryCut ι G) (h : c.Within p) (A : Subtype p),
    ∀ f : X.obj A ⟶ X.obj ⟨_,h.parent⟩,
    f ≫ arrow X c.toLeft h.parent h.left ∈ d.mark A ⟨_,h.left⟩ →
    f ≫ arrow X c.toRight h.parent h.right ∈ d.mark A ⟨_,h.right⟩ →
    f ∈ d.mark A ⟨_,h.parent⟩

/-- Marked support cutoffs. -/
def Patches [FDel C] : Prop :=
  ∀ (A : Subtype p) (s : Swatch ι), s.On A.val →
    ∃ f ∈ d.mark A A, Del 0 f ∧
    ∀ (B : Subtype p) (t : Trim A.val B.val),
      (s.Inside B.val → f ≫ X.map (homOfLE t.le : A ⟶ B) = X.map (homOfLE t.le : A ⟶ B)) ∧
      (s.Miss B.val → f ≫ X.map (homOfLE t.le : A ⟶ B) = 0)

/-- Marked insertion contractions. We test against any color assignment
respected by fast marked arrows. Thus contractions with fast marked
entries in all degrees suffice. -/
def Insert [LinearOrder ι] [HasFiniteBiproducts C] [FDel C]
    (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ ⦃J⦄ (e : Insertion p J), e.Large ℓ bw → ∀ ⦃I : Type u⦄ ⦃T : I → C⦄,
    ∀ t : Tint T (e.diagram X),
    (∀ s s' f, f ∈ d.mark (e.stars.obj s) (e.stars.obj s') →
      Del 0 f → Color.Good (t.app s) (t.app s') f) →
    (cubeFr J).Contractible ((J.card:ℤ)-1) t

structure Tests [LinearOrder ι] [HasFiniteBiproducts C] [FDel C]
    (ℓ : ℝ) (bw : ι → ℝ) : Prop where
  detects : d.Detects
  patches : d.Patches
  insert : d.Insert ℓ bw

/-- Testing with marked input columns. -/
def tint : Tint X.obj X where
  app B A := d.mark A B
  map f := fun _ _ h => d.comp_mem h (d.map_mem f)

lemma good_iff (A B) (f : X.obj A ⟶ X.obj B) :
    Color.Good (d.tint.app A) (d.tint.app B) f ↔ f ∈ d.mark A B := by
  refine ⟨fun h => ?_, fun k _ _ g => d.comp_mem g k⟩
  rw [← Category.id_comp f]
  exact h (d.id_mem A)


end Decor

variable [LinearOrder ι] [HasFiniteBiproducts C]

/-- Face inclusion, zero in other degrees. -/
def Sample.inject (A : Sample p) (r : ℤ) (X : Subtype p ⥤ C)
    (n : ℤ) (s : FaceIx A.block) :
    X.obj (A.stars.obj s) ⟶ ((A.cochain r).obj X).X n :=
  ((simplex A.block).offset r).ι (A.stars ⋙ X) n s

namespace Decor

variable {X : Subtype p ⥤ C} (d : Decor X) {r k : ℤ} {A B : Sample p}

def palette (r : ℤ) (A : Sample p) : SharedCat.Palette X.obj ((A.cochain r).obj X) :=
  ((simplex A.block).offset r).palette (d.tint.pull A.stars)

def Marked (f : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X)) :=
  PMor.Good (d.palette r A) (d.palette r B) f

lemma Marked.mem {d : Decor X} {f : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X)}
    (h : d.Marked f) (n) (a) (b) :
    A.inject r X n a ≫ f.f n ≫ B.π r X n b ∈ d.mark (A.stars.obj a) (B.stars.obj b) :=
  (d.good_iff ..).mp ((((simplex A.block).offset r).good_ι (d.tint.pull A.stars) n a).comp
    ((h n).comp (((simplex B.block).offset r).good_π (d.tint.pull B.stars) n b)))


lemma marked_iff (f : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X)) :
    d.Marked f ↔
      ∀ (n) (a : FaceIx A.block), (a.val.card:ℤ) + r = n →
        ∀ (b : FaceIx B.block), (b.val.card:ℤ) + r = n →
          A.inject r X n a ≫ f.f n ≫ B.π r X n b ∈ d.mark (A.stars.obj a) (B.stars.obj b) :=
  ⟨fun h n a _ b _ => h.mem n a b, fun h =>
    (Cell.good_pMor_iff_entry ..).mpr (fun n a ha b hb =>
      (d.good_iff ..).mpr (h n a ha b hb))⟩

lemma Marked.comp {d : Decor X} {D : Sample p}
    {f : PMor k ((A.cochain r).obj X) ((B.cochain r).obj X)}
    {g : PMor k ((B.cochain r).obj X) ((D.cochain r).obj X)}
    (hf : d.Marked f) (hg : d.Marked g) :
    d.Marked (f.comp g) := PMor.Good.comp hf hg

end Decor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
