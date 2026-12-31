module

public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull

/-!
# Sequence and tower diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {D : DGCat}

inductive SeqEdge : ℕ → ℕ → Type
  | gen (i : ℕ) : SeqEdge i (i+1)

abbrev seqGraph : Graph := ⟨ℕ, SeqEdge⟩

/-- Shape for sequences. -/
abbrev seq : Shape := seqGraph.shape

abbrev seq.gen (i : ℕ) := seqGraph.gen (SeqEdge.gen i)
lemma seq.arrow_gen (i : ℕ) : seq.Arrow (seq.gen i) := seqGraph.arrow_gen _

/-- Generating map of a sequence diagram. -/
def DGCat.Obj.step (X : Diag seq D) (i : ℕ) : X.ob i ⟶ X.ob (i+1) :=
  X.arm (seq.arrow_gen i)

namespace seq

/-- Constant up to equivalence. -/
def IsConst (X : Diag seq D) : Prop := ∀ i, IsIso (X.step i)

/-- Homotopy colimit (in a stable category).
The cocone is a diagram map to an essentially constant diagram. -/
structure IsColim {X Y : Diag seq D} (f : X ⟶ Y) : Prop where
  isConst : IsConst Y
  universal : ∀ (Z : Diag seq D), IsConst Z →
    Function.Bijective (fun g : Y ⟶ Z => f ≫ g)

/-- The homotopy colimit is zero. -/
def IsNull (X : Diag seq D) : Prop :=
  ∀ (Y : Diag seq D), IsConst Y → ∀ f : X ⟶ Y, f = 0

@[reassoc] lemma naturality {X Y : Diag seq D} (f : X ⟶ Y) (i : ℕ) :
    X.step i ≫ atV f (i+1) = atV f i ≫ Y.step i :=
  atV_naturality f (arrow_gen i)

section
variable (V : ℕ → D.Obj) (d : ∀ i, V i ⟶ V (i+1))

def edges : ∀ {i j}, SeqEdge i j → (V i ⟶ V j)
  | _, _, .gen k => d k

/-- Construct a sequence diagram. -/
abbrev mk : Diag seq D := seqGraph.ofArms V (edges V d)

@[simp] lemma mk_step (i) : (mk V d).step i = d i :=
  seqGraph.ofArms_arm V (edges V d) (SeqEdge.gen i)

end

lemma full (X Y : Diag seq D) (a : ∀ i, X.ob i ⟶ Y.ob i)
    (h : ∀ i, X.step i ≫ a (i+1) = a i ≫ Y.step i) :
    ∃ f : X ⟶ Y, ∀ i, atV f i = a i :=
  seqGraph.full a (by rintro _ _ ⟨_⟩; exact h _)

lemma isIso {X Y : Diag seq D} {f : X ⟶ Y}
    (h : ∀ i, IsIso (atV f i)) : IsIso f :=
  seqGraph.isIso h

lemma full_iso (X Y : Diag seq D) (a : ∀ i, X.ob i ≅ Y.ob i)
    (h : ∀ i, X.step i ≫ (a (i+1)).hom = (a i).hom ≫ Y.step i) :
    ∃ f : X ≅ Y, ∀ i, atV f.hom i = (a i).hom :=
  seqGraph.full_iso a (by rintro _ _ ⟨_⟩; exact h _)

end seq

inductive TwrEdge : ℕ → ℕ → Type
  | gen (i : ℕ) : TwrEdge (i+1) i

abbrev twrGraph : Graph := ⟨ℕ, TwrEdge⟩

/-- Shape for towers. -/
abbrev twr : Shape := twrGraph.shape

abbrev twr.gen (i : ℕ) := twrGraph.gen (TwrEdge.gen i)
lemma twr.arrow_gen (i : ℕ) : twr.Arrow (twr.gen i) := twrGraph.arrow_gen _

/-- Generating map of a tower diagram. -/
def DGCat.Obj.back (X : Diag twr D) (i : ℕ) : X.ob (i+1) ⟶ X.ob i :=
  X.arm (twr.arrow_gen i)

namespace twr

/-- Constant up to equivalence. -/
def IsConst (X : Diag twr D) : Prop := ∀ i, IsIso (X.back i)

/-- Homotopy limit (in a stable category).
The cone is a diagram map from an essentially constant diagram. -/
structure IsLim {X Y : Diag twr D} (f : X ⟶ Y) : Prop where
  isConst : IsConst X
  universal : ∀ (Z : Diag twr D), IsConst Z →
    Function.Bijective (fun g : Z ⟶ X => g ≫ f)

/-- The homotopy limit is zero. -/
def IsNull (X : Diag twr D) : Prop :=
  ∀ (Y : Diag twr D), IsConst Y → ∀ f : Y ⟶ X, f = 0

@[reassoc] lemma naturality {X Y : Diag twr D} (f : X ⟶ Y) (i : ℕ) :
    X.back i ≫ atV f i = atV f (i+1) ≫ Y.back i :=
  atV_naturality f (arrow_gen i)

section
variable (V : ℕ → D.Obj) (d : ∀ i, V (i+1) ⟶ V i)

def edges : ∀ {i j}, TwrEdge i j → (V i ⟶ V j)
  | _, _, .gen k => d k

/-- Construct a tower diagram. -/
abbrev mk : Diag twr D := twrGraph.ofArms V (edges V d)

@[simp] lemma mk_back (i) : (mk V d).back i = d i :=
  twrGraph.ofArms_arm V (edges V d) (TwrEdge.gen i)

end

lemma full (X Y : Diag twr D) (a : ∀ i, X.ob i ⟶ Y.ob i)
    (h : ∀ i, X.back i ≫ a i = a (i+1) ≫ Y.back i) :
    ∃ f : X ⟶ Y, ∀ i, atV f i = a i :=
  twrGraph.full a (by rintro _ _ ⟨_⟩; exact h _)

lemma isIso {X Y : Diag twr D} {f : X ⟶ Y}
    (h : ∀ i, IsIso (atV f i)) : IsIso f :=
  twrGraph.isIso h

lemma full_iso (X Y : Diag twr D) (a : ∀ i, X.ob i ≅ Y.ob i)
    (h : ∀ i, X.back i ≫ (a i).hom = (a (i+1)).hom ≫ Y.back i) :
    ∃ f : X ≅ Y, ∀ i, atV f.hom i = (a i).hom :=
  twrGraph.full_iso a (by rintro _ _ ⟨_⟩; exact h _)

end twr

end OAI.NumberTheory.Langlands.DG
