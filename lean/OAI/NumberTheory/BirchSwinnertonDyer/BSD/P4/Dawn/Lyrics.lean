module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Factors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Frame

/-!
# Lyrics for the finite maneuver

Specification of the compressed chain coordinates.

The lists (in order) are L,A,B; L and B are the two positive
lists and A the negative list. Positive complexes on L and B,
and a joint one on L∪B. We state the degree formula for a general
offset p, so a vertex has degree p (0 in P4, 1 in P6 as the
coefficient is via MV connecting). Two vacuum terms. Negative
list coefficients indexed oppositely. These are exactly the terms
needed in `Maneuver.Factors`.

Prescribe also endpoint chain maps, via face projections.
The conclusion (`Lyrics.Finale`) is the snake chain factorization
and homotopy relative to those endpoint maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver

universe u v

/-- Preadditive coefficient categories and exterior pairings. -/
structure Tonality where
  P : Voice → Type u
  [cat (v) : Category.{v} (P v)]
  [add (v) : Preadditive (P v)]
  μ (p : Duet) : BiAdd (P p.left) (P p.right) (P p.out)
  σ : BiAdd.Assoc (μ .ba) (μ .al) (μ .bal) (μ .bal')

attribute [instance] Tonality.cat Tonality.add

section

variable {P : Type*} [Category* P] [Preadditive P] {p : ℤ}
  {K : Finset ℝ}

variable (P) in
structure Arc (p : ℤ) (K : Finset ℝ) where
  curve : CochainComplex P ℤ
  faces : Faces K ⥤ P
  frame : ((fan K).offset p).Frame faces curve

variable {Q J : Type*} [Category* Q] [Preadditive Q] [Category* J] [Preadditive J]
  {U : Finset ℝ}

/-- Endpoint map from joint arc to extended single-list arc. -/
structure Hook (u : K ⊆ U) (F : BiAdd P Q J)
    (B : Arc P p K) (w : Q) (Y : Arc J p U) where
  bell (s : Faces K) : F.obj (B.faces.obj s) w ≅ Y.faces.obj (subfan u s)
  pull : Y.curve ⟶ stop F B.curve w
  square (n s) : pull.f n ≫ F.map (B.frame.π n s) (𝟙 _) ≫ (bell s).hom =
    Y.frame.π n (subfan u s)

attribute [reassoc] Hook.square

end

/-- Index of an A-vertex: use negative term opposite a
positive face of size idx+1. -/
def note (T : Theme) (p : ℤ) (a : ℝ) := p + idx T.A a

/-- Inputs to the finite maneuver after compression. -/
structure Lyrics (T : Theme) (k : Tonality) (p : ℤ) where
  left : Arc (k.P .l) p T.L
  back : ℤ → k.P .a
  silence (n) : (∀ a ∈ T.A, note T p a ≠ n) → IsZero (back n)
  right : Arc (k.P .b) p T.B
  joint : Arc (k.P .joint) p T.posLists
  u : k.P .ba
  w : k.P .al
  r : Hook T.L_pos (k.μ .bal).flip left u joint
  s : Hook T.B_pos (k.μ .bal') right w joint

namespace Lyrics
variable {T : Theme} {k : Tonality} {p : ℤ}
  (x : Lyrics T k p)

abbrev factors :=
  Factors (k.μ .ba) (k.μ .al) x.right.curve x.back x.left.curve x.u x.w

abbrev Turns (f : x.factors) : Prop :=
  f.Turns k.σ x.r.pull x.s.pull

def Finale : Prop := ∃ f : x.factors, x.Turns f

/-- Coevaluation component to one positive face. -/
abbrev inFace (f : x.factors) (n : ℤ) (s : Faces T.B) :=
  f.η n ≫ (k.μ .ba).map (x.right.frame.π n s) (𝟙 _)

/-- Evaluation component from one positive face. -/
abbrev outFace (f : x.factors) (n : ℤ) (s : Faces T.L) :=
  (k.μ .al).map (𝟙 _) (x.left.frame.ι n s) ≫ f.e n

end Lyrics

/-! Building hooks: use a natural identification on faces. -/

namespace Drop

variable {I J C : Type*} [Preorder I] [Preorder J] [Finite I] [Finite J]
  [Category* C] [Preadditive C]
  {c : Cell I} {d : Cell J} (f : Cell.FaceMap c d)
  {Y : J ⥤ C} {B W : CochainComplex C ℤ}
  (s : d.Frame Y W) (t : c.Frame (f.functor ⋙ Y) B)

def term (n) : W.X n ⟶ B.X n :=
  t.lift n fun i => s.π n (f i)

lemma term_π (n i) : term f s t n ≫ t.π n i = s.π n (f i) := by
  by_cases h : c.deg i = n
  · exact t.lift_π _ h
  · rw [t.π_zero h, comp_zero, s.π_zero (by rwa [← f.deg])]

def drop : W ⟶ B where
  f := term f s t
  comm' := by
    rintro n _ rfl
    refine t.π_ext fun i _ => ?_
    simp only [Category.assoc, t.d_π, Cell.comp_δ, term_π]
    exact (f.δ Y (s.π n) i).trans (s.d_π n (f i)).symm

lemma drop_π (n i) : (drop f s t).f n ≫ t.π n i = s.π n (f i) :=
  term_π ..

end Drop

namespace Hook

variable {P Q J : Type*} [Category* P] [Preadditive P] [Category* Q] [Preadditive Q]
  [Category* J] [Preadditive J]
  {p : ℤ} {K U : Finset ℝ}
  {u : K ⊆ U} {F : BiAdd P Q J}
  {B : Arc P p K} {w : Q} {Y : Arc J p U}

variable (u F B w Y) in
def ofNat (e : B.faces ⋙ F.right w ≅ (subfan u).functor ⋙ Y.faces) :
    Hook u F B w Y where
  bell i := e.app i
  pull := Drop.drop ((subfan u).offset p) Y.frame ((B.frame.map (F.right w)).change e)
  square := Drop.drop_π ((subfan u).offset p) Y.frame ((B.frame.map (F.right w)).change e)

variable (u F B w Y) in
def ofBells (bell : ∀ i, F.obj (B.faces.obj i) w ≅ Y.faces.obj (subfan u i))
    (nat : ∀ {i j} (f : i ⟶ j), F.map (B.faces.map f) (𝟙 _) ≫ (bell j).hom =
      (bell i).hom ≫ Y.faces.map ((subfan u).functor.map f)) :
    Hook u F B w Y :=
  ofNat _ _ _ _ _ (NatIso.ofComponents bell nat)

variable (k : Hook u F B w Y)

@[reassoc]
lemma pull_π (n i) :
    k.pull.f n ≫ F.map (B.frame.π n i) (𝟙 _) =
      Y.frame.π n (subfan u i) ≫ (k.bell i).inv := by
  rw [← cancel_mono (k.bell i).hom, Category.assoc, Category.assoc,
    k.square, Iso.inv_hom_id, Category.comp_id]

end Hook
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn
