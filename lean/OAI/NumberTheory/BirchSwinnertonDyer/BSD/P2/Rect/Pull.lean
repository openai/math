module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Lines

/-!
Coordinatewise change of poles.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


section
variable {A B : Type*} [Preorder A] [Preorder B]

/-- Coordinatewise map. -/
def axisMap (f : I → A →o B) : (I → A) →o (I → B) where
  toFun x i := f i (x i)
  monotone' _ _ h i := (f i).monotone (h i)

/-- Pull back via coordinatewise map. -/
def pullNet (V : Net (I → B) C) (f : I → A →o B) : Net (I → A) C :=
  (axisMap f).monotone.functor ⋙ V

theorem line_pullNet (V : Net (I → B) C) (f : I → A →o B) (i : I) (x : I → A) :
    line (pullNet V f) i x = (f i).monotone.functor ⋙ line V i (axisMap f x) := by
  apply Same.functor_eq
  intro a b h
  have e (t) : axisMap f (put i x t) = put i (axisMap f x) (f i t) :=
    put_map (fun j => f j) i x t
  exact Same.go V (e a) (e b) ((axisMap f).monotone (put_mono i x h))
    (put_mono _ _ ((f i).monotone h))

/-- Order map on arcs. -/
def arcs (f : A →o B) : Arc A →o Arc B := ⟨Arc.map f, monotone_map f⟩

end

variable {P Q W W' : Type*}
  [AddCommGroup P] [Lattice P] [AddCommGroup W] [Lattice W] [Mass P W]
  [AddCommGroup Q] [Lattice Q] [AddCommGroup W'] [Lattice W'] [Mass Q W']
  [Preadditive C]

theorem Binary.pull {o : W} {o' : W'} {V : Q ⥤ C} (h : Binary o' V)
    {f : P →o Q} {s : W →+o W'} (k : Align o o' f s) :
    Binary o (f.monotone.functor ⋙ V) where
  zero x w := h.zero (f x) (by rw [k.width]; exact (s.monotone' w).trans (map_zero s).le)
  duo t w := h.duo (k.tile t) (by rw [k.width,w,map_zero])
  same l w := h.same (f.monotone l)
    (by rw [k.width,k.width,← k.pos,← k.pos,w])

variable {o : I → W} {o' : I → W'}
  {f : I → P →o Q} {s : I → W →+o W'}
  {V : Net (I → Q) C} {F : Net (I → Arc Q) C}

theorem BoxLaw.pull (h : BoxLaw o' V) (k : ∀ i, Align (o i) (o' i) (f i) (s i)) :
    BoxLaw o (pullNet V f) := by
  intro i x; rw [line_pullNet]; exact (h i _).pull (k i)

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q]
  [IsOrderedAddMonoid W] [IsOrderedAddMonoid W']

theorem ArcLaw.pull (h : ArcLaw o' F) (k : ∀ i, Align (o i) (o' i) (f i) (s i)) :
    ArcLaw o (pullNet F fun i => arcs (f i)) := by
  intro i x; rw [line_pullNet]; exact (h i _).pull (k i)

theorem CalLaw.pull {z : ∀ i, Zoom P (o i)} {z' : ∀ i, Zoom Q (o' i)}
    (h : CalLaw z' F) (k : ∀ i, (z i).Follows (z' i) (f i)) :
    CalLaw z (pullNet F fun i => arcs (f i)) := by
  intro i x; rw [line_pullNet]; exact (h i _).pull (k i)

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
