module

public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Projective line and cubes

Small file for geometry and étale APIs that use a distinguished P¹.
Chart convention: [x₀:x₁], with affine coordinate x₁/x₀ (so 0 is [1:0]).
`Lyn.join`: strict tuple constructors into P¹.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

/-- Projective line over X. -/
abbrev Lyn (X : Space k) := ProjSpace X (Fin 2)

namespace Lyn

abbrev π (X : Space k) : Lyn X ⟶ X := ProjSpace.π _ _

abbrev O1 (X : Space k) : QC.Line (Lyn X) := ProjSpace.O1 _ _

def map (f : X ⟶ Y) : Lyn X ⟶ Lyn Y := Grass.pullback f (QC.free Y (Fin 2)) 1

lemma pullback (f : X ⟶ Y) : IsPullback (map f) (π X) (π Y) f :=
  Grass.isPullback f (QC.free Y (Fin 2)) 1

@[reassoc (attr := simp)] lemma map_π (f : X ⟶ Y) : map f ≫ π Y = π X ≫ f := rfl

@[simp] lemma map_id (X : Space k) : map (𝟙 X) = 𝟙 _ := rfl

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := rfl

lemma pull_O1 (f : X ⟶ Y) : (O1 Y).pull (map f) = O1 X := rfl

abbrev ab (X : Space k) : Lyn X ⟶ Lyn (pt k) := map (toPt X)

@[reassoc (attr := simp)] lemma map_ab (f : X ⟶ Y) : map f ≫ ab Y = ab X := rfl

def join (b : Y ⟶ X) (v : Y ⟶ Lyn (pt k)) : Y ⟶ Lyn X where
  app y := ⟨b.app y, (v.app y).pt⟩
  naturality φ y := Eq.symm (Grass.map_eq_iff.mpr
    ⟨(b.naturality φ y).symm, Grass.pt_map_eq (v.naturality φ y).symm⟩)

@[reassoc (attr := simp)] lemma join_π (b : Y ⟶ X) (v : Y ⟶ Lyn (pt k)) :
    join b v ≫ π X = b := rfl

@[reassoc (attr := simp)] lemma join_ab (b : Y ⟶ X) (v : Y ⟶ Lyn (pt k)) :
    join b v ≫ ab X = v := rfl

lemma hom_ext {f g : Y ⟶ Lyn X} (h : f ≫ π X = g ≫ π X)
    (h' : f ≫ ab X = g ≫ ab X) : f = g :=
  show join (f ≫ π X) (f ≫ ab X) = join (g ≫ π X) (g ≫ ab X) by rw [h, h']

end Lyn

def Cube (n : ℕ) (X : Space k) : Space k :=
  Nat.rec X (fun _ => Lyn) n

namespace Cube
variable {n : ℕ}

abbrev hd (n : ℕ) (X : Space k) : Cube (n+1) X ⟶ Lyn (pt k) :=
  Lyn.ab (Cube n X)
abbrev tl (n : ℕ) (X : Space k) : Cube (n+1) X ⟶ Cube n X :=
  Lyn.π (Cube n X)

def π (n : ℕ) (X : Space k) : Cube n X ⟶ X :=
  Nat.rec (motive := fun n => Cube n X ⟶ X) (𝟙 X) (fun i v => tl i X ≫ v) n

def side (X : Space k) : ∀ {n}, Fin n → (Cube n X ⟶ Lyn (pt k))
| 0 => Fin.elim0
| n+1 => Fin.cases (hd n X) fun i => tl n X ≫ side X i

def join (f : Y ⟶ X) : ∀ {n}, (Fin n → (Y ⟶ Lyn (pt k))) → (Y ⟶ Cube n X)
| 0 => fun _ => f
| _+1 => fun v => Lyn.join (join f (fun i => v i.succ)) (v 0)

@[reassoc (attr := simp)] lemma join_π (f : Y ⟶ X) (v : Fin n → (Y ⟶ Lyn (pt k))) :
    join f v ≫ π n X = f := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun i => v i.succ)

lemma side_zero : side X (0 : Fin (n+1)) = hd n X := rfl

lemma side_succ (i : Fin n) :
    side X i.succ = tl n X ≫ side X i := rfl

@[reassoc (attr := simp)] lemma join_side (f : Y ⟶ X) (v : Fin n → (Y ⟶ Lyn (pt k))) (i : Fin n) :
    join f v ≫ side X i = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rw [side_succ]
      exact ih (fun i => v i.succ) i

lemma hom_ext {f g : Y ⟶ Cube n X} (h : f ≫ π n X = g ≫ π n X)
    (k' : ∀ i : Fin n, f ≫ side X i = g ≫ side X i) : f = g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact Lyn.hom_ext (X := Cube n X) (ih h (fun i => k' i.succ)) (k' 0)

/-- Base change of cube. -/
def map (n : ℕ) (f : X ⟶ Y) : Cube n X ⟶ Cube n Y :=
  Nat.rec (motive := fun n => Cube n X ⟶ Cube n Y) f (fun _ => Lyn.map) n

lemma pullback (n : ℕ) (f : X ⟶ Y) :
    IsPullback (map n f) (π n X) (π n Y) f := by
  induction n with
  | zero =>
    show IsPullback f (𝟙 X) (𝟙 Y) f
    exact .of_vert_isIso ⟨rfl⟩
  | succ n ih =>
    exact (Lyn.pullback _).paste_vert ih

@[reassoc (attr := simp)] lemma map_π (f : X ⟶ Y) :
    map n f ≫ π n Y = π n X ≫ f :=
  (pullback n f).w

@[reassoc (attr := simp)] lemma map_side (f : X ⟶ Y) (i : Fin n) :
    map n f ≫ side Y i = side X i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact congrArg (tl n X ≫ ·) (ih i)

end Cube
