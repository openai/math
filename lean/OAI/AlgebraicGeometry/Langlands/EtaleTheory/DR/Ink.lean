module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas.Color
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.First
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Framed

/-!
# First Chern class by dlog

Use Gm's family of all local trivializations, and refine to compute with
any cover of choice. Units change vectors from frame i to j:
`e_j = u_ij • e_i`. We use positive dlog for this ratio.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG QC

namespace Ink

open Gm Gm.Framed Canvas

variable {K : Type} [Field K] {X : Spc} (u : X ⟶ spec K)
  {L : Line X} {P : Family X}

section

variable [IsScheme X]

def sample (L : Line X) : H (tail 1) (Over.mk u) 2 :=
  swatch u le_rfl (frames zariski L).cocycle ((framedZar X).cover L)

lemma sample_eq (h : P.Cover zariski) (e : Frames L P) :
    sample u L = swatch u le_rfl e.cocycle h :=
  let g : P.Hom (family zariski L) (𝟙 X) :=
    ⟨fun i => ⟨_,_,h.chart i,e.win i⟩,fun _ => 𝟙 _,fun _ => rfl⟩
  swatch_refine u le_rfl (frames zariski L).cocycle _ h g

def classFn : Pic X → H (tail 1) (Over.mk u) 2 :=
  Pic.lift (sample u) (fun L _ f => by
    rw [sample_eq u ((framedZar X).cover L) ((frames zariski L).transport f),
      Frames.transport_cocycle]; rfl)

lemma plus (x y) : classFn u (x + y) = classFn u x + classFn u y := by
  induction x with | cls A =>
  induction y with | cls B =>
  obtain ⟨_,h,⟨a⟩,⟨b⟩⟩ := framedZar X A B
  change sample u (A.mul B) = sample u A + sample u B
  rw [sample_eq u h (a.mul b), sample_eq u h a, sample_eq u h b,
    Frames.mul_cocycle, swatch_add]

end

@[no_expose]
def pen : Pic X →+ H (tail 1) (Over.mk u) 2 := by
  classical
  exact if _ : IsScheme X then AddMonoidHom.mk' (classFn u) (plus u) else 0

lemma pen_eq [m : IsScheme X] (h : P.Cover zariski) (e : Frames L P) :
    pen u L.cls = swatch u le_rfl e.cocycle h := by
  rw [pen, dite_eq_left m]
  exact sample_eq u h e

lemma natural [IsScheme X] {Y : Spc} [IsScheme Y] (f : Y ⟶ X) (x) :
    pull _ (arrow u f) _ (pen u x) = pen (f ≫ u) (Pic.pull f x) := by
  induction x with | cls A =>
  obtain ⟨Q,h,⟨e⟩,_⟩ := framedZar X A A
  rw [pen_eq u h e, Pic.pull_cls, pen_eq _ (h.pull f) (e.along (Q.pullHom f))]
  exact pull_swatch _ _ _ _ _ (Q.pullHom f)

end Ink

def ink (K : Type) [Field K] : First K where
  c X := Ink.pen X.hom
  pull_c {X Y} _ m f := by
    revert m
    induction f using arrow_induction with
    | @step Z g =>
      intro h
      have : IsScheme Z := h
      exact Ink.natural X.hom g

open Canvas

lemma ink_formula {K : Type} [Field K] (X : Over (spec K)) [IsScheme X.left]
    {I} (l : I ≤ tail 1) {L : Line X.left} {P : Family X.left}
    (h : P.Cover zariski) (e : Gm.Frames L P) :
    lower l X _ ((ink K).c X L.cls) = swatch X.hom l e.cocycle h :=
  (congrArg (lower l X _) (Ink.pen_eq _ h e)).trans (lower_swatch ..)

lemma ink_chern {K : Type} [Field K] (X : Over (spec K)) [IsScheme X.left]
    {L : Line X.left} {P : Family X.left} (h : P.Cover zariski) (e : Gm.Frames L P) :
    (ink K).chern X L.cls = swatch X.hom (full_tail 1) e.cocycle h :=
  ink_formula ..

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
