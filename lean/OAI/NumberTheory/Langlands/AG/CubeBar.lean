module

public import OAI.NumberTheory.Langlands.AG.Lyn
public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Chart
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Affine line and projective line charts
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k} {A B : CommAlgCat.{0} k}

abbrev Bar (X : Space k) := AffSpace X Unit

namespace Bar

abbrev π (X : Space k) : Bar X ⟶ X := AffSpace.π _ _
abbrev T (X : Space k) : (QC.unit (Bar X)).Sec := AffSpace.coord X ()
abbrev map (f : X ⟶ Y) : Bar X ⟶ Bar Y := AffSpace.map f Unit

lemma pullback (f : X ⟶ Y) : IsPullback (map f) (π X) (π Y) f :=
  AffSpace.isPullback ..

@[reassoc (attr := simp)] lemma map_π (f : X ⟶ Y) : map f ≫ π Y = π X ≫ f := rfl

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := rfl

def lift (f : Y ⟶ X) (s : (QC.unit Y).Sec) : Y ⟶ Bar X := AffSpace.lift f (fun _ => s)

@[reassoc (attr := simp)] lemma lift_π (f : Y ⟶ X) (s : (QC.unit Y).Sec) :
    lift f s ≫ π X = f := rfl

open scoped Polynomial

abbrev Poly (A : CommAlgCat.{0} k) := CommAlgCat.of k A[X]

def C (A : CommAlgCat.{0} k) : A ⟶ Poly A :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A[X])

def ofSpec (A : CommAlgCat.{0} k) : Spec (Poly A) ⟶ Bar (Spec A) :=
  Space.ofPoint (C A, fun _ => Polynomial.X)

lemma ofSpec_π : ofSpec A ≫ π _ = Spec.map (C A) := rfl

lemma ofSpec_app (x : Poly A ⟶ B) :
    (ofSpec A).app x = (C A ≫ x, fun _ => x Polynomial.X) := rfl

instance (A : CommAlgCat.{0} k) : IsIso (ofSpec A) := by
  rw [Space.isIso_iff_bijective]
  intro B
  constructor
  · intro x y h
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext'
    · exact congrArg (fun z => (z.1 : A ⟶ B).hom) h
    · exact congrArg (fun z => z.2 ()) h
  · rintro ⟨(f : A ⟶ B), x⟩
    refine ⟨CommAlgCat.ofHom (Polynomial.aevalTower f.hom (x ())),
      Prod.ext (CommAlgCat.hom_ext ?_) (funext fun _ => Polynomial.aevalTower_X _ _)⟩
    exact Polynomial.aevalTower_comp_toAlgHom _ _

end Bar

namespace Lyn

def toChart (X : Space k) (i : Fin 2) : Bar X ⟶ ProjSpace.Chart X i :=
  AffSpace.lift (Bar.π X) (fun _ => Bar.T X)

lemma rev_ne (i : Fin 2) : i.rev ≠ i := (by decide : ∀ i : Fin 2, i.rev ≠ i) _

lemma eq_rev {i j : Fin 2} (h : j ≠ i) : j = i.rev :=
  (by decide : ∀ i j : Fin 2, j ≠ i → j = i.rev) _ _ h

instance (i : Fin 2) : IsIso (toChart X i) := by
  rw [Space.isIso_iff_bijective]
  intro A
  let j : {j // j ≠ i} := ⟨i.rev, rev_ne i⟩
  constructor
  · intro x y h
    exact Prod.ext (congrArg (fun z => z.1) h)
      (funext fun _ => congrArg (fun z => z.2 j) h)
  · exact fun y => ⟨(y.1, fun _ => y.2 j), Prod.ext rfl (funext fun u =>
      congrArg y.2 (Subtype.ext (eq_rev u.property).symm))⟩

/-- `i=0`: [1:t], `i=1`: [t:1]. -/
def chart (X : Space k) (i : Fin 2) : Bar X ⟶ Lyn X :=
  join (Bar.π X) (Bar.map (toPt X) ≫ toChart (pt k) i ≫ ProjSpace.chart (pt k) i)

@[reassoc (attr := simp)] lemma chart_π (i : Fin 2) :
    chart X i ≫ π X = Bar.π X := rfl

lemma chart_map (i : Fin 2) (f : X ⟶ Y) :
    chart X i ≫ map f = Bar.map f ≫ chart Y i := rfl

abbrev Xc (X : Space k) (i : Fin 2) : (O1 X).sheaf.Sec :=
  ProjSpace.coord _ i

def frame (i : Fin 2) (x : Bar X A) : (O1 X).Frame ((chart X i).app x) :=
  ⟨(ProjSpace.Chart.frame ((Bar.map (toPt X) ≫ toChart (pt k) i).app x)).coeffL⟩

lemma frame_self (i : Fin 2) (x : Bar X A) :
    (frame i x).coeff ((Xc X i).eval _) = 1 :=
  ProjSpace.Chart.coeff_frame_self ((Bar.map (toPt X) ≫ toChart (pt k) i).app x)

lemma frame_ne {i j : Fin 2} (x : Bar X A) (h : j ≠ i) :
    (frame i x).coeff ((Xc X j).eval _) = x.2 () :=
  ProjSpace.Chart.coeff_frame_ne ((Bar.map (toPt X) ≫ toChart (pt k) i).app x) h

lemma frame_ext (i : Fin 2) (x : Bar X A) (y : Lyn X A)
    (h : y.base = x.1) (u : (O1 X).Frame y)
    (hs : u.coeff ((Xc X i).eval y) = 1)
    (hn : ∀ j : Fin 2, j ≠ i → u.coeff ((Xc X j).eval y) = x.2 ()) :
    (chart X i).app x = y := by
  refine ProjSpace.point_ext_frame h.symm (frame i x) u (fun j => ?_)
  by_cases e : j = i
  · subst j
    exact (frame_self i x).trans hs.symm
  · exact (frame_ne x e).trans (hn j e).symm

lemma chart_eq (i : Fin 2) : chart X i = toChart X i ≫ ProjSpace.chart X i :=
  Space.hom_ext fun _ x =>
    frame_ext i x ((ProjSpace.chart X i).app ((toChart X i).app x)) rfl
      (ProjSpace.Chart.frame ((toChart X i).app x))
      (ProjSpace.Chart.coeff_frame_self ((toChart X i).app x))
      (fun _ => ProjSpace.Chart.coeff_frame_ne ((toChart X i).app x))

instance (i : Fin 2) : Mono (chart X i) := by rw [chart_eq]; infer_instance

lemma chart_square (i : Fin 2) (f : X ⟶ Y) :
    IsPullback (Bar.map f) (chart X i) (chart Y i) (map f) := by
  refine .of_bot ?_ (chart_map i f).symm (pullback f)
  rw [chart_π, chart_π]
  exact Bar.pullback f

def top (X : Space k) : X ⟶ Lyn X := Bar.lift (𝟙 X) 0 ≫ chart X 1

lemma top_π : top X ≫ π X = 𝟙 X := rfl

lemma top_square (f : X ⟶ Y) : IsPullback f (top X) (top Y) (map f) := by
  refine .of_bot ?_ rfl (pullback f)
  rw [top_π, top_π]
  exact .of_vert_isIso ⟨rfl⟩

lemma chart_eq_frame {i j : Fin 2} (h : j ≠ i)
    (x : Bar X A) (y : Lyn X A) (u : (O1 X).Frame y)
    (hj : u.coeff ((Xc X j).eval _) = 1) :
    (chart X i).app x = y ↔ x.1 = y.base ∧
      x.2 () * u.coeff ((Xc X i).eval _) = 1 := by
  constructor
  · rintro rfl
    refine ⟨rfl, ?_⟩
    rw [← u.coeff_smul, ← hj]
    apply congrArg
    apply (frame i x).coeff_injective
    rw [QC.Line.Frame.coeff_smul, frame_self, frame_ne x h, mul_one]
  · rintro ⟨hb, hx⟩
    let a : Aˣ := ⟨x.2 (), _, hx, (mul_comm _ _).trans hx⟩
    refine frame_ext i x y hb.symm ⟨u.coeffL.trans (LinearEquiv.smulOfUnit a)⟩ hx ?_
    intro k hk
    rw [(eq_rev hk).trans (eq_rev h).symm]
    exact (congrArg (x.2 () * ·) hj).trans (mul_one _)

lemma chart_overlap {i j : Fin 2} (h : i ≠ j) (x y : Bar X A) :
    (chart X i).app x = (chart X j).app y ↔ x.1 = y.1 ∧ x.2 () * y.2 () = 1 := by
  rw [chart_eq_frame h.symm x _ (frame j y) (frame_self ..), frame_ne y h]
  rfl
