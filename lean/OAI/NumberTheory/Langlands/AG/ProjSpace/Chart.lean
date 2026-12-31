module

public import OAI.NumberTheory.Langlands.AG.ProjSpace.Point
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-! # Affine charts -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {ι : Type} {A B : CommAlgCat.{0} k}

namespace ProjSpace
open QC

/-- Source of an affine chart. -/
abbrev Chart (X : Space k) (i : ι) := AffSpace X {j // j ≠ i}

namespace Chart

/-- Projective coordinates in a chart. -/
def coord (X : Space k) (i j : ι) : (unit (Chart X i)).Sec := by
  classical
  exact if h : j = i then ⟨fun {A} _ => (1 : A), fun φ _ => φ.hom.map_one⟩
    else AffSpace.coord X ⟨j, h⟩

variable {i : ι}

@[simp] lemma eval_coord_self (x : Chart X i A) :
    (coord X i i).eval x = (1 : A) := by
  rw [coord, dite_eq_left rfl]

lemma coord_ne {j : ι} (h : j ≠ i) :
    coord X i j = AffSpace.coord X ⟨j, h⟩ := by
  rw [coord, dite_eq_right h]

lemma span_coord (x : Chart X i A) :
    Submodule.span A (Set.range fun j => (coord X i j).eval x) = ⊤ := by
  change (Submodule.span A _ : Submodule A A) = ⊤
  exact (Ideal.eq_top_iff_one _).mpr (Submodule.subset_span ⟨i, eval_coord_self x⟩)

end Chart

/-- Affine chart. -/
def chart (X : Space k) (i : ι) : Chart X i ⟶ ProjSpace X ι :=
  lift (AffSpace.π _ _) ⟨unit _, fun A _ => HasRank.self A⟩
    (Chart.coord X i) (fun _ => Chart.span_coord)

@[reassoc (attr := simp)] lemma chart_π (X : Space k) (i : ι) :
    chart X i ≫ π X ι = AffSpace.π _ _ := rfl

def chartIso (X : Space k) (i : ι) :
    (QC.pull (chart X i)).obj (O1 X ι).sheaf ≅ unit _ :=
  liftIso _ _ _ _

lemma chartIso_hom_coord (X : Space k) (i j : ι) :
    Sec.map (chartIso X i).hom ((coord X j).pull (chart X i)) = Chart.coord X i j :=
  liftIso_hom_coord (AffSpace.π _ _) ⟨unit _, fun A _ => HasRank.self A⟩
    (Chart.coord X i) (fun _ => Chart.span_coord) _

namespace Chart

variable {i : ι}

def frame (x : Chart X i A) :
    (O1 X ι).Frame ((chart X i).app x) where
  coeffL :=
    { (chartIso X i).hom.appL x with
      invFun := (chartIso X i).inv.app x
      left_inv := QC.inv_hom_app (chartIso X i) x
      right_inv := QC.hom_inv_app (chartIso X i) x }

lemma coeff_frame (x : Chart X i A) (j : ι) :
    (frame x).coeff ((ProjSpace.coord X j).eval ((chart X i).app x)) =
      (coord X i j).eval x :=
  congrArg (fun s => Sec.eval s x) (chartIso_hom_coord X i j)

lemma coeff_frame_self (x : Chart X i A) :
    (frame x).coeff ((ProjSpace.coord X i).eval ((chart X i).app x)) = 1 :=
  (coeff_frame ..).trans (eval_coord_self x)

lemma coeff_frame_ne (x : Chart X i A) {j : ι} (h : j ≠ i) :
    (frame x).coeff ((ProjSpace.coord X j).eval ((chart X i).app x)) = x.2 ⟨j, h⟩ := by
  rw [coeff_frame, coord_ne h]
  rfl

end Chart

variable {i : ι}

lemma coord_eq_smul (x : Chart X i A) {j : ι} (h : j ≠ i) :
    (coord X j).eval ((chart X i).app x) =
      x.2 ⟨j, h⟩ • (coord X i).eval ((chart X i).app x) := by
  apply (Chart.frame x).coeff_injective
  rw [Line.Frame.coeff_smul, Chart.coeff_frame_ne x h, Chart.coeff_frame_self, mul_one]

instance chart_mono : Mono (chart X i) := by
  rw [Space.mono_iff_injective]
  intro A x y e
  refine Prod.ext (congrArg (fun z => Grass.Point.base z) e) (funext ?_)
  rintro ⟨j, h⟩
  have he := coord_eq_smul x h
  rw [e] at he
  rw [← Chart.coeff_frame_ne y h, he, Line.Frame.coeff_smul, Chart.coeff_frame_self, mul_one]

lemma chart_app_of_frame {x : ProjSpace X ι A} (u : (O1 X ι).Frame x)
    (h : u.coeff ((coord X i).eval x) = 1) :
    (chart X i).app (x.base, fun j => u.coeff ((coord X j.1).eval x)) = x := by
  refine point_ext_frame rfl (Chart.frame _) u (fun j => ?_)
  by_cases hj : j = i
  · erw [hj, h, Chart.coeff_frame_self]
  · exact Chart.coeff_frame_ne _ hj

end ProjSpace
end OAI.NumberTheory.Langlands.AG
