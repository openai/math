module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Models
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSSCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmoothTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
Bridge from smooth cochains to Betti, with coefficient compatibility.
Pages = cocycles representing Betti classes over Qbar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
namespace RdAux
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage

namespace Sm
open Sing
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

lemma restr (M : Type) [AddCommGroup M] : (SS.restrict M).pass.Iso :=
  fun _ => Theory.Hom.eval_qi _ _ (fun _ => SS.restrict_qi M _)

def bridge (M : Type) [AddCommGroup M] :
    (SmRawTh M).Pass ((Sing M).pre StageCat.space) :=
  ((SS.restrict M).pass.inv (restr M)).comp (SS.quotient M).pass


lemma bridge_conn (M : Type) [AddCommGroup M] :
    Theory.Connect _ _ (bridge M) := by
  have ge (X : StageCat) : ((SS M).obj X).GE 0 := Shape.co_GE ..
  exact ((Theory.Connect.direct (SS.restrict M) (fun _ => Co_GE ..) ge (restr M)).inv (restr M)).comp
    (.direct _ (fun _ => Shape.raw_GE ..) ge
      (fun _ => Theory.Hom.eval_qi _ _ (fun _ => SS.quotient_qi ..)))

lemma bridge_iff (S : Dia StageCat) (x y) :
    bridge M S x = y ↔ (SS.quotient M).pass S x = (SS.restrict M).pass S y := by
  rw [bridge, Theory.Pass.comp_apply, Theory.Pass.inv_eq_iff]

private lemma square (f : M →+ N) :
    (bridge M).Square (bridge N) (SmRawTh.coeff f).pass
      ((tCoeff f).pass.pre StageCat.space) := by
  rw [← Theory.Hom.pass_pre]
  apply Theory.Pass.Square.comp (r := (SS.coeff f).pass)
  · apply Theory.Pass.Square.inv
    rw [Theory.Pass.square_iff, ← Theory.Hom.pass_comp, ← Theory.Hom.pass_comp, SS.restrict_coeff]
  · rw [Theory.Pass.square_iff, ← Theory.Hom.pass_comp, ← Theory.Hom.pass_comp, SS.quotient_coeff]

lemma bridge_coeff (S : Dia StageCat) (f : M →+ N) (x) :
    bridge N S ((SmRawTh.coeff f).pass S x) =
      (S.map StageCat.space).coeff f (bridge M S x) :=
  (square f S x).symm

def anchor (X : StageCat) (m : M) : Leaf ((SmRawTh M).obj X) 0 :=
  ⟨_, Shape.deg_rCnst (smShape X.stage) m, Shape.cycle_rCnst _ _⟩

lemma bridge_anchor (X : StageCat) (m : M) :
    bridge M (.of X) (anchor X m).cl = bCnst X M m := by
  apply (bridge_iff ..).mpr
  change (smQ X.stage M).H (anchor X m).cl = (toSm X.stage M).H (bCnst X M m)
  erw [← cl_cnst, Leaf.cl, DG.Hom.H_cl, DG.Hom.H_cl]
  exact DG.cl_congr (Shape.cPull_cCnst (sm_cforget X.stage) m).symm

end Sm

open Sm

/-- Pages on a diagram D over Qbar hold cocycles in smooth cochains. -/
abbrev Page (D : Dia (QP Ω)) (j : Ω →+* ℂ) (M : Type) [AddCommGroup M] (n : ℤ) :=
  Leaf (D.eval (co j M)) n

abbrev passage (j : Ω →+* ℂ) (M : Type) [AddCommGroup M] :
    (co j M).Pass ((Sing M).pre (QP.ptFunctor j)) :=
  (bridge M).pre (lens j)

lemma passage_conn (j : Ω →+* ℂ) (M : Type) [AddCommGroup M] :
    Theory.Connect _ _ (passage j M) :=
  (bridge_conn M).pre (lens j)

variable {D : Dia (QP Ω)} {j : Ω →+* ℂ} {M : Type} [AddCommGroup M] {n : ℤ}

def value (x : Page D j M n) : (D.pt j).B M := passage j M D x.cl

lemma value_deg (x : Page D j M n) : ((D.pt j).B M).Deg n (value x) :=
  (passage j M D).deg₀ x.cl_deg

lemma value_surj {a : (D.pt j).B M} (d : ((D.pt j).B M).Deg n a) :
    ∃ x : Page D j M n, value x = a := by
  obtain ⟨b,db,e⟩ := (passage j M D).lift_deg₀ d (((passage_conn j M).iso D).surjective a)
  obtain ⟨x,rfl⟩ := Leaf.cl_surj b db
  exact ⟨x,e⟩

/-- Choose a page representing each value. -/
def pick (D : Dia (QP Ω)) (j : Ω →+* ℂ) (v : ((D.pt j).B M).slice n) :
    Page D j M n :=
  (value_surj v.property).choose

lemma value_pick (v : ((D.pt j).B M).slice n) : value (pick D j v) = v :=
  (value_surj v.property).choose_spec

end RdAux

open RdAux RdAux.Sm
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage

namespace Layout

variable {D : Dia (QP Ω)} (L : Layout D) {j : Ω →+* ℂ}
  {M : Type} [AddCommGroup M] {n : ℤ}

def total (x : Page D j M n) : (models.T j M).Total L.test :=
  L.see (positive j M) x.val

lemma total_cocycle (x : Page D j M n) :
    (models.T j M).Cocycle L.test n (L.total x) :=
  L.see_leaf (positive j M) x

lemma total_surj {x} (h : (models.T j M).Cocycle L.test n x) :
    ∃ y : Page D j M n, L.total y = x :=
  L.see_leaf_surj (positive j M) h

lemma value_eq (x y : Page D j M n) :
    (models.T j M).Boundary L.test n (L.total x - L.total y) ↔ value x = value y :=
  (L.see_same (positive j M) x y).trans (((passage_conn j M).iso D).injective.eq_iff.symm)

def rep (j : Ω →+* ℂ) (n : ℤ) (v : ((D.pt j).B M).slice n) :
    (models.T j M).Total L.test := L.total (pick D j v)

lemma rep_cocycle (v) : (models.T j M).Cocycle L.test n (L.rep j n v) := L.total_cocycle _

lemma rep_boundary (x : Page D j M n) (v) :
    (models.T j M).Boundary L.test n (L.total x - L.rep j n v) ↔ value x = v :=
  (L.value_eq x (pick D j v)).trans (by rw [value_pick])

lemma rep_add (v w : ((D.pt j).B M).slice n) :
    (models.T j M).Boundary L.test n (L.rep j n (v+w) - (L.rep j n v + L.rep j n w)) := by
  let z := (pick D j v).plus (pick D j w)
  rw [show L.rep j n v + L.rep j n w = L.total z from (map_add (L.see (positive j M)) ..).symm]
  have ez : value z = value (pick D j v) + value (pick D j w) := by
    unfold value
    rw [Leaf.cl_plus, map_add]
  rw [rep, value_eq, ez, value_pick, value_pick, value_pick]; rfl

lemma rep_inj (v) (h : (models.T j M).Boundary L.test n (L.rep j n v)) : v = 0 := by
  apply Subtype.ext
  rw [← value_pick]
  have e := (L.see_boundary (positive j M) (pick D j v).deg).mp h
  have e' : (pick D j v).cl = 0 := (DG.cl_eq_zero _).mpr e
  unfold value
  rw [e', map_zero]
  rfl

lemma rep_surj (x) (h : (models.T j M).Cocycle L.test n x) :
    ∃ v, (models.T j M).Boundary L.test n (x - L.rep j n v) := by
  obtain ⟨z,rfl⟩ := L.see_leaf_surj (positive j M) h
  exact ⟨⟨_,value_deg z⟩, (L.rep_boundary z _).mpr rfl⟩

end Layout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
