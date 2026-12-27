module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BaseBQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.CordFiberOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows

/-! # Base evaluation on cords -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory


open Common Mesh Cord
open scoped Common.Analytic TensorProduct

variable {k R V : Type} [CommRing k] [CommRing R]

/-- $H^1(X)(m)$ as a cord. -/
abbrev QP.vOne (X : QP k) (b : V → k →+* Qbar) (m : ℤ) : Cord (geo b) :=
  (X.cordN b 1).twist m

/-- $H^1(X)(m)$ on underlying BQ model (through singleton diagram). -/
abbrev QP.vOneBQ (X : QP ℚ) (m : ℤ) : Cord meshQ :=
  ((Dia.of X).cordNQ 1).twist m

namespace Dia

variable (D : Dia (QP R)) (a : k →+* R) (ha : a.Smooth)
variable (b : V → k →+* Qbar) (e : k →+* ℂ)

/-- Compatibility of base cup with cords on total cohomology. -/
theorem cord_baseCup :
    ((QP.spec a ha).cord b).Pair (D.cordTotal a ha b) (D.cordTotal a ha b)
      (fun v => (D.baseCup (.spec a (arch (b v)))).overQ) :=
  (((of _).cord_ptCup _ _).compr₂ ((D.restrictLand a ha).graph.cord_B b)).congr_apply
    fun _ x y => (D.restrict_baseCup a ha _ x y).symm

/-- Compatibility on graded pieces. -/
theorem cord_baseCup_slice (h i j : ℤ) (p : h+i=j) :
    ((QP.spec a ha).cordN b h).Pair (D.cordTotalN a ha b i) (D.cordTotalN a ha b j)
      (fun v => (D.baseCup (.spec a (arch (b v)))).sliceProdQ h i j p) :=
  ((QP.spec a ha).cordKit b).sliceProdQ _ _ _ (D.cord_baseCup a ha b) h i j p


section

variable (a : ℚ →+* R) (ha : a.Smooth)
local notation "T" => Dia.restrict D a ha
local notation "X" => QP.spec a ha

theorem cord_bqBaseCup :
    (of X).cordQ.PairQ (T).cordQ (T).cordQ (D.bqBaseCup a ha).overQ :=
  D.cord_baseCup a ha _

theorem cord_bqBaseCup_slice (t i j : ℤ) (p : t+i=j) :
    ((of X).cordNQ t).PairQ ((T).cordNQ i) ((T).cordNQ j)
      ((D.bqBaseCup a ha).sliceProdQ t i j p) :=
  ((of X).cordKit placeQ).sliceProdQ ((T).cordKit _) ((T).cordKit _) _
    (D.cord_bqBaseCup a ha) t i j p

end
end Dia


abbrev QP.hOne (X : QP k) (e : k →+* ℂ) :=
  (Sing.Betti (X.pt e) ℚ).slice 1

namespace QP.Hom

variable {X Y Z : QP k} (f : X ⟶ Y) (e : k →+* ℂ)

abbrev pullHOne : hOne Y e →ₗ[ℚ] hOne X e :=
  (Sing.bPull (f.pt e).hom.continuous ℚ).sliceQ 1

theorem cord_pullHOne (b : V → k →+* Qbar) (m : ℤ) :
    (Y.vOne b m).Hom (X.vOne b m) (fun v => f.pullHOne (arch (b v))) :=
  (f.cord_bPull_slice b 1).twist m

theorem pullHOne_comp (f : X ⟶ Y) (g : Y ⟶ Z) (e : k →+* ℂ) :
    (f ≫ g).pullHOne e = f.pullHOne e ∘ₗ g.pullHOne e := by
  have h := congrArg (fun l => DG.Hom.sliceQ l 1)
    (Sing.bPull_comp (g.pt e).hom.continuous (f.pt e).hom.continuous ℚ)
  exact h

theorem pullHOne_id (X : QP k) (e : k →+* ℂ) :
    pullHOne (𝟙 X) e = .id :=
  congrArg (fun l => DG.Hom.sliceQ l 1) (Sing.bPull_id (X.pt e) ℚ)

section
variable {X Y : QP ℚ} (f : X ⟶ Y)

/-- Pull on H¹, at archQ. -/
abbrev pullOne := f.pullHOne archQ

/-- Graph morphism of pull on H¹, with twist. -/
theorem pullOne_hom (m : ℤ) :
    (Y.cordOne.twist m).HomQ (X.cordOne.twist m) f.pullOne :=
  f.cord_pullHOne _ m


/-- Same pull, in BQ style presentation. -/
abbrev pullOneBQ := f.BQ.sliceQ 1

theorem pullOneBQ_hom (m : ℤ) :
    (Y.vOneBQ m).HomQ (X.vOneBQ m) f.pullOneBQ :=
  ((Dia.ofHom f).cord_B_slice _ 1).twist m

end
end QP.Hom


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
