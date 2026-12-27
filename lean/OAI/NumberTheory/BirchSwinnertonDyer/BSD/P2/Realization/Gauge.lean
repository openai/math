module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR.SliceRed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.Reduction

/-!
# Slice gauges

Evaluate the integral raw matrices on cyclic coefficients,
over a fixed probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization
open Log Probe P3

variable (R : Realization) (U : R.sat.C)

abbrev gauge (m : ℕ) : Raw R.A ⥤ SliceR U :=
  R.eval.obj (CoeffMod.cyc m) ⋙ R.sat.over U

def gaugeUnit (m : ℕ) : (R.gauge U m).obj (Raw.unit R.A) ≅ (R.Wmod m).over U :=
  (R.sat.over U).mapIso (R.evalUnit _)

open SliceR

variable {m n k : ℕ} (h : m ∣ n)

def gaugeTrans : R.gauge U n ⟶ R.gauge U m :=
  Functor.whiskerRight (R.eval.map (CoeffMod.cast h)) _

theorem mod_gaugeTrans (X : Raw R.A) : Mod m ((R.gaugeTrans U h).app X) :=
  .over _ ((CoeffMod.isReduction_cast h).map (R.eval.flip.obj X))

instance (X : Raw R.A) : Epi ((R.gaugeTrans U h).app X) :=
  (R.mod_gaugeTrans U h X).epi

/-- Comparison of functorial reduction with gauge at reduced coefficients. -/
def gaugeMod : R.gauge U n ⋙ modulo U m ≅ R.gauge U m :=
  moduloIso _ (R.mod_gaugeTrans U h)

def gaugeBand (X : Raw R.A) :
    (modulo U m).obj ((R.gauge U n).obj X) ≅ (R.gauge U m).obj X :=
  (R.gaugeMod U h).app X

@[reassoc]
theorem gaugeMod_hom (X : Raw R.A) :
    quotient U m ((R.gauge U n).obj X) ≫ (R.gaugeBand U h X).hom =
      (R.gaugeTrans U h).app X :=
  moduloIso_hom _ (R.mod_gaugeTrans U h) X

@[reassoc]
theorem gaugeMod_inv (X : Raw R.A) :
    (R.gaugeTrans U h).app X ≫ (R.gaugeBand U h X).inv =
      quotient U m ((R.gauge U n).obj X) :=
  moduloIso_inv _ (R.mod_gaugeTrans U h) X

@[reassoc]
theorem gaugeTrans_trans (h' : k ∣ m) (X : Raw R.A) :
    (R.gaugeTrans U h).app X ≫ (R.gaugeTrans U h').app X =
      (R.gaugeTrans U (dvd_trans h' h)).app X := by
  exact ((R.sat.over U).map_comp _ _).symm.trans
    (congrArg _ (NatTrans.congr_app ((R.eval.map_comp _ _).symm.trans
      (congrArg _ (CoeffMod.cast_cast h h'))) X))

@[reassoc]
theorem gaugeTrans_unit :
    (R.gaugeTrans U h).app (Raw.unit R.A) ≫ (R.gaugeUnit U m).hom =
      (R.gaugeUnit U n).hom ≫ (R.sat.over U).map (R.trans h) :=
  ((R.sat.over U).map_comp _ _).symm.trans
    ((congrArg _ (R.evalUnit_natural (CoeffMod.cast h))).trans ((R.sat.over U).map_comp _ _))

/-! ## Reducing gauge arrows -/

variable {R U} {X Y Z : Raw R.A}

def gaugeDown (f : (R.gauge U n).obj X ⟶ (R.gauge U n).obj Y) :
    (R.gauge U m).obj X ⟶ (R.gauge U m).obj Y :=
  (R.gaugeBand U h X).inv ≫
    (modulo U m).map f ≫ (R.gaugeBand U h Y).hom

variable {h} (f : (R.gauge U n).obj X ⟶ (R.gauge U n).obj Y)

@[reassoc]
theorem gaugeTrans_gaugeDown :
    (R.gaugeTrans U h).app X ≫ gaugeDown h f =
      f ≫ (R.gaugeTrans U h).app Y := by
  unfold gaugeDown
  rw [gaugeMod_inv_assoc,quot_nat_assoc,gaugeMod_hom]

theorem gaugeDown_eq {g : (R.gauge U m).obj X ⟶ (R.gauge U m).obj Y} :
    gaugeDown h f = g ↔ (R.gaugeTrans U h).app X ≫ g = f ≫ (R.gaugeTrans U h).app Y := by
  rw [← gaugeTrans_gaugeDown,cancel_epi,eq_comm]

variable (h)

@[simp] theorem gaugeDown_map (g : X ⟶ Y) : gaugeDown h ((R.gauge U n).map g) = (R.gauge U m).map g :=
  (gaugeDown_eq _).mpr (NatTrans.naturality _ _).symm

@[simp] theorem gaugeDown_comp (g : (R.gauge U n).obj Y ⟶ (R.gauge U n).obj Z) :
    gaugeDown h (f ≫ g) = gaugeDown h f ≫ gaugeDown h g := by
  rw [gaugeDown_eq,gaugeTrans_gaugeDown_assoc,gaugeTrans_gaugeDown,Category.assoc]

@[simp] theorem gaugeDown_gaugeDown (h' : k ∣ m) :
    gaugeDown h' (gaugeDown h f) = gaugeDown (dvd_trans h' h) f := by
  symm
  rw [gaugeDown_eq, ← gaugeTrans_trans_assoc R U h h', gaugeTrans_gaugeDown,
    gaugeTrans_gaugeDown_assoc, gaugeTrans_trans]


variable (R U)

/-- Integral gauges are separated for reduction over any unbounded family. -/
theorem sep_gauge {I : Type} (n : I → ℕ) (hn : ∀ k, ∃ i, k < n i) (X : Raw R.A) :
    Sep n ((R.gauge U 0).obj X) := by
  apply Sep.over (fun i => (R.eval.map (CoeffMod.cast (dvd_zero (n i)))).app X)
  · intro i
    have := R.mod_gaugeTrans U (dvd_zero (n i)) X
    apply (R.sat.over U).map_injective
    rw [Functor.map_nsmul,Functor.map_zero]
    exact this.smul_zero
  · intro A f g h
    apply (R.evalFrame (CoeffMod.cyc 0) X).proj_ext
    intro j
    apply R.trans_joint n hn
    intro i
    simp only [Category.assoc]
    change f ≫ _ ≫ R.coeff.map (CoeffMod.cast (dvd_zero (n i))) =
      g ≫ _ ≫ R.coeff.map (CoeffMod.cast (dvd_zero (n i)))
    erw [← R.eval_map_proj, ← Category.assoc,h,Category.assoc]

theorem gaugeDown_joint {I : Type} (n : I → ℕ) (hn : ∀ k, ∃ i, k < n i)
    {f g : (R.gauge U 0).obj X ⟶ (R.gauge U 0).obj Y}
    (h : ∀ i, gaugeDown (dvd_zero (n i)) f = gaugeDown (dvd_zero (n i)) g) :
    f = g := by
  apply (R.sep_gauge U n hn Y).map
  intro i
  simpa [gaugeDown] using h i

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
