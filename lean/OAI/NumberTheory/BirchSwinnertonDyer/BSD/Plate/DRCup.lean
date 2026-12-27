module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalAssoc

/-!
# Algebraic de Rham cup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {D E K : Dia (QP R)} {k l : ℤ}
variable {C C' : Dia (SNC R)} {X Y Z : QP R} {P Q : SNC R}

namespace Dia

section
variable (D E)

/-- External algebraic de Rham cup. -/
@[instance_reducible] def dCup : D.dR.Pair E.dR (D.tensor E).dR :=
  (Alg.cup R).ev D E

lemma dCup_bilinear : (D.dCup E).Bilinear R :=
  (Alg.cup_bilinear R).ev D E

@[simp] lemma dCup_smul_left (r : R) (x y) :
    D.dCup E (r • x) y = r • D.dCup E x y :=
  (D.dCup_bilinear E).smul_left ..

@[simp] lemma dCup_smul_right (r : R) (x y) :
    D.dCup E x (r • y) = r • D.dCup E x y :=
  (D.dCup_bilinear E).smul_right ..

lemma extDR_dCup (a : R →+* S) (x y) :
    (D.tensor E).extDR a (D.dCup E x y) =
      (D.bc a).dCup (E.bc a) (D.extDR a x) (E.extDR a y) :=
  (Alg.cup_bc a).ev D E x y

variable (K)

lemma dCup_assoc (x y z) :
    (D.tensor E).dCup K (D.dCup E x y) z =
      (associator D E K).hom.dR (D.dCup (E.tensor K) x (E.dCup K y z)) :=
  (show (Alg.cup R).Assoc (Alg.cup R) (Alg.cup R) (Alg.cup R)
      from Alg.cup_assoc R).ev D E K x y z

lemma dCup_dOne (Y : QP R) (x) :
    D.dCup (of Y) x Y.dOne = (D.pr₁ Y).dR x :=
  (Alg.cup R).ev_unit_right D Y (Alg.one Y) (Alg.cycle_one Y)
    (by intros; rw [Alg.pull_one, Alg.cup_one]) x

lemma dOne_dCup (X : QP R) (y) :
    (of X).dCup E X.dOne y = (pr₂ X E).dR y :=
  (Alg.cup R).ev_unit_left X E (Alg.one X) (Alg.deg_one X) (Alg.cycle_one X)
    (by intros; rw [Alg.pull_one, Alg.one_cup]) y

end

variable {D' E' : Dia (QP R)}

lemma tensorDeg_dCup (f : D.Hom D' k) (g : E.Hom E' l) (x y) :
    (f.tensorDeg g).dR (D'.dCup E' x y) =
      D.dCup E (f.dR (D'.dR.par l x)) (g.dR y) :=
  (Alg.cup R).ev_tensorDeg f g x y

lemma tensor_dCup (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (x y) :
    (f.tensor g).dR (D'.dCup E' x y) = D.dCup E (f.dR x) (g.dR y) :=
  (Alg.cup R).ev_tensor f g x y

lemma tensorLeft_dCup (D : Dia (QP R)) (g : E.Hom E' l) (x y) :
    (g.tensorLeft D).dR (D.dCup E' x y) =
      D.dCup E (D.dR.par l x) (g.dR y) :=
  (Alg.cup R).ev_tensorLeft D g x y

lemma tensorRight_dCup (f : D.Hom D' k) (E : Dia (QP R)) (x y) :
    (f.tensorRight E).dR (D'.dCup E x y) =
      D.dCup E (f.dR x) y :=
  (Alg.cup R).ev_tensorRight f E x y

lemma dCup_cl (x y) (hx : (D.eval (Alg R)).Cycle x) (hy : (E.eval (Alg R)).Cycle y) :
    D.dCup E ((D.eval (Alg R)).cl x hx) ((E.eval (Alg R)).cl y hy) =
      ((D.tensor E).eval (Alg R)).cl ((Alg.cup R).eval D E x y)
        (((Alg.cup R).eval D E).cycle hx hy) :=
  DG.Pair.H_cl ..

variable (C C')

/-- External cup on logarithmic de Rham cohomology. -/
@[instance_reducible] def logCup : C.logDR.Pair C'.logDR (C.tensor C').logDR :=
  (AlgLog.cup R).ev C C'

lemma logCup_bilinear : (C.logCup C').Bilinear R :=
  (AlgLog.cup_bilinear R).ev C C'

lemma fromLog_logCup (x y) :
    (C.tensor C').fromLog (C.logCup C' x y) =
      C.inside.dCup C'.inside (C.fromLog x) (C'.fromLog y) :=
  (AlgLog.cup_restrict R).ev C C' x y

end Dia

namespace QP

section
variable (X)

/-- Internal algebraic de Rham cup product. -/
@[instance_reducible] def dCup : X.dR.Pair X.dR X.dR :=
  ((Alg.cup R).app X).H

lemma dCup_bilinear : X.dCup.Bilinear R :=
  (Alg.cup_bilinear R X).H

@[simp] lemma dCup_smul_left (r : R) (x y) :
    X.dCup (r • x) y = r • X.dCup x y :=
  X.dCup_bilinear.smul_left ..

@[simp] lemma dCup_smul_right (r : R) (x y) :
    X.dCup x (r • y) = r • X.dCup x y :=
  X.dCup_bilinear.smul_right ..

lemma dCup_cl (x y) (hx : ((Alg R).obj X).Cycle x) (hy : ((Alg R).obj X).Cycle y) :
    X.dCup (((Alg R).obj X).cl x hx) (((Alg R).obj X).cl y hy) =
      ((Alg R).obj X).cl ((Alg.cup R).app X x y) (((Alg.cup R).app X).cycle hx hy) :=
  DG.Pair.H_cl ..

lemma dCup_assoc (x y z) : X.dCup (X.dCup x y) z = X.dCup x (X.dCup y z) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  induction z using DG.H_induction
  simp only [dCup_cl]
  exact DG.cl_congr (Alg.cup_assoc ..)

@[simp] lemma dCup_dOne (x) : X.dCup x X.dOne = x := by
  induction x using DG.H_induction
  rw [dOne, dCup_cl]
  exact DG.cl_congr (Alg.cup_one ..)

@[simp] lemma dOne_dCup (x) : X.dCup X.dOne x = x := by
  induction x using DG.H_induction
  rw [dOne, dCup_cl]
  exact DG.cl_congr (Alg.one_cup ..)

lemma extDR_dCup (a : R →+* S) (x y) :
    X.extDR a (X.dCup x y) = (X.bc a).dCup (X.extDR a x) (X.extDR a y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp only [dCup_cl, extDR_cl]
  exact DG.cl_congr (Alg.cup_bc a X _ _)

end

lemma Hom.dR_dCup (f : X ⟶ Y) (x y) :
    f.dR (Y.dCup x y) = X.dCup (f.dR x) (f.dR y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp only [dCup_cl, Hom.dR_cl]
  exact DG.cl_congr ((Alg.cup R).natural f _ _)

end QP

namespace Dia

lemma diag_dCup (X : QP R) (x y) :
    (ofHom (ProdCat.diag X) ≫ᵈ (ofProd X X).inv).dR
      ((of X).dCup (of X) x y) = X.dCup x y :=
  (Alg.cup R).ev_diag X x y

lemma dCup_of (X Y : QP R) (x y) :
    (of X).dCup (of Y) x y =
      (ofProd X Y).hom.dR ((X.prod Y).dCup ((X.prodFst Y).dR x) ((X.prodSnd Y).dR y)) := by
  have h : ((Alg.cup R).outer X Y).H =
      (X.prod Y).dCup.comp (X.prodFst Y).dR (X.prodSnd Y).dR :=
    DG.Pair.H_comp ..
  have s := (Alg.cup R).ev_of X Y x y
  rw [h] at s
  exact s

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
