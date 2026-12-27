module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CordFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlongDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows

/-!
# Fiber cord interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

/-! ## Base change for fiber cords -/

section
open Mesh

variable {R S V : Type} [CommRing R] [CommRing S]

namespace Dia
variable {W : Type}
variable (D : Dia (QP R)) (i : R →+* S) (b : V → S →+* Qbar) (c : W → R →+* Qbar)
    (j : V → W) (h : ∀ v, (b v).comp i = c (j v))

lemma cordFiber_along :
    ((D.cord c).restrict (Mesh.along b c i j h)).Over (D.cordFiber i b)
      (fun v => (D.ptTransport (congrArg arch (h v))).ribbon) :=
  D.cord_along i b c j h

lemma cordFiber_bc :
    ((D.cordKit (preplace i b)).restrict (alongPre i b)).Same (D.cordFiberKit i b) :=
  D.cord_bc i b

end Dia

end

/-! ## Operations on fiber cords -/

section
open Mesh

variable {R S V : Type} [CommRing R] [CommRing S]

namespace Dia

variable {D E : Dia (QP R)} {n : ℤ}
variable (i : R →+* S) (b : V → S →+* Qbar)

lemma Hom.cordFiber_B (f : D.Hom E n) :
    (E.cordFiber i b).Hom (D.cordFiber i b)
      (fun v => ((f.pt (fiberArch i (b v))).B ℚ).overQ) :=
  (D.cordFiber_bc i b).total.comp
    (((f.cord_B _).restrict (alongPre i b)).comp (E.cordFiber_bc i b).total.symm)

lemma Hom.cordFiber_B_sliceMap (f : D.Hom E n) (j k) (h : j+n=k) :
    (E.cordFiberN i b j).Hom (D.cordFiberN i b k)
      (fun v => ((f.pt (fiberArch i (b v))).B ℚ).sliceMapQ j k h) :=
  (E.cordFiberKit i b).sliceMapQ (D.cordFiberKit i b) _ (f.cordFiber_B i b) ..

lemma Hom.cordFiber_B_slice (f : D ⟶ᵈ E) (j) :
    (E.cordFiberN i b j).Hom (D.cordFiberN i b j)
      (fun v => ((f.pt (fiberArch i (b v))).B ℚ).sliceQ j) :=
  f.cordFiber_B_sliceMap i b j j (add_zero _)

lemma cordFiber_ptCup (D E : Dia (QP R)) (i : R →+* S) (b : V → S →+* Qbar) :
    (D.cordFiber i b).Pair (E.cordFiber i b) ((D.tensor E).cordFiber i b)
      (fun v => (D.ptCup E (fiberArch i (b v)) ℚ).overQ) :=
  (((D.cord_ptCup E _).restrict (alongPre i b)).compl₁₂
    (D.cordFiber_bc i b).total.symm (E.cordFiber_bc i b).total.symm).compr₂
      ((D.tensor E).cordFiber_bc i b).total

lemma cordFiber_ptCup_slice (D E : Dia (QP R)) (i : R →+* S) (b : V → S →+* Qbar)
    (j k n) (h : j+k=n) :
    (D.cordFiberN i b j).Pair (E.cordFiberN i b k) ((D.tensor E).cordFiberN i b n)
      (fun v => (D.ptCup E (fiberArch i (b v)) ℚ).sliceProdQ j k n h) :=
  (D.cordFiberKit i b).sliceProdQ (E.cordFiberKit i b)
    ((D.tensor E).cordFiberKit i b) _ (D.cordFiber_ptCup E i b) ..

end Dia

end

/-! ## Total cords -/

section
open Common
open scoped Common.Analytic
open Mesh

variable {R S V : Type} [CommRing R] [CommRing S]

namespace Dia
variable (D : Dia (QP R)) (a : S →+* R) (ha : a.Smooth)
    (b : V → S →+* Qbar) (x : (Sch.spec a).pt (.id S))

/-- Cord on the total space: via restriction of scalars, the kit retyped
on total Betti spaces. -/
abbrev cordTotalKit :
    Cord.GKit (geo b) (fun v => (D.total (.spec a (arch (b v)))).B ℚ) :=
  (D.restrict a ha).cordKit b

abbrev cordTotal : Cord (geo b) := (D.cordTotalKit a ha b).all.cord

abbrev cordTotalN (n : ℤ) : Cord (geo b) := ((D.cordTotalKit a ha b).degree n).cord

lemma cord_toFiber :
    (D.cordTotal a ha b).Hom (D.cordFiber x.1 b)
      (fun v => (D.toFiber (.spec a (arch (b v))) ℚ
        ((Sch.spec a).map (arch (b v)) rfl x)).overQ) :=
  Hom.cord_B (D := D.bc x.1) (E := D.restrict a ha) (D.fiberRestrict a ha x) b

lemma cord_toFiber_slice (n) :
    (D.cordTotalN a ha b n).Hom (D.cordFiberN x.1 b n)
      (fun v => (D.toFiber (.spec a (arch (b v))) ℚ
        ((Sch.spec a).map (arch (b v)) rfl x)).sliceQ n) :=
  (D.cordTotalKit a ha b).sliceQ (D.cordFiberKit x.1 b) _ (D.cord_toFiber a ha b x) _

end Dia

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
