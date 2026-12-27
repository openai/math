module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Terms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Impl.Desk

/-!
# Two-axis lengths on measurable phase sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open P2 Absolute SharedCat _root_.CategoryTheory CategoryTheory Set Filter MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} [Fintype I] [LinearOrder I] {p : Primes}
variable {C : Type*} [Category* C] [Abelian C]

open Limits
variable [LengthInf C] [SubobjectComplete C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (T I p) C} {c : ℝ} {P : Box I p} {D : T I p}
variable {x y : I} {U V : Set (Phase p)} {E Q : Cut Seam} {F : Level}

theorem single_upper (eco : Eco X c) (f : Focus P x y U V) (ck : E.val.Compact) :
    edefect ⊤ ((book X).ideal P D (seamCut x y E)) ≤
      factor c P x y * one U V E (P.d y) := by
  exact Impl.single_upper eco f ck

theorem single (eco : Eco X c) (f : Focus P x y U V)
    (ck : E.val.Compact) (lvl : E.val.AtLevel F)
    (a : Cut Pole) (pin : a.val.IsPin) (al : a.val.AtLevel F)
    (dom : (P.d y).val ≤ RefinedPole.duration p a.val)
    (src : Paid (P.d x) U F (Rx.ofSeam E.val.transpose) (Rx.ofX a.val)) :
    edefect ⊤ ((book X).ideal P D (seamCut x y E)) =
      factor c P x y * one U V E (P.d y) := by
  exact Impl.single eco f ck lvl a pin al dom src

theorem double (eco : Eco X c) (f : Focus P x y U V)
    (h : Dyad F E Q)
    (src : Paid (P.d x) U F (Rx.ofSeam E.val.transpose) (Rx.ofSeam Q.val.transpose))
    (tgt : Paid (P.d y) V F (Rx.ofSeam E.val) (Rx.ofSeam Q.val)) :
    edefect ⊤ ((book X).ideal P D (seamCut x y E) ⊔ (book X).ideal P D (seamCut x y Q)) =
      factor c P x y * two U V F E Q := by
  exact Impl.double eco f h src tgt

theorem ideal_le (eco : Eco X c) (f : Focus P x y U V)
    (ck' : Q.val.Compact)
    (le : ∀ ψ ∈ V, ∀ z : TimeAxis, z • ψ ∈ U → Q.val z ≤ E.val z) :
    (book X).ideal P D (seamCut x y E) ≤ (book X).ideal P D (seamCut x y Q) := by
  exact Impl.ideal_left eco f ck' le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
