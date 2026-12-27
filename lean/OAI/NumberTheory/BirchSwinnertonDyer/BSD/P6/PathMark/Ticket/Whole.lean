module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Choir

/-!
# Surjectivity and depth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

theorem Ticket.upgrade (E : EC ℚ) (m : ℕ) (hm : 2 ≤ m) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (hu : U.Honest) {d : ℕ} (T : Ticket U p d) :
    ∃ S : Ticket U p (2*m-1), Function.Surjective S.t :=
  Whole.tighten E m hm h hu T (Whole.sings_high E hm)

theorem Ticket.shortest (E : EC ℚ) (m : ℕ) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (hu : U.Honest) {d : ℕ} (T : Ticket U p d) (onto : Function.Surjective T.t) :
    m ≤ d := Whole.shortest E m h hu T onto

theorem Ticket.split_case (E : EC ℚ) (m : ℕ) (hm : 2 ≤ m) {U : Cord meshQ} {i p s}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (hs : (Cord.unit meshQ).HomQ U s) (sec : ∀ v, p (s v) = v) :
    ∃ S : Ticket U p m, Function.Surjective S.t :=
  Whole.present_split h hs sec (Whole.sings_high E hm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
