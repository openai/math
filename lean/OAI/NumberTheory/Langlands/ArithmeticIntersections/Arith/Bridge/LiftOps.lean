module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
public import OAI.NumberTheory.Langlands.RelA.RelSign
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! # Lifting linear combinations -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable [LiftRules p]
variable {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}
variable (a : Bridge p A X) (b : Bridge p B Y)

theorem Arrives.lifts {a : Bridge p A X} {b : Bridge p B Y}
    {f g} (h : a.Arrives b f g) :
    a.Lifts b (fun i => ((A i).map (B i) (f i)).asRel) g := by
  rw [← h.eq]
  exact a.lifts_mor b f

open Langlands.bip

theorem lifts_zero : a.Lifts b (fun _ => 0) 0 := by
  refine (a.arrives_zero b).lifts.congr (Filter.Eventually.of_forall fun i => ?_)
  exact congrArg Mor.asRel ((A i).map_zero (B i))

theorem lifts_neg_aid :
    a.Lifts a (fun _ => (-aid _).asRel) (-aid _) := by
  refine a.arrives_aid.neg.lifts.congr (Filter.Eventually.of_forall fun i => ?_)
  apply congrArg Mor.asRel
  change (A i).map _ (-aid _) = _
  rw [Bundle.map_neg, Bundle.map_aid]

theorem lifts_diag :
    a.Lifts (a.bip a) (fun _ => (lift (aid _) (aid _)).asRel) (lift (aid _) (aid _)) := by
  refine (a.arrives_aid.lift a.arrives_aid).lifts.congr (Filter.Eventually.of_forall fun i => ?_)
  apply congrArg Mor.asRel
  change (A i).map ((A i).bip (A i)) (lift (aid _) (aid _)) = _
  rw [Bundle.map_lift, Bundle.map_aid]

theorem lifts_codiag :
    (a.bip a).Lifts a (fun _ => (desc (aid _) (aid _)).asRel) (desc (aid _) (aid _)) := by
  refine (a.arrives_aid.desc a.arrives_aid).lifts.congr (Filter.Eventually.of_forall fun i => ?_)
  apply congrArg Mor.asRel
  change ((A i).bip (A i)).map _ (desc (aid _) (aid _)) = _
  rw [Bundle.map_desc, Bundle.map_aid]

variable {a b}

namespace Lifts

theorem neg {r f} (h : a.Lifts b r f) :
    a.Lifts b (fun i => -r i) (-f) := by
  simpa only [RelA.neg_def, Mor.seq_neg, Mor.seq_aid] using h.seq b.lifts_neg_aid

theorem add {r s f g} (h : a.Lifts b r f) (k : a.Lifts b s g) :
    a.Lifts b (fun i => r i + s i) (f + g) := by
  have e : map f g ≫ₐ desc (aid _) (aid _) = desc f g := ext_out (by simp) (by simp)
  have eq : lift (aid _) (aid _) ≫ₐ map f g ≫ₐ desc (aid _) (aid _) = f + g := by
    rw [e, lift_desc, Mor.aid_seq, Mor.aid_seq]
  rw [← eq]
  exact a.lifts_diag.seq ((h.prod k).seq b.lifts_codiag)

theorem sub {r s f g} (h : a.Lifts b r f) (k : a.Lifts b s g) :
    a.Lifts b (fun i => r i - s i) (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {J : Type*}
    {r : J → ∀ i, RelA (A i).gen (B i).gen} {f : J → Mor X.obj Y.obj}
    (s : Finset J) (h : ∀ j ∈ s, a.Lifts b (r j) (f j)) :
    a.Lifts b (fun i => ∑ j ∈ s, r j i) (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using a.lifts_zero b
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end Lifts

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
