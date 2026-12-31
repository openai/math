module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OrdinaryModel.Valid.OrdinaryEmit
import OAI.NumberTheory.Langlands.Digit.OrdinaryModel

/-! # The ordinary digit model is PP-exact -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Digit Meters EN

variable {o : OrdFrame} {p : Nat.Primes} {G : Geo o.kit} [EmCore G]
  [∀ D, BTMetric (Em G D)] [Digit.API]
  {M : OrdinaryModel o p G} {w : ℝ}

private theorem lattice (m : M.Valid w) (D : o.replica)
    [∀ i, PPower p (D.seq i)] : ShowsLattice M D where
  predicate hu := ⟨(m.emulates D).em hu,rfl⟩
  bounds hu := (m.emulates D).caps hu
  compare hu hv := (m.emulates D).emit hu hv
  join {U V} hu hv z := by
    let R := m.emulates D
    change z ≤ R.em (Scale.Valid.sup hu hv) ↔ z ≤ R.em hu ∧ z ≤ R.em hv
    rw [R.em_sup hu hv, le_inf_iff]
  meet {U V} hu hv z := by
    let R := m.emulates D
    change R.em (Scale.Valid.inf hu hv) ≤ z ↔ R.em hu ≤ z ∧ R.em hv ≤ z
    rw [R.em_inf hu hv, sup_le_iff]
  rounded hu t := by
    rw [← (m.emulates D).delta _ hu]
    exact ((m.emulates D).eq_iff (Scale.Valid.rounded hu _) (Scale.Valid.delta hu _)).mpr
      (Scale.rank_rounded hu _)

open ALab Lab Function Filter

-- Other orientation than Flag.split.
private def splitL {K : LabelKit} (A Q : ALab K) : Flag A (A.prod Q) Q where
  i := Hom.pair (Hom.id _) 0
  p := Hom.snd _ _
  σ := Map.pair (Map.const Q.lab A.lab 0) (Map.id _)
  injective := fun _ _ h => congrArg Prod.fst h
  exact' := fun x => ⟨fun h => ⟨x.1,Prod.ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩
  sec _ := rfl

private theorem grades (m : M.Valid w) (D E : o.replica)
    [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] :
    ShowsGrades M D E := by
  let F := splitL D.obj E.obj
  let R := m.emulates (D.prod E)
  have h {U} (hu : (o.digit p (D.prod E)).valid U) :
      ((R.em hu).ker F).state = M.read D (fun n => left (U n)) ∧
      ((R.em hu).quot F).state = M.read E (fun n => right (U n)) :=
    m.grades (D := D.prod E) (A := D) (Q := E)
      (a := fun _ => AddMonoidHom.inl ..) (b := fun _ => AddMonoidHom.snd ..)
      F (fun _ => Prod.ext rfl E.cls_zero.symm) (fun _ => rfl)
      (.of_forall fun _ => inl_injective)
      (.of_forall fun _ => exact_inl_snd)
      (.of_forall fun _ => snd_surjective) hu
  constructor
  · intro U hu z
    rw [← (h hu).1]
    exact (R.em hu).emit_ker_iff F (.id _) z.state
  · intro U hu z
    rw [← (h hu).2]
    exact (R.em hu).emit_quot_iff F (.id _) z.state

theorem showsPP (m : M.Valid w) : ShowsPP M where
  lattice D _ := lattice m D
  grades D E _ _ := grades m D E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
