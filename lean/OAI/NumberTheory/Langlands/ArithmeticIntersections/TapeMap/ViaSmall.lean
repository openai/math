module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Reflection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CrossLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber

/-!
# Descent via small subsystem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
variable {L} {u : Tape Q L}

/-- A suitable small intermediate hull. -/
structure ViaSmall (m : Map R S) (P : PrimePlaces R) (l' : u.Label G) (Z : Set S.C)
    (Λ : Cardinal.{0}) where
  T : Arith
  J : PrimePlaces T
  [full : T.Full]
  [amb : T.Ambient]
  trimmed : T.Trimmed
  size : T.SizeLE Λ
  left : Map R T
  right : Map T S
  hl : left.Matches P J Set.univ
  hr : right.Matches J Q Set.univ
  iso (X : R.C) : IsoA (right.c (left.c X)) (m.c X)
  sub : Z ⊆ Set.range right.c.obj
  data : LiftData right u l'
  rat : ∀ A B i X, Bundle.Rational B (right.subCmp A B i X) → A.Rational X

attribute [instance] ViaSmall.full ViaSmall.amb

variable [SlotInput] [Ambient R] [Ambient S] (E : EvalAssumption)
include E

theorem descends_via {m : Map R S} {Λ} (ec : R.EC Λ)
    (hm : m.Matches P Q Set.univ)
    (acc : ∀ {L} {t : Tape Q L}, t.Valid → Accessible t)
    (hull : ∀ {L} {u : Tape Q L}
      {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
      [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G]
      (l' : u.Label G) (Z : Set S.C), Z.Countable →
        Nonempty (ViaSmall m P l' Z Λ)) :
    Descends m P Q := by
  intro L u G _ _ _ _ _ _ _ _ l' d' hu hd xs hx
  obtain ⟨Z,hz,supp⟩ := exists_support hd.motion
  obtain ⟨W⟩ := hull l' Z hz
  obtain ⟨t,l,x,c⟩ := W.data.exists_change (W.hr.mono (Set.subset_univ _))
    hd.tape (acc hd.tape)
  have supp' : Supports (Set.range W.right.c.obj) d' :=
    fun p hp e e' k => supp p hp e e' (fun _ h => k _ (W.sub h))
  obtain ⟨d,h,ret,eq⟩ := x.reflect E W.hr
    (fun B y X => W.rat _ _ _ X) c hd supp'
  let := phaseProof E
  obtain ⟨t₀,l₀,d₀,fu,ph,rt,k⟩ :=
    descends_small E ec W.trimmed W.size W.hl (x.full_iff.mp hu) h xs hx
  refine ⟨t₀,l₀,d₀,fu,ph,rt.trans ret,?_⟩
  intro p hp e
  obtain ⟨e₀,ed,el⟩ := k p (ret.symm ▸ hp) (W.right.eval _ _ e)
  refine ⟨e₀, ?_, ?_⟩
  · rw [eq p hp]
    exact ed
  · intro X hX
    rw [el X hX]
    by_cases hx : (P.place p).IsLocal X
    · have ha := W.hl.eq (Set.mem_univ p)
      have hb := W.hr.eq (Set.mem_univ p)
      have hc := hm.eq (Set.mem_univ p)
      rw [(E _ W.hl.strong ha).len ha, (E _ W.hr.strong hb).len hb,
        (E _ hm.strong hc).len hc]
      exact e.len_iso_aux ((m.isLocal_iff hc X).mpr hx) (W.iso X)
    · rw [Place.Eval.len_off _ hx, Place.Eval.len_off _ hx]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
