module
import OAI.NumberTheory.Langlands.EquivBasic

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Advance
public import OAI.NumberTheory.Langlands.LawObservations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.EquivDefs

/-! Property of arithmetic extension that a law equality over old
neutrals is still a law equality over new neutrals. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections Arith Law

variable {R S T U : Arith}
  {J : Ac.{0}}

/-- Law of a generic diagram over neutrals. -/
noncomputable def report (R : Arith) (j : AF J R.G) : TLaw R.N J :=
  observe R.nGen j

/-- No two generic diagrams indistinguishable on tests over old
neutrals can be distinguished after extension of the scalars. -/
def Primitive (d : Map R S) : Prop :=
  ∀ {J : Ac.{0}} {j k : AF J R.G}, report R j = report R k →
    report S (j.seq d.g) = report S (k.seq d.g)

namespace Primitive

theorem refl (R : Arith) : Primitive (Map.id R) := by
  intro J j k h
  exact h

theorem via {d e : Map R S} (i : AI d.g e.g) (h : Primitive d) : Primitive e := by
  intro J j k hk
  unfold report
  exact (observe_iso (.refl _) (i.symm.pre j)).trans
    ((h hk).trans (observe_iso (.refl _) (i.pre k)))

theorem seq {d : Map R S} {e : Map S T} (hd : Primitive d) (he : Primitive e) :
    Primitive (d.seq e) :=
  fun h => he (hd h)

theorem pull {e : Map S T} (he : e.Strong) (j : AF J S.G) :
    (report T (j.seq e.g)).pull he.neutralAF = report S j := by
  let i : AI (he.neutralAF.seq T.nGen) (S.nGen.seq e.g) :=
    e.bundleGenTI.toAI.pre S.nIncl
  exact (observe_iso i (.refl (j.seq e.g))).trans
    (observe_post _ _ (Corner.advance_generic e))

theorem of_seq {d : Map R S} {e : Map S T} (he : e.Strong) (h : Primitive (d.seq e)) :
    Primitive d := by
  intro J j k hk
  rw [← pull he, ← pull he (k.seq d.g)]
  exact congrArg (fun l : TLaw T.N J => l.pull he.neutralAF) (h hk)

theorem of_equiv {e : Map S T} (he : e.Strong) (hx : he.neutralAF.IsEquiv) :
    Primitive e := by
  intro J j k hk
  have h (j : AF J S.G) :
      report T (j.seq e.g) = (report S j).pull hx.equiv.inverse := by
    rw [← pull he]
    exact observe_iso (hx.equiv.counit.symm.post T.nGen) (.refl (j.seq e.g))
  rw [h, h k, hk]

end Primitive
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
