module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Accord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reduction

/-!
# Upper seam: sharing boards and reaching agreement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Bonus

variable {v : EraStock G}

/-- Unary probe: for each eligible old station, the two wage readouts
agree after transport along *some* boarding. -/
def Shares {x : Years L (G.script.theme I)} {b : U.Branch V}
    {d : J → Multiplier} (B C : Bonus D v)
    (ν : J → Multiplier) (k : Shift x b (v.years d)) : Prop :=
  ∀ ⦃p : Spark g⦄, p.Short → ∀ ⦃i⦄, G.Works p p.face i →
    ∃ m, Boards k p p.face i m ∧ B.Accord C p p.face ν k i m

/-- For each short spark, get agreement on static probes in
*some* campaign at *some* pad. -/
def Peace (B C : Bonus D v) : Prop :=
  ∀ ⦃p : Spark g⦄, p.Short →
    ∃ (A : Face) (I : Type) (U : UFrame I) (i : G.Pad U),
      G.Works p A i ∧ B.Tie C p A i

variable {p : Spark g} {A : Face} {B C : Bonus D v}

/-- Thus agreement at arbitrary boards and campaigns. -/
lemma Shares.accord
    {x : Years L (G.script.theme I)} {b : U.Branch V}
    {d ν : J → Multiplier} {k : Shift x b (v.years d)}
    (hh : B.Shares C ν k)
    (hb : B.Pays) (hc : C.Pays) {s : Stage g.d.N}
    (w : G.bureau.GCharter s) (hp : p.Short)
    (ch : Channel D k p A)
    {i m} (hi : G.Works p A i) (u : Boards k p A i m) :
    B.Accord C p A ν k i m := by
  have le := hi.pal.1.trans hi.pal.2
  exact of_origin ch (hb hp le) (hc hp le) w hp (fun _ hj => hh hp hj) hi u

/-- Thus agreement at any unary appointment. -/
lemma Peace.unary (hh : B.Peace C) (hb : B.Pays) (hc : C.Pays)
    {s : Stage g.d.N} (w : G.bureau.GCharter s) (hp : p.Short)
    {i : G.Pad U} (hi : G.Works p p.face i) {d ν : I → Multiplier} :
    B.Match C p p.face i d ν := by
  obtain ⟨A, J, V, j, hj, h⟩ := hh hp
  have le := hj.pal.1.trans hj.pal.2
  exact of_tie_unary (hb hp le) (hc hp le) hj h hi (hi.expand w hp le)

end Bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas
