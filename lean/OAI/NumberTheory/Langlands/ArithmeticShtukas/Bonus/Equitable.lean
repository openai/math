module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Peace

/-!
# Shared measurement after every boarding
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

variable {v : EraStock G} {x : Years L (G.script.theme I)}
variable {b : U.Branch V} {d ν : J → Multiplier} {k : Shift x b (v.years d)}

def Equitable (B C : Bonus D v) (ν : J → Multiplier)
    (k : Shift x b (v.years d)) : Prop :=
  ∀ ⦃p : Spark g⦄, p.Short → ∀ ⦃A⦄, p.face ⊆ A →
    ∀ ⦃i⦄, G.Works p A i →
      ∀ ⦃m⦄, Boards k p A i m → B.Accord C p A ν k i m

lemma Shares.equitable {B C : Bonus D v} (hh : B.Shares C ν k)
    (hb : B.Pays) (hc : C.Pays) {s : Stage g.d.N} (w : G.bureau.GCharter s)
    (ch : ∀ ⦃p : Spark g⦄, p.Short → ∀ ⦃A⦄, p.face ⊆ A → Channel D k p A) :
    B.Equitable C ν k :=
  fun _ hp _ hf _ hi _ m => hh.accord hb hc w hp (ch hp hf) hi m

end Bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas
