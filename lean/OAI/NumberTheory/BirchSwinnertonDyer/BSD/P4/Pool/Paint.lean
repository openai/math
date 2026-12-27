module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Gesso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SplitImpl.SplitImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Bushel


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log Columns

lemma painted (C : Context) (V : Primary) (j : ℕ) : Painted C V j := by
  exact paintAll C V j

variable {C : Context} {U V W : Primary}

lemma follows_desplit (P : Pool C) (i : U ⟶ V) (q : V ⟶ W) (d : Coeff.Designated i.hom q.hom) :
    P.Follows (P.desplit i q d).r ∧ P.Follows (P.desplit i q d).s := by
  exact SplitImpl.follows (P.desplit i q d) d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
