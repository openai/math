module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Ready for blocks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Primary

open SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

lemma len_bin (p : BinSum X Y) : len p.pt = len X + len Y :=
  (len_iso (p.iso (.std _ _))).trans (len_biprod X Y)

lemma size_bin (p : BinSum X Y) (u : Subobject X) (v : Subobject Y) :
    size (p.subobj u v) = size u + size v :=
  len_bin (p.subSum u v)

omit [Length C]

lemma inf_bin (p : BinSum X Y) (u u' : Subobject X) (v v' : Subobject Y) :
    p.subobj u v ⊓ p.subobj u' v' = p.subobj (u ⊓ u') (v ⊓ v') := by
  simp only [BinSum.subobj_eq_pull, Subobject.pull_inf]
  exact inf_inf_inf_comm ..

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
