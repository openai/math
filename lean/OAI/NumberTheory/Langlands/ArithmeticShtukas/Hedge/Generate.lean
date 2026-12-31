module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Spawning by attainment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac

open WireSys

variable {C : Ac} [Tensor C] {R S T A B : WireSys C}
  {J : Type*} {ax : J → A.Emb S}

/-- Generation of a target system by copies of a system along axes. -/
def Spawns (ax : J → A.Emb S) : Prop :=
  ∀ V : S.Sub, V.AttainClosed →
    (∀ j {X} (p : A.pred X), V.mem (ax j p)) →
    ∀ {X} (p : S.pred X), V.mem p

lemma spawns_of_attain (h : (⨆ j, (ax j).range).attain = ⊤) :
    Spawns ax := by
  intro V hc v X p
  have le : ⊤ ≤ V := by
    rw [← h]
    exact Sub.attain_le (iSup_le fun j => Emb.range_le_iff.mpr (v j)) hc
  exact le (Sub.mem_top p)

namespace Spawns

lemma ext (h : Spawns ax) (f g : S.Emb R)
    (e : ∀ j {X} (p : A.pred X), f (ax j p) = g (ax j p)) :
    f = g :=
  Emb.ext (h (f.eqLocus g) (f.attainClosed_eqLocus g) (fun j _ p => e j p))

/-- If spawned systems are realized in a common system with the same axes images,
there is a full correspondence. -/
lemma merge {ay : J → B.Emb T} [S.Attained] [T.Attained]
    (hs : Spawns ax) (ht : Spawns ay)
    (f : S.Emb R) (g : T.Emb R) (e : A.Emb B) (he : e.Surjective)
    (agree : ∀ j {X} (p : A.pred X), f (ax j p) = g (ay j (e p))) :
    ∃ q : S.Emb T, q.Surjective ∧ ∀ j {X} (p : A.pred X), q (ax j p) = ay j (e p) := by
  have le : f.range ≤ g.range := by
    refine Emb.range_le_iff.mpr (hs (f.comap g.range)
      (f.attainClosed_comap g.attainClosed_range) ?_)
    exact fun j _ p => ⟨_, (agree j p).symm⟩
  let q := f.liftThrough g le
  have axis (j) {X} (p : A.pred X) : q (ax j p) = ay j (e p) :=
    g.injective ((f.app_liftThrough g le _).trans (agree j p))
  refine ⟨q, (fun _ p => ht q.range q.attainClosed_range ?_ p), axis⟩
  intro j X p
  obtain ⟨a, rfl⟩ := he p
  exact ⟨_, axis j a⟩

end Spawns
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
