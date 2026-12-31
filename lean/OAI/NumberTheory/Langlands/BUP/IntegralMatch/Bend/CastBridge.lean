module

public import OAI.NumberTheory.Langlands.BUP.IntegralMatch.Bend.IntegerUltra
public import OAI.NumberTheory.Langlands.BUP.CastMove
public import OAI.NumberTheory.Langlands.LatticeModifications.Seasons.SeasonSeq
import OAI.NumberTheory.Langlands.ActionA.Functor

/-! # Casting the bridge -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BUP.IntegralMatch.Bend

open DG _root_.CategoryTheory LatticeModifications
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {N : Ac.{0}} [Tensor N] {K : BUP U C} {P : Prices C} {t : K.IntegralMatch P}
    [Stable K.pre]
    {H : I → Heart}
    (b : t.Bend fun i => (H i).C)
    {s : ∀ i, Performance (C i) N} (k : K.Cast s)

local notation "L" => Heart.plan U H

abbrev up (i) := (b.f i).seq ((P i).heartIncl _)

@[instance_reducible]
def march : AF (L).Seq K.pre.triCat.ac where
  obj X := K.pre.triCat.pack (b.bundle X)
  map f := K.pre.triCat.packMor (b.bundleMap f)
  map_aid X := b.bundleMap_aid X
  map_seq f g := b.bundleMap_seq f g
  map_add f g := b.bundleMap_add f g

lemma eval_march {X Y : (L).Seq} (f : Mor X Y) (i) :
    (K.evalAF i).map (b.march.map f) =
      (b.up i).map (((L).eval i).map f) :=
  b.eval_bundleMap f i

variable [Serre.Available.{0}] {w : Seasons U H N}
    (m : ∀ i, (w.t i).ModData (s i).action (b.up i))

include m

lemma marchMove : Nonempty (w.raw.ModData k.pre.action b.march) := by
  refine jointMove k fun i => ⟨fun X a => (m i).move ((L).eval i X) a,?_,?_,?_⟩
  · intro X Y a c f g
    rw [AF.seq_map,AF.seq_map,b.eval_march,b.eval_march]
    exact (m i).natural _ _
  · intro X a c
    rw [AF.seq_map,b.eval_march]
    exact (m i).assoc _ _ _
  · intro X
    rw [AF.seq_map,b.eval_march]
    exact (m i).unit _

variable [Law] [U.CI]

abbrev sendBridge := b.bridge.seq (t.price.heartIncl _)

lemma bridgeMove : Nonempty (w.stage.ModData k.endgame.action b.sendBridge) := by
  refine ⟨w.walk ?_⟩
  have e : (L).q.seq b.sendBridge = b.march.seq K.qAF := by
    exact congrArg (fun f => f.seq (t.price.heartIncl _))
      ((L).q_seq_desc b.wrap b.wrap_inverts)
  rw [e]
  exact ((b.marchMove k m).some.promote.seq k.quote.modData.promote).toModData

end OAI.NumberTheory.Langlands.BUP.IntegralMatch.Bend
