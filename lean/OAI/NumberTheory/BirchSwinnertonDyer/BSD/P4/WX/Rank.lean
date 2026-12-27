module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GM.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RankProof


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {C : Context} {W : WX C}

theorem rank_formula
    {x : W.α → Wrd W.I} {d : W.T} (hx : W.Valid x)
    (hc : Concentrated (W.XG (.clear _) x) d)
    (i : W.α) (hd : (d.eval i).twist.graph.IsAcyclic)
    {v : Raw C.R.A} (r : RepBy
      ((Obj.change (VP.eval i)).obj ((Γ (W.XG (.clear _) x)).obj d)) v)
    (p : Nat.Primes) :
    C.R.rankA.raw (𝟙 v) =
      GM.val C.R.b (Letter.mean p) (x i) (d.eval i) := by
  exact rank_formulaCore hx hc i hd r p

theorem Box.rank_formula
    {x : W.Box} (hx : x.Sound) (hp : x.ps = [])
    (i : W.α) (hd : (x.d.eval i).twist.graph.IsAcyclic)
    {v : Raw C.R.A} (r : RepBy ((Obj.change (VP.eval i)).obj x.sec) v)
    (p : Nat.Primes) :
    C.R.rankA.raw (𝟙 v) =
      GM.val C.R.b (Letter.mean p) (x.w i) (x.d.eval i) := by
  obtain ⟨⟨w,ps⟩,d⟩ := x
  change ps = [] at hp
  subst ps
  exact WX.rank_formula hx.blank.valid hx.conc i hd r p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
