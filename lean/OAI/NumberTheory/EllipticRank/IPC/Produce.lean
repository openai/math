module

public import OAI.NumberTheory.EllipticRank.IPC.Together

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}
    {A : D.Press a img n} {S T : D.Stage}

lemma Press.Fit.produce (h : A.Fit T) (d : A.market.Draft T A.x)
    (has : A.market.wallet.Has ((SlotList.pi fun _ : Fin n => a.slots).prod a.slots)) :
    (A.post T).State ∧ Production A.market.wallet a img n (A.post T).wallet A.stamp := by
  have e : A.cut.Deal A.market T A.x := ⟨d,rfl,h.sound⟩
  obtain ⟨U,y,o,r⟩ := e.side has
  have p := e.pair o
  have z : A.Together (A.post T) U y :=
    ⟨h.refit p.pre p.toFeasible,p.post,r⟩
  refine ⟨e.state,e.receipt.toMove,
    e.mint A.port false n (by have := h.hn; omega) rfl rfl A.stock_give.ge,
    rfl,le_rfl,?_,?_,?_⟩
  · rintro rfl
    exact z.kernel
  · rintro rfl
    exact z.image
  · rintro rfl
    exact z.wire

lemma Stage.State.produce (R : D.Ready) (g : S.State)
    (a : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) (hn : 2 ≤ n)
    (size : (K.prod I).vol ≤ P.s.M)
    (nh : a.l.All fun t => t.stamp.hero = false)
    (has : S.wallet.Has ((blueprint a img).copies (n+2)).slots) :
    ∃ V : D.Stage, ∃ s, V.State ∧ Production S.wallet a img n V.wallet s := by
  have use : S.wallet.Has ((SlotList.pi fun _ : Fin n => a.slots).prod a.slots) := by
    intro k hk
    refine le_trans ?_ (has k hk)
    change _ ≤ needs (.pi fun _ : Fin (n+2) => a.slots) k
    simp [needs_prod,needs_pi,add_mul]; omega
  obtain ⟨T,x,d⟩ := g.draft R use.left
  let A : D.Press a img n := ⟨x,T.serial,S⟩
  have h : A.Fit T := ⟨d.toModel,d.sub,
    fun _ m e => (newer m).ne (congrArg Expedition.serial e),nh,size,hn⟩
  exact ⟨A.post T,A.stamp,h.produce d use⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
