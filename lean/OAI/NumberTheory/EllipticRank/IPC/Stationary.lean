module

public import OAI.NumberTheory.EllipticRank.IPC.Diagonal
public import OAI.NumberTheory.EllipticRank.IPC.Split
public import OAI.NumberTheory.EllipticRank.IPC.Redeem
public import OAI.NumberTheory.EllipticRank.IPC.Honor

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

theorem Stage.State.sound {S : D.Stage} (R : D.Ready) (g : S.State) :
    S.wallet.Sound D.extra where
  spent := g.spent R
  ink := g.ink
  invariant := g.invariant R
  core := g.core R
  noop := g.noop R
  rate := g.rate R
  cap := g.cap R
  diag := g.diag R
  wire_nil := g.wire_nil R
  wire_pi := g.wire_pi R
  cash b len _ := g.cash R b len
  honors _ _ _ _ ink _ has agrees :=
    Stage.AGREEMENT.quote ⟨g.model R,ink,has,agrees⟩

def empty (D : Expedition E P) : D.Stage :=
  ⟨start {D.y}, ∅, 0⟩

theorem empty_state : (empty D).State where
  y := by simp [empty]
  good := by simpa [Stage.foot, empty] using good_single D.y 0
  typed := by simp [empty]
  sites := by simp [empty]
  symm := by simp [Stage.Symmetric, empty]
  linear := by simp [empty]
  absorb := by simp [empty]
  ink := le_refl 0
  earned := by simp [empty]
  leak := by simpa [empty] using (price_single D.y (-1) none).le
  stored := by simp [Stage.Stored,empty]

/-- Wallet bank state predicate. -/
def GoodWallet (D : Expedition E P) (w : P.Wallet) : Prop :=
  ∃ S : D.Stage, S.State ∧ w = S.wallet

lemma Stage.State.wallet_good {S : D.Stage} (g : S.State) :
    D.GoodWallet S.wallet := ⟨S,g,rfl⟩

lemma Ready.start (R : D.Ready) :
    ∃ w, D.GoodWallet w ∧ w.ink = 0 ∧ w.spent = 0 := by
  refine ⟨D.empty.wallet, empty_state.wallet_good, rfl, ?_⟩
  change D.spent (Trace.start {D.y}) = 0
  simp [spent, R.y_ht]

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
