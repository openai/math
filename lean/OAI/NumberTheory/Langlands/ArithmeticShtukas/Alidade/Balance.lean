module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Alight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Lantern.Lit.Lantern

/-!
# A local condition imposed on candles
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}


namespace Alidade

variable [Serre.Available.{0}] {D : Depot L} {Ξ : Galaxy g K}

def Ready (hd : d.p ∉ g.S₀) (owed : CapPrint D R Ξ → Prop) : Prop :=
  ∃ c : Multiplier → ℕ → Candle D R Ξ d hd,
    (∀ m n, (c m n).Steady n) ∧
    (∀ lamp : Lantern D R Ξ, lamp.Lit → lamp.candle d hd = c → owed lamp.cap)

lemma Ready.map {hd : d.p ∉ g.S₀} {owed owed' : CapPrint D R Ξ → Prop}
    (h : Ready hd owed) (imp : ∀ t, owed t → owed' t) : Ready hd owed' :=
  let ⟨_, good, ok⟩ := h
  ⟨_,good, fun _ l e => imp _ (ok _ l e)⟩

lemma lantern {owed : ∀ d : Donor K, d.p ∉ g.S₀ → CapPrint D R Ξ → Prop}
    (h : ∀ d hd, Ready hd (owed d hd)) :
    ∃ lamp : Lantern D R Ξ, lamp.Lit ∧ ∀ d hd, owed d hd lamp.cap := by
  choose c steady ok using h
  exact ⟨⟨c⟩, steady, fun d hd => ok d hd _ steady rfl⟩


open AG Space Paygrade

lemma Exact.refund [BM (Space Q.scope.ground.k)]
    {t : CapPrint D R Ξ} {r : Q.RHitch R} {hd : d.p ∉ g.S₀} {due a}
    (exactly : Exact t r hd due a)
    {v : Ticket Q.scope}
    (due_refund : ∀ k, g.Fixes (d.frobs k) → due k (Ξ.refund d hd k) v) :
    Q.CapRefund d r (a v) t := by
  intro _ _ _ _ _ show' h m _ _ eq range
  exact exactly show' h m eq range (due_refund _ show'.restores)

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
