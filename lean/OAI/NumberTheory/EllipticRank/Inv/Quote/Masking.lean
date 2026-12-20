module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Bounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

private theorem exact_play (μ : P.Mask) {Ω : Type} {R : Ports}
    (u : P.C.tokens.Slot) (d : ℝ) (f : Ω → P.C.tokens.Sym u) :
    Test.exact (P := R) d ((μ.play.alphabet u) ∘ f) = Test.exact d f := by
  cases u <;> rfl

theorem reveals_play (μ : P.Mask) (c : Ctx P.C.tokens.Sym) {R : Ports} (s : c.I → ℝ) :
    (μ.play.ctx c).reveals (P := R) s = c.reveals s :=
  Finset.sum_congr rfl (fun i _ => exact_play μ (c.slot i) (s i) (c.sym i))

/-- Full played marginal table before truncating its domain. -/
def spread (w : P.Wallet) (ws : Warm P) (μ : P.Mask) : P.Table :=
  fun q => w.quotes ws μ q.v ⟨q.c,q.s,q.t⟩

namespace Sound

variable (hw : Sound E w) (ws : Warm P) (μ : P.Mask)
include hw

theorem quotes_cold (A) : w.quotes ws μ none A = w.cold (A.map μ.play) := by
  rw [quotes,back,(Block.nil_prod _).cost hw.invariant,hw.cost_nil,sub_zero]
  rfl

theorem spread_cold (c s t) :
    w.spread ws μ ⟨c,none,s,t⟩ = w.q ⟨μ.play.ctx c,none,s,t⟩ :=
  hw.quotes_cold ws μ ⟨c,s,t⟩

theorem spread_invariant : Db.Invariant (w.spread ws μ) where
  mono c v s s' t t' h := by
    let X : Tape (μ.play.ctx c) (P.K.ports v) := ⟨s,t⟩
    let Y : Tape (μ.play.ctx c) (P.K.ports v) := ⟨s',t'⟩
    have l : X.scene ≤ Y.scene := by
      unfold Tape.scene
      rw [reveals_play,reveals_play]
      exact h
    let b := (back ws v).tape
    exact sub_le_sub
      (hw.invariant.fare_mono (v := v) (Tape.prod_mono (x := b) le_rfl l)) le_rfl

  reindex r v s t := by
    unfold spread quotes
    apply congrArg (· - _)
    apply Block.Same.cost _ hw.invariant
    exact Block.Same.prod (.refl _) (Block.Same.of_eq (r.map _) (fun _ => rfl) rfl)

/-- Core laws on slots jointly available with warm-up after masking.
Stitch as before while leaving warm-up unchanged (there: itself + idle). -/
theorem spread_core (c : Ctx P.C.tokens.Sym)
    (has : ∀ v, w.Has ((back ws v).slots.prod ((μ.play.ctx c).toSlotList))) :
    Db.LocalCore (w.spread ws μ) c where
  zero v := sub_eq_zero.mpr (hw.noop v _ _ (has v))
  scale k hk s t := by
    rw [hw.spread_cold,hw.spread_cold]
    exact (hw.core _ (has none).right).scale k hk s t
  stitch := by
    intro v s u r t a b h
    rw [hw.spread_cold]

    let X : Tape (μ.play.ctx c) (P.K.ports v) := ⟨u,a⟩
    let Y : Tape (μ.play.ctx c) Clock.dry := ⟨r,b⟩
    let Z : Tape (μ.play.ctx c) (P.K.ports v) := ⟨s,t⟩
    have g : X.scene.Stitch Y.scene Z.scene := by
      unfold Tape.scene
      rw [reveals_play,reveals_play,reveals_play]
      exact h
    have e := (hw.core _ (has v)).merge (v := v)
      (Tape.prod_stitch (Tape.stitch_zero (back ws v).tape) g)
    rw [hw.zero_left none _ (has v)] at e
    exact (sub_le_sub e (le_refl (w.q.cost v (back ws v)))).trans_eq
      (sub_add_eq_add_sub ..).symm

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
