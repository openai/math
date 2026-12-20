module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Blank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

namespace Sound

variable (hw : Sound E w)

include hw

/-- Marginal cost bound even with warm-up.
Pay to toggle B off or on by stitching with a depth-a step there. -/
theorem marginal (v) (A B : Block P.W.Sym (P.K.ports v))
    (h : w.Has (A.slots.prod B.slots))
    {a : ℝ} (ha : 0 ≤ a) (hc : B.Clamp a) :
    |w.q.cost v (A.prod B) - w.q.cost v A| ≤
      a * (B.slots.total wrate + B.slots.total werr) := by
  let t : Tape B.c Clock.dry := .step _ a
  let z : Tape B.c (P.K.ports v) := .step _ 0
  let x := A.tape
  let y := B.tape
  have j := hw.core (A.c.prod B.c) h
  have lo : y.scene.Stitch t.scene z.scene :=
    (Tape.step_stitch _ (-a) a 0 (neg_add_cancel a).ge).up (Tape.clamp_lower hc) le_rfl
  have up : z.scene.Stitch t.scene y.scene :=
    (Tape.step_stitch _ 0 a a (zero_add a).ge).down (Tape.clamp_upper hc)
  have q : w.q.fare none t ≤ a * (B.slots.total wrate + B.slots.total werr) := by
    have s := hw.step_upper B.c h.right a
    rw [abs_of_nonneg ha, ← mul_add] at s
    exact s
  have b := j.merge (v := v) (Tape.prod_stitch (Tape.stitch_zero x) lo)
  have c := j.merge (v := v) (Tape.prod_stitch (Tape.stitch_zero x) up)

  rw [show z = 0 from rfl, hw.zero_right v x h, hw.zero_left none t h] at b c
  change |w.q.fare v (x.prod y) - w.q.fare v x| ≤ _
  cash only [b,c,q]

theorem bound (v) (B : Block P.W.Sym (P.K.ports v)) (h : w.Has B.slots)
    {a : ℝ} (ha : 0 ≤ a) (hc : B.Clamp a) :
    |w.q.cost v B| ≤ a * (B.slots.total wrate + B.slots.total werr) := by
  have t := hw.marginal v .nil B
    (h.of_bag (by simp only [slot_simp,zero_add])) ha hc
  rwa [(Block.nil_prod _).cost hw.invariant,hw.cost_nil,sub_zero] at t

end Sound

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

namespace OAI.NumberTheory.EllipticRank.Gems.Block

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {P : OAI.NumberTheory.RankCircuits.Flow.Ports}
variable {a b : ℝ} {A B : Block α P}

theorem Clamp.mono (h : A.Clamp a) (l : a ≤ b) : A.Clamp b :=
  ⟨fun i => (h.1 i).trans l, fun r m => (h.2 r m).trans l⟩

theorem Clamp.map (h : A.Clamp a) (ρ : Rename α β) : (A.map ρ).Clamp a := h

end OAI.NumberTheory.EllipticRank.Gems.Block
