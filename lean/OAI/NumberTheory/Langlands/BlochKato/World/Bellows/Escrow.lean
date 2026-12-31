module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Blow
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Squad
public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Chime
public import OAI.NumberTheory.Langlands.BlochKato.MarginRect
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Transfer the price claim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections Packet EN Lab GaloisReciprocity Winding

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}
variable {B E : Base} {r : Arith.Reversal B.R E.R}
variable [Arith.HaveSun] [E.R.Full] {s : Mixed.Spindle E.R} {N : Sky finiteKit E.R}
variable (g : GLift N) (W : World C k B E r ⟨s,g.regs 1⟩) [HaveMarker]
variable {Y Z : ALab finiteKit}

attribute [local instance] World.good

open Meters
variable (H : Heat W.Ext) {T : PlaceTower} (M : Sky.Screen E N (Physical.script T))

variable {g W H M} [E.R.Ambient] [Port.Observe]
variable (ha : W.Aligned) (hs : s.toShaft.Valid 1)
variable {P : Pack} {A : Lab finiteKit}
include ha hs

theorem Rects.price {X U} {a : Mark.Place A} (h : Rects g W P a X U)
    (fin : ((s.X P.size).tensor (g.row 1 A).bdl).height U < ⊤) :
    W.stage.gauge 0 X ≠ ⊤ ∧
    P.size * (W.stage.gauge 0 X).toReal =
      (((s.X P.size).tensor (g.row 1 A).bdl).height U).toReal := by
  have e : ENNReal.ofReal P.size * W.stage.gauge 0 X =
      ((s.X P.size).tensor (g.row 1 A).bdl).height U := by
    obtain ⟨_,u,v,rfl,rfl⟩ := h
    exact W.gauge_rect ha hs P a u v
  constructor
  · intro he
    rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr P.size_pos).ne'] at e
    exact fin.ne e.symm
  · rw [← e,ENNReal.toReal_mul,ENNReal.toReal_ofReal P.size_pos.le]

variable [LMS.JTheory.{0}] [StabilizeAPI] [g.Good] (hl : W.Lit g H)
variable {y : Mark.Place Y.lab} {z : Mark.Place Z.lab} {d : Disjoint y.wires z.wires}
variable {L : ℝ}
include hl

local notation "Xrow" => Stock.packRow (Stock.mk s (g.regs 1)) hs P

theorem Rects.chime {X U} (h : Rects (A := (Y.prod Z).lab) g W P (y.prod z d) X U)
    (p : Nat.Primes) (key : Key) :
    P.size * W.rebate p ((W.atmosphere H p).eval y (squad g W H M ℓ L p Y))
      (Cut.place (.single key) X) =
    chime g M Xrow ℓ k Y Z p (dial C p L) U := by
  let q := seat g M p ℓ k (dial C p L) Y Z
  have hq : Ranked.rk q = 0 :=
    ((g.loc 1 (E.prime p)).centered _).rk_eq
  change P.size * W.mega.margin (W.spec p) _ _ = _
  rw [reads_squad hl p y z d]
  obtain ⟨_,u,v,rfl,rfl⟩ := h
  have t := W.margin_rect (A := (Y.prod Z).lab) ha hs P (y.prod z d)
    (E.prime p).canSpec (W.spec p) rfl key q u v
  dsimp only at t
  rw [hq,zero_mul,sub_zero, Arith.Specialization.returnJ_eq,Port.sys_inr] at t
  exact t

theorem to_wind {X U X' U'} {ε : ℝ}
    (h : Rects (A := (Y.prod Z).lab) g W P (y.prod z d) X U)
    (h' : Rects (A := (Y.prod Z).lab) g W P (y.prod z d) X' U')
    (finite : C.goodᶜ.Finite)
    (bet : Bet ((s.X P.size).tensor (g.row 1 (Y.prod Z).lab).bdl) U U'
      (∑ p ∈ finite.toFinset, chime g M Xrow ℓ k Y Z p (dial C p L) U) ε) :
    W.WindPayment H (squad g W H M ℓ L) Y y P ε X X' := by
  obtain ⟨fx,gx⟩ := h.price ha hs bet.mask
  obtain ⟨fb,gb⟩ := h'.price ha hs bet.bare
  refine ⟨fx,fb,fun key => ?_⟩
  apply le_of_mul_le_mul_left _ P.size_pos
  rw [mul_sub,mul_add,gx,gb,mul_div_cancel₀ _ P.size_pos.ne',
    windCharge,finsum_mem_eq_finite_toFinset_sum _ finite,Finset.mul_sum]
  simpa only [h.chime ha hs hl] using bet.paid

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
