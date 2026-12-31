module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Spread
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Replays

/-!
# Real spread and angular replay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Bonus
open Vice
variable {v : EraStock G} {p : Spark g} {A : Face}
variable {B C : Bonus D v}
variable {Ang : Type} {Ω : UFrame Ang} {r : v.Replay Ang}
variable (hb : B.Replays Ω r) (hc : C.Replays Ω r)
include hb hc

lemma spread_replay
    (f : ℂ →L[ℝ] ℝ) {b : U.Branch V} {ζ} (h : Projection Ω b ζ)
    (d ν : I → Multiplier) {i : G.Pad U} {n}
    (hp : p.Short) (hi : G.Works p A i) (hj : G.Works p A (i.roll b n))
    (air : (r.move b d (d ∘ b.base) ζ).Air (v.coupon d) (v.coupon (d ∘ b.base))
      g.dimensions p.face i.data n 1) :
    (D.emit (r.move b d (d ∘ b.base) ζ) p.face i.data n).pull
      (B.spread C f (d ∘ b.base) (ν ∘ b.base) p A (i.roll b n)) =
      B.spread C f d ν p A i := by
  unfold spread
  rw [← hb h d ν hp hi hj air, ← hc h d ν hp hi hj air]
  rfl

end Bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas
