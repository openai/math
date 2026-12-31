module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB

/-! Ordinary jets: generic interface. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB

open ArithmeticIntersections Toric
open scoped Ac

variable {R : Arith} {w : ℝ} (H : HB R w)

/-- Generic packet laws, at width w (we will use at positive widths only). -/
structure Law : Prop where
  neutral : H.E.Neutral
  rank : H.E.rank = w
  mono (P) : Monotone (H.pkt P)
  packet_rank (P t) : R.rank (H.pkt P t).obj = min w (max t 0)
  rational (P t) : H.E.Rational (H.pkt P t)
  fill {ι : Type} [Fintype ι] (P : ι → Site) (t : ι → ℝ) :
    Function.Injective P → (∀ i, 0 ≤ t i) → ∑ i, t i = w →
    Finset.univ.sup (fun i => H.pkt (P i) (t i)) = ⊤
  /-- Height bound; an absolute arch. overhead suffices. -/
  height (P t) (ht : t ∈ Set.Icc 0 w) :
    - H.E.d (H.pkt P t) ≤ (((w - t) * P.height + w) * t : ℝ)
  integral_head (t) : H.E.Integral H.E (H.head t)
  idempotent (t) : H.head t ≫ₐ H.head t = H.head t
  range (t) : (H.head t).range = H.pkt .origin t
  ker (t) : (H.head t).ker = H.pkt .infinity (w - t)
  integral_rot (ζ) : H.E.Integral H.E (H.rot ζ)
  rot_one : H.rot 1 = aid _
  rot_mul (ζ η) : H.rot (ζ * η) = H.rot ζ ≫ₐ H.rot η
  rot_pkt (ζ P t) : (H.rot ζ).push (H.pkt P t) = H.pkt (.rotate ζ P) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB
