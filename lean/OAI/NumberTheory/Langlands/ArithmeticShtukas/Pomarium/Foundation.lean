module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# Tree foundations at a station

Here we set up a single slot, to serve as the active node of a tree.
The pricing variable runs along a strictly positive ray. Tests, indexed by
all rational multiples, use packets and the chosen coefficient system;
seeds use the raw graph generators.

We need the background estimates for trees at this node, and row
factorization ("Polar"). The estimates include both evaluation and
recovery costs as we move the active price center.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open LatticeModifications Cache Emission Supply Tree
open _root_.CategoryTheory DG

namespace Foundation

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records)

/-- Active node. -/
abbrev node (H : F → ℚ) (D : Stand.Gleaner x U m)
    (p : ℚ → (Stand.test x U F m).Packet) : Node ((↑) : ℚ → ℝ) D.metal.heart where
  Act := (x.venue U .direct F m).C.triCat
  P z := (x.venue U .direct F m).P.price ((z : ℂ) • Lab.rc (Lab.qr H))
  Coef := D.metal.C.triCat
  Q := D.metal.price
  Γ r := Stand.see x U F m D (p r)
  H := D.metal.price.coh (-1/2)

/-- Seeds; width lower bound in units of the ray. -/
def Seed (H : F → ℚ) (y : ℝ) (X : (x.venue U .direct F m).C.Obj) : Prop :=
  ∃ a : x.raw U F m, (∀ i : F, y * (H i : ℝ) ≤ (a.grain.width i.val : ℝ)) ∧
    X = (x.matrix U F m).ob (cpx.single _ a)

end Foundation

open Foundation

/-- Choose rank-one packets on the ray and obtain both the tree basis
and the polar properties. -/
class FoundationLaw : Prop where
  start [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p₀ s d F m} :
    x.Age U p₀ s d F m →
    ∀ {H : F → ℚ}, (∀ i, 0 < H i) →
    ∀ {D : Stand.Gleaner x U m} (h : D.Good 1) (L : ℚ),
    letI := h.metal.integral.iMeasured
    ∃ (p : ℚ → (Stand.test x U F m).Packet) (g : ℕ),
      (∀ r, (Stand.test x U F m).label (p r) = r • H) ∧
      (∀ r, (Stand.test x U F m).rank (p r) = 1) ∧
      (node x U F m H D p).Basis (Seed x U F m H) g ∧
      Polar L (node x U F m H D p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
