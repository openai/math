module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.RoundPair
public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Tickets for stairs
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open scoped Ac _root_.Topology

variable {W : Ac.{0}} [Tensor W] {X Y : W}
variable {S H L : WireSys W} {k : ℕ}

structure CrossRead (H L : WireSys W) where
  spot {X : W} : H.pred X → L.pred X → ℝ

namespace CrossRead

def swap (p : CrossRead H L) : CrossRead L H where
  spot y x := p.spot x y

end CrossRead

variable [H.Complete]

def Ticket (i : S.Emb H) (f : Stair (H.pred X) k) : Prop :=
  ∀ x, f.test (i x) ≤ 0

def Admits (i : S.Emb H) (p : CrossRead H L) : Prop :=
  ∀ {X k} (f : Stair (H.pred X) k), Ticket i f →
    ∀ y, ∑ j ∈ Finset.range k, p.spot (f.rung (j+1)) y ≤ (k/2 : ℝ) * rk y

def Stacks [H.Independent] (i : S.Emb H) : Prop :=
  ∀ {X Y} (n : ℕ) (f : Stair (H.pred X) (2 ^ n)) (g : Stair (H.pred Y) (2 ^ n)),
    Ticket i f → Ticket i g → Ticket i (f.tensor (H.pair X Y) g)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
