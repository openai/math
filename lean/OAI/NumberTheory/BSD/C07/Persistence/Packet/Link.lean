module

public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C07.Persistence.Map
public import OAI.NumberTheory.BSD.C04.RF.Map
public import OAI.NumberTheory.BSD.C14.Dual.Link

/-!
# Two kinds of link for packet systems

`PLink` weak, for persistence including renewal.
`DPLink` records additionally the link of underlying diagrams.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.PlaceEnv.Map

variable [RFClosed]
  {S T : ArithSys} {E : Geo} (M : (S.goodEnv E).Map (T.goodEnv E))
  {ι : Type} [Finite ι] (X : PacketSys S E ι) (x : PacketSys T E ι)

/-- A weak link between packet systems. -/
@[ext] structure PLink where
  r (A) : M.RLink (X.R A) (x.R A)
  wall (p A C) : (r A).Rel (r C) ((X.D p).run A C).rf ((x.D p).run A C).rf
  pkt (A B w v g d) : ((r A).slot B w).fiber.relCut (ofDual (X.Y A B w v g d))
    (ofDual (x.Y A B w v g d))

/-- A link of packet systems including the whole restriction diagrams. -/
@[ext] structure DPLink where
  d (A) : M.F.DLink (X.R A) (x.R A)
  wall (p A C) : (d A).relHom (d C) ((X.D p).run A C).rf ((x.D p).run A C).rf
  pkt (A B w v g t) : ((d A).slot B w).fiber.relCut (ofDual (X.Y A B w v g t))
    (ofDual (x.Y A B w v g t))

variable {M X x}
  {κ : Type} [Finite κ] {L : MarkAlg} {inc : Herm κ ℚ →+ Herm ι ℚ}

/-- Compatibility also with markings. -/
def PLink.Mark (l : M.PLink X x)
    (μ : MarkerAct L inc X.W) (μ' : MarkerAct L inc x.W) : Prop :=
  ∀ a A C, (l.r A).Rel (l.r C) ((μ a).run A C).rf ((μ' a).run A C).rf

/-- Compatibility also with markings. -/
def DPLink.Mark (l : M.DPLink X x)
    (μ : MarkerAct L inc X.W) (μ' : MarkerAct L inc x.W) : Prop :=
  ∀ a A C, (l.d A).relHom (l.d C) ((μ a).run A C).rf ((μ' a).run A C).rf

theorem PLink.dpkt (l : M.PLink X x) (A B w v g d) :
    ((l.r A).slot B w).fiber.relDCut (X.Y A B w v g d) (x.Y A B w v g d) :=
  l.pkt ..

theorem DPLink.dpkt (l : M.DPLink X x) (A B w v g d) :
    ((l.d A).slot B w).fiber.relDCut (X.Y A B w v g d) (x.Y A B w v g d) :=
  l.pkt ..


/-- Price conditions needed for weak persistence. Slot mass scales;
finite intersections of packets stay rational and their prices
can only improve. -/
structure PLink.Gain (l : M.PLink X x) (c : ℝ) (m : PktMode) : Prop where
  mass (A B w) : (x.slot A B w).mass = c * (X.slot A B w).mass
  gain {A} (hA : m.PD A) (B w) {α : Type} [Fintype α] (v : α → Col ι)
      (hv : ∀ i, m.Column (v i)) (g : α → Dyad) (d : α → ℝ) :
    let U := ⨅ i, X.Y A B w (v i) (g i) (d i)
    let u := ((l.r A).slot B w).fiber.dcut U
    (x.slot A B w).DGood u ∧ (x.slot A B w).fee u ≤ c * (X.slot A B w).fee U

end OAI.NumberTheory.BSD.PlaceEnv.Map
