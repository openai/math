module

public import OAI.NumberTheory.Langlands.BlochKato.World.Aligned
public import OAI.NumberTheory.Langlands.BlochKato.Carriers.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Down
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification

/-!
# Joining FF and RF into a World

Inputs are arithmetic epoch wire criteria.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base}

@[instance_reducible]
def Projector.rfWire (P : Projector C k B) {R : Arith} (r : Arith.Reversal B.R R)
    (n : ℕ) : EpochWire R (C.G k) :=
  ⟨P.rfBundle r (levelWidth n), P.rfSlot r (levelWidth n)⟩

@[instance_reducible]
def Stock.ffWire {R : Arith} (s : Stock R) (F : GField) (n : ℕ) : EpochWire R F.G :=
  ⟨s.spindle.X (levelWidth n), s.spindle.slot (levelWidth n) F⟩

variable {P : Projector C k B} {r : Arith.Reversal B.R E.R} {s : Stock E.R}

namespace World

theorem join [MegaTheory] [EpochAmplification] [E.Valid] [E.R.Ambient]
    (hs : ∀ p, (E.P.spec p).Good) (hP : P.Valid)
    {m : PrimeMotion E.P (C.G k)} (hm : m.Valid) (hh : m.Horizon)
    (hr : ∀ n, (P.rfWire r n).Good m (levelWidth n))
    (pair : ∀ n, ∃ v : PrimeMotion E.P (C.A k), v.Valid ∧ v.Horizon ∧
      (s.ffWire (C.F k) n).Good v (levelWidth n) ∧
      ((P.rfWire r n).down (C.label k)).Good v (levelWidth n)) :
    ∃ W : World C k B E r s, W.Aligned ∧ W.P = P := by
  choose v hv hhv hf hr' using pair
  choose carrier ff rf neutral rank agree using
    fun n => EpochAmplification.match_slots (hv n) (hhv n) (hf n) (hr' n)
  let c : Carriers E.R := ⟨carrier, neutral, rank⟩
  obtain ⟨M,T,full,active⟩ :=
    MegaTheory.factory hm hh _ hr (c.bank s.regs) (c.rank_bank s.regs) rf
  choose spec good using
    fun p => full.possible (E.prime p) ⟨_, hs p⟩
  let W : World C k B E r s :=
    ⟨P, c.bank s.regs, rf, ff, c.mooring s.regs, M, T, full, spec, good⟩
  exact ⟨W, ⟨hP, active, agree⟩, rfl⟩

end World

end OAI.NumberTheory.Langlands.BlochKato
