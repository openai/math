module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailSquare
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Bare

/-!
# Outward probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

omit [HaveMarker] in
theorem outward_sky {u} (l : Local u) (d : ℝ) :
    ∀ᶠ P in Pack.outward, Sky u d (P.chart : J) := by
  filter_upwards [Pack.fresh_outward l,
      Pack.size_outward.eventually (eventually_gt_atTop d)]
    with _ a b
  exact sky_pack_iff.mpr ⟨a,b⟩

namespace Sail

variable {b : W.Booth T} {i : Bool} (S : b.Sail i)

theorem outward_ok : ∀ᶠ P in Pack.outward, S.Ok P.chart :=
  outward_sky S.near S.d

variable {S} {Q : Chart (C.G k) Early}

theorem outward_above (q : S.Ok Q) : ∀ᶠ P in Pack.outward, S.Above P Q := by
  filter_upwards [Pack.fresh_outward (Local.singleton Q.wire),
    outward_sky (K := K) (C := C) (k := k) S.near 0] with _ ne v
  exact ⟨v,q,ne⟩

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
