module

public import OAI.NumberTheory.Langlands.BlochKato.World.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceConst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import Mathlib.Analysis.Real.Cardinality

/-!
# The fresh slots within a World

Constant space at active gauge, with slots indexed by the strictly earlier epochs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

abbrev Early := ↥(Set.Iio (0 : ℝ))

open Cardinal in
instance : Uncountable Early := by
  rw [Early, ← aleph0_lt_mk_iff, mk_Iio_real]
  exact aleph0_lt_continuum

namespace World

open ArithmeticIntersections Packet
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

abbrev fresh : W.mega.space.Subspace :=
  W.mega.space.const {W.stage.gauge 0}

lemma fresh_mem {a} (x : W.mega.space.pred a) :
    W.fresh.mem x ↔ W.stage.gauge 0 x = 0 := by
  simp [fresh, Space.const_mem]

lemma fresh_slot (p : Pack) (f : MP (C.G k) Early) :
    W.fresh.mem (W.stage.slot p (f.mapDomain Subtype.val)) := by
  revert f
  refine MP.single_induction zero_lt_one ?_ ?_
  · intro _ _ hx hy
    rw [MP.mapDomain_sup _ _ Subtype.val_injective, W.stage.mds.sup]
    exact W.fresh.sup hx hy
  · intro i g _
    rw [Finsupp.mapDomain_single, W.fresh_mem]
    exact W.stage.fresh p g i.2

/-- Earlier slots on the fresh constant space. -/
def slots : Slots (C.G k) Early W.fresh.space where
  core p f := W.fresh.ofMem _ (W.fresh_slot p f)

theorem map_slots :
    W.slots.map W.fresh.emb.toHom = W.stage.slots.reindex Subtype.val :=
  rfl

end World

end OAI.NumberTheory.Langlands.BlochKato
