module
public import OAI.NumberTheory.EllipticRank.FQ.Delivery
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Plant
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Slow
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Hot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open FQ OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

namespace Forge

/-- Compiler pairing. Reduction via pan; price readout via batch fee. -/
abbrev compiler (z : Input) : Low.Pairing (C z) (H z) (@red z) (@ht z) where
  cold := coldCompiler z
  hot := hotCompiler z
  reduce _ _ _ hg ha hl := by
    rintro ⟨_,b,k⟩
    have a := (local_frame ha).pull hg
    exact ⟨_, Batch.wide_pan a (Stamp.box_batch a b) (fun i => (k i).ready)
      (hl.internal.comp hg), fun i => (Batch.red_eq ..).symm.trans (congrArg _ (k i).eq)⟩
  price _ _ hg ha := by
    rintro ⟨s,b,k⟩
    have a := (local_frame ha).pull hg
    simp_rw [← fun i => (k i).eq, Batch.ht_zone]
    exact readout (q := fun t i => (s i).batch.amount t)
      (Batch.box_wallet a (Stamp.box_batch a b))
      (fun _ i => Batch.wallet_reads _ (k i).ready)
      (Filter.Eventually.of_forall fun _ i => Batch.amount_nn _ (k i).ready)

end Forge

/-- Production implementation of FQ delivery. -/
def FQ.delivery : Delivery where
  gives z := {
    toPlant := Forge.plant z
    compiler := Forge.compiler z
    budget := rfl }
  chute := Forge.chute
