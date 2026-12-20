module
public import OAI.NumberTheory.EllipticRank.Desk.Finale
public import OAI.NumberTheory.EllipticRank.Rebase.Roll

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

lemma rebase_done : RebaseDone :=
  fun z _ => ⟨roll z,roll_sound z,roll_soundScan z⟩

end OAI.NumberTheory.EllipticRank.Desk
