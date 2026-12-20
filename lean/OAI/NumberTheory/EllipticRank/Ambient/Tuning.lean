module

public import OAI.NumberTheory.EllipticRank.Ambient.Showpiece

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq
set_option synthInstance.maxSize 4096

theorem Playhouse.mesh (z : Playhouse) (v : View) : MeshParameters (z.raw v) :=
  ⟨le_trans (by norm_num) z.size.bound_K0.1, by trop [z.sound.facts]⟩

theorem Playhouse.mesh_finish (z : Playhouse) : MeshParameters z.finish :=
  ⟨(z.mesh .mid).large,(z.mesh .mid).low_bar⟩

theorem Playhouse.rebate (z : Playhouse) (v : View) :
    letI : (z.raw v).G.Light (z.raw v).primes := (z.raw v).g_small
    (z.gauge v).δ.val ≺ₐ[Ej 12] 1 := by
  have := (z.raw v).g_small
  rw [δ]
  trop [v.range]

theorem Playhouse.width_mod (z : Playhouse) :
    z.finish.G.Mod (StageSize.rolls : ℝˢ) := by trop

end OAI.NumberTheory.EllipticRank.Casting
