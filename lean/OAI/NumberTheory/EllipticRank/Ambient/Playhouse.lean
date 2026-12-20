module

public import OAI.NumberTheory.EllipticRank.Ambient.Snapshot
public import OAI.NumberTheory.EllipticRank.Ambient.Performance
public import OAI.NumberTheory.EllipticRank.FQ.Delivery
public import OAI.NumberTheory.EllipticRank.Arrow.Screen

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

@[internal] def sceneOf (p : Hy Production) : Hy Scenery := ★(p.toScenery)

structure Playhouse where
  p : Hy Production
  size : StageLimits (snapshot (sceneOf p))
  runs (v : View) : Runnable (frameOf p) v.level logHorizonCore
  width : ★(p.dial.width) ≤ StageSize.rolls
  pad : ★(p.pad) = EjN 14
  bits : ★(p.bits)+1 = Ejbits 30
  l : ★(p.dial.I.l) = EjN 15
  L : ★(p.dial.I.L) = Ej 16
  mill : FQ.Delivery

namespace Playhouse
variable (z : Playhouse) (v : View)

abbrev sound : Soundstage :=
  ⟨snapshot (sceneOf z.p), z.size⟩

abbrev raw := z.sound.raw v
abbrev finish := z.sound.finish

abbrev showing : Performance :=
  ⟨z.p, v.level, logHorizonCore, z.runs v⟩

abbrev input : FQ.Input := (z.showing v).input

abbrev zoom : FQ.Zoom (z.input .mid) :=
  ⟨View.high.level, by change View.mid.level ≤ _; trop, (z.input .high).g_large⟩

abbrev fuel : FQ.Yield (z.input v) :=
  z.mill.gives _

abbrev chute :
    FQ.Chute z.zoom (z.fuel .mid).toMill (z.fuel .high).toMill :=
  z.mill.chute _

theorem bounds :
    (z.showing v).pad = EjN 14 ∧ (z.showing v).width ≤ StageSize.rolls :=
  ⟨z.pad,z.width⟩

instance airy : (z.showing v).Airy := by
  constructor
  obtain ⟨a,b⟩ := z.bounds v
  have c : 1 ≤ (z.showing v).width := by pstd; exact P.dial.width_ge
  rw [Performance.volume_eq, a]
  change v.level.Mod _
  trop [v.range]

theorem coin :
    (z.input v).l = Ej 15 ∧ (z.input v).L = Ej 16 := by
  rw [← EjN_cast 15, ← z.l, ← z.L]
  pstd; exact ⟨rfl,rfl⟩

end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
