module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Tonal
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Waveband
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Dyestuff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run.Bench
variable [PrismAPI] {z : Run} {p : HPrime}
    (b : z.Bench) (D : z.specimen p b.x)

lemma wave_diff {f g h} (e : b.dye h = b.dye f - b.dye g) :
    z.wave D h = z.wave D f - z.wave D g := by
  dstd with e; exact F.wave_diff D e

lemma wave_nib {M : z.cfg.mat} {f g}
    (e : b.dye g = b.belt (z.cfg.vert M) (b.dye f)) :
    z.wave D g = (z.cfg.nib M).hit (z.wave D f) := by
  dstd with e; exact F.wave_nib D e

end Run.Bench

end OAI.NumberTheory.EllipticRank.Casting
