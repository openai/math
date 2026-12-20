module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Shortwave
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.SpectrumKey
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Mast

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

namespace Run
open Filter
variable [PrismAPI] (z : Run)

/-- String listener. -/
abbrev Wand (R : z.feed.sig.Wire) := z.Via R z.String

abbrev Bit (o : Obs z.G) := z.H.Pin o z.String

variable {R U : z.feed.sig.Wire} {r : z.Horn R} {x : z.Pool R} {p : HPrime}

@[internal] def wave (D : z.specimen p x) (f : z.Wand R) :
    z.cfg.yarn (z.cell D) :=
  ℙᵃ(F.wave D f)

lemma wave_earth (D : z.specimen p x) (f : z.Wand R) :
    z.wave D f ∈ₗ z.cfg.earth := by
  dstd; exact F.wave_earth D f

lemma wave_tap (hp : z.cfg.Has p) (D : z.specimen p x) (f : z.Wand R)
    (h : z.Sees D (z.feed.tap r f)) :
    z.wave D f ∈ₗ z.cfg.sea := by
  dstd with hp h; exact F.wave_tap D hp h

lemma pigment_halyard (D : z.specimen p x) (g : z.Via R z.Sock) :
    z.pigment D g z.halyard = z.wave D (z.pull.comp g) := by
  dstd; exact F.wave_halyard D g _

abbrev Flash := Knobs.prod (K := z.feed.knobs) z.Sock z.Sock

abbrev portside := Knobs.fst (K := z.feed.knobs) z.Sock z.Sock
abbrev starboard := Knobs.snd (K := z.feed.knobs) z.Sock z.Sock

lemma pigment_braces (D : z.specimen p x) (g : z.Via R z.Flash) :
    z.pigment D g z.braces =
      z.cfg.zip (z.wave D (z.pull.comp (z.portside.comp g)))
        (z.wave D (z.pull.comp (z.starboard.comp g))) := by
  dstd; exact F.wave_braces D g _

namespace Session
variable {z} {o : Obs z.G} (b : z.Session p o)

abbrev pointsTo (f : z.Wand b.port) : z.Bit o := z.H.act f b.pin

lemma wave_zero (hp : z.cfg.Has p) {f} (e : b.pointsTo f = 0) :
    ∀ᶠ D in b.filter, z.wave D f ∈ₗ z.cfg.sea := by
  have s : b.Silent (z.feed.tap b.horn f) := by
    rw [Silent,z.mute_tap p b.cued]
    exact Zone.mem_ker.mpr ⟨b.mem,e⟩
  exact (b.sees_silent (FQ.Input.valid_tap f) s).mono (fun D => z.wave_tap hp D f)

end Session
end Run

end OAI.NumberTheory.EllipticRank.Casting
