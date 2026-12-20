module

public import OAI.NumberTheory.EllipticRank.Ambient.Premises
public import OAI.NumberTheory.EllipticRank.Ambient.Playhouse
public import OAI.NumberTheory.EllipticRank.Ambient.Ink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable [Spectrum.WAPI]

@[internal] def pamphlet (p : Hy Production) : Hy Program := ★(p.toProgram)

structure Provisions (p : Hy Production) : Prop where
  premises : Premises (sceneOf p)
  bits : ★(p.bits)+1 = Ejbits 30
  ink : ★(p.Inked)

namespace Provisions

variable {p : Hy Production} (h : Provisions p)

abbrev sound : Soundstage := ⟨_, h.premises.size⟩

include h

theorem privileges : ★(p.toScenery.Privileges) := by
  have a := h.premises.privileges
  standardize with a; exact a

theorem pitch : Pitch.On ★(p.dial) := by
  convert h.premises.pitch using 1
  standardize; rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] frameOf snapshot sceneOf in
theorem runnable (ready : Oracle.Ready) (v : View) :
    Runnable (frameOf p) v.level logHorizonCore := by
  generalize e : frameOf p = f
  have a : Drum.On ★(f.s) := by
    convert h.pitch.drum using 1
    subst f
    standardize; rfl
  constructor
  · exact ready
  · rw [show ★((f.s.J : ℝ)) = Drum.J from by rw [←a.1]; standardize; rfl]
    exact Drum.age
  · rw [show ★((f.s.M : ℝ)) = Drum.M from by rw [←a.2.2.2.1]; standardize; rfl]
    exact Drum.width
  · rw [show ★(f.s.L) = Drum.L from Eq.trans (by standardize; rfl) a.2.2.2.2.2]
    trop [v.range]
  · rw [show ★((f.s.G : ℝ)) = Drum.G from by rw [←a.2.2.1]; standardize; rfl]
    trop [v.range]
  · constructor
    have := h.sound.light_raw v
    convert v.level.light_mod h.sound.primes using 1
    subst f
    standardize; rfl
  · have : HFinite ★(f.K.V) := by standardize; infer_instance
    rw [testable_iff_card]
    have m : (hcard ★(f.K.V) : ℝˢ) = HFinset.card h.sound.primes * h.sound.k.dg := by
      subst f; standardize
      change ((Nat.card p.retain) : ℝ) = _
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact_mod_cast p.retain_card
    trop [h.sound.place_capacity]

abbrev playhouse (ready : Oracle.Ready) (mill : FQ.Delivery) : Playhouse where
  p := p
  size := h.premises.size
  runs := h.runnable ready
  width := Eq.le (Eq.trans (by standardize; rfl) h.pitch.width) |>.trans Pitch.offset.2
  pad := Eq.trans (by standardize; rfl) h.premises.pad
  bits := h.bits
  l := Eq.trans (by standardize; rfl) h.pitch.drum.2.1
  L := Eq.trans (by standardize; rfl) h.pitch.drum.2.2.2.2.2
  mill := mill

end Provisions

end OAI.NumberTheory.EllipticRank.Casting
