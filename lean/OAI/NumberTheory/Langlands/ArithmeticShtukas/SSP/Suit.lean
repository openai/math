module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Relay
public import OAI.NumberTheory.Langlands.WireSys.Preamp
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.WireModel

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Annual geometry by amplifying predicates on models. -/

@[expose] section

open WireSys
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {D : ChartBook Ω}
  {k : PackOn D K} {S T : WireSys K}

structure Suit (k : PackOn D K) (S : WireSys K) where
  m : S.Model
  w : Stock m.cat Ω
  scale : w.F.Scales 1
  [sound : w.Sound]
  power : Socket k (⟨m.wire,w⟩ : Case K m.cat Ω)
  full : power.amp.Full
  dance : power.amp.Dances (.id Ω) w.ctrl.storage

attribute [instance] Suit.sound

namespace Suit

variable (s : Suit k S) (t : Suit k T)

abbrev slot : Case K s.m.cat Ω := ⟨s.m.wire,s.w⟩

def amp : S.Amplifier k s.slot.sys := s.power.core.pre s.m.cut

theorem core_full : s.power.core.Full := s.power.full s.full

theorem amp_full : s.amp.Full := s.core_full.pre fun p => s.m.surjective p

def specialize (f : S.Spec T) : s.slot.sys.Spec t.slot.sys :=
  s.amp_full.liftSpec t.amp f

/-- Specialization in terms of the passive slot cuts. -/
theorem specialize_close (f : S.Spec T) (i) {X}
    (p : s.m.wire.wireSys.pred (k.bat i ⊗ₒ X)) :
    (s.specialize t f).sp (s.power.core.close i p) =
      t.power.core.close i (t.m.cut (f.sp (s.m.read p))) := by
  nth_rw 1 [← s.m.cut_read p]
  exact Amplifier.liftSpec_close s.amp_full t.amp f i (s.m.read p)

/-- A gate on a horizontal embedding carrying a relay. -/
structure Stair (e : S.Emb T) where
  gate : Gate s.w t.w
  moves (n) : gate.Moves n n
  relay : Relay s.power t.power gate ((t.m.cut.comp e).comp s.m.read)

end Suit

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
