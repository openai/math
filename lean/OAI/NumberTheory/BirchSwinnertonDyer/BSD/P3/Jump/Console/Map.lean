module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ConsoleBasic

/-!
# Transport consoles
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace Console
variable {K R S : Type*} [Zero K] [One K] [Inv K] [Ring R] [Ring S] {u : Pitch}
  (k : Console K R u) (f : R →+* S)

def map : Console K S u where
  stereo := ⟨fun b I => f (k.stereo.proj b I), fun b c I => f (k.stereo.repl b c I)⟩
  good := k.good
  laws := {
    proj_eq := fun b I => by simpa [Stereo.tay] using congrArg f (k.laws.proj_eq b I)
    proj_span := fun b => by simp [k.laws.proj_span]
    proj_flip := fun b I => congrArg f (k.laws.proj_flip b I)
    tay_zero := fun b d => congrArg f (k.laws.tay_zero b d)
    tay_absorb := fun b c _ _ h => by simpa [Stereo.tay] using congrArg f (k.laws.tay_absorb b c h)
    tay_absorb' := fun b c _ _ h => by simpa [Stereo.tay] using congrArg f (k.laws.tay_absorb' b c h)
    proj_repl := fun {b} _ _ hi hc => by
      simpa using congrArg f (k.laws.proj_repl (b := b) hi hc)
    repl_proj := fun {b} _ _ hi hc => by
      simpa using congrArg f (k.laws.repl_proj (b := b) hi hc)
    repl_tay := fun {b} _ _ hi hc => by
      simpa [Stereo.tay] using congrArg f (k.laws.repl_tay (b := b) hi hc)
    tay_repl := fun {b} _ _ hi hc => by
      simpa [Stereo.tay] using congrArg f (k.laws.tay_repl (b := b) hi hc)
    repl_flip := fun {b} _ _ hi hc => congrArg f (k.laws.repl_flip (b := b) hi hc)
  }
  one := k.one
  rev := k.rev

lemma Central.map {k : Console K R u} {a} (h : k.Central a) :
    (k.map f).Central (f a) :=
  (k.map f).central_of fun c I => (h _ (k.rewrite_mem c I)).map f

end Console
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
