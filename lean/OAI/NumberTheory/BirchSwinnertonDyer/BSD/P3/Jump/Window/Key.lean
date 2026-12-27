module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ConsoleBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window

/-!
# The console in a window
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker

namespace Window

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C]
    [Length.Complete C] (W : Window p C)

def key (u : Ori) : Console (Cp p) (End W.V) u :=
  ⟨_, _, Stereo.unpack_laws W.laws u.marker, by simp, u.rev⟩

lemma key_sized (u) : (W.key u).Sized := fun _ h => W.size_freq u h

end Window
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
