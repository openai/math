module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Density

/-!
# Packet attached to `Start`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start

variable {p : Nat.Primes} (X : Start p)

def packet : Auto.Packet p where
  val := X.eigen
  odd := X.odd
  nonEis _ h := (X.nonEis (Nat.pos_of_ne_zero h)).mono fun _ hq =>
    ⟨hq.1, by rw [hq.2.1, one_add_one_eq_two]; exact hq.2.2⟩

@[simp] lemma packet_apply (q : Nat.Primes) : X.packet q = X.eigen q := rfl

abbrev H := Auto.H X.packet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
