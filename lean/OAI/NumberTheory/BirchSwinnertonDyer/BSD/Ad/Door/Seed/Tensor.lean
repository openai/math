module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Tensor

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
open BSD.Common.TruncPath VHS
open scoped Kronecker

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (s : Seed L t a ι) (r : Seed L t a κ)

def tensor : Seed L t a (ι × κ) where
  toSystem := s.toSystem.tensor r.toSystem
  gal := kronHom.comp (s.gal.prod r.gal)
  auxGal := kronHom.comp (s.auxGal.prod r.auxGal)
  arith := s.arith.tensor r.arith

lemma tensor_toSystem : (s.tensor r).toSystem = s.toSystem.tensor r.toSystem := rfl

lemma tensor_F (u : Univ t.base) :
    (s.tensor r).F u = tensorFil (s.F u) (r.F u) := rfl

lemma tensor_w : (s.tensor r).w = tensorWeight s.w r.w := rfl

lemma tensor_M (γ : Loop t.base) : (s.tensor r).M γ = s.M γ ⊗ₖ r.M γ := rfl

lemma tensor_gal (g : L.G) : (s.tensor r).gal g = s.gal g ⊗ₖ r.gal g := rfl

lemma tensor_auxGal (g : L.G) : (s.tensor r).auxGal g = s.auxGal g ⊗ₖ r.auxGal g := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seed
