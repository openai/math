module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Music
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.BaseChange

/-!
# Specialization of finite cube models

`quasi_specialize` says that the map from a finite free model to the cube
remains a quasi-isomorphism after a continuous change of coefficients.
For an injective vertical differential with finite free cokernel,
`coker_specialize` preserves injectivity and transports a chosen cokernel basis.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord

open Common Common.Hodge

variable {p : Nat.Primes} {R S : Type}
  [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S] [CompleteSpace S]
  {V : CRep ℚ_[p] (Gp p)} (c : Coord V)
  (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
  {a w : R} {a' w' : S}

/-- Specialization of a finite free model is a model. -/
theorem quasi_specialize (ha : σ a = a') (hw : σ w = w')
    {I : Tracks} {M : Music R I} {N : Music S I}
    (i : Music.Map σ.toRingHom M N)
    {f : Trio.Hom M.C (c.cube a w)}
    {g : Trio.Hom N.C (c.cube a' w')}
    (e : ((c.cubeMap σ hσ ha hw).comp f : Trio.Map σ.toRingHom _ _) = g.comp i.m)
    (hf : f.Quasi) :
    g.Quasi := by
  exact CP.quasi_specialize (R := ⟨R⟩) (S := ⟨S⟩) σ hσ c ha hw i e hf

/-- An injective vertical differential with finite free cokernel:
this persists under specialization. -/
theorem coker_specialize (hw : σ w = w') {J : Band} {ι : Type} [Finite ι]
    (h : Function.Injective (c.v w J)) (b : Module.Basis ι R (c.coker w J)) :
    Function.Injective (c.v w' J) ∧
      ∃ b' : Module.Basis ι S (c.coker w' J), ∀ i, c.cokerMap σ hσ hw (b i) = b' i := by
  exact CP.coker_specialize (R := ⟨R⟩) (S := ⟨S⟩) σ hσ c hw h b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
