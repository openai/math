module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinIce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map

/-!
# Integral mark and its finite realization

Interface between arithmetic, geometry and comparison. The map of
primary systems `α : A ⟶ K` (our case: inclusion of Tate in a
Kummer extension) is independent of measurement. At a given prime
and exponent the K coefficients are unramified outside S, so give
a global coefficient; we also have an identification at the source
with a given global coefficient M (roots of unity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest
open Raw P4 Common _root_.CategoryTheory CategoryTheory Limits

variable {S : Finset Nat.Primes}

abbrev Global (S : Finset Nat.Primes) := FRep (GalS ℚ S)

abbrev ab {M N : Global S} (f : M ⟶ N) : M.ab ⟶ N.ab :=
  (FRep.forgetAb _).map f

/-- Map of primary systems used in testing. -/
structure Mark where
  K : Primary
  Q : Primary
  α : Primary.tate.obj ⟶ K.obj
  β : K.obj ⟶ Q.obj
  exact : Coeff.Designated α β

namespace Mark

abbrev A (_P : Mark) := Primary.tate

/-- Global coefficient from K. -/
abbrev book (P : Mark) {p n}
    (h : (P.K.obj.ice p n).obj.UnramOutside (S : Set _)) : Global S :=
  FRep.of ((P.K.obj.ice p n).obj.descend h)


/-- Identification at finite precision. -/
structure Stamp (P : Mark) (p : Nat.Primes) (n : ℕ) (M : Global S) where
  mem : p ∈ S
  unram : (P.K.obj.ice p n).obj.UnramOutside (S : Set _)
  zoom : M.ab ≅ P.A.obj.floe p n
  i : M ⟶ P.book unram
  align : zoom.hom ≫ P.α.floe p n = ab i

namespace Stamp

variable {P : Mark} {p : Nat.Primes} {n : ℕ} {M : Global S} (T : P.Stamp p n M)

abbrev B := P.book T.unram

/-- Effacement in local H¹ at every finite place above S. -/
def Effaces (cost : ℕ) : Prop :=
  ∀ (r : Ref ℚ) (v : FPlace ℚ), v.p ∈ S → cost • (T.i.hom.loc r (.finite v)).H 1 = 0

end Stamp
end Mark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest
