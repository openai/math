module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicContinuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalPts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CRep

/-!
# Continuous Tate representations
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct
namespace BSD.Common

variable {K : Type} [Field K]

instance (p : Nat.Primes) (A : Type*) [AddCommGroup A]
    [Module.Finite ℤ_[p] (Tate p A)] : IsModuleTopology ℤ_[p] (Tate p A) := by
  apply IsModuleTopology.of_compact

instance (p : Nat.Primes) (A : Type*) [AddCommGroup A]
    [Module.Finite ℤ_[p] (Tate p A)] : CompactSpace (Tate p A) :=
  Module.Finite.compactSpace ℤ_[p] _

open scoped BSD.ModuleTop in
instance (p : Nat.Primes) (A : Type*) [AddCommGroup A]
    [Module.Finite ℤ_[p] (Tate p A)] : T2Space (ℚ_[p] ⊗[ℤ_[p]] Tate p A) :=
  IsModuleTopology.t2Space_of_free ℚ_[p] _

namespace GS

section Integral

variable (G : GS K) [G.LocallyFiniteType] (p : Nat.Primes)

abbrev torsGal (n : ℕ) : CRep ℤ (GalAbs K) := G.galPts.ctors n

/-- Tp as a bundled continuous representation. Also agrees with
`G.galPts.tate p` (but reduces directly to Tp, ρT). -/
abbrev TpRep : CRep ℤ_[p] (GalAbs K) :=
  CRep.of (G.ρT p) (by exact (G.galPts.tate p).cont)

lemma TpRep_eq_tate : G.TpRep p = G.galPts.tate p := rfl

/-- Bridge if abstracting over galPts. -/
def galTateIso : G.galPts.tate p ≅ G.TpRep p :=
  Iso.refl _

lemma galTateIso_hom_apply (x : G.galPts.tate p) (n : ℕ) :
    (G.galTateIso p).hom x n = G.galPtsEquiv (x n) := rfl

lemma galTateIso_inv_apply (x : G.Tp p) (n : ℕ) :
    (G.galTateIso p).inv x n = G.galPtsEquiv.symm (x n) := rfl

/-- Projection on the n-th layer, valued at torsion of galPts. -/
def galProj (n : ℕ) : G.TpRep p ⟶ G.galPts.ctorsP p n :=
  G.galPts.tateProj p n

lemma galProj_val (n : ℕ) (x : G.Tp p) :
    G.galPtsEquiv (G.galProj p n x : G.galPts) = x n := rfl

variable {G} {H : GS K} [H.LocallyFiniteType]

def NatHom.onTpRep (f : G ⟶ H) : G.TpRep p ⟶ H.TpRep p where
  hom := f.onTp p
  comm := onTp_intertwines p f
  cont := (f.onGalPts.tate p).cont

@[simp] lemma onTpRep_hom (f : G ⟶ H) : (f.onTpRep p).hom = f.onTp p := rfl

end Integral

instance (G : GS K) [G.FiniteType] [G.IsSmooth] (n : ℕ) [NeZero (n : K)] :
    Finite (ntors G.galPts n) :=
  inferInstanceAs (Finite (ntors (G.pts (AlgebraicClosure K)) n))

lemma galProj_surjective (G : GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
    (p : Nat.Primes) [NeZero (p.val : K)] (n : ℕ) :
    Function.Surjective (G.galProj p n) :=
  G.surjective_proj p n

variable (G : GS K) [G.LocallyFiniteType] (p : Nat.Primes)
  [Module.Finite ℤ_[p] (G.Tp p)]

/-- Vp as a bundled continuous representation (topology as in `CRep/CRep.lean`). -/
abbrev VpRep : CRep ℚ_[p] (GalAbs K) :=
  (G.TpRep p).baseChange ℚ_[p]

variable {G} {H : GS K} [H.LocallyFiniteType] [Module.Finite ℤ_[p] (H.Tp p)]

def NatHom.onVpRep (f : G ⟶ H) : G.VpRep p ⟶ H.VpRep p :=
  (f.onTpRep p).baseChange ℚ_[p]

@[simp] lemma onVpRep_hom (f : G ⟶ H) : (f.onVpRep p).hom = f.onVp p := rfl

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
