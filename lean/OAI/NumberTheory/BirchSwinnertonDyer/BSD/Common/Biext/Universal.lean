module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Adjoint

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
namespace Biext

variable {K L : Type} [Field K] [Field L]
variable {A B C D : AV K} {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS}

namespace Universal

theorem bc (u : P.Universal) (i : K →+* L) :
    Universal (A := A.bc i) (B := B.bc i) (P.bc i) :=
  fun j => u (j.comp i)

theorem lift (u : P.Universal) (Q : Biext C.toGS D.toGS) (f : A.Hom C) :
    ∃! g : D.Hom B, P.IsAdjoint Q f g := u (.id K) Q f

theorem unique (u : P.Universal) {f : A.Hom C} {g g' : D.Hom B}
    (a : P.IsAdjoint Q f g) (b : P.IsAdjoint Q f g') :
    g = g' := (u.lift Q f).unique a b

def adj (u : P.Universal) (Q : Biext C.toGS D.toGS) (f : A.Hom C) : D.Hom B :=
  (u.lift Q f).exists.choose

theorem isAdjoint (u : P.Universal) (Q : Biext C.toGS D.toGS) (f : A.Hom C) :
    P.IsAdjoint Q f (u.adj Q f) := (u.lift Q f).exists.choose_spec

/-- Canonical comparison when the underlying abelian varieties are the same.
The hom goes from u's dual to v's dual. -/
def compare (u : P.Universal) {Q : Biext A.toGS D.toGS} (v : Q.Universal) :
    B.toGS ≅ D.toGS where
  hom := v.adj P (𝟙 _)
  inv := u.adj Q (𝟙 _)
  hom_inv_id := u.unique ((u.isAdjoint Q (𝟙 _)).trans (v.isAdjoint P (𝟙 _))) (.refl _)
  inv_hom_id := v.unique ((v.isAdjoint P (𝟙 _)).trans (u.isAdjoint Q (𝟙 _))) (.refl _)

theorem compare_hom (u : P.Universal) {Q : Biext A.toGS D.toGS} (v : Q.Universal) :
    Q.IsAdjoint P (𝟙 _) (u.compare v).hom := v.isAdjoint ..

theorem compare_inv (u : P.Universal) {Q : Biext A.toGS D.toGS} (v : Q.Universal) :
    P.IsAdjoint Q (𝟙 _) (u.compare v).inv := u.isAdjoint ..

end Universal

namespace IsDuality

theorem bc (u : P.IsDuality) (i : K →+* L) :
    IsDuality (A := A.bc i) (B := B.bc i) (P.bc i) :=
  ⟨Universal.bc u.1 i, Universal.bc u.2 i⟩

theorem flip (u : P.IsDuality) : P.flip.IsDuality := ⟨u.2,u.1⟩

end IsDuality
end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
