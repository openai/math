module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HCohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FrDer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HMap

/-!
# Frobenius on cohomology
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

section

variable {K : Type} [Field K] [Countable K]

theorem gal_H (A : Box (spec K)) (p : Pin K) (σ) :
    A.H.gal p σ = (A.gal p σ).H :=
  fly_H _

theorem RawMap.gal {A B : Box (spec K)} (u : A.raw B) (p : Pin K) (σ) (a) :
    B.gal p σ (u p.pt a) = u p.pt (A.gal p σ a) :=
  u.fly ..

end

variable {X Y : Land} {k : Type} [Field k] [Finite k]

theorem Hmap_dcl_frMove (f : X ⟶ spec k) {a b : X ⟶ Y} (e : Frob f ≫ a = b) (A : Box Y) :
    Hmap (dcl (frMove f e A)) = frMove f e A.H := by
  ext x α
  erw [(closed_frMove ..).Hmap_dcl, frMove_apply f e A.H x α, fly_H]
  have h : (closed_frMove f e A).hom x = A.fly (frJet f e x) :=
    Plate.DG.Hom.ext (frMove_apply f e A x)
  rw [h]
  rfl

theorem Hmap_frDer (f : X ⟶ spec k) (A : Box X) :
    Hmap (frDer f A) = frRaw f A.H :=
  Hmap_dcl_frMove f (Category.comp_id _) A

theorem Hmap_frEnd (A : Box (spec k)) : Hmap A.frEnd = A.H.frEndRaw :=
  Hmap_dcl_frMove (𝟙 _) (Frob_over (𝟙 _)) A

theorem Hmap_frEnd_apply (A : Box (spec k)) (p : Pin k) (α) :
    Hmap A.frEnd p.pt α = (A.gal p (fr k)).H α := by
  rw [Hmap_frEnd, frEndRaw_apply, gal_H]
  rfl

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
