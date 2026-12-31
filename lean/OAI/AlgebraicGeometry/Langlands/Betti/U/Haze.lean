module

public import OAI.AlgebraicGeometry.Langlands.Betti.UAPI
public import OAI.AlgebraicGeometry.Langlands.Betti.U.Roof

/-! Analytic form coefficient. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.U

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space Form

variable {X Y : Spc}

abbrev op (u : X ⟶ spec ℂ) (f : Y ⟶ X) : Over.mk (f ≫ u) ⟶ Over.mk u :=
  Aurora.via (Over.mk u) f

abbrev ray (u : X ⟶ spec ℂ) (f : Y ⟶ X) := An.holo (op u f)

abbrev haze (p : ℕ) : Coeff (spec ℂ) where
  val u := (filCx (An (Over.mk u)) p).cx
  r u f := (pullFilCx (ray u f) p).f
  laws.r_id _ _ _ := val_injective (pull_id _)
  laws.r_r u f g _ _ := val_injective (pull_comp (ray u f) (ray (f ≫ u) g) _).symm

def pair : (haze 0).Pair (haze 0) (haze 0) where
  app _ := (pairCx _).p
  natural u f := pullFilCx_pair (ray u f) _ _

def lower (p) : (haze p).Hom (haze 0) where
  app _ := (inclCx _ p).f
  natural _ _ _ _ := val_injective rfl

lemma res (p) (u : X ⟶ spec ℂ) (v : Y ⟶ spec ℂ) (f : Y ⟶ X) (w : f ≫ u = v) :
    (haze p).res f w = (pullFilCx (An.holo (show Over.mk v ⟶ Over.mk u from Over.homMk f w)) p).f := by
  subst v; rfl

end OAI.AlgebraicGeometry.Langlands.Betti.U
