module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeutralImpl

/-!
# The identity component

Characterization of the `neutral` construction and functoriality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory Function

variable {K : Type} [Field K] (G : GS K) [G.IsSmooth] [G.FiniteType]

lemma isNeutral : IsNeutral G.neutralι := by
  exact Neron.Impl.isNeutral G

lemma neutralι_injective {S : Type} [CommRing S] (f : K →+* S) :
    Injective (G.neutralι.app f) := by
  exact Neron.Impl.neutralι_injective G f

lemma neutralι_finite_quotient {L : Type} [Field L] (f : K →+* L) :
    Finite (G.pt f ⧸ (G.neutralι.app f).range) := by
  exact Neron.Impl.neutralι_finite_quotient G f

lemma neutralι_lie : Bijective G.neutralι.lie := by
  exact Neron.Impl.neutralι_lie G

instance : G.neutral.IsSmooth := G.isNeutral.smooth
instance : G.neutral.FiniteType := G.isNeutral.finiteType
instance : G.neutral.GeomConnected := G.isNeutral.geomConnected

instance : Mono G.neutralι where
  right_cancellation u v e := hom_ext fun f x =>
    G.neutralι_injective f (by exact congr($(e).app f x))

section
variable {G} {X : GS K} [X.IsSmooth] [X.FiniteType] [X.GeomConnected]

lemma exists_neutralLift (u : X ⟶ G) : ∃ v, v ≫ G.neutralι = u :=
  (G.isNeutral.ump _ inferInstance inferInstance inferInstance).2 u

/-- Lift a map from a geometrically connected group to the identity component. -/
def neutralLift (u : X ⟶ G) : X ⟶ G.neutral :=
  (exists_neutralLift u).choose

@[simp] lemma neutralLift_ι (u : X ⟶ G) :
    neutralLift u ≫ G.neutralι = u :=
  (exists_neutralLift u).choose_spec

end

instance [G.GeomConnected] : IsIso G.neutralι :=
  ⟨neutralLift (𝟙 G),
    (cancel_mono G.neutralι).mp (by simp),
    neutralLift_ι _⟩

variable {G} {H J : GS K} [H.IsSmooth] [H.FiniteType] [J.IsSmooth] [J.FiniteType]

/-- Map on identity components. -/
def neutralMap : (G ⟶ H) →+ (G.neutral ⟶ H.neutral) where
  toFun u := neutralLift (G.neutralι ≫ u)
  map_zero' := (cancel_mono H.neutralι).mp (by simp)
  map_add' u v := (cancel_mono H.neutralι).mp (by simp)

lemma neutralMap_ι (u : G ⟶ H) :
    neutralMap u ≫ H.neutralι = G.neutralι ≫ u :=
  neutralLift_ι _

lemma neutralMap_app {S : Type} [CommRing S] (u : G ⟶ H) (f : K →+* S)
    (x : G.neutral.pt f) :
    H.neutralι.app f ((neutralMap u).app f x) = u.app f (G.neutralι.app f x) :=
  congr($(neutralMap_ι u).app f x)

@[simp] lemma neutralMap_id : neutralMap (𝟙 G) = 𝟙 _ :=
  (cancel_mono G.neutralι).mp (by simp [neutralMap_ι])

lemma neutralMap_comp (u : G ⟶ H) (v : H ⟶ J) :
    neutralMap (u ≫ v) = neutralMap u ≫ neutralMap v := by
  apply (cancel_mono J.neutralι).mp
  rw [neutralMap_ι, Category.assoc, neutralMap_ι, ← Category.assoc (neutralMap u),
    neutralMap_ι, Category.assoc]

def neutralIso (e : G ≅ H) : G.neutral ≅ H.neutral where
  hom := neutralMap e.hom
  inv := neutralMap e.inv
  hom_inv_id := by rw [← neutralMap_comp, e.hom_inv_id, neutralMap_id]
  inv_hom_id := by rw [← neutralMap_comp, e.inv_hom_id, neutralMap_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
