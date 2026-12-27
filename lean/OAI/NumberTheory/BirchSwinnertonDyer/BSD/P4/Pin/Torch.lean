module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinRelay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Laurent testing and frozen band operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
open _root_.CategoryTheory CategoryTheory Opposite P3.Raw Wide

variable (C : Context) (v : Place ℚ)

/-- Inspect a wide system on one Laurent object. -/
@[instance_reducible]
def torch : Wide (Place ℚ) (Curr C) ⥤ Curr C where
  obj X := (X.band v).L
  map f := (f.localMap v).mapL
  map_id _ := Band.Hom.mapL_id _
  map_comp _ _ := Band.Hom.mapL_comp ..

instance : (torch C v).Additive where
  map_add := Band.Hom.mapL_add _ _

instance : (torch C v).Faithful where
  map_injective h := Hom.ext_local _ _ v (Band.Hom.mapL_injective h)

variable {C v} {X Y Z : Ribbon}
variable (p : Nat.Primes) (n : ℕ)
variable (f : (X.wide C).band v ⟶ (Y.wide C).band v)

def blaze :
    ((X.wide C).band v ⟶ (Y.wide C).band v) →+
      ((torch C v).obj (X.freeze C p n) ⟶ (torch C v).obj (Y.freeze C p n)) :=
  AddMonoidHom.mk' (fun f => (Ribbon.freezeLocal p n f).mapL) <| by
    intro g h
    unfold Ribbon.freezeLocal
    erw [Band.Hom.push_add,Band.Hom.mapL_add]

lemma blaze_apply : blaze p n f = (Ribbon.freezeLocal p n f).mapL := rfl

lemma blaze_id : blaze p n (𝟙 ((X.wide C).band v)) = 𝟙 _ := by
  rw [blaze_apply, Ribbon.freezeLocal]
  erw [Band.Hom.push_id,Band.Hom.mapL_id]
  rfl

@[reassoc] lemma blaze_blaze (g : (Y.wide C).band v ⟶ (Z.wide C).band v) :
    blaze p n f ≫ blaze p n g = blaze p n (f ≫ g) := by
  simp only [blaze_apply,Ribbon.freezeLocal]
  erw [← Band.Hom.mapL_comp,← Band.Hom.push_comp]

variable {n} in
@[reassoc] lemma blaze_melt {m} (u : op n ⟶ op m) :
    blaze p n f ≫ (torch C v).map (Y.melt C p u) =
      (torch C v).map (X.melt C p u) ≫ blaze p m f := by
  change (Ribbon.freezeLocal p n f).mapL ≫ Band.Hom.mapL _ =
    Band.Hom.mapL _ ≫ (Ribbon.freezeLocal p m f).mapL
  erw [← Band.Hom.mapL_comp,← Band.Hom.mapL_comp]
  congr 1
  exact Band.pushNat_naturality _ _ _ _ _ f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
