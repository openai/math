module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.GluingProof


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Subdivision

/-- Any extension satisfying subdivision represents compatible values
on all small receiving stars. -/
lemma receivingUP (hp : Domain b p) (hq : Domain b q) (le : p ≤ q)
    {Y : Subtype q ⥤ C} (h : Subdivision Y) : ReceivingUP Y le := by
  exact Proof.receivingUP hp hq le h

/-- Any morphism into the restriction of a system satisfying subdivision
extends uniquely. -/
lemma morphismUP (hp : Domain b p) (hq : Domain b q) (le : p ≤ q)
    {Y : Subtype q ⥤ C} (h : Subdivision Y) : MorphismUP Y le :=
  MorphismUP.of_receiving (h.receivingUP hp hq le)

theorem exists_extension [HasPullbacks C] (hp : Domain b p)
    {X : Subtype p ⥤ C} (h : Subdivision X) :
    Nonempty (Extension X hp.valid) := by
  exact Proof.exists_extension hp h

def extension [HasPullbacks C] (hp : Domain b p)
    {X : Subtype p ⥤ C} (h : Subdivision X) :
    Extension X hp.valid :=
  Classical.choice (h.exists_extension hp)

end Subdivision

namespace Extension

variable {X Y Z : Subtype p ⥤ C}
variable (hp : Domain b p) (E : Extension X hp.valid) (H : Extension Y hp.valid)

/-- The unique extension of a morphism on the small system. -/
def map (f : X ⟶ Y) : E.wide ⟶ H.wide :=
  ((E.descend_bijective H (H.subdiv.morphismUP hp (.long b) hp.valid)).surjective f).choose

lemma descend_map (f : X ⟶ Y) : E.descend H (E.map hp H f) = f :=
  ((E.descend_bijective H (H.subdiv.morphismUP hp (.long b) hp.valid)).surjective f).choose_spec

lemma map_descend' (f : E.wide ⟶ H.wide) : E.map hp H (E.descend H f) = f :=
  (E.descend_bijective H (H.subdiv.morphismUP hp (.long b) hp.valid)).injective
    (E.descend_map hp H _)

@[reassoc]
lemma map_iso_hom (f : X ⟶ Y) :
    (restrict hp.valid).map (E.map hp H f) ≫ H.iso.hom = E.iso.hom ≫ f := by
  rw [E.map_descend,E.descend_map]

lemma map_id : E.map hp E (𝟙 _) = 𝟙 _ := by rw [← E.descend_id, E.map_descend']

lemma map_comp (K : Extension Z hp.valid) (f : X ⟶ Y) (g : Y ⟶ Z) :
    E.map hp K (f ≫ g) = E.map hp H f ≫ H.map hp K g := by
  apply (E.descend_bijective K (K.subdiv.morphismUP hp (.long b) hp.valid)).injective
  rw [E.descend_comp H K,E.descend_map,E.descend_map,H.descend_map]

def mapIso (f : X ≅ Y) : E.wide ≅ H.wide where
  hom := E.map hp H f.hom
  inv := H.map hp E f.inv
  hom_inv_id := by rw [← E.map_comp,f.hom_inv_id,map_id]
  inv_hom_id := by rw [← H.map_comp,f.inv_hom_id,map_id]

end Extension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
