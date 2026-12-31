module
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Concrete sites. Saturating chart classes keeps dependencies small;
`Concrete` asserts the saturations redundant. -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open CategoryTheory NumberTheory.Langlands.AG Space

structure GeoFld where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]

instance : CoeSort GeoFld Type := ⟨GeoFld.carrier⟩
attribute [instance] GeoFld.field GeoFld.closed

abbrev GeoFld.of (F : Type) [Field F] [IsAlgClosed F] : GeoFld := ⟨F⟩

section
variable (P : ∀ ⦃X Y : Spc⦄, (X ⟶ Y) → Prop)

def ChartSat {X Y : Spc} (f : X ⟶ Y) : Prop :=
  ∀ (s : Site), (∀ {X Y} (g : X ⟶ Y), P g → s.Chart g) → s.Chart f

abbrev concreteSite {α : Type 1} (X : α → Spc) : Site where
  Chart f := ChartSat P f
  id _ s _ := s.id _
  comp h k s p := s.comp (h s p) (k s p)
  cancel h k s p := s.cancel (h s p) (k s p)
  base_change sq h s p := s.base_change sq (h s p)
  Probe := α
  space := X
end

abbrev zariski := concreteSite (@OpenImm ℤ _) (fun F : GeoFld => spec F)
abbrev etale := concreteSite (@Etale ℤ _) (fun F : GeoFld => spec F)
abbrev properSite := concreteSite (@Proper ℤ _)
  (fun F : {F : GeoFld // CharZero F} => spec F.val)

variable {X Y : Spc} {f : X ⟶ Y}

lemma zarChart (h : OpenImm f) : zariski.Chart f := fun _ p => p f h
lemma etChart (h : Etale f) : etale.Chart f := fun _ p => p f h
lemma properChart (h : Proper f) : properSite.Chart f := fun _ p => p f h

class Concrete : Prop where
  zar {X Y : Spc} {f : X ⟶ Y} : zariski.Chart f → OpenImm f
  et {X Y : Spc} {f : X ⟶ Y} : etale.Chart f → Etale f
  proper {X Y : Spc} {f : X ⟶ Y} : properSite.Chart f → Proper f

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
