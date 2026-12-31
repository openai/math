module

public import OAI.NumberTheory.Langlands.DG.Bar.BarSpec
import OAI.NumberTheory.Langlands.DG.Bar.Spec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-- Existence of bar constructions. -/
theorem Bar.spec (C : DGCat.{0}) : Spec C :=
  Bar.spec_words C

namespace DGCat
variable (C : DGCat.{0})

def barData : Bar.Raw C := (Bar.spec C).choose

theorem bar_laws : C.barData.Laws := (Bar.spec C).choose_spec

/-- The bar shape. -/
@[reducible] def bar : Shape := C.barData.K

/-- Universal diagram. -/
@[instance_reducible]
def eta : Diag C.bar C := C.barData.e

def cons {X Y Z} : C.hom Y Z →ₗ[ℚ] C.bar.edge X Y →ₗ[ℚ] C.bar.edge X Z :=
  C.barData.cons

def single {X Y} : C.hom X Y →ₗ[ℚ] C.bar.edge X Y := C.barData.single

def fromBar (K : Shape) : K.Hom C.bar ≃ Diag K C :=
  Equiv.ofBijective (fun r => (r.pull C).obj C.eta) (C.bar_laws.repr K)

end DGCat

namespace Diag
variable {K : Shape} {C : DGCat.{0}}

theorem exists_mapData (f : Diag K C) :
    ∃ x : MapData K C.bar f.ob, (x.out.pull C).obj C.eta = f := by
  obtain ⟨r,rfl⟩ := (C.fromBar K).surjective f
  change ∃ x : MapData K C.bar r.obj, _
  exact ⟨r.asData,rfl⟩

def mapData (f : Diag K C) := (exists_mapData f).choose

end Diag

variable {K L : Shape} {C : DGCat.{0}} (f : Diag K C)

namespace DGCat.Obj

/-- Map classifying a diagram. -/
@[instance_reducible]
def barMap : K.Hom C.bar := (Diag.mapData f).out

theorem barMap_obj : f.barMap.obj = f.ob := rfl

@[simp] theorem pull_eta : (f.barMap.pull C).obj C.eta = f :=
  (Diag.exists_mapData f).choose_spec

theorem eta_barMap {i j} (a : K.edge i j) : C.eta.on (f.barMap.map a) = f.on a := by
  have e : ((f.barMap.pull C).obj C.eta).on a ≍ f.on a := by rw [pull_eta]
  rw [Shape.Hom.pull_on] at e
  exact eq_of_heq e

theorem barMap_injective : Function.Injective (barMap (K := K) (C := C)) := by
  intro f g e
  rw [← f.pull_eta,e,g.pull_eta]

end DGCat.Obj

namespace Shape.Hom

@[simp] theorem barMap_eta (r : K.Hom C.bar) : ((r.pull C).obj C.eta).barMap = r :=
  (C.fromBar K).injective (((r.pull C).obj C.eta).pull_eta)

theorem pull_barMap (r : L.Hom K) :
    ((r.pull C).obj f).barMap = f.barMap.comp r := by
  apply (C.fromBar L).injective
  change (((r.pull C).obj f).barMap.pull C).obj C.eta = ((f.barMap.comp r).pull C).obj C.eta
  rw [comp_pull,Strict.comp_obj,DGCat.Obj.pull_eta,DGCat.Obj.pull_eta]

end Shape.Hom

theorem DGCat.eta_barMap_id (C : DGCat.{0}) : C.eta.barMap = .id C.bar := by
  have h := (Shape.Hom.id C.bar).barMap_eta
  rwa [Shape.Hom.id_pull,Strict.id_obj] at h

end OAI.NumberTheory.Langlands.DG
