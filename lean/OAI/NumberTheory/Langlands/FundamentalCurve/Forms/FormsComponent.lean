module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Terminal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Space

/-!
# Components of clocks

Sheafification for `Clock.Path`, initially unrestricted as to vanishing loci.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Opposite Sites

variable {k : Type} [Field k] {R S T : CommAlgCat.{0} k}
variable {D : Display k}

/-- Select a subfamily of gates. -/
def Clock.select {A : Type} [CommRing A] (e : ℕ ↪ ℕ) (x : Clock A) : Clock A where
  mask := x.mask
  r p := x.r (e p)
  detects hpq := x.detects (e.injective.ne hpq)

/-- Data of the sheafification. -/
structure ComponentData (k : Type) [Field k] where
  F : CommAlgCat.{0} k ⥤ Type 1
  send {R : CommAlgCat.{0} k} : Clock R → F.obj R
  natural {R S : CommAlgCat.{0} k} (f : R ⟶ S) (x : Clock R) :
    F.map f (send x) = send (x.map f.hom.toRingHom)
  locus {R : CommAlgCat.{0} k} : F.obj R → ℕ → affOpen (op R)
  select {R : CommAlgCat.{0} k} : (ℕ ↪ ℕ) → F.obj R → F.obj R

section
variable (F : CommAlgCat.{0} k ⥤ Type 1) (D)

/-- Limit a functor to tests. -/
def onTests : D.Psh where
  obj X := F.obj X.unop.base.unop
  map f := F.map (baseMap f.unop).unop
  map_id X := by rw [unop_id, baseMap_id, unop_id, F.map_id]
  map_comp f g := by rw [unop_comp, baseMap_comp, unop_comp, F.map_comp]
end

structure ComponentData.Good (H : ComponentData k) : Prop where
  locus {R : CommAlgCat.{0} k} (x : Clock R) (n) :
    H.locus (H.send x) n = PrimeSpectrum.basicOpen (x.r n)
  locus_map {R S : CommAlgCat.{0} k} (f : R ⟶ S) (c) (n) :
    H.locus (H.F.map f c) n = preimage f.op (H.locus c n)
  select {R : CommAlgCat.{0} k} (x : Clock R) (e) : H.select e (H.send x) = H.send (x.select e)
  select_map {R S : CommAlgCat.{0} k} (f : R ⟶ S) (c) (e) :
    H.select e (H.F.map f c) = H.F.map f (H.select e c)
  locus_select {R : CommAlgCat.{0} k} (c : H.F.obj R) (e n) :
    H.locus (H.select e c) n = H.locus c (e n)
  sheaf (D : Display k) [IsSite D] : Presheaf.IsSheaf D.J (onTests D H.F)
  equal {R : CommAlgCat.{0} k} (x y : Clock R) : H.send x = H.send y ↔
    Locally (terminalTest (op R)) (fun _ f =>
      (x.map (baseMap f).unop.hom.toRingHom).Path
        (y.map (baseMap f).unop.hom.toRingHom))
  hits {R : CommAlgCat.{0} k} (c : H.F.obj R) :
    Locally (terminalTest (op R)) (fun _ f => ∃ x, H.send x = H.F.map (baseMap f).unop c)

variable (k)

instance : Nonempty (ComponentData k) :=
  ⟨⟨(Functor.const _).obj PUnit, fun _ => ⟨⟩, fun _ _ => rfl, fun _ _ => ⊥, fun _ x => x⟩⟩

/-- Interface assumption for the sheafification of components. -/
class HaveComponent : Prop where
  exists_good : ∃ H : ComponentData k, H.Good

@[no_expose] def componentData : ComponentData k :=
  Classical.epsilon ComponentData.Good

theorem componentData_good [HaveComponent k] : (componentData k).Good :=
  Classical.epsilon_spec (HaveComponent.exists_good (k := k))

variable {k}

/-- Sheaf of components of clocks. -/
def Component (R : CommAlgCat.{0} k) : Type 1 := (componentData k).F.obj R

/-- Class of a clock. -/
def Clock.component : Clock R → Component R := (componentData k).send

namespace Component

/-- Pullback. -/
def map (f : R ⟶ S) : Component R → Component S := (componentData k).F.map f

@[simp]
theorem map_id (c : Component R) : map (𝟙 R) c = c :=
  ConcreteCategory.congr_hom ((componentData k).F.map_id _) c

theorem map_comp (f : R ⟶ S) (g : S ⟶ T) (c : Component R) :
    map (f ≫ g) c = map g (map f c) :=
  ConcreteCategory.congr_hom ((componentData k).F.map_comp f g) c

/-- Open complements of vanishing loci of gates. -/
def locus : Component R → ℕ → affOpen (op R) := (componentData k).locus

/-- Select a subfamily of gates. -/
def select : (ℕ ↪ ℕ) → Component R → Component R := (componentData k).select

/-- Components on any display. -/
def presheaf (D : Display k) : D.Psh where
  obj X := Component X.unop.base.unop
  map f := (onTests D (componentData k).F).map f
  map_id X := (onTests D (componentData k).F).map_id X
  map_comp f g := (onTests D (componentData k).F).map_comp f g

theorem presheaf_map {X Y : D.Test} (f : X ⟶ Y) (c) :
    (presheaf D).map f.op c = map (baseMap f).unop c := rfl

variable [HaveComponent k]

theorem isSheaf (D : Display k) [IsSite D] : Presheaf.IsSheaf D.J (presheaf D) :=
  (componentData_good k).sheaf D

theorem locus_map (f : R ⟶ S) (c : Component R) (n) :
    locus (map f c) n = preimage f.op (locus c n) :=
  (componentData_good k).locus_map f c n

theorem select_map (f : R ⟶ S) (c : Component R) (e) :
    select e (map f c) = map f (select e c) :=
  (componentData_good k).select_map f c e

theorem locus_select (c : Component R) (e n) :
    locus (select e c) n = locus c (e n) :=
  (componentData_good k).locus_select c e n

theorem locally (c : Component R) :
    Locally (terminalTest (op R)) (fun _ f =>
      ∃ x, Clock.component x = map (baseMap f).unop c) :=
  (componentData_good k).hits c

end Component

namespace Clock

theorem map_component (x : Clock R) (f : R ⟶ S) :
    x.component.map f = (x.map f.hom.toRingHom).component :=
  (componentData k).natural f x

variable [HaveComponent k]

theorem locus_component (x : Clock R) (n) :
    x.component.locus n = PrimeSpectrum.basicOpen (x.r n) :=
  (componentData_good k).locus x n

theorem select_component (x : Clock R) (e) :
    x.component.select e = (x.select e).component :=
  (componentData_good k).select x e

theorem component_eq (x y : Clock R) : x.component = y.component ↔
    Locally (terminalTest (op R)) (fun _ f =>
      (x.map (baseMap f).unop.hom.toRingHom).Path
        (y.map (baseMap f).unop.hom.toRingHom)) :=
  (componentData_good k).equal x y

theorem Path.component {x y : Clock R} (h : x.Path y) : x.component = y.component :=
  (component_eq _ _).mpr <| Locally.all fun _ _ => h.map _

end Clock

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
