module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.FunctorLES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.UnderH

/-!
# Ports and change of category

Over and under an exact functor, morphisms of localization diagrams
induce morphisms at every port, natural in the original diagram, with
full compatibility along long exact sequence moves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

namespace Plumb

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {ι : Type} {A A' : Type*} [Category* A] [Category* A'] [Abelian A] [Abelian A']
  (F : A ⥤ A')

local notation "Φ" => F.mapHomologicalComplex (ComplexShape.up ℤ)

section
variable [F.Additive]

abbrev map : Plumb ι A ⥤ Plumb ι A' where
  obj X :=
    { G := (Φ).obj X.G
      B := (Φ).obj X.B
      L := fun v => (Φ).obj (X.L v)
      arch := (Φ).map X.arch
      fin := fun v => (Φ).map (X.fin v) }
  map f :=
    { G := (Φ).map f.G
      B := (Φ).map f.B
      L := fun v => (Φ).map (f.L v)
      arch := by rw [← Functor.map_comp, ← Functor.map_comp, f.arch]
      fin := by intro; rw [← Functor.map_comp, ← Functor.map_comp, f.fin] }
  map_id X := by
    apply hom_ext
    · exact (Φ).map_id _
    · exact (Φ).map_id _
    · exact fun v => (Φ).map_id _
  map_comp f g := by
    apply hom_ext
    · exact (Φ).map_comp ..
    · exact (Φ).map_comp ..
    · exact fun v => (Φ).map_comp ..


variable (X : Plumb ι A)

abbrev commD : (Φ).obj X.D ⟶ ((map F).obj X).D :=
  mappingFiber.mapOver F _ _ (𝟙 _) (𝟙 _) (by rw [Category.id_comp, Category.comp_id])

variable [Finite ι]

abbrev commP : (Φ).obj X.P ≅ ((map F).obj X).P :=
  (Φ).mapBiproduct X.L

@[reassoc]
lemma commP_proj (v : ι) :
    (commP F X).hom ≫ ((map F).obj X).proj v = (Φ).map (X.proj v) :=
  biproduct.lift_π _ v

@[reassoc]
lemma incl_commP (v : ι) :
    (Φ).map (X.incl v) ≫ (commP F X).hom = ((map F).obj X).incl v := by
  rw [← cancel_mono (commP F X).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  symm; exact biproduct.ι_desc _ v

@[reassoc]
lemma commP_fin :
    (Φ).map X.tot.fin ≫ (commP F X).hom = ((map F).obj X).tot.fin := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, commP_proj, ← Functor.map_comp, biproduct.lift_π, biproduct.lift_π]

@[reassoc]
lemma comm_loc :
    commD F X ≫ ((map F).obj X).tot.loc = (Φ).map X.tot.loc ≫ (commP F X).hom := by
  rw [Drawers.loc, Drawers.loc, mappingFiber.mapOver_π_assoc,
    Category.id_comp, Functor.map_comp, Category.assoc, commP_fin]

abbrev commC : (Φ).obj X.C ⟶ ((map F).obj X).C :=
  mappingFiber.mapOver F _ _ _ _ (comm_loc F X)


variable {X} {Y : Plumb ι A} (f : X ⟶ Y)

omit [Finite ι] in
@[reassoc]
lemma commD_nat :
    (Φ).map f.D ≫ commD F Y = commD F X ≫ ((map F).map f).D := by
  rw [mappingFiber.map_mapOver, mappingFiber.mapOver_map]
  simp only [Category.id_comp, Category.comp_id]

@[reassoc]
lemma commP_nat :
    (Φ).map f.P ≫ (commP F Y).hom = (commP F X).hom ≫ ((map F).map f).P := by
  apply biproduct.hom_ext; intro v
  rw [Category.assoc, commP_proj, ← Functor.map_comp, biproduct.map_π,
    Functor.map_comp, Category.assoc, biproduct.map_π, commP_proj_assoc]

@[reassoc]
lemma commC_nat :
    (Φ).map f.C ≫ commC F Y = commC F X ≫ ((map F).map f).C := by
  rw [mappingFiber.map_mapOver, mappingFiber.mapOver_map]
  simp only [commD_nat, commP_nat]

/-- Forming a port commutes with additive change of category. -/
abbrev comm (x : Port ι) (X : Plumb ι A) :
    (Φ).obj ((port A x).obj X) ≅ (port A' x).obj ((map F).obj X) :=
  match x with
  | .G => Iso.refl _
  | .B => Iso.refl _
  | .L _ => Iso.refl _
  | .D => asIso (commD F X)
  | .P => commP F X
  | .C => asIso (commC F X)


@[reassoc]
lemma comm_nat (x : Port ι) :
    (Φ).map ((port A x).map f) ≫ (comm F x Y).hom =
      (comm F x X).hom ≫ (port A' x).map ((map F).map f) := by
  cases x
  case D => exact commD_nat F f
  case P => exact commP_nat F f
  case C => exact commC_nat F f
  all_goals exact (Category.comp_id _).trans (Category.id_comp _).symm

def commIso (x : Port ι) : port A x ⋙ Φ ≅ map F ⋙ port A' x :=
  NatIso.ofComponents (comm F x) (fun f => comm_nat F f x)

variable {U V : Plumb ι A'}

/-- Map of ports over F. On the original nodes this reduces to the given component. -/
abbrev over (u : (map F).obj X ⟶ U) (x : Port ι) :
    (Φ).obj ((port A x).obj X) ⟶ (port A' x).obj U :=
  match x with
  | .G => u.G
  | .B => u.B
  | .L v => u.L v
  | .D => commD F X ≫ u.D
  | .P => (commP F X).hom ≫ u.P
  | .C => commC F X ≫ u.C

lemma over_eq (u : (map F).obj X ⟶ U) (x : Port ι) :
    over F u x = (comm F x X).hom ≫ (port A' x).map u := by
  cases x <;> first | rfl | symm; exact Category.id_comp _


/-- Map of ports under F. On the original nodes this reduces to the given component. -/
abbrev under (u : U ⟶ (map F).obj X) (x : Port ι) :
    (port A' x).obj U ⟶ (Φ).obj ((port A x).obj X) :=
  match x with
  | .G => u.G
  | .B => u.B
  | .L v => u.L v
  | .D => u.D ≫ inv (commD F X)
  | .P => u.P ≫ (commP F X).inv
  | .C => u.C ≫ inv (commC F X)

lemma under_eq (u : U ⟶ (map F).obj X) (x : Port ι) :
    under F u x = (port A' x).map u ≫ (comm F x X).inv := by
  cases x <;> first | rfl | symm; exact Category.comp_id _

@[reassoc]
lemma over_natural (g : U ⟶ V)
    (u : (map F).obj X ⟶ U) (v : (map F).obj Y ⟶ V)
    (h : (map F).map f ≫ v = u ≫ g) (x : Port ι) :
    (Φ).map ((port A x).map f) ≫ over F v x =
      over F u x ≫ (port A' x).map g := by
  rw [over_eq, over_eq, comm_nat_assoc, ← Functor.map_comp, h,
    Functor.map_comp, Category.assoc]


@[reassoc]
lemma under_natural (g : U ⟶ V)
    (u : U ⟶ (map F).obj X) (v : V ⟶ (map F).obj Y)
    (h : g ≫ v = u ≫ (map F).map f) (x : Port ι) :
    (port A' x).map g ≫ under F v x =
      under F u x ≫ (Φ).map ((port A x).map f) := by
  rw [under_eq, under_eq, ← cancel_mono (comm F x Y).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, comm_nat, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, h, Functor.map_comp]

end

section
variable [Finite ι] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {i j : ℤ} {x y : Port ι}

@[reassoc]
lemma Move.comm (m : Move x i y j) (X : Plumb ι A) :
    F.map (m.app X) ≫ overH F (comm F y X).hom j =
      overH F (comm F x X).hom i ≫ m.app ((map F).obj X) := by
  cases m with
  | cd =>
    exact mappingFiber.overH_π _ _ _ _ _ (comm_loc F X) _
  | dp =>
    exact overH_square _ _ _ _ _ (comm_loc F X).symm _
  | pc =>
    exact mappingFiber.overH_δ' _ _ _ _ _ (comm_loc F X) _ _ _
  | bd =>
    exact mappingFiber.overH_δ' F X.arch ((map F).obj X).arch (𝟙 _) (𝟙 _)
      (by rw [Category.id_comp, Category.comp_id]) _ _ _
  | lp =>
    apply overH_square
    rw [incl_commP]
    exact (Category.id_comp _).symm

variable {X : Plumb ι A} {U : Plumb ι A'}

@[reassoc]
lemma Move.naturality_over (m : Move x i y j) (u : (map F).obj X ⟶ U) :
    F.map (m.app X) ≫ overH F (over F u y) j =
      overH F (over F u x) i ≫ m.app U := by
  rw [over_eq, over_eq, ← overH_post, ← overH_post, Move.comm_assoc, Category.assoc, m.naturality]

@[reassoc]
lemma Move.naturality_under (m : Move x i y j) (u : U ⟶ (map F).obj X) :
    m.app U ≫ underH F (under F u y) j =
      underH F (under F u x) i ≫ F.map (m.app X) := by
  rw [← cancel_mono (overH F (Plumb.comm F y X).hom j)]
  simp only [Category.assoc, Move.comm, underH_overH, underH_overH_assoc, under_eq,
    Iso.inv_hom_id, Category.comp_id, Move.naturality]

end
section
variable [F.Additive] [Finite ι] {X : Plumb ι A} {U : Plumb ι A'}

lemma quasiIsoAt_over (u : (map F).obj X ⟶ U) (x : Port ι) (i : ℤ) :
    QuasiIsoAt (over F u x) i ↔ QuasiIsoAt ((port A' x).map u) i := by
  rw [over_eq]
  rw [quasiIsoAt_iff_comp_left]

lemma quasiIsoAt_under (u : U ⟶ (map F).obj X) (x : Port ι) (i : ℤ) :
    QuasiIsoAt (under F u x) i ↔ QuasiIsoAt ((port A' x).map u) i := by
  rw [under_eq]
  rw [quasiIsoAt_iff_comp_right]

lemma quasiIso_over (u : (map F).obj X ⟶ U) (x : Port ι) :
    QuasiIso (over F u x) ↔ QuasiIso ((port A' x).map u) := by
  rw [over_eq, quasiIso_iff_comp_left]

lemma quasiIso_under (u : U ⟶ (map F).obj X) (x : Port ι) :
    QuasiIso (under F u x) ↔ QuasiIso ((port A' x).map u) := by
  rw [under_eq, quasiIso_iff_comp_right]

end
end Plumb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
