module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface

/-!
# Global and local table coefficients

Use `CRep.table χ`, functions from a finite quotient to the input module;
level diagrams move towards refinement. Our categories of finite local
and finite admissible global coefficients present all such coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Layers

open BSDSpec.Laurent.Layers Replay Cascade Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
open Spec.Hub


variable {G : Type} [Group G] [TopologicalSpace G]

/-- The common closure properties of the coefficient categories we'll use. -/
structure Collection (P : ObjectProperty (CRep ℤ G)) : Prop where
  finite (M : P.FullSubcategory) : finiteRep G M.obj
  tables (M : P.FullSubcategory)
    {J : Type} [Group J] [TopologicalSpace J] [DiscreteTopology J] [Finite J]
    (χ : G →ₜ* J) : P (M.obj.table χ) ∧ P (M.obj.tableQ χ)

lemma localCollection (G : Type) [Group G] [TopologicalSpace G] :
    Collection (finiteRep G) where
  finite M := M.property
  tables _ := fun _ => ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

lemma globalCollection (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :
    Collection (gproperty K S ℤ) where
  finite _ := ⟨inferInstance, inferInstance⟩
  tables M := fun χ =>
    ⟨⟨inferInstance, M.obj.admissible_table χ (EFin.adm M)⟩,
      inferInstance, M.obj.admissible_tableQ χ (EFin.adm M)⟩

namespace Collection

variable {P : ObjectProperty (CRep ℤ G)} (h : Collection P)

/-! ### Rack and coefficient views -/

abbrev see (M : P.FullSubcategory) : FRep G := ⟨M.obj, h.finite M⟩

def lens : Lens P.FullSubcategory G where
  obj M := coeff (h.see M)
  map f := unarrow ⟨f.hom⟩
  ff M N := by
    let i : (coeff (h.see M)).Map (coeff (h.see N)) → (M ⟶ N) :=
      fun a ↦ ⟨(arrow a).hom⟩
    exact Function.bijective_iff_has_inverse.mpr ⟨i, fun _ ↦ rfl, fun _ ↦ rfl⟩
  id _ := rfl
  comp _ _ := rfl
  add _ _ := rfl

end Collection

abbrev localCat (v : SPlace K S) := FRep (GalAbs v.val.Completion)

abbrev eRes (S : Finset Nat.Primes) (r : Ref K) (v : SPlace K S) :
    EFin K S ℤ ⥤ localCat v :=
  EFin.raw K S ⋙ FRep.resFunctor (GalS.loc S r v.val)

def eRack (S : Finset Nat.Primes) (r : Ref K) :
    Rack S (fun v : SPlace K S => GalS.loc S r v.val) (eRes S r) where
  globalView := (globalCollection K S).lens
  localView _ := (localCollection _).lens
  home M := M.adm
  coversHome M h := ⟨⟨(rep M).obj, inferInstance, h⟩, rfl⟩
  coversLocal _ M := ⟨rep M, rfl⟩
  passport _ _ := BSDSpec.Laurent.Impact.Coeff.ident _
  passport_bij _ _ := Function.bijective_id
  passport_natural _ := fun _ => rfl

namespace Collection

variable {P : ObjectProperty (CRep ℤ G)} (h : Collection P)

/-! ### One layer -/

section

variable {J : Type} [Group J] [TopologicalSpace J] [DiscreteTopology J] [Finite J]
  (χ : G →ₜ* J)

def tablesB : P.FullSubcategory ⥤ P.FullSubcategory where
  obj M := ⟨M.obj.table χ, (h.tables M χ).1⟩
  map f := ⟨f.hom.table χ⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def tablesQ : P.FullSubcategory ⥤ P.FullSubcategory where
  obj M := ⟨M.obj.tableQ χ, (h.tables M χ).2⟩
  map f := ⟨f.hom.tableQ χ⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def layer : Layer P.FullSubcategory where
  B := h.tablesB χ
  Q := h.tablesQ χ
  addB := ⟨by intros; rfl⟩
  addQ := ⟨by intros; rfl⟩
  η := { app := fun M ↦ ⟨M.obj.tableUnit χ⟩
         naturality := fun _ _ _ ↦ rfl }
  π := { app := fun M ↦ ⟨M.obj.tableπ χ⟩
         naturality := fun _ _ f ↦ P.hom_ext
           (CRep.tableπ_map χ χ f.hom (.id _) (fun _ ↦ rfl)).symm }
  zero M := P.hom_ext (M.obj.tableSES χ).zero

end

/-! ### Towards refinement -/

def refineIndex {m n : (Level G)ᵒᵖ} (p : m ⟶ n) :
    G ⧸ n.unop.toSubgroup →* G ⧸ m.unop.toSubgroup :=
  QuotientGroup.map _ _ (MonoidHom.id _) (fun _ hx => leOfHom p.unop hx)

variable [IsTopologicalGroup G] [CompactSpace G]

abbrev tier (n : (Level G)ᵒᵖ) : Layer P.FullSubcategory :=
  h.layer n.unop.quotient

def inflateB {m n : (Level G)ᵒᵖ} (p : m ⟶ n) : (h.tier m).B ⟶ (h.tier n).B where
  app M := ⟨CRep.Hom.tableMap _ _ (𝟙 M.obj) (refineIndex p) (fun _ ↦ rfl)⟩
  naturality _ _ _ := rfl

def inflateQ {m n : (Level G)ᵒᵖ} (p : m ⟶ n) : (h.tier m).Q ⟶ (h.tier n).Q where
  app M := ⟨CRep.Hom.tableQMap _ _ (𝟙 M.obj) (refineIndex p) (fun _ ↦ rfl)⟩
  naturality _ _ _ := rfl

def systemB : (Level G)ᵒᵖ ⥤ P.FullSubcategory ⥤ P.FullSubcategory where
  obj n := (h.tier n).B
  map := h.inflateB
  map_id n := NatTrans.ext (funext fun _ ↦ P.hom_ext <| CRep.hom_ext fun _ ↦ funext fun a => by
    obtain ⟨g,rfl⟩ := n.unop.quotient_surjective a
    rfl)
  map_comp {i j k} _ _ := NatTrans.ext (funext fun _ ↦ P.hom_ext <|
    CRep.hom_ext fun _ ↦ funext fun a => by
      obtain ⟨g,rfl⟩ := k.unop.quotient_surjective a
      rfl)

def systemQ : (Level G)ᵒᵖ ⥤ P.FullSubcategory ⥤ P.FullSubcategory where
  obj n := (h.tier n).Q
  map := h.inflateQ
  map_id n := NatTrans.ext (funext fun _ ↦ P.hom_ext <|
    CRep.hom_ext fun _ ↦ Subtype.ext <| funext fun a => by
      obtain ⟨g,rfl⟩ := n.unop.quotient_surjective a
      rfl)
  map_comp {i j k} _ _ := NatTrans.ext (funext fun _ ↦ P.hom_ext <|
    CRep.hom_ext fun _ ↦ Subtype.ext <| funext fun a => by
      obtain ⟨g,rfl⟩ := k.unop.quotient_surjective a
      rfl)

def table : Table h.lens where
  B := h.systemB
  out := h.systemQ
  unit := { app := fun n ↦ (h.tier n).η
            naturality := fun _ _ _ ↦ rfl }
  project := {
    app := fun n ↦ (h.tier n).π
    naturality := fun m n p ↦ NatTrans.ext (funext fun M ↦ P.hom_ext
      (CRep.tableπ_map _ _ (𝟙 M.obj) (refineIndex p) (fun _ ↦ rfl)).symm) }
  ses n M := ses_iff.mpr <| by
    have e := M.obj.tableSES n.unop.quotient
    exact .of_module e.injective e.exact e.surjective
  slot _ _ := AddEquiv.refl _
  act _ _ _ _ _ := rfl
  diag _ _ _ _ := rfl
  natural _ := fun _ _ _ ↦ rfl
  inflate _ _ _ _ := rfl

end Collection

variable (S)

/-- Global admissible layer with one index module (also for the periodic step). -/
def mapLayer {J : Type} [Group J] [TopologicalSpace J] [DiscreteTopology J] [Finite J]
    (χ : GalS K S →ₜ* J) :
    Layer (EFin K S ℤ) :=
  (globalCollection K S).layer χ

def eOrbit (r : Ref K) : Table (eRack S r).globalView :=
  (globalCollection K S).table

def eBranch (r : Ref K) (v : SPlace K S) : Table ((eRack S r).localView v) :=
  (localCollection _).table

end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
