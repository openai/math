module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Affine

/-!
# Promoting packable fabrics to true bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark

namespace VB

universe u v
variable {X Y : QP ℚ} {F G H : Fabric X} {E : VB X}
variable {C : Type u} [Category.{v} C] {D A : C ⥤ Fabric X} {V : C ⥤ VB X}

@[instance_reducible]
def pack (p : F.Pack) : VB X := ofRibbon p.ribbon

def mapPack (p : F.Pack) (q : G.Pack) (f : F ⟶ G) : pack p ⟶ pack q :=
  mapRibbon p.ribbon q.ribbon f.polish

def unwrap (p : F.Pack) : (pack p).fabric ⟶ F :=
  (fabricRibbon p.ribbon).hom ≫ F.glean

theorem unwrap_natural (p : F.Pack) (q : G.Pack) (f : F ⟶ G) :
    (mapPack p q f).fabric ≫ unwrap q = unwrap p ≫ f := by
  change ((fabricRibbon _).hom ≫ f.polish ≫ (fabricRibbon _).inv) ≫ _ = _
  rw [unwrap,unwrap,Category.assoc,Category.assoc,Category.assoc,
      Iso.inv_hom_id_assoc,Fabric.polish_glean]

theorem clean_unwrap (p : F.Pack) : Fabric.Clean (unwrap p) :=
  (Fabric.clean_iso _).comp F.clean_glean

def fromPack (p : F.Pack) (f : E.fabric ⟶ F) : E ⟶ pack p :=
  Hom.ofFabric (Fabric.rise E.ribbon f ≫ (fabricRibbon p.ribbon).inv)

@[reassoc] theorem fromPack_unwrap (p : F.Pack) (f : E.fabric ⟶ F) :
    (fromPack p f).fabric ≫ unwrap p = f := by
  change (Fabric.rise _ _ ≫ (fabricRibbon _).inv) ≫ _ = _
  rw [unwrap,Category.assoc,Iso.inv_hom_id_assoc,Fabric.rise_glean]

theorem fromPack_iso (p : F.Pack) {f : E.fabric ⟶ F} (h : Fabric.Clean f) :
    IsIso (fromPack p f) := by
  have := Fabric.rise_iso E.ribbon h
  have : IsIso ((toFabric X).map (fromPack p f)) :=
    inferInstanceAs (IsIso (Fabric.rise E.ribbon f ≫ (fabricRibbon p.ribbon).inv))
  exact isIso_of_reflects_iso _ (toFabric X)

theorem unwrap_ext {p : F.Pack} {f g : E ⟶ pack p}
    (h : f.fabric ≫ unwrap p = g.fabric ≫ unwrap p) : f = g :=
  (toFabric X).map_injective (E.ribbon.cancel (clean_unwrap p).1 h)

theorem short_mapPack (p : F.Pack) (q : G.Pack) (r : H.Pack) (f : F ⟶ G) (g : G ⟶ H) :
    Short (mapPack p q f) (mapPack q r g) ↔ Fabric.Short f g :=
  short_fabric.symm.trans (Fabric.clean_short (clean_unwrap p)
    (clean_unwrap q) (clean_unwrap r) (unwrap_natural p q f) (unwrap_natural q r g))

theorem isZero_iff_null : Limits.IsZero E ↔ E.fabric.Null := by
  rw [isZero_iff, E.ribbon.null]
  exact forall_congr' fun x ↦ Module.finrank_zero_iff (M := E.fiber x)

theorem isZero_pack (p : F.Pack) : Limits.IsZero (pack p) ↔ F.Null :=
  isZero_iff_null.trans (clean_unwrap p).null

theorem mapPack_comp (p : F.Pack) (q : G.Pack) (r : H.Pack) (f : F ⟶ G) (g : G ⟶ H) :
    mapPack p r (f ≫ g) = mapPack p q f ≫ mapPack q r g := by
  apply unwrap_ext
  change _ = ((mapPack p q f).fabric ≫ (mapPack q r g).fabric) ≫ _
  rw [unwrap_natural,Category.assoc, unwrap_natural,←Category.assoc,←Category.assoc,
    unwrap_natural]

@[instance_reducible]
def packaging (D : C ⥤ Fabric X) (p : ∀ i, (D.obj i).Pack) : C ⥤ VB X :=
  ofRibbons (D ⋙ Fabric.polishing X) (fun i ↦ (p i).ribbon)

variable (p : ∀ i, (D.obj i).Pack)

def unwrapping : packaging D p ⋙ toFabric X ⟶ D where
  app i := unwrap (p i)
  naturality _ _ f := unwrap_natural (p _) (p _) (D.map f)

def mapPackaging (q : ∀ i, (A.obj i).Pack) (η : D ⟶ A) :
    packaging D p ⟶ packaging A q where
  app i := mapPack (p i) (q i) (η.app i)
  naturality i j f := by
    change mapPack _ _ (D.map f) ≫ _ = _ ≫ mapPack _ _ (A.map f)
    rw [← mapPack_comp, ←mapPack_comp, η.naturality]

def fromPackaging (η : V ⋙ toFabric X ⟶ D) : V ⟶ packaging D p where
  app i := fromPack (p i) (η.app i)
  naturality i j f := by
    apply unwrap_ext
    change (((V ⋙ toFabric X).map f) ≫ (fromPack _ _).fabric) ≫ _ =
      ((fromPack _ _).fabric ≫ (mapPack _ _ (D.map f)).fabric) ≫ _
    erw [Category.assoc,fromPack_unwrap,η.naturality,Category.assoc,
      unwrap_natural,fromPack_unwrap_assoc]

def fromPackagingIso (η : V ⋙ toFabric X ⟶ D)
    (h : ∀ i, Fabric.Clean (η.app i)) : V ≅ packaging D p :=
  have : ∀ i, IsIso ((fromPackaging p η).app i) := fun i ↦ fromPack_iso (p i) (h i)
  have := NatIso.isIso_of_isIso_app (fromPackaging p η)
  asIso (fromPackaging p η)

/-- Compatibility of VB packaging with restriction. -/
def packagingPull (u : Y ⟶ X) [AlgebraicGeometry.IsOpenImmersion u.hom.scheme.left] :
    packaging D p ⋙ pulling u ≅
      packaging (D ⋙ Fabric.pulling u) (fun i ↦ (p i).pull u) :=
  fromPackagingIso _
    ((Functor.whiskerLeft (packaging D p) (fabricPullNat u).hom) ≫
      Functor.whiskerRight (unwrapping p) (Fabric.pulling u))
    (fun i ↦ (Fabric.clean_iso ((pack (p i)).fabricPull u).hom).comp ((clean_unwrap (p i)).pull u))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
