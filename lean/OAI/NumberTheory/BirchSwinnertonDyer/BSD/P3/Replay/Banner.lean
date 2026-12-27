module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Indices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Engine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Banners: coefficients for localization diagrams

We work on any shape over a system `F` of profinite groups and
maps going the other way (`Scene`). A banner has a representation
at each vertex and a semilinear arrow over each shape arrow. This lets us
do diagrammatic constructions uniformly even over localization arrows.

`Scene.C` is ordinary cochains with all the induced maps.
`Loc` applies to a complex of banners; the headline complex will be
the pointwise totalization of this localization bicomplex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common


/-- Diagram of groups. -/
structure Scene (J : Type*) [Category* J] where
  grp : J → PG
  φ {i j : J} (f : i ⟶ j) : grp j →ₜ* grp i
  id (i : J) : φ (𝟙 i) = .id _
  comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) : φ (f ≫ g) = (φ f).comp (φ g)
  thin {i j : J} (f g : i ⟶ j) : φ f = φ g

/-- Finite discrete coefficient, order supported in S. -/
def Good (S : Finset Nat.Primes) {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (M : CRep R G) : Prop :=
  DiscreteTopology M ∧ Admissible S M

variable {J : Type*} [Category* J]

/-- Coefficient banner. With parameter `some S`, require finite discrete
and admissible; `none` unrestricted. -/
structure Banner (F : Scene J) (R : Type) [CommRing R] (s : Option (Finset Nat.Primes)) where
  obj (i : J) : CRep R (F.grp i)
  map {i j : J} (f : i ⟶ j) : (obj i).res (F.φ f) ⟶ obj j

  map_id (i : J) (x : obj i) : map (𝟙 i) x = x
  map_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (x : obj i) :
    map (f ≫ g) x = map g (map f x)
  good' (S : Finset Nat.Primes) (h : s = some S) (i : J) : Good S (obj i)

variable {F : Scene J} {R : Type} [CommRing R]
    {s : Option (Finset Nat.Primes)} {S : Finset Nat.Primes}

namespace Banner

lemma good (M : Banner F R (some S)) (i : J) : Good S (M.obj i) :=
  M.good' S rfl i

instance disc (M : Banner F R (some S)) (i : J) : DiscreteTopology (M.obj i) :=
  (M.good i).1

lemma adm (M : Banner F R (some S)) (i : J) : Admissible S (M.obj i) :=
  (M.good i).2

instance finite (M : Banner F R (some S)) (i : J) : Finite (M.obj i) :=
  (M.adm i).finite


def homs (M N : Banner F R s) : AddSubgroup (∀ i, M.obj i ⟶ N.obj i) where
  carrier := { u | ∀ (i j : J) (f : i ⟶ j) (x : M.obj i),
    u j (M.map f x) = N.map f (u i x) }
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i j f x
    simp [hu i j f, hv i j f]
  neg_mem' := by
    intro u hu i j f x
    simp [hu i j f]

/-- Morphisms of banners. -/
def Hom (M N : Banner F R s) := ↥(homs M N)

variable {M N : Banner F R s}

abbrev Hom.app (u : Hom M N) (i : J) : M.obj i ⟶ N.obj i :=
  u.1 i

lemma Hom.comm (u : Hom M N) {i j : J} (f : i ⟶ j) (x : M.obj i) :
    u.app j (M.map f x) = N.map f (u.app i x) :=
  u.2 i j f x

instance : Category (Banner F R s) where
  Hom := Hom
  id _ := ⟨fun _ ↦ 𝟙 _, fun _ _ _ _ ↦ rfl⟩
  comp u v := ⟨fun i ↦ u.app i ≫ v.app i, fun _ j f x ↦
    (congrArg (v.app j) (u.comm f x)).trans (v.comm f _)⟩

@[ext]
lemma ext {u v : M ⟶ N} (h : ∀ i, u.app i = v.app i) : u = v :=
  Subtype.ext (funext h)


instance : AddCommGroup (M ⟶ N) :=
  inferInstanceAs <| AddCommGroup (homs M N)

instance : Preadditive (Banner F R s) where
  add_comp _ _ _ _ _ _ := ext fun _ ↦ Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := ext fun _ ↦ Preadditive.comp_add ..

variable (F R s)

abbrev evalAt (i : J) : Banner F R s ⥤ CRep R (F.grp i) where
  obj M := M.obj i
  map f := f.app i

instance (i : J) : (evalAt F R s i).Additive :=
  ⟨by intros; rfl⟩

def nil : Banner F R s where
  obj i := CRep.ofDiscrete (W := Unit) 1 (by simp)
  map _ := 0
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  good' S _ _ := by
    exact ⟨inferInstance, show Admissible S Unit by
      simpa only [Admissible, Nat.card_unique] using SupportedOn.one⟩

instance : HasZeroObject (Banner F R s) :=
  ⟨nil F R s, (IsZero.iff_id_eq_zero _).mpr
    (ext fun _ ↦ CRep.hom_ext fun _ ↦ rfl)⟩


end Banner

/-- Quiet vertex. -/
abbrev Quiet (i : J) (M : Banner F R s) : Prop :=
  Subsingleton (M.obj i)

lemma quiet_iff (i : J) (M : Banner F R s) : Quiet i M ↔ IsZero (M.obj i) := by
  rw [IsZero.iff_id_eq_zero]
  exact ⟨fun h ↦ CRep.hom_ext fun _ ↦ h.elim .., fun h ↦
    let z (x : M.obj i) : x = 0 := congrArg (fun u ↦ u.hom x) h
    ⟨fun x y ↦ (z x).trans (z y).symm⟩⟩

lemma quiet_of_isZero {M : Banner F R s} (h : IsZero M) (i : J) : Quiet i M :=
  (quiet_iff ..).mpr <| (Banner.evalAt F R s i).map_isZero h


/-! Localization engine. -/

section

variable {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']
  {M : CRep R G} {M' : CRep R G'}

lemma map_congr {φ ψ : G' →ₜ* G} {f : M.res φ ⟶ M'} {g : M.res ψ ⟶ M'}
    (hφ : φ = ψ) (hf : ∀ x : M, f x = g x) :
    CRep.map φ f = CRep.map ψ g := by
  subst ψ
  rw [show f=g from CRep.hom_ext hf]

end

namespace Banner


/-- Ordinary cochains. -/
def cochains (M : Banner F R s) : ChDiagram J (ModuleCat R) where
  obj i := (M.obj i).cochains
  map f := CRep.map (F.φ f) (M.map f)
  map_id i := by rw [← CRep.map_id]; exact map_congr (F.id i) (M.map_id i)
  map_comp f g := by rw [← CRep.map_comp]; exact map_congr (F.comp f g) (M.map_comp f g)

variable (F R s)

def cochainsFun : Banner F R s ⥤ ChDiagram J (ModuleCat R) where
  obj M := M.cochains
  map u := {
    app i := (u.app i).cochains
    naturality _ _ f := by
      dsimp only [cochains, CRep.Hom.cochains]
      rw [← CRep.map_comp, ← CRep.map_comp]
      exact map_congr rfl (u.comm f)
  }
  map_id M := NatTrans.ext (funext fun i ↦ (CRep.cochainsFunctor _ _).map_id (M.obj i))
  map_comp u v := NatTrans.ext
    (funext fun i ↦ (CRep.cochainsFunctor _ _).map_comp (u.app i) (v.app i))

instance : (cochainsFun F R s).Additive :=
  ⟨fun {_ _ u v} ↦ NatTrans.ext
    (funext fun i ↦ (CRep.cochainsFunctor _ _).map_add (f := u.app i) (g := v.app i))⟩


end Banner

abbrev Modules (R : Type) [CommRing R] := ModuleCat.{0} R

variable (F R s) in
/-- Localization engine. -/
def Scene.C : Engine (Banner F R s) (J ⥤ Modules R) where
  F := Banner.cochainsFun F R s ⋙ pack _ _
  add := inferInstance
  ge _ := (isStrictlyGE_iff _ _).mpr (fun _ hi ↦
    (Functor.isZero_iff _).mpr (fun _ ↦ CRep.cochains_isZero_neg hi))

/-- Localization bicomplex. Horizontal: coefficient complex.
Vertical: ordinary cochains of the coefficient at that vertex. -/
def Loc (X : CochainComplex (Banner F R s) ℤ) : Grid J (Modules R) :=
  (F.C R s).bi.obj X

/-- Bounds by vertex. -/
def Band (a b : J → ℤ) (X : CochainComplex (Banner F R s) ℤ) : Prop :=
  ∀ j i, i < a j ∨ b j < i → Quiet j (X.X i)

variable {a b : J → ℤ} {X : CochainComplex (Banner F R s) ℤ}

lemma Band.gate {D : Type*} [Category* D] [Abelian D] (h : Band a b X)
    (E : Engine (Banner F R s) (J ⥤ D))
    (q : ∀ j, E.Holds (Quiet j) (nullAt (ev D j))) :
    Gate a (E.bi.obj X) :=
  fun j i k r ↦ r.elim
    (fun hi ↦ q j _ (h j i (.inl hi)) k)
    (fun hk ↦ (ev D j).map_isZero (E.geX _ k hk))


namespace Scene
variable (F R s)

/-- Engine homology computed pointwise. -/
def Hiso (M : Banner F R s) (i : ℤ) (j : J) :
    (((F.C R s).F.obj M).homology i).obj j ≅ (M.obj j).H i :=
  (splitHObj i ((F.C R s).F.obj M)).app j

lemma quiet (j : J) : (F.C R s).Holds (Quiet j) (nullAt (ev _ j)) :=
  fun M h i ↦ (eval _ _ i).map_isZero
    ((CRep.cochainsFunctor _ _).map_isZero ((quiet_iff j M).mp h))

attribute [local instance] Abelian.hasFiniteBiproducts

lemma quietH (j : J) :
    (center (F.C R s).H).Holds (Quiet j) (nullAt (ev _ j)) :=
  Engine.Holds.at_center _ <| fun M h ↦
    ((CRep.HFunctor _ _ 0).map_isZero ((quiet_iff j M).mp h)).of_iso
      (F.Hiso R s M 0 j)

end Scene

lemma Band.loc (h : Band a b X) : Gate a (Loc X) :=
  h.gate (F.C R s) (F.quiet R s)

/-- Localization complex: pointwise totalization. -/
abbrev localization (h : Band a b X) : ChDiagram J (Modules R) :=
  h.loc.collapse


variable {I : Type*} [Category* I]

abbrev Scene.reindex (F : Scene J) (p : I ⥤ J) : Scene I where
  grp i := F.grp (p.obj i)
  φ f := F.φ (p.map f)
  id i := by rw [p.map_id, F.id]
  comp f g := by rw [p.map_comp, F.comp]
  thin _ _ := F.thin _ _

/-! Indexing shapes for simultaneous recovery. -/

abbrev Above (j : J) := {i : J // Nonempty (i ⟶ j)}

class FinitePast (J : Type*) [Category* J] : Prop where
  finite (j : J) : Finite (Above j)

attribute [instance] FinitePast.finite

instance [Finite J] : FinitePast J := ⟨fun _ ↦ inferInstance⟩

instance [FinitePast I] [FinitePast J] : FinitePast (I × J) where
  finite ij := by
    let f : Above ij → Above ij.1 × Above ij.2 :=
      fun x ↦ (⟨x.1.1, x.2.map fun s ↦ s.1⟩, ⟨x.1.2, x.2.map fun s ↦ s.2⟩)
    exact Finite.of_injective f fun _ _ h ↦ Subtype.ext <| Prod.ext
      (congrArg (fun x ↦ x.1.val) h) (congrArg (fun x ↦ x.2.val) h)


/-- Shape for retaining **all** arrows (including squares giving
boundary roofs) simultaneously even for an infinite family.
At each slot of a finite shelf we place a copy of the indicated
object. On each shelf retain all arrows between its objects.
And include arrows to copies on larger shelves (over the identity),
so the copies produced in any simultaneous recovery are identified
by quasi-isomorphisms there. -/
structure Shelf (I : Type*) where
  set : Finset I
  obj : I
  mem : obj ∈ set

namespace Shelf

structure Hom (x y : Shelf I) where
  hom : x.obj ⟶ y.obj
  incl : x.set ⊆ y.set

instance : Category (Shelf I) where
  Hom := Hom
  id _ := ⟨𝟙 _, le_rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, f.incl.trans g.incl⟩
  id_comp f := by simp
  comp_id f := by simp
  assoc _ _ _ := by simp

def proj (I : Type*) [Category* I] : Shelf I ⥤ I where
  obj x := x.obj
  map f := f.hom

instance : FinitePast (Shelf I) where
  finite x := by
    let f : Above x → (↥x.set.powerset × ↥x.set) := fun y ↦
      (⟨y.1.set, Finset.mem_powerset.mpr y.2.some.incl⟩, ⟨y.1.obj, y.2.some.incl y.1.mem⟩)
    apply Finite.of_injective f
    intro y z h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have h₁ := congrArg Subtype.val h₁
    have h₂ := congrArg Subtype.val h₂
    rcases y with ⟨⟨⟩,_⟩
    rcases z with ⟨⟨⟩,_⟩
    cases h₁; cases h₂; rfl


def single (i : I) : Shelf I := ⟨{i}, i, Finset.mem_singleton_self _⟩

/-- Identity arrow from the singleton shelf. -/
def inOne (x : Shelf I) : single x.obj ⟶ x :=
  ⟨𝟙 _, Finset.singleton_subset_iff.mpr x.mem⟩

def place [Finite J] (p : J ⥤ I) : J ⥤ Shelf I where
  obj j := ⟨(Set.finite_range p.obj).toFinset, p.obj j,
    (Set.Finite.mem_toFinset _).mpr (Set.mem_range_self _)⟩
  map f := ⟨p.map f, le_rfl⟩
  map_id j := by rw [p.map_id]; rfl
  map_comp f g := by rw [p.map_comp]; rfl

lemma place_proj [Finite J] (p : J ⥤ I) : place p ⋙ proj I = p := rfl

end Shelf
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
