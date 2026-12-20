module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs

/-!
# Cohomological boundary maps: definitions

Given a short exact sequence on affine-basic charts, we have connecting
maps in cohomology. Here the last term is allowed to be a direct image
along a map with affine inverse images of affine-basic charts, or more
generally a product of such. This accommodates, for instance, the restriction
sequence along a divisor parametrized by disjoint components.

The characterizing relation is concrete: cocycles and a cochain lift on
a basic cover. Outside the hypotheses the definitions are junk.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Space

/-- A presentation of an effective Cartier divisor by a finite disjoint
family (typically applied to a section of some line). -/
structure DivisorFamily (s : X.Fn) {Z : ι → Space A}
    (u : ∀ i, Z i ⟶ X) : Prop where
  finite : Finite ι
  cartier : X.Cartier s
  injective (R) : Injective (fun z : Σ i, Z i R => u z.1 z.2)
  image {R} (x : X R) : s x = 0 ↔ ∃ i y, u i y = x

/-- A presentation of an effective Cartier divisor. -/
structure Divisor (s : X.Fn) (u : Y ⟶ X) : Prop where
  cartier : X.Cartier s
  injective (R) : Injective (u (R := R))
  image {R} (x : X R) : s x = 0 ↔ ∃ y, u y = x

lemma Divisor.family {s : X.Fn} {u : Y ⟶ X} (h : Divisor s u) :
    DivisorFamily s (Z := fun _ : Unit => Y) (fun _ => u) where
  finite := inferInstance
  cartier := h.cartier
  injective R := by
    rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩ e
    obtain rfl : x = y := h.injective R e
    rfl
  image x := (h.image x).trans ⟨fun k => ⟨(),k⟩,fun ⟨_,k⟩ => k⟩

lemma Cartier.divisor {s : X.Fn} (h : X.Cartier s) {L : Line X} (hs : s ∈ L.sects) :
    Divisor s (L.V hs).ι where
  cartier := h
  injective _ := Subtype.val_injective
  image x := ⟨fun k => ⟨⟨x,k⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

end Space

namespace Bundle

open Cech
variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}

section OneMap

variable {Q : Bundle Y q} {b : Matrix q p Y.Fn}

/-- Map on sections on a chart to those on its preimage. -/
def ΓpreOn (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom Q) (U : X.Sub) :
    (P.pull U.ι).sects →ₗ[A] (Q.pull (U.pull u).ι).sects :=
  (Γmap (comap_mem (U.pull u).ι hb)).comp
    ((P.pull U.ι).Γpull (U.pullHom u))

def cxPre (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom Q) (T : ι → X.Sub) :
    (complex P T).Hom (complex Q (Cech.pull T u)) :=
  (cxPull P T u).seq (cxMap _ hb)

end OneMap

/-- Map on sections on a chart. -/
def ΓmapOn (ha : a ∈ V.hom P) (U : X.Sub) :
    (V.pull U.ι).sects →ₗ[A] (P.pull U.ι).sects :=
  Γmap (comap_mem U.ι ha)

section Family

variable {W : ι → Space A} {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}
variable (ha : a ∈ V.hom P) (u : ∀ i, W i ⟶ X)
  (hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i))

include hb in
def ΓpreFamilyOn (U : X.Sub) :
    (P.pull U.ι).sects →ₗ[A] (∀ i, ((Q i).pull (U.pull (u i)).ι).sects) :=
  LinearMap.pi fun i => ΓpreOn (u i) (hb i) U

/-- Section sequence is exact on affine-basic charts; charts have affine preimages. -/
structure ChartSESFamily : Prop where
  affine i : ChartAffine' (u i)
  injective {U : X.Sub} : U.IsChart → Injective (ΓmapOn ha U)
  exact {U : X.Sub} : U.IsChart → Function.Exact (ΓmapOn ha U) (ΓpreFamilyOn u hb U)
  surjective {U : X.Sub} : U.IsChart → Surjective (ΓpreFamilyOn u hb U)

/-- Product map in cohomology for the last arrow in the sequence. -/
def HpreFamily (n : ℕ) : P.H n →ₗ[A] (∀ i, (Q i).H n) :=
  LinearMap.pi fun i => (Hmap (hb i) n).comp (P.Hpull (u i) n)

/-- Boundary witnesses on a particular family. -/
def BoundaryOn (T : κ → X.Sub) {n : ℕ}
    (x : ∀ i, (Q i).H n) (y : V.H (n+1)) : Prop :=
  ∃ (c : (complex V T).Z (n+1)) (d : (complex P T).obj n)
    (z : ∀ i, (complex (Q i) (Cech.pull T (u i))).Z n),
    (∀ i, (cxPre (u i) (hb i) T).f n d = (z i).1) ∧
    (cxMap T ha).f _ c.1 = (complex P T).d n d ∧
    (∀ i, toH _ _ _ (cl _ _ _ (z i)) = x i) ∧
    toH _ _ _ (cl _ _ _ c) = y

/-- Cohomological boundary relation. -/
def BoundaryFamily {n : ℕ} (x : ∀ i, (Q i).H n) (y : V.H (n+1)) : Prop :=
  ∃ (κ : Type) (T : κ → X.Sub), BasicCover T ∧ BoundaryOn ha u hb T x y

def RepresentsBoundary (n : ℕ) (l : (∀ i, (Q i).H n) →ₗ[A] V.H (n+1)) : Prop :=
  ∀ x y, BoundaryFamily ha u hb x y ↔ l x = y

structure BoundaryModel (n : ℕ) where
  val : (∀ i, (Q i).H n) →ₗ[A] V.H (n+1)
  rep : (∃ l, RepresentsBoundary ha u hb n l) → RepresentsBoundary ha u hb n val

open Classical in
opaque boundaryModel (n : ℕ) : BoundaryModel ha u hb n :=
  if h : ∃ l, RepresentsBoundary ha u hb n l then ⟨h.choose,fun _ => h.choose_spec⟩
  else ⟨0,fun k => (h k).elim⟩

/-- Boundary map for a short exact sequence on affine-basic charts,
with last term a product of direct images. -/
def boundaryFamily (n : ℕ) : (∀ i, (Q i).H n) →ₗ[A] V.H (n+1) :=
  (boundaryModel ha u hb n).val

end Family

section Single

variable {Q : Bundle Y q} {b : Matrix q p Y.Fn}
variable (ha : a ∈ V.hom P) (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom Q)

structure ChartSES : Prop where
  affine : ChartAffine' u
  injective {U : X.Sub} : U.IsChart → Injective (ΓmapOn ha U)
  exact {U : X.Sub} : U.IsChart → Function.Exact (ΓmapOn ha U) (ΓpreOn u hb U)
  surjective {U : X.Sub} : U.IsChart → Surjective (ΓpreOn u hb U)

/-- Boundary map for a short exact sequence on affine-basic charts. -/
def boundary (n : ℕ) : Q.H n →ₗ[A] V.H (n+1) :=
  (boundaryFamily ha (W := fun _ : Unit => Y) (Q := fun _ => Q)
    (b := fun _ => b) (fun _ => u) (fun _ => hb) n).comp
      (LinearMap.pi (fun _ => LinearMap.id))

end Single

/-- Special case: boundary for an ordinary short exact sequence. -/
def delta (ha : a ∈ V.hom P) {Q : Bundle X q} {b : Matrix q p X.Fn}
    (hb : b ∈ P.hom Q) (n : ℕ) : Q.H n →ₗ[A] V.H (n+1) :=
  boundary ha (𝟙 X) hb n

/-- Boundary for sequences with last map a pullback. -/
def boundaryPull (ha : a ∈ V.hom P) (u : Y ⟶ X) (n : ℕ) :
    (P.pull u).H n →ₗ[A] V.H (n+1) :=
  boundary ha u (one_mem _) n

def boundaryPullFamily (ha : a ∈ V.hom P) {W : ι → Space A}
    (u : ∀ i, W i ⟶ X) (n : ℕ) :
    (∀ i, (P.pull (u i)).H n) →ₗ[A] V.H (n+1) :=
  boundaryFamily ha u (b := fun _ => 1) (fun _ => one_mem _) n

end Bundle

namespace Line

variable {L M : Line X} {s : X.Fn}

/-- Boundary map for restriction along an effective Cartier divisor. -/
def boundary (hs : s ∈ (M-L).sects) (u : Y ⟶ X) (n : ℕ) :
    (M.pull u).H n →ₗ[A] L.H (n+1) :=
  Bundle.boundaryPull (bundle_hom hs) u n

/-- Boundary map for restriction along a disjoint family parametrizing
an effective Cartier divisor. -/
def boundaryFamily (hs : s ∈ (M-L).sects) {W : ι → Space A}
    (u : ∀ i, W i ⟶ X) (n : ℕ) :
    (∀ i, (M.pull (u i)).H n) →ₗ[A] L.H (n+1) :=
  Bundle.boundaryPullFamily (bundle_hom hs) u n

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
