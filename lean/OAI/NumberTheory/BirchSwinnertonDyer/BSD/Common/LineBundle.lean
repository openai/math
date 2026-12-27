module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineMod

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f : R →+* S} {g : R →+* T} {k : R →+* U} {X Y Z : Sch R}


theorem point_triangle {x : X.pt f} {y : X.pt g} {z : X.pt k}
    {i : S →+* T} {hi : i.comp f = g} (ei : X.map i hi x = y)
    {j : T →+* U} {hj : j.comp g = k} (ej : X.map j hj y = z) :
    X.map (j.comp i) (ringHom_triangle hi hj) x = z := by rw [← X.map_map i hi j hj, ei, ej]

theorem point_naturality (u : X ⟶ Y) {x : X.pt f} {y : X.pt g}
    {i : S →+* T} {h : i.comp f = g} (e : X.map i h x = y) :
    Y.map i h (u.app f x) = u.app g y := by rw [← u.naturality, e]

/-- Invertible sheaf, via the affine functor of points. Equivalently for each
affine `Spec S → X`, an invertible module over S, compatible with arbitrary
base change (see `LineMod.Trans`). This is the usual datum: an invertible sheaf
restricts to all such points, and conversely the modules glue on an affine cover;
compatibility of an affine point's module with the glued sheaf is seen locally by
pulling back affine charts. -/
structure LineBundle (X : Sch R) where
  fiber {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : LineMod S
  map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
      (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y) :
    LineMod.Trans i (fiber x) (fiber y)
  map_id {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) (a : fiber x) :
    map (.id S) rfl (X.map_id x) a = a
  map_map {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
      {f : R →+* S} {g : R →+* T} {k : R →+* U} {x : X.pt f} {y : X.pt g} {z : X.pt k}
      (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y)
      (j : T →+* U) (h' : j.comp g = k) (e' : X.map j h' y = z)
      (a : fiber x) :
    map j h' e' (map i h e a) = map (j.comp i) (ringHom_triangle h h') (point_triangle e e') a


namespace LineBundle

@[instance_reducible]
def bc (L : LineBundle X) (a : R →+* S) : LineBundle (X.bc a) where
  fiber := L.fiber
  map i h e := L.map i (right_whisker a h) e
  map_id _ := L.map_id _
  map_map i _ e j _ e' := L.map_map i _ e j _ e'

@[instance_reducible]
def pull (L : LineBundle X) (u : Y ⟶ X) : LineBundle Y where
  fiber x := L.fiber (u.app _ x)
  map i h e := L.map i h (point_naturality u e)
  map_id _ := L.map_id _
  map_map i h e j h' e' := L.map_map i h (point_naturality u e) j h' (point_naturality u e')

attribute [simp] map_id

variable {L M N : LineBundle X}

/-- Section. -/
structure Section (L : LineBundle X) where
  app {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : L.fiber x
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
      (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y) :
    L.map i h e (app x) = app y

attribute [simp] Section.naturality

@[instance_reducible]
def Section.pull (s : L.Section) (u : Y ⟶ X) : (L.pull u).Section where
  app x := s.app (u.app _ x)
  naturality i h e := s.naturality i h (point_naturality u e)

@[instance_reducible]
def Section.bc (s : L.Section) (a : R →+* S) : (L.bc a).Section where
  app := s.app
  naturality i h e := s.naturality i (right_whisker a h) e

/-- Bundle isomorphism. -/
structure Iso (L M : LineBundle X) where
  app {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) : L.fiber x ≃ₗ[S] M.fiber x
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
      (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y)
      (a : L.fiber x) :
    M.map i h e (app x a) = app y (L.map i h e a)


structure TotalRaw {P : Type} (M : P → LineMod S) where
  point : P
  frame : (M point).Frame

/-- Frames, as the total (punctured) space of the line bundle.
We use this type frequently to reason about biextensions. -/
abbrev Total (L : LineBundle X) (f : R →+* S) :=
  TotalRaw (P := X.pt f) L.fiber

def Total.coord (u : L.Total f) (s : L.Section) : S := u.frame.coord (s.app u.point)

instance {P} (M : P → LineMod S) : SMul Sˣ (TotalRaw M) := ⟨fun a u => ⟨u.point, a • u.frame⟩⟩

@[simp] theorem TotalRaw.point_smul {P} {M : P → LineMod S} (u : TotalRaw M) (a : Sˣ) :
    (a • u).point = u.point := rfl

@[simp] theorem Total.smul_coord (u : L.Total f) (a : Sˣ) (s : L.Section) :
    (a • u).coord s = ↑(a⁻¹) * u.coord s := u.frame.coord_smul a _

instance {P} (M : P → LineMod S) : MulAction Sˣ (TotalRaw M) where
  one_smul u := congrArg (TotalRaw.mk u.point) (one_smul _ u.frame)
  mul_smul a b u := congrArg (TotalRaw.mk u.point) (mul_smul a b u.frame)

/-- Variant for convenient rewriting of equalities on total spaces. -/
def Total.mapTo (u : L.Total f) {y : X.pt g} (i : S →+* T)
    (h : i.comp f = g) (e : X.map i h u.point = y) :
    L.Total g := ⟨y,(L.map i h e).frame u.frame⟩


def mapTotal (L : LineBundle X) (i : S →+* T) (h : i.comp f = g) :
    L.Total f → L.Total g := fun u => u.mapTo i h rfl

@[simp] theorem Total.mapTo_eq (u : L.Total f) {y : X.pt g} (i : S →+* T)
    (h : i.comp f = g) (e : X.map i h u.point = y) :
    u.mapTo i h e = L.mapTotal i h u := by subst y; rfl

@[simp] theorem point_mapTotal (u : L.Total f) (i : S →+* T) (h : i.comp f = g) :
    (L.mapTotal i h u).point = X.map i h u.point := rfl


@[simp] theorem mapTotal_id (u : L.Total f) :
    L.mapTotal (g := f) (.id S) rfl u = u := by
  rw [← u.mapTo_eq _ _ (X.map_id u.point)]
  exact congrArg (TotalRaw.mk u.point) (LineMod.Frame.ext (L.map_id _ _))

theorem mapTotal_mapTotal (u : L.Total f) (i : S →+* T) (h : i.comp f = g)
    (j : T →+* U) (h' : j.comp g = k) :
    L.mapTotal j h' (L.mapTotal i h u) =
      L.mapTotal (j.comp i) (ringHom_triangle h h') u := by
  rw [← u.mapTo_eq _ _ (X.map_map i h j h' u.point).symm]
  exact congrArg (TotalRaw.mk _) (LineMod.Frame.ext (L.map_map i h rfl j h' rfl _))

@[simp] theorem mapTotal_smul (u : L.Total f) (i : S →+* T) (h : i.comp f = g) (r : Sˣ) :
    L.mapTotal i h (r • u) = Units.map i.toMonoidHom r • L.mapTotal i h u :=
  congrArg (TotalRaw.mk _) ((L.map i h rfl).frame_smul _ _)

@[simp] theorem mapTotal_coord (u : L.Total f) (i : S →+* T) (h : i.comp f = g)
    (s : L.Section) :
    (L.mapTotal i h u).coord s = i (u.coord s) := by
  have e := ((L.map i h rfl).coord u.frame (s.app u.point)).symm
  rw [s.naturality] at e
  exact e

/-- Basepoint free family of sections. -/
def Generated {ι : Type*} (s : ι → L.Section) : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f),
    Submodule.span S (Set.range (fun j => (s j).app x)) = ⊤

/-- These sections embed X as a closed subscheme of projective space: in the
punctured affine cone, they identify the space of frames with the closed subfunctor
cut out by the displayed equations. For homogeneous defining equations over
fields one may take all elements of the homogeneous ideal. -/
structure Presents {ι : Type} (s : ι → L.Section) (E : Set (MvPolynomial ι R)) : Prop where
  generated : Generated s
  vanishes {S : Type} [CommRing S] {f : R →+* S} (u : L.Total f) (p : MvPolynomial ι R) (hp : p ∈ E) :
    MvPolynomial.eval₂ f (fun i => u.coord (s i)) p = 0
  lift {S : Type} [CommRing S] {f : R →+* S} (v : ι → S)
      (gen : Ideal.span (Set.range v) = ⊤)
      (van : ∀ p ∈ E, MvPolynomial.eval₂ f v p = 0) :
    ∃! u : L.Total f, (fun i => u.coord (s i)) = v

/-- Very ample via a closed embedding into some finite-dimensional projective
space (so stronger than the usual definition if X is not proper). -/
def IsVeryAmpleClosed (L : LineBundle X) : Prop :=
  ∃ (n : ℕ) (s : Fin n → L.Section) (E : Set (MvPolynomial (Fin n) R)), Presents s E

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
