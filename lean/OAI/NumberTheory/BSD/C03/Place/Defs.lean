module
public import OAI.NumberTheory.BSD.C03.Place.Bare
public import OAI.NumberTheory.BSD.C03.Tensor

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]
namespace BarePlace
variable (v : A.BarePlace)

/-- Shifts pass through tensoring by a fixed bundle. -/
class IsMonoidal : Prop where
  form_tw_tens (t : ℝ) (B D : A.Bundle) :
    (v.tw t (B ⊗ᵦ D)).form = ((v.tw t B) ⊗ᵦ D).form

/-- Line form for this place, determines the shifts given monoidality. -/
def line (t : ℝ) : A.Form A.G.unit := v.shift t A.unit.form

/-- Extend a cut in the reduction of the left factor to a cylinder.
In this definition we compute by preimage, ordinary tensoring and image.
This agrees with reducing a tensor cylinder on the nose. -/
def cyl (t : ℝ) (B D : A.Bundle) (X : (v.R t B).Cut) : (v.R t (B ⊗ᵦ D)).Cut :=
  (v.proj t (B.obj ⊗ₒ D.obj)).map (D.obj.tensRight.cut ((v.proj t B.obj).comap X))

/-- Cylinder from a cut on the right. -/
def cyl' (t : ℝ) (B D : A.Bundle) (Y : (v.R t D).Cut) : (v.R t (B ⊗ᵦ D)).Cut :=
  (v.proj t (B.obj ⊗ₒ D.obj)).map (B.obj.tensLeft.cut ((v.proj t D.obj).comap Y))

structure Spec where
  mono : v.IsMonoidal
  spec (t : ℝ) (B : A.Bundle) : B.Cut → (v.R t B).Cut
  dlen (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    A.dlen (spec t B X) = v.n * (max t 0) * len X
  map_le (t : ℝ) {B D : A.Bundle} {X : B.Cut} {Y : D.Cut} (f : B ⟶ᵦ D) :
    f.fiber.map X ≤ Y → ((v.red t).map f.obj).map (spec t B X) ≤ spec t D Y
  shorter {s t} (h : s ≤ t) (B : A.Bundle) (X : B.Cut) :
    (v.shorter h B.obj).map (spec t B X) = spec s B X
  cyl (t) (B D : A.Bundle) (X : B.Cut) :
    spec t (B ⊗ᵦ D) (D.fiber.tensRight.cut X) = v.cyl t B D (spec t B X)
  rect (t) (B D : A.Bundle) (X : B.Cut) (Y : D.Cut) :
    spec t (B ⊗ᵦ D) (D.fiber.tensRight.cut X ⊓ B.fiber.tensLeft.cut Y) =
      spec t (B ⊗ᵦ D) (D.fiber.tensRight.cut X) ⊓ spec t (B ⊗ᵦ D) (B.fiber.tensLeft.cut Y)
end BarePlace

structure Place (A : AC) [A.Tensor] extends BarePlace A where
  data : toBarePlace.Spec

instance : CoeOut (Place A) A.BarePlace := ⟨Place.toBarePlace⟩

namespace Place
variable (v : A.Place)

instance : v.toBarePlace.IsMonoidal := v.data.mono

def spec (t : ℝ) (B : A.Bundle) : B.Cut → (v.R t B).Cut := v.data.spec t B

theorem dlen_spec (t : ℝ) (B : A.Bundle) (X : B.Cut) :
    A.dlen (v.spec t B X) = v.n * (max t 0) * len X :=
  v.data.dlen t B X

theorem map_spec_le (t : ℝ) {B D : A.Bundle} {X : B.Cut} {Y : D.Cut} (f : B ⟶ᵦ D)
    (h : f.fiber.map X ≤ Y) :
    ((v.red t).map f.obj).map (v.spec t B X) ≤ v.spec t D Y :=
  v.data.map_le t f h

theorem shorter_spec {s t} (h : s ≤ t) (B : A.Bundle) (X : B.Cut) :
    (v.shorter h B.obj).map (v.spec t B X) = v.spec s B X :=
  v.data.shorter h B X

theorem spec_cyl (t) (B D : A.Bundle) (X : B.Cut) :
    v.spec t (B ⊗ᵦ D) (D.fiber.tensRight.cut X) = v.cyl t B D (v.spec t B X) :=
  v.data.cyl t B D X

theorem spec_rect (t) (B D : A.Bundle) (X : B.Cut) (Y : D.Cut) :
    v.spec t (B ⊗ᵦ D) (D.fiber.tensRight.cut X ⊓ B.fiber.tensLeft.cut Y) =
      v.spec t (B ⊗ᵦ D) (D.fiber.tensRight.cut X) ⊓ v.spec t (B ⊗ᵦ D) (B.fiber.tensLeft.cut Y) :=
  v.data.rect t B D X Y

theorem spec_mono (t) (B : A.Bundle) : Monotone (v.spec t B) := by
  intro X Y h
  have h' := v.map_spec_le t (X := X) (Y := Y) B.id (by simpa using h)
  simpa using h'

end Place
end OAI.NumberTheory.BSD.AC
