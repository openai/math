module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-!
# Affine slices of projective embeddings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace PS

open Sch

variable {ι : Type} {X : Sch R} (i : X ⟶ PS R ι) (b : ι)
variable {f : R →+* S} {g : R →+* T}

@[instance_reducible]
def standardOpen (R : Type) [CommRing R] (b : ι) : (PS R ι).OpenSub where
  contains x := Point.InChart x b
  definesOpen := ⟨(aff R b).opens, fun x => (aff_contains _ _ x).symm⟩

@[instance_reducible]
def slice : X.OpenSub :=
  (standardOpen R b).pull i


theorem in_slice (x : (slice i b).obj.pt f) : Point.InChart (i.app f x.val) b := x.property

def ratios : (slice i b).obj ⟶ affineSpace R ι where
  app _ x := (in_slice i b x).normed
  naturality k hk x := by
    apply ((in_slice i b _).coords_iff _ (by change k _ = 1; rw [Point.InChart.self,map_one])).mp
    change Point.Coords (i.app _ (X.map k hk x.val)) _
    rw [i.naturality]
    exact (in_slice i b x).coords.map k

lemma ratios_coords (x : (slice i b).obj.pt f) :
    Point.Coords (i.app f x.val) ((ratios i b).app _ x) :=
  (in_slice i b x).coords

lemma ratios_self (x : (slice i b).obj.pt f) :
    ((ratios i b).app _ x) b = (1 : S) :=
  (in_slice i b x).self


lemma exists_slice (x : X.pt f) (z : ι → S) (h : Point.Coords (i.app _ x) z) (hb : z b = 1) :
    ∃ y : (slice i b).obj.pt f, y.val = x ∧ (ratios i b).app _ y = z :=
  have c := (h.inChart_iff b).mpr (by simp [hb])
  ⟨⟨x,c⟩,rfl,(c.coords_iff _ hb).mp h⟩

lemma ratios_injective [Mono i.scheme.left] (f : R →+* S) :
    Function.Injective ((ratios i b).app f) := by
  intro x y e
  apply Subtype.ext
  apply i.app_injective_of_mono
  exact (ratios_coords i b x).unique (by rw [e]; exact ratios_coords ..)

end PS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
