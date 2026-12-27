module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Y
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Geometry

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common Plate CategoryTheory AlgebraicGeometry Ad.Door

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

namespace Specimen

theorem Y_proper (p : Specimen d R) : IsProper p.Y.scheme.hom := by
  exact p.proper_impl

theorem Y_qproj (p : Specimen d R) : QProj p.Y := by
  exact p.qproj_impl

theorem Good.smooth_dim {p : Specimen d R} (h : p.Good) :
    SmoothOfRelativeDimension d p.Y.scheme.hom := by
  exact h.smooth_dim_impl

namespace Good

variable {p : Specimen d R}

@[instance_reducible]
def Y (h : p.Good) : QP R where
  space := p.Y
  smooth := by have := h.smooth_dim; exact SmoothOfRelativeDimension.smooth d _
  qc := by have := p.Y_proper; exact inferInstance
  qp := p.Y_qproj

variable (h : p.Good)

theorem dim : h.Y.Dim d := h.smooth_dim
theorem proj : h.Y.Proj := p.Y_proper

@[instance_reducible]
def deck : h.Y ⟶ h.Y := ⟨p.flip⟩

theorem deck_squared : h.deck ≫ h.deck = 𝟙 h.Y :=
  QP.hom_ext p.flip_squared

theorem bc_Y (f : R →+* S) : h.Y.bc f = (h.bc f).Y := rfl

theorem bc_deck (f : R →+* S) : h.deck.bc f = (h.bc f).deck := rfl

end Good
end Specimen

namespace Flower

variable {B : Latch} (F : Flower B d)

@[instance_reducible]
def Y : QP B.R := F.good.Y

theorem dim : F.Y.Dim d := F.good.dim
theorem proj : F.Y.Proj := F.good.proj

@[instance_reducible]
def deck : F.Y ⟶ F.Y := F.good.deck

theorem deck_squared : F.deck ≫ F.deck = 𝟙 F.Y := F.good.deck_squared

theorem bc_Y (z : B.U) :
    F.Y.bc (B.minus.atPoint z) = (F.spec_good z).Y := rfl

theorem bc_deck (z : B.U) :
    F.deck.bc (B.minus.atPoint z) = (F.spec_good z).deck := rfl

end Flower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
