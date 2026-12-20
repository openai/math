module

public import OAI.NumberTheory.Transcendence.Geo.PD.Equations
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar

/-! # Base cuts and stalks -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Scheme.{0}}

/-- Type-normalized `spStalk`. -/
abbrev aloc (f : X ⟶ Sp A) (x : X) : A →+* X.Os x := f.spStalk x

lemma stalk_comap_spKer (φ : B →+* A) (g : Y ⟶ Sp B) (y : Y) :
    ((Sp.map φ).ker.comap g).stalk y = (RingHom.ker φ).map (aloc g y) := by
  rw [← IdealSheafData.eval_ptOs, ← IdealSheafData.eval_pt, Sp.ker_map, Sp.eval_ideal]
  congr 1
  exact RingHom.ext (fun r => (g.spCoord_apply r y).symm)

lemma stalk_pullback_ker {φ : B →+* A} [IsClosedImmersion (Sp.map φ)]
    {i : X ⟶ Y} {f : X ⟶ Sp A} {g : Y ⟶ Sp B}
    (sq : IsPullback i f g (Sp.map φ)) (y : Y) :
    i.ker.stalk y = (RingHom.ker φ).map (aloc g y) := by
  rw [IdealSheafData.ker_of_closed_pullback sq, stalk_comap_spKer]

lemma map_aloc {φ : B →+* A} {i : X ⟶ Y} {f : X ⟶ Sp A} {g : Y ⟶ Sp B}
    (e : i ≫ g = f ≫ Sp.map φ) (x : X) (b : B) :
    i.mapOs x (aloc g (i x) b) = aloc f x (φ b) := by
  rw [← f.spStalk_comp_map φ x b, ← e]
  exact (i.comp_spStalk g x b).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
