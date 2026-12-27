module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Boost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Cojoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Block.BlockProjection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure

/-!
# Geometric inputs to boost
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root
open CategoryTheory Plate Sing

private abbrev b := RingHom.id Qbar
private abbrev c := arch b

lemma piece_of_sect {X Y : QP Qbar} (f : X ⟶ Y)
    {g : Y.pt c → X.pt c} (cg : Continuous g)
    (sec : ∀ y, (f.pt c) (g y) = y) (d : ℤ) :
    (Y.realizeN b d).Piece (X.realizeN b d) := by
  have h := f.hom_seat_slice b d
  rw [seat_id] at h
  refine h.piece_inj ?_
  have retr (x : Betti (Y.pt c) ℚ) :
      bPull cg ℚ (bPull (f.pt c).hom.continuous ℚ x) = x := by
    rw [bPull_bPull, bPull_congr ((f.pt c).hom.continuous.comp cg) continuous_id ℚ sec, bPull_id]
    rfl
  intro x y e
  apply Subtype.ext
  rw [← retr x.val, ← retr y.val]
  exact congrArg _ (congrArg Subtype.val e)

lemma piece_of_iso {X Y : QP Qbar} (e : Nonempty (X ≅ Y)) (d : ℤ) :
    (Y.realizeN b d).Piece (X.realizeN b d) := by
  obtain ⟨e⟩ := e
  refine piece_of_sect e.hom (e.inv.pt c).hom.continuous (fun y => ?_) d
  change ((e.inv ≫ e.hom).pt c) y = _
  rw [e.inv_hom_id]
  rfl

open Block

private lemma gain_one : (Rzn.tate (-1)).Piece (U.realize (one Qbar)) :=
  puncture (by decide) (one_compl _)

private lemma gain_plane : (Rzn.tate (-2)).Piece ((plane Qbar).realizeN b 3) :=
  puncture (by decide) (origin Qbar 2).outside_spec

private lemma tensor_tate (m n : ℤ) :
    (Rzn.tate (m+n)).Piece ((Rzn.tate m).tensor (Rzn.tate n)) := by
  rw [← Rzn.twist_tate]
  exact ((Rzn.tate m).hom_rid_tate n).piece_surj (TensorProduct.rid _ _).surjective

private lemma gain_det : (Rzn.tate (-3)).Piece (U.realize (det Qbar)) := by
  rw [show (-3 : ℤ) = -2 + -1 from rfl]
  refine (tensor_tate (-2) (-1)).trans ((gain_plane.tensor gain_one).trans ?_)
  refine (tensor_piece (plane Qbar) (U (one Qbar)) 3 1).trans ?_
  exact piece_of_sect (proj Qbar) (continuous_sec Qbar c) (proj_sec Qbar c) 4

public theorem gain : Gain where
  couple {d e} f g := by
    refine (tensor_piece (U f) (U g) d e).trans ?_
    rw [← Nat.cast_add]
    exact piece_of_iso (U.couple_iso f g) _
  thicken f n := piece_of_iso (U.thicken_iso f n) _
  one := gain_one
  det := gain_det
  absorb _ h := by
    obtain ⟨n,-,f,t,H⟩ := piece_principal h 0
    exact ⟨n,f,t,H⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root
