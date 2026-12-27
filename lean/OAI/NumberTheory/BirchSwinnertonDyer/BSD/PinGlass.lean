module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Drawing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Arc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Swatch

/-!
# Arch formula

After effective insertion, the arch frame coordinates are given by
the root-label rotation.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Pin

lemma flake_nsmul {p : Nat.Primes} {n : ℕ} (f : flake p n ⟶ flake p n) :
    ∃ d : ℕ, f = d • 𝟙 _ := by
  let x : Zpm p n := entry (unit₀ p n) f
  refine ⟨x.val,mono_flake ?_⟩
  rw [map_nsmul, entry_id]
  change x = x.val • (1 : Zpm p n)
  rw [nsmul_one,ZMod.natCast_zmod_val]

open Wide P3.Raw Band.Hom in
lemma nsmul_mapL {C : Context} {X Y : Band (Curr C)} (m : X ⟶ Y) (d : ℕ) :
    (d • m).mapL = d • m.mapL :=
  map_nsmul (AddMonoidHom.mk' (fun t : X ⟶ Y => t.mapL) (fun a b => mapL_add a b)) d m

end BSD.P4.Pin

namespace BSD.P3.Raw.Sheet
open P4 Pin Cabin

variable {C : Context} {D : Sheet C} {b : Cabin C}
variable (a : Wheel C (.laur arch)) (h : b.Covers D a.val)
variable (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

open Covers Wide Band.Hom in
private lemma entry_test (i j) :
    (clip D a p n).mapL ≫ ((h.chime A c p n i).localMap arch).mapL ≫
      (arcLocal p n a.val A c j D).mapL =
      D.tint a (auric p n A i j) ≫ (clip D a p n).mapL := by
  have lc : IsLocallyConstant (auric p n A i j) :=
    (lc_alpha A.obj p n).comp (fun x => Frost.column _ _ _ i ≫ x ≫ Frost.row _ _ _ j)
  refine D.eq_tint_comp a lc ?_
  intro U g e
  obtain ⟨d,ed⟩ := flake_nsmul (auric p n A i j g)
  rw [patchTest, ed, ← mapL_comp ((h.chime ..).localMap arch)]
  rw [(h.recorded_hoop p n A c i j).spot U (Recorded.id.nsmul d)
    (fun t => h.hoop_unison _ _ _ _ _ _ _ _ _ _ d (fun s hs => (e s hs).trans ed))]
  rw [nsmul_mapL,mapL_id,Functor.map_nsmul,(D.V a).map_id,
    Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.comp_id,Category.id_comp]

@[reassoc]
private lemma page_chime (i) :
    (D.V a).map (Frost.column A.obj p n i) ≫
      (torch C arch).map (h.gantry A c p n).hom =
    (D.pageSocket a p n).hom ≫ (torch C arch).map (h.chime A c p n i) := by
  have e := congrArg (torch C arch).map (h.gantry_column A c p n i)
  simp only [Functor.map_comp] at e
  exact e

lemma glass :
    (torch C arch).map (h.gantry A c p n).hom ≫ (D.drawing a A c p n).hom =
      D.aurora a A.obj p n := by
  refine (D.pageFrames a p n A.obj).ι_ext fun i => (D.pageFrames a p n A.obj).π_ext fun j => ?_
  change ((D.V a).map (Frost.column A.obj p n i) ≫ _ ≫ _) ≫
    (D.V a).map (Frost.row A.obj p n j) =
    ((D.V a).map (Frost.column A.obj p n i) ≫ _) ≫ (D.V a).map (Frost.row A.obj p n j)
  rw [Category.assoc,Category.assoc,Category.assoc,drawing_row,page_chime_assoc]
  rw [aurora,tint_entry _ _ (lc_alpha _ _ _),← cancel_mono (D.pageSocket a p n).hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact entry_test a h A c p n i j

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
