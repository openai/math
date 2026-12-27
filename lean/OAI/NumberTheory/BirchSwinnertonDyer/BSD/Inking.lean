module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Drawing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune

/-!
# Drawing: coefficient and precision compatibility
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P4.Pin
open P3.Raw

variable (X : Coeff) (p : Nat.Primes) {n m : ℕ} (u : op n ⟶ op m)

abbrev drip : flake p n ⟶ flake p m := ⟨(powerTower p).map u⟩

lemma drip_one : entry (unit₀ p n) (drip p u) = unit₀ p m := by
  change _ = (1 : Zpm p m)
  exact map_one (ZMod.castHom (pow_dvd_pow _ (leOfHom u.unop)) _)

lemma column_thaw (i) :
    Frost.column X p n i ≫ X.thaw p u = drip p u ≫ Frost.column X p m i := by
  apply mono_flake
  rw [entry_comp,entry_comp,Frost.column_one,Frost.thaw_vector,drip_one,Frost.column_one]

end BSD.P4.Pin

namespace BSD.P3.Raw.Sheet
open P4 Pin

variable {C : Context} (D : Sheet C) (a : Wheel C (.laur arch))
variable (A : Primary) (c : ℝ) (p : Nat.Primes) {n m : ℕ} (u : op n ⟶ op m)

abbrev doll :=
  (D.ribbon a.val).melt C p u

lemma socket_melt :
    D.coeff a.val (drip p u) ≫ (D.socket a.val p m).hom =
      (D.socket a.val p n).hom ≫ D.doll a p u :=
  D.match_coeff a.val (drip p u)

@[reassoc] lemma pageSocket_melt :
    (torch C arch).map (D.doll a p u) ≫ (D.pageSocket a p m).inv =
     (D.pageSocket a p n).inv ≫ (D.V a).map (drip p u) := by
  have e := congrArg (torch C arch).map (D.socket_melt a p u)
  rw [Functor.map_comp,Functor.map_comp] at e
  rw [← cancel_mono (D.pageSocket a p m).hom, ← cancel_epi (D.pageSocket a p n).hom]
  simp only [Category.assoc, Iso.inv_hom_id,Iso.hom_inv_id_assoc, Category.comp_id]
  exact e.symm

@[reassoc] lemma pageCol_melt (i) :
    D.pageCol a A c p n i ≫ (torch C arch).map (D.deckMelt a.val A c p u) =
      (torch C arch).map (D.doll a p u) ≫ D.pageCol a A c p m i :=
  blaze_melt p (Ribbon.betaCol C (D.ribbon a.val) A c i) u

@[reassoc] lemma drawing_melt :
    (torch C arch).map (D.deckMelt a.val A c p u) ≫ (D.drawing a A c p m).hom =
      (D.drawing a A c p n).hom ≫ (D.V a).map (A.obj.thaw p u) := by
  refine (D.palettePages a A c p n).ι_ext (fun i => ?_)
  change D.pageCol a A c p n i ≫ _ = D.pageCol a A c p n i ≫ _
  rw [pageCol_melt_assoc,pageCol_drawing_assoc,pageCol_drawing,pageSocket_melt_assoc,
    ← (D.V a).map_comp (drip p u) (Frost.column A.obj p m i),← column_thaw,Functor.map_comp]

end BSD.P3.Raw.Sheet

namespace BSD.P4.Ribbon

variable {C : Context} {X : Ribbon} (hx : X.Valid C)
include hx

private lemma tint_smul (z : ℤ) :
    paint C (X.tag 1) (X.tag 1) (z • 1) = z • 𝟙 _ := by
  let h (m : Matrix Unit Unit ℤ) : Paints C (X.tag 1) (X.tag 1) m :=
    paints_base (a := .one) (b := .one) hx m
  let f := AddMonoidHom.mk' (fun m => paint C (X.tag 1) (X.tag 1) m)
    (fun a b => (h a).paint_add (h b))
  rw [← paint_one (hx.tag _)]
  exact map_zsmul f _ _

lemma bettiCol_arrow_row {A B : Coeff} (f : A ⟶ B) (i j) :
    bettiCol C X A i ≫ arrow C (X.betti A) (X.betti B) f.matrix ≫ bettiRow C X B j =
      f.matrix j i • 𝟙 _ := by
  rw [bettiCol, bettiRow, ← paint_eq_arrow (X := X.betti A) (Y := X.betti B) rfl]
  · rw [(paints_betti hx A B _).comp (paints_to_scalar hx B _),
      (paints_of_scalar hx A _).comp (paints_to_scalar hx A _),← tint_smul hx]
    congr 1
    change Matrix.single () j 1 * f.matrix * Matrix.single i () 1 = _
    rw [Matrix.single_mul_mul_single]
    ext ⟨⟩ ⟨⟩; simp
  exact A.kTrivial_template.isEquivariant B.kTrivial_template f.conj

lemma betaCol_arrow_row {A B : Primary} (f : A.obj ⟶ B.obj) (c) (i j) :
    betaCol C X A c i ≫
        (arrow C (X.prim A c) (X.prim B c) f.matrix).localMap (.infinite ratInf) ≫
        betaRow C X B c j =
      f.matrix j i • 𝟙 _ := by
  rw [betaRow,← Category.assoc (Wide.Hom.localMap ..), bettiOut_hom hx f, betaCol,
    Category.assoc, Category.assoc (bres C (X.prim A c) _),
    ← Category.assoc (bres C (X.betti A.obj) _),
    (bettiIn_link hx A c).cancel (bettiOut_link hx A c), Category.id_comp,
    ← Wide.Hom.localMap_comp, ← Wide.Hom.localMap_comp,
    bettiCol_arrow_row hx f]
  let g := AddMonoidHom.mk' (fun v : (X.tag 1).wide C ⟶ (X.tag 1).wide C =>
    v.localMap (.infinite ratInf)) (fun _ _ => rfl)
  exact map_zsmul g _ _

end BSD.P4.Ribbon

namespace BSD.P4.Pin.Frost
open scoped _root_.Matrix

variable {p : Nat.Primes} {n : ℕ}
lemma integer {X Y : Coeff} (v : X.floe p n ⟶ Y.floe p n) (M : Matrix Y.ι X.ι ℤ)
    (hv : ∀ x, entry (vector X p n x) v = vector Y p n (M.castInt (Zp p) *ᵥ x))
    (i j) :
    column X p n i ≫ v ≫ row Y p n j = M j i • 𝟙 _ := by
  apply mono_flake
  rw [entry_comp, column_one, entry_comp, hv, row_vector, map_zsmul, entry_id]
  change (red p n) _ = M j i • (1 : Zpm p n)
  simp

end BSD.P4.Pin.Frost

namespace BSD.P3.Raw.Sheet
open P4 Pin

variable {C : Context} (D : Sheet C) (a : Wheel C (.laur arch))
variable {A B : Primary} (f : A.obj ⟶ B.obj)
variable (c : ℝ) (p : Nat.Primes) (n : ℕ)

lemma tile_floe (i j) :
    D.pageCol a A c p n i ≫
      (torch C arch).map (D.deckMap (A := A) (B := B) a.val f c p n) ≫
      D.pageRow a B c p n j = f.matrix j i • 𝟙 _ := by
  let X := D.ribbon a.val
  let z := Ribbon.arrow C (X.prim A c) (X.prim B c) f.matrix
  rw [pageCol,pageRow]
  change blaze p n (Ribbon.betaCol C X A c i) ≫
    blaze p n (z.localMap arch) ≫ blaze p n (Ribbon.betaRow C X B c j) = _
  rw [blaze_blaze,blaze_blaze]
  erw [Ribbon.betaCol_arrow_row (D.valid a.valid) f,map_zsmul,blaze_id]

@[reassoc] lemma drawing_floe :
    (torch C arch).map (D.deckMap (A := A) (B := B) a.val f c p n) ≫
      (D.drawing a B c p n).hom =
      (D.drawing a A c p n).hom ≫ (D.V a).map (f.floe p n) := by
  apply drawing_shift
  intro i j
  rw [tile_floe, ← (D.V a).map_comp_assoc (f.floe p n), ← (D.V a).map_comp_assoc,
    Frost.integer _ f.matrix (Frost.floe_vector _ _ _ f),
    Functor.map_zsmul,(D.V a).map_id, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.id_comp,Category.comp_id]

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
