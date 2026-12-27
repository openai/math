module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Inking
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BettiConnection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune

/-!
# Drawing on changing root

On monochromatic connector, arch transition relative to drawing
is scalar shift with Gaussian signature.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
open _root_.CategoryTheory CategoryTheory Common ArchSector P4 Pin P2

variable {C : Context} {D E : Sheet C} {a b : Wheel C (.laur arch)}
variable (h : Pass D E a.val b.val)
variable (A : Primary) {c d : ℝ} (p : Nat.Primes) (n : ℕ)

private lemma reflect_integer (g : GQ) (i j) :
    Frost.column A.obj p n i ≫ (A.obj.ice p n).spin (reflect g) ≫ Frost.row A.obj p n j =
      A.obj.signature (gaussChar g) j i • 𝟙 _ := by
  refine Frost.integer _ _ (fun x => ?_) i j
  rw [Frost.spin_vector,Coeff.signature,reflect]
  split
  · rw [map_one,Matrix.castInt_one]
  · rw [Coeff.act_conj]

private lemma positive_good {s : Spokes} {t z} (k : s.Positive t z) : Good s z := by
  intro i hi hz
  have d := k i hi
  rw [hz] at d
  exact (lt_irrefl 0) d

include h in
private lemma bettiPass (X : Coeff) :
    Ribbon.Link C ((D.ribbon a.val).betti X) ((E.ribbon b.val).betti X) := by
  exact Ribbon.betti_link (D.valid h.src) (E.valid h.trg) h.star h.sheet X

private abbrev waltz (D E : Sheet C) (a b : Wheel C (.laur arch)) (p) (n) :
    D.pageMusic a p n ⟶ E.pageMusic b p n :=
  blaze p n ((D.srcShift E a.val b.val).localMap arch)

include h in
private lemma tile_res (w : a.val.CanSwitch b.val c d) {g : GQ}
    (e : MonoRise A.obj p n a.val b.val g) (i j) :
    D.pageCol a A c p n i ≫ (torch C arch).map (D.deckRes E a.val b.val A c d p n) ≫
      E.pageRow b A d p n j =
      A.obj.signature (gaussChar g) j i • waltz D E a b p n := by
  let X := D.ribbon a.val
  let Y := E.ribbon b.val
  let z := Ribbon.res C (X.prim A c) (Y.prim A d)
  change blaze p n (Ribbon.betaCol C X A c i) ≫
    blaze p n (z.localMap arch) ≫ blaze p n (Ribbon.betaRow C Y A d j) = _
  rw [blaze_blaze,blaze_blaze]
  have k : ∀ t z, b.val.Positive t z →
      gaussChar (z a.val.root / z b.val.root) = (gaussChar g)⁻¹ := by
    intro t r hr
    rw [← inv_div, map_inv, div_eq_mul_inv, (e r (positive_good hr)).2]
  have lnk := Ribbon.primary_link (D.valid h.src) (E.valid h.trg) h.star h.sheet w A
  erw [Ribbon.betaCol_res_row_of_gauss lnk (bettiPass h A.obj)
    h.link k i j, Coeff.signature_inv,map_zsmul]
  rfl

private lemma socket_waltz :
    (D.pageSocket a p n).hom ≫ waltz D E a b p n =
      (move h.sheet (le_refl _) h.star).app _ ≫ (E.pageSocket b p n).hom := by
  have e := congrArg (torch C arch).map (D.match_shift E a.val b.val (flake p n))
  rw [Functor.map_comp,Functor.map_comp] at e
  rw [move_app]
  exact e.symm

@[reassoc] lemma drawing_res (w : a.val.CanSwitch b.val c d) {g : GQ}
    (e : MonoRise A.obj p n a.val b.val g) :
    (torch C arch).map (D.deckRes E a.val b.val A c d p n) ≫ (E.drawing b A d p n).hom =
      (D.drawing a A c p n).hom ≫
        (move h.sheet (le_refl _) h.star).app _ ≫ (E.V b).map ((A.obj.ice p n).spin (reflect g)) := by
  apply drawing_shift
  intro i j
  rw [tile_res h A p n w e, Preadditive.comp_zsmul, socket_waltz h,
    Category.assoc, NatTrans.naturality_assoc,
    ← (E.V b).map_comp_assoc ((A.obj.ice p n).spin (reflect g)), ← (E.V b).map_comp_assoc,
    reflect_integer,Functor.map_zsmul,(E.V b).map_id,Preadditive.zsmul_comp,Category.id_comp,
    Preadditive.comp_zsmul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
