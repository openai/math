module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Dye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortalAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Kindling

/-!
# Archimedean column formula

Compare by each Betti row in the drawing. Corrected sector rotation
sends the pigment label to the constant lift. Thus the glass formula
reduces its row coordinate to the scalar spark times an integer.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking

open _root_.CategoryTheory CategoryTheory P3.Raw Pin Sheet Wide Common

variable {Y : Primary} (B : Marking Y)
variable {C : Context} (D : Sheet C) (a : Wheel C (.laur (.infinite ratInf)))
variable (c : ℝ) (p : Nat.Primes) (n : ℕ)

-- Laurentian freeze of one raw column.
private def crystallize {X : Ribbon} :
    (X.arch C).Local D.lamp →+
      ((Pin.eval C p n).obj D.lamp ⟶ ((X.freeze C p n).band arch).L) :=
  AddMonoidHom.mk'
    (fun z => (z.push _ ((X.canFreeze C p n).band arch)).toLaurent)
    (fun _ _ => by rw [Band.Local.add_push,Band.Local.add_toLaurent])

private lemma crystal_map {X X' : Ribbon} (z : (X.arch C).Local D.lamp)
    (m : X.arch C ⟶ X'.arch C) :
    crystallize D p n z ≫ blaze p n m =
      crystallize D p n (z.map m) := by
  change _ ≫ (m.push _ ((X.canFreeze C p n).band arch) _).mapL =
    ((z.map m).push _ _).toLaurent
  rw [Band.Local.map_push _ ((X.canFreeze C p n).band arch),Band.Local.map_toLaurent]
  rfl

private lemma tap_test :
    D.tap a (flake p n) ≫ (D.pageSocket a p n).hom =
      (D.litAt _).hom ≫ crystallize D p n ((D.spark (D.ribbon a.val)).view arch) := by
  rw [← kindling_tap,kindling,Band.Local.toJet_ι]
  change _ ≫ ((D.connect a.val (flake p n)).hom.localMap arch).mapL = _
  erw [← Band.Local.map_toLaurent,← Global.map_view, ember_connect,
    Global.pre_view, Band.Local.pre_toLaurent]
  rfl

private lemma ink_test (i : B.E.obj.ι) :
    (D.litAt _).hom ≫ B.inkFrost D a.val c p n ≫ D.pageRow a B.E c p n i =
      B.lift i • (D.tap a (flake p n) ≫ (D.pageSocket a p n).hom) := by
  rw [tap_test,pageRow]
  change _ ≫ crystallize D p n (B.inkAt D (D.ribbon a.val) c) ≫ _ = _
  erw [crystal_map, B.inkAt_betaRow D (D.valid a.valid), map_zsmul, Preadditive.comp_zsmul]
  rfl

private abbrev point : B.E.obj.ι → ℤ_[p] := fun i => (B.lift i : ℤ_[p])

open ArchSector in
private lemma pigment_alpha (g : GalAbs ℚ) :
    entry (B.pinPigment p n g)
      (alpha B.E.obj p n (g • P2.PlaceOver.origin arch)) =
        Frost.vector B.E.obj p n (B.point p) := by
  change entry (entry (Frost.vector B.E.obj p n (B.point p)) ((B.E.obj.ice p n).spin g)) _ = _
  rw [← entry_comp,alpha,sector_origin, ← FRep.spin_mul,gal_ofRep,inv_mul_cancel_right,
    Frost.spin_vector]
  congr 1
  unfold reflect
  split
  · rw [map_one,Matrix.one_mulVec]
  · rw [Coeff.act_conj]
    funext i
    have e := congrFun B.conj_lift i
    simpa [Matrix.castInt,Matrix.mulVec,dotProduct,point] using
      congrArg (Int.cast : ℤ → ℤ_[p]) e

private lemma label_test (i : B.E.obj.ι) :
    D.act a (fun x => B.E.obj.dart p n (B.pinPigment p n (x a.val.root))) ≫
      D.aurora a B.E.obj p n ≫ (D.V a).map (Frost.row B.E.obj p n i) =
    B.lift i • 𝟙 _ := by
  rw [aurora,tint_map D a (lc_alpha _ _ _),tint,act_act D a
    ((B.pigment_label a p n).map (B.E.obj.dart p n))
    (a.label_tinge (f := fun s => alpha B.E.obj p n s ≫ Frost.row B.E.obj p n i)
      ((lc_alpha _ _ _).comp (· ≫ Frost.row B.E.obj p n i)))]
  rw [← (D.V a).map_id,← (D.V a).map_zsmul,← act_const]
  refine congrArg _ (funext fun x => mono_flake ?_)
  have ed (z) : entry (unit₀ p n) (B.E.obj.dart p n z) = z := B.E.obj.dart_first p n z
  rw [entry_comp,ed,entry_comp,Wheel.tinge,B.pigment_alpha,Frost.row_vector,point,
    map_intCast,map_zsmul,entry_id]
  exact (zsmul_one (R := Zpm p n) _).symm

private lemma enter_test :
    D.enter a B.E c p n ≫ (D.drawing a B.E c p n).hom = D.aurora a B.E.obj p n := by
  change (torch C arch).map (D.portal a.val B.E c p n) ≫ _ = _
  rw [portal_eq_gate,gate_glass]

lemma engrave_ink :
    D.engrave a B.E c p n (fun x => B.pinPigment p n (x a.val.root)) =
      (D.litAt _).hom ≫ B.inkFrost D a.val c p n := by
  refine (D.palettePages a B.E c p n).π_ext fun i => ?_
  change D.engrave a B.E c p n _ ≫ D.pageRow a B.E c p n i =
    (_ ≫ _) ≫ D.pageRow a B.E c p n i
  rw [Category.assoc,B.ink_test]
  have e : D.pageRow a B.E c p n i =
      (D.drawing a B.E c p n).hom ≫ (D.V a).map (Frost.row B.E.obj p n i) ≫
        (D.pageSocket a p n).hom := by
    rw [drawing_row_assoc, Iso.inv_hom_id,Category.comp_id]
  erw [e,engrave,print,Category.assoc,Category.assoc,reassoc_of% B.enter_test,
    ← Category.assoc (D.aurora ..), ← Category.assoc (D.act ..), B.label_test,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking
