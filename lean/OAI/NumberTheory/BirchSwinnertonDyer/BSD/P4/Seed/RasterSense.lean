module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SeedRaster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WindBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

/-!
# Reading the change of basis, I

On the archimedean scalar slot a sensor endomorphism showing the
right label function agrees with the raw piecewise lift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Seed

open P2 P3 Columns SharedCat Log
open _root_.CategoryTheory CategoryTheory Category Preadditive

/-- Convenient arch/p-slot cut, using ordinary pins. -/
abbrev mark (p : Nat.Primes) {v} (A : Pane v) :=
  STw.ordPin p () A.cut

abbrev File (p : Nat.Primes) {v} (A : Pane v) (D : Pole) :=
  A.Filed (TMap.ofHom (STw.path p)) D (mark p A)

lemma file (p : Nat.Primes) {v} (A : Pane v) (D : Pole)
    (e : ∀ x ∈ A.region, D x.lab = A.hi x.lab) : File p A D :=
  ⟨e, (STw.ofTT_cut_pinCut p () A.cut).symm⟩

namespace Raster

abbrev zone (A : Pane arch) : WZone Unit := .pin () arch A.cut

abbrev span (s t : ℝ) : Cut ℝ := ⟨(t-s)⁺, posPart_nonneg _⟩

lemma zone_fits (s t) :
    (zone (archBand s t)).Fits (.pin () arch (span s t)) :=
  WZone.fits_of_le (.pin (Subtype.ext (Pane.band_depth ..)).le)

lemma trim_wf (s t) (U) (p) :
    (zone ((archBand s t).trim U)).WFAt p := by
  refine ⟨by simp [arch],span s t,le_trans (show _ ≤ (archBand s t).cut from
    Pane.trim_depth_le _ _) (Subtype.ext (Pane.band_depth ..)).le⟩

/-- Label of a trimmed pin gives the arch sector.
As in ArchWeight. -/
lemma here (g : GQ) :
    Here (g • PlaceOver.origin arch) (.ofRep g) := by
  intro z
  rw [ArchSector.norm_emb_ofRep, PlaceOver.val_smul,
    AbsPlace.abs_smul, AbsPlace.abs_origin]
  exact ratInf.norm_complexClosure _

lemma trim_lbl (s t) (U) {g}
    (h : (zone ((archBand s t).trim U)).Labels g) :
    g () • PlaceOver.origin arch ∈ U :=
  (((archBand s t).trim U).mem_region _ (sub_pos.mp h)).2

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)
  (C : Coeff) (n : ℕ) {s t : ℝ}

local notation "A" => archBand s t
local notation "z" => mark p A
local notation "r" => Raster.mk C p n
local notation "W" => R.sWire S.dir
local notation "F" => Obj.toReps S.breezeOver

/-- Sensor detection of the arch gauge. -/
lemma flash_eq (i j : C.ι) (le : S.n ≤ n)
    {D} (h : File p A D)
    (f : Sat (S.slot 1 [z]) (S.slot 1 [z]) 0)
    (M : S.TestMat 1 1) (hf : S.Shows (zone A).Fits f M)
    (e : ∀ g, M g () () =
      PadicInt.toZModPow S.n (C.act p (ArchSector.ofRep (g ())).gal i j)) :
    S.breeze.flash A D z ≫ (Γmap f.nat).app ((TMap.ofHom (STw.path p)) D) =
      (F).map ((r).adj W A true i j) ≫ S.breeze.flash A D z := by
  let L := S.breeze.flashIso h
  rw [show S.breeze.flash A D z = L.hom from rfl, ← cancel_mono L.inv,
    assoc, assoc, L.hom_inv_id, comp_id]
  have bin := R.binary_sWire S.dir
  apply (r).ext_dot A bin F
  intro k
  let m := (r).ink true k i j
  let U := (r).cell k
  rw [← (F).map_comp, (r).adj_dot A bin, dot, Pane.mask, (F).map_zsmul, (F).map_comp]
  suffices (L.hom ≫ (Γmap f.nat).app ((TMap.ofHom (STw.path p)) D) ≫ L.inv) ≫
      (F).map ((A).proj W U) = m • (F).map ((A).proj W U) by
    rw [← assoc, this, zsmul_comp]
  let B := (A).trim U
  let q := mark p B
  have qz : q ≤ z := (STw.ordPin p ()).monotone' ((A).trim_depth_le U)
  have zonele : zone B ≤ zone A := .pin ((A).trim_depth_le U)
  have rest : S.Restr [z] [q] := S.restr_zone zonele
  have desc : f.descend (rest 1) (rest 1) = m • Sat.id _ := by
    apply (S.accurate_self (trim_wf s t U p)).eq
      ((hf.descend rest).mono (fun _ hz => hz.of_le zonele))
      (Sense.Shows.id.zsmul m)
    intro g hg
    ext ⟨⟩ ⟨⟩
    rw [e]
    have ek := (r).match_ink k _ (trim_lbl s t U hg) _ (here _) le
    simpa using (Matrix.ext_iff.mpr ek i j).symm
  let res := QSlot.shrink (S.X 1) qz
  have rel : f.nat ≫ res = m • res := by
    have ee := Sat.res_descend_nat (rest 1) (rest 1) f
    have idt : (m • Sat.id (S.slot 1 [q])).nat = m • 𝟙 _ := by
      ext; simp
    rw [desc, idt, comp_zsmul, comp_id] at ee
    exact ee.symm
  have relΓ (x) : (Γmap f.nat).app x ≫ (Γmap res).app x =
      m • (Γmap res).app x := by
    have : (sections Unit (Obj S.P)).Additive := by
      unfold sections
      exact Functor.additive_of_preserves_binary_products _
    rw [Γmap, Γmap]
    change (sections _ _).map _ ≫ (sections _ _).map _ = m • (sections _ _).map _
    rw [← Functor.map_comp, ← NatTrans.comp_app, rel, NatTrans.app_zsmul, Functor.map_zsmul]
  have hb : File p B D := file _ _ _ (fun x hx => h.aligned x hx.1)
  have := S.breeze.isIso_flash hb
  have ef : (F).map ((A).proj W U) ≫ S.breeze.flash B D q =
      L.hom ≫ (Γmap res).app ((TMap.ofHom (STw.path p)) D) :=
    S.breeze.move_flash_shrink h hb qz (fun _ hx => hx.1)
  rw [← cancel_mono (S.breeze.flash B D q), assoc, ef, assoc, assoc, L.inv_hom_id_assoc,
    relΓ, comp_zsmul, zsmul_comp, ef]

end Raster
end BSD.P4.Seed

/-! ### Ambient comparison -/

namespace BSD.P4.Seed

open P2 P3 SharedCat Log _root_.CategoryTheory CategoryTheory Category Limits

variable {R : Realization} [R.World] {p : Nat.Primes}
    (S : Sense R p Unit)

abbrev τ (p) := TMap.ofHom (STw.path p)

abbrev sensor : Raw R.A ⥤ R.sat.RAb := R.eye p S.n

abbrev booth : Subring R.A := R.palette {S.dir}

abbrev wire := R.sWire S.dir

abbrev pass : RawOver (booth S) ⥤ R.sat.RAb := RawOver.forget _ ⋙ sensor S

/-- Take sections and move to the ambient category. -/
@[instance_reducible] def view (D : Pole) : Sh Unit (STw p Unit) (Obj S.P) ⥤ R.sat.RAb :=
  sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj (τ p D) ⋙ S.apply

abbrev face : pass S ≅ Obj.toReps S.breezeOver ⋙ S.apply :=
  Functor.isoWhiskerLeft S.breezeOver (S.applyReps).symm

/-- Identification on sections of the scalar wire. -/
def door (D : Pole) : (sensor S).obj ((wire S).obj D).raw ≅
    (view S D).obj (S.X 1) :=
  (face S).app _ ≪≫ S.apply.mapIso (S.breeze.app D)

variable {v : Place ℚ}

/-- Identification of slots, used for a filed pane. -/
def glass (A : Pane v) (D : Pole) : (sensor S).obj (A.obj (wire S)).raw ⟶
    (view S D).obj (S.slot 1 [mark p A]) :=
  (face S).hom.app _ ≫ S.apply.map (S.breeze.flash A D _)


variable {A : Pane v} {D : Pole}

lemma iso_glass (h : File p A D) : IsIso (glass S A D) := by
  exact ((face S).app _ ≪≫ S.apply.mapIso (S.breeze.flashIso h)).isIso_hom

@[reassoc] lemma turn_face {X Y : RawOver (booth S)} (f : X ⟶ Y) :
    (sensor S).map f.raw ≫ (face S).hom.app Y =
    (face S).hom.app X ≫ S.apply.map ((Obj.toReps S.breezeOver).map f) :=
  (face S).hom.naturality f

lemma turn {X Y : RawOver (booth S)} (f : X ⟶ Y)
    {u w : Obj S.P} (li : (Obj.toReps S.breezeOver).obj X ⟶ u)
    (ri : (Obj.toReps S.breezeOver).obj Y ⟶ w) (g : u ⟶ w)
    (sq : (Obj.toReps S.breezeOver).map f ≫ ri = li ≫ g) :
    (sensor S).map f.raw ≫ (face S).hom.app Y ≫ S.apply.map ri =
      ((face S).hom.app X ≫ S.apply.map li) ≫ S.apply.map g := by
  erw [← assoc, turn_face, assoc, ← S.apply.map_comp, sq, assoc, S.apply.map_comp]

@[reassoc] lemma read_glass (h : File p A D) :
    (sensor S).map (A.read (wire S) D).raw ≫ glass S A D =
      (door S D).hom ≫ (view S D).map (QSlot.π (S.X 1) [mark p A]) := by
  exact turn S _ _ _ _ (S.breeze.read_flash h)

open Columns

@[reassoc] lemma adj_glass
    (C : Coeff) (n : ℕ) {s t : ℝ} (i j : C.ι) (le : S.n ≤ n)
    (h : File p (archBand s t) D)
    (f : Sat (S.slot 1 [mark p (archBand s t)]) (S.slot 1 [mark p (archBand s t)]) 0)
    (M : S.TestMat 1 1) (hf : S.Shows (Raster.zone (archBand s t)).Fits f M)
    (e : ∀ g, M g () () =
      PadicInt.toZModPow S.n (C.act p (ArchSector.ofRep (g ())).gal i j)) :

    (sensor S).map ((Raster.mk C p n).adj (wire S) (archBand s t) true i j).raw ≫
      glass S (archBand s t) D =
    glass S (archBand s t) D ≫ (view S D).map f.nat := by
  exact turn S _ _ _ _ (Raster.flash_eq S C n i j le h f M hf e).symm

end BSD.P4.Seed

end OAI.NumberTheory.BirchSwinnertonDyer
