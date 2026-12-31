module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Dlog
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Frames

/-! # Čech representative of the first Chern class -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas

open CategoryTheory Forms

variable {R : Type} [CommRing R] {X Y : Spc}
  (u : X ⟶ spec R) {I : Band} (l : I ≤ tail 1)

def dyeRecord (x : Gm.Section X) : Record u 1 :=
  ⟨fun p => dlog _ (Gm.test p x).toMul, fun _ => dlog_mem .., fun p f => by
    rw [map_dlog]
    refine congrArg _ (Units.ext ?_)
    have h := Gm.test_sp (AffCoeff.ring f) p x
    rw [AffCoeff.sp_ring] at h
    exact h.symm⟩

def dye (l : I ≤ tail 1) (x : Gm.Section X) : ((forms I R).val u).X 1 :=
  (dyeRecord u x).sectionOf l.1

lemma read_dye {A : Type} [CommRing A] (p : spec A ⟶ X) (x) (w : I.sees 1) :
    read u p (dye u l x) = dlog _ (Gm.test p x).toMul :=
  (dyeRecord u x).read_sectionOf p _ w

lemma dye_add (x y) : dye u l (x + y) = dye u l x + dye u l y := by
  apply read_ext; intro w A _ p
  rw [read_dye _ _ _ _ w, map_add,
    map_add (read u p), read_dye _ _ _ _ w, read_dye _ _ _ _ w, ← dlog_mul]
  rfl

lemma d_dye (x) : ((forms I R).val u).d 1 (dye u l x) = 0 := by
  apply read_ext; intro w A _ p
  rw [read_d _ _ _ w, read_dye _ _ _ _ (I.mono (by decide) w), d_dlog, map_zero]

lemma res_dye (f : Y ⟶ X) (x) :
    ((forms I R).r u f).f 1 (dye u l x) = dye (f ≫ u) l (Gm.res f x) := by
  apply read_ext; intro w A _ p
  rw [read_r, read_dye _ _ _ _ w, read_dye _ _ _ _ w]
  rfl

lemma down_dye {J} (k : J ≤ I) (x) :
    ((down R k).app u).f 1 (dye u l x) = dye u (k.trans l) x := by
  apply read_ext; intro w A _ p
  rw [read_down _ _ _ _ w, read_dye _ _ _ _ (k.2 _ w), read_dye _ _ _ _ w]

def dyeHom (l : I ≤ tail 1) : (Gm X).Hom (((forms I R).pull u).term 1) :=
  ⟨fun v => AddMonoidHom.mk' (dye (v ≫ u) l) (dye_add _ l), fun v g x => res_dye (v ≫ u) l g x⟩

variable {P : Family X} {Q : Family Y} {f : Y ⟶ X}
  (z : (Gm X).Cocycle P)

def pigment (l : I ≤ tail 1) (z : (Gm X).Cocycle P) : (canvas I u P).bix.X 1 1 :=
  (z.map (dyeHom u l)).cochain

def color (l : I ≤ tail 1) (z : (Gm X).Cocycle P) : (canvas I u P).total.X 2 :=
  (canvas I u P).bix.single rfl (pigment u l z)

lemma h_pigment : ((canvas I u P).bix.d 1).f 1 (pigment u l z) = 0 :=
  (z.map (dyeHom u l)).alt_cochain

lemma v_pigment : ((canvas I u P).bix.col 1).d 1 (pigment u l z) = 0 :=
  funext fun w => d_dye (P.base w ≫ u) l (z.cochain w)

lemma d_color : (canvas I u P).total.d 2 (color u l z) = 0 := by
  apply ((canvas I u P).bix.diff_single ..).trans
  rw [h_pigment,v_pigment,map_zero,map_zero,smul_zero,add_zero]

lemma color_add (z') : color u l (z+z') = color u l z + color u l z' := by
  unfold color
  rw [← map_add]
  exact congrArg _ (funext fun w => dye_add (P.base w ≫ u) l (z.cochain w) (z'.cochain w))

lemma zip_color {J} (k : J ≤ I) :
    (zip u P k).total.f 2 (color u l z) = color u (k.trans l) z :=
  ((zip u P k).bix.total_single _ _).trans
    (congrArg _ (funext fun w => down_dye (P.base w ≫ u) l k (z.cochain w)))

lemma go_color (g : Q.Hom P f) :
    (go u I g).total.f 2 (color u l z) = color (f ≫ u) l (z.pull g) := by
  apply ((go u I g).bix.total_single ..).trans
  refine congrArg ((canvas I (f ≫ u) Q).bix.single _) (funext fun w => ?_)
  let v : P.Word 2 := fun j => g.index (w j)
  exact (z.map (dyeHom u l)).natural (P.meetSlice v 0) (P.meetSlice v 1) (g.meet w)

def swatch (l : I ≤ tail 1) (z : (Gm X).Cocycle P) (h : P.Cover zariski) :
    H I (Over.mk u) 2 :=
  paint u I h 2 ((canvas I u P).total.cls _ (d_color u l z))

variable (h : P.Cover zariski) (k : Q.Cover zariski)

lemma swatch_add (z') :
    swatch u l (z+z') h = swatch u l z h + swatch u l z' h := by
  unfold swatch
  rw [← map_add, ← Cx.cls_add]
  exact congrArg _ ((canvas I u P).total.cls_congr (color_add ..))

lemma lower_swatch {J} (a : J ≤ I) :
    lower a _ _ (swatch u l z h) = swatch u (a.trans l) z h := by
  rw [swatch, lower_paint, Cx.Hom.H_cls, swatch]
  exact congrArg _ ((canvas J u P).total.cls_congr (zip_color ..))

lemma pull_swatch (g : Q.Hom P f) :
    pull I (arrow u f) _ (swatch u l z h) = swatch (f ≫ u) l (z.pull g) k := by
  rw [swatch, pull_paint u h k I g, Cx.Hom.H_cls, swatch]
  exact congrArg _ ((canvas I _ Q).total.cls_congr (go_color ..))

lemma swatch_refine {Q : Family X} (k : Q.Cover zariski) (g : Q.Hom P (𝟙 X)) :
    swatch u l z h = swatch u l (z.pull g) k :=
  (pull_id _).symm.trans (pull_swatch u l z h k g)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas
