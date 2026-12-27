module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsTame

/-!
Triangular resolution of a band diagram.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open CategoryTheory Limits SharedCat

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide

variable {I : Type*} [Category* I]
    {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law]

abbrev rankFuel (i : ℤ) : ℝ := ell i

structure Span where
  lo : ℤ → ℤ
  hi : ℤ → ℤ
  mlo : Moderate rankFuel fun i => (lo i : ℝ)
  mhi : Moderate rankFuel fun i => (hi i : ℝ)

abbrev atom : Span where
  lo i := i
  hi i := i+1
  mlo := Poly.refl _
  mhi := Moderate.int_add (Poly.refl _) (.const _ _)

structure Hall (I : Type*) [Category* I] (T : TameSys C) where
  band : I ⥤ Band C
  co (X : I) : (band.obj X).Coords
  fits {X Y} (f : X ⟶ Y) : (band.map f).Fits 1
  tame (X : I) : Band.Coords.Tame T (0 : Unit → ℝ) (fun _ => co X)
  stable {X Y} (f : X ⟶ Y) : Band.MapTame T (0 : Unit → ℝ) (fun _ => band.map f)

namespace Hall
variable (H : Hall I T) (s : Span)

abbrev space (X : I) : Dia T where
  x i := (H.band.obj X).B (s.lo i) (s.hi i)
  good := (H.tame X (fun _ => ()) (.const _ _)).obj.B s.mlo s.mhi

abbrev read {X Y : I} (f : X ⟶ Y) : H.space s X ⟶ H.space s Y :=
  ⟨_,((H.stable f (fun _ => ()) (.const _ _)).app s.mlo s.mhi s.mlo s.mhi
    (fun _ => (H.fits f).refl _) (fun _ => (H.fits f).refl _)).mono (Moderate.refl _).ell⟩

variable [T.RankComplete]

@[instance_reducible]
def rotate : I ⥤ Tri T where
  obj X := ⟨H.space atom X⟩
  map {X Y} f :=
    let hd := (H.fits f).laurent_drop (H.co X) (H.co Y)
    let c := (H.stable f).laurent (H.tame _) (H.tame _) (.one ..) (fun _ => H.fits f)
    ⟨_, fun _ _ ne => by simpa using hd ne, ⟨_,(c.isRMap () hd).choose_spec.relax (Regime.L_le _)⟩⟩
  map_id X := MatSystem.hom_ext (congrArg DSeq.Hom.mat (show
    (H.band.map (𝟙 X)).laurent (H.co _) (H.co _) = 𝟙 _ by
      rw [H.band.map_id, Band.Hom.laurent_id]))
  map_comp f g := MatSystem.hom_ext (congrArg DSeq.Hom.mat (show
    (H.band.map (f ≫ g)).laurent (H.co _) (H.co _) =
    (H.band.map f).laurent (H.co _) (H.co _) ≫ (H.band.map g).laurent (H.co _) (H.co _) by
      rw [H.band.map_comp, Band.Hom.laurent_comp]))

lemma diagonal {X Y : I} (f : X ⟶ Y) :
    diag.map (H.rotate.map f) = H.read atom f :=
  Dia.ext fun _ => (H.band.map f).laurent_unit _ _ ((H.fits f).refl _) ((H.fits f).refl _)

end Hall

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
