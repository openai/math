module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.HubGood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-!
# Estimates for ribbon band peels

Estimate transfer lemmas, usable in the proof of tameness of
ribbon systems. Also
`Ctrl.good_B`: band projector estimate via hub.
`Ctrl.peelB`: knot estimate for peeling.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon
open P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide
variable {C : Context} {I : Type} {u : I → ℝ}
  {X Y X' Y' : I → Ribbon} {D D' : I → C.R.Rect}
  {v : I → Place ℚ} {k l k' l' : I → ℝ}

namespace More

section
variable (h : ∀ i, More C (X i) (D i) (Y i))
include h

theorem good_B
    (hx : C.tame.GoodObj u (fun i => (((X i).wide C).band (v i)).B (k i) (l i)))
    (hd : C.tame.GoodObj u (fun i => C.specs.obj (D i))) :
    C.tame.GoodObj u (fun i => (((Y i).wide C).band (v i)).B (k i) (l i)) :=
  Knot.Label.good (fun i => (h i).label ..) hx hd

theorem peelB_tame
    (hy : C.tame.GoodObj u (fun i => (((Y i).wide C).band (v i)).B (k i) (l i))) :
    Knot.Tame C.R.plot (.basic u) (fun i => (X i).peelB C (D i) (Y i) (v i) (k i) (l i)) :=
  Knot.Tame.of_label (fun i => (h i).label ..) hy

theorem band_test (hx : Band.Test C.tame u (fun i => ((X i).wide C).band (v i)))
    (hd : C.tame.GoodObj u (fun i => C.specs.obj (D i))) :
    Band.Test C.tame u (fun i => ((Y i).wide C).band (v i)) where
  B mk ml := good_B h (hx.B mk ml) hd
  tr mk ml mk' ml' hk hl :=
    ((peelB_tame h (good_B h (hx.B mk ml) hd)).goodMap
      (peelB_tame h (good_B h (hx.B mk' ml') hd))
      (hx.tr mk ml mk' ml' hk hl) hd.id).congr (fun i => (h i).laws.tr ..)

theorem band_tame (hx : Band.Tame C.tame u (fun i => ((X i).wide C).band (v i)))
    (hd : C.tame.GoodObj u (fun i => C.specs.obj (D i))) :
    Band.Tame C.tame u (fun i => ((Y i).wide C).band (v i)) :=
  fun _ _ r e => band_test (fun i => h (r i)) (hx r e) ((hd.reindex r).mono e)

end

variable {h : ∀ i, More C (X i) (D i) (Y i)} {h' : ∀ i, More C (X' i) (D' i) (Y' i)}
  {f : ∀ i, C.specs.obj (D i) ⟶ C.specs.obj (D' i)}

namespace BMoves
variable {m : ∀ i, ((X i).wide C).band (v i) ⟶ ((X' i).wide C).band (v i)}
  {n : ∀ i, ((Y i).wide C).band (v i) ⟶ ((Y' i).wide C).band (v i)}
variable (w : ∀ i, (h i).BMoves (h' i) (f i) (m i) (n i))
include w

theorem good_app (hf : C.tame.GoodMap u f)
    (hy : C.tame.GoodObj u (fun i => (((Y i).wide C).band (v i)).B (k i) (l i)))
    (hy' : C.tame.GoodObj u (fun i => (((Y' i).wide C).band (v i)).B (k' i) (l' i)))
    {hk : ∀ i, (m i).Allows (k i) (k' i)} {hl : ∀ i, (m i).Allows (l i) (l' i)}
    (hm : C.tame.GoodMap u (fun i => (m i).app (hk i) (hl i))) :
    C.tame.GoodMap u (fun i => (n i).app ((w i).allows (hk i)) ((w i).allows (hl i))) :=
  ((peelB_tame h hy).goodMap (peelB_tame h' hy') hm hf).congr (fun i => (w i).app _ _)

variable {F : ∀ i, (((Y i).wide C).band (v i)).Frame}
  {F' : ∀ i, (((Y' i).wide C).band (v i)).Frame} {t : I → Toll}

theorem map_test (hf : C.tame.GoodMap u f)
    (hy : Band.Frame.Tame C.tame u F) (hy' : Band.Frame.Tame C.tame u F')
    (hm : Band.MapTest C.tame u m) (ht : Toll.Test u t) (fit : ∀ i, (m i).Fits (t i)) :
    Band.MapTest C.tame u n :=
  .of_toll hy hy' ht (fun i => (w i).fits (fit i)) fun mk ml =>
    good_app w hf (hy.obj.here.B mk ml) (hy'.obj.here.B (ht.edge mk) (ht.edge ml))
      (hm.app mk ml (ht.edge mk) (ht.edge ml) (fun i => fit i _) (fun i => fit i _))

theorem map_tame (hf : C.tame.GoodMap u f)
    (hy : Band.Frame.Tame C.tame u F) (hy' : Band.Frame.Tame C.tame u F')
    (hm : Band.MapTame C.tame u m) (ht : Toll.Tame u t) (fit : ∀ i, (m i).Fits (t i)) :
    Band.MapTame C.tame u n :=
  fun _ _ r e => map_test (fun i => w (r i)) ((hf.reindex r).mono e)
    ((hy.reindex r).mono e) ((hy'.reindex r).mono e) (hm r e) (ht r e) (fun i => fit (r i))

end BMoves

theorem Moves.map_tame {m : ∀ i, (X i).wide C ⟶ (X' i).wide C}
    {n : ∀ i, (Y i).wide C ⟶ (Y' i).wide C}
    (w : ∀ i, (h i).Moves (h' i) (f i) (m i) (n i))
    (hf : C.tame.GoodMap u f)
    {F : ∀ i, ((Y i).wide C).Frame} {F' : ∀ i, ((Y' i).wide C).Frame}
    (hy : Frame.Tame C.tame Place.sizeR u F) (hy' : Frame.Tame C.tame Place.sizeR u F')
    (hm : MapTame C.tame Place.sizeR u m)
    {t} (ht : Fee.Tame Place.sizeR u t) (fit : ∀ i, (m i).Fits (t i)) :
    MapTame C.tame Place.sizeR u n :=
  .of_one hy hy' ht (fun i => (w i).fits (fit i)) (v := fun _ => .two) (.const ..) <|
    BMoves.map_tame (fun i => (w i).band .two) hf (hy.band (.const ..)) (hy'.band (.const ..))
      (hm.localMap (.const ..)) (ht.toll (.const ..)) (fun i => fit i _)

end More

namespace Ctrl

theorem good_B (hx : Ctrl C u X)
    (mv : Moderate u (fun i => (v i).sizeR)) (mk : Moderate u k) (ml : Moderate u l) :
    C.tame.GoodObj u (fun i => (((X i).wide C).band (v i)).B (k i) (l i)) :=
  ((hx.mirror v).hub_good (fun _ => leaves_mirror ..) mv mk ml).congr
    (fun i => ((hx.valid i).mirror_B ..).symm)

theorem peelB (hy : Ctrl C u Y) (h : ∀ i, More C (X i) (D i) (Y i))
    (mv : Moderate u (fun i => (v i).sizeR)) (mk : Moderate u k) (ml : Moderate u l) :
    Knot.Tame C.R.plot (.basic u) (fun i => (X i).peelB C (D i) (Y i) (v i) (k i) (l i)) :=
  More.peelB_tame h (hy.good_B mv mk ml)

theorem good_specs (hy : Ctrl C u Y) (h : ∀ i, More C (X i) (D i) (Y i)) :
    C.tame.GoodObj u (fun i => C.specs.obj (D i)) :=
  C.specs_good (hy.more_rect h).fast

theorem good_specs_inc (hy : Ctrl C u Y) (hy' : Ctrl C u Y')
    (h : ∀ i, More C (X i) (D i) (Y i)) (h' : ∀ i, More C (X' i) (D' i) (Y' i))
    (le : ∀ i, D i ≤ D' i) :
    C.tame.GoodMap u (fun i => Box.inc C.specs (le i)) :=
  Raw.goodMap (C.specs_inc_good (hy.more_rect h).fast (hy'.more_rect h').fast le)

end Ctrl
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
