module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fever
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FrameCap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FatEpic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.HubBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LawsImpl

/-!
# Feeding from a pane

Restriction compatibility for the quantitative heater.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace

open _root_.CategoryTheory CategoryTheory
open P3.Raw Wide

variable {C : Context} {D F : Sheet C} {a : Spokes} {v : Place ℚ} {k l : ℝ}

lemma feed_of {x : (D.source a).Global F.lamp}
    (hk : (x.view v).Depth k) (l)
    (eq : x.map (D.srcShift F a a) = F.spark (F.ribbon a)) :
    Feed a D F v k l ((x.view v).app hk l) := by
  intro M
  let y := x.push _ (D.can a M)
  let z := (y.pre (F.litAt M.obj).hom).map (D.connect a M).inv
  have connect : z.map (D.connect a M).hom = y.pre (F.litAt M.obj).hom := by
    rw [Global.map_map,Iso.inv_hom_id,Global.map_id]
  have shift : z.map (D.shift F a a M) = F.ember a M := by
    suffices (z.map (D.shift F a a M)).map (F.connect a M).hom =
        (F.litSpark a M).pre (F.litAt M.obj).hom by
      rw [Sheet.ember,←this,Global.map_map _ (F.connect a M).hom,Iso.hom_inv_id,Global.map_id]
    rw [Global.map_map, D.shift_connect, ← Global.map_map,connect,Global.pre_map]
    unfold y
    rw [←Global.map_push,eq]; rfl
  have hy : (y.view v).Depth k := by rw [Global.push_view]; exact hk.push _ _
  have hz : (z.view v).Depth k := by
    rw [Global.map_view,Global.pre_view]
    exact (hy.pre _).map ((D.fits_connect_inv a M v).refl k)
  refine ⟨(z.view v).toJet hz, ?_, ?_⟩
  · rw [Sheet.kindling,Band.Local.toJet_ι_assoc,←Band.Local.map_toLaurent,
      ←Global.map_view,shift,Band.Local.toJet_ι]
  have view := congrArg (fun g => Global.view g v) connect
  simp only [Global.map_view,Global.pre_view] at view
  rw [Band.Local.toJet_π_assoc, ←D.connect_app a M, ←Band.Local.map_app, Band.Local.congr_app view,
    Band.Local.pre_app hy]
  exact congrArg (_ ≫ ·) (Band.Local.push_app _ ((D.can a M).band v) hk l).symm

open Ribbon

structure Window (Y : Ribbon) (F : Sheet C) (v : Place ℚ) (k l : ℝ) : Prop where
  valid : Y.Valid C
  pane : Y.pane = Y
  scalar : Y.coeff = 1
  shape : Y.frameRect C v k l = F.box
  high : (Y.wide C).High (Y.frameCap v k l)

namespace Window

variable {Y : Ribbon} (w : Window Y F v k l)
include w

lemma cell :
    ((Y.wire C).dressE (Y.frameCap v k l)).cell = F.lampDress.cell := by
  change (Y.wireData C).cellE _ = (C.plain F.box).cell
  rw [w.valid.frameCap (by rw [←w.pane,leaves_pane]) w.scalar,w.shape]
  rfl

lemma band_eq : ((Y.wide C).band v).B k l = F.lamp := by
  rw [w.valid.pane_scalar w.pane w.scalar,w.shape]
  rfl

/-- Rectangle label as a global column on the pane,
of pole bound given by the tuned cap. -/
def light : (Y.wide C).Global F.lamp :=
  .of w.high (F.lampDress.res ((Y.wire C).dressE _))

lemma spark (ha : P3.Raw.Valid C a)
    (r : Restrict Y (F.ribbon a)) :
    w.light.map (res C Y (F.ribbon a)) = F.spark (F.ribbon a) := by
  obtain ⟨p,hp,h⟩ := ((F.ribbon a).wide C).exists_high_ge (0 ⊔ Y.frameCap v k l)
  obtain ⟨h₀,h₁⟩ := sup_le_iff.mp h
  have x := F.grants ha
  rw [light, Global.of_map w.high hp ((r.fits w.valid x.valid).le h₁),
    r.res_onE w.valid x.valid _ _ h₁]
  erw [F.valid_lampDress.res_comp (w.valid.dressE w.high) (x.valid.dressE hp),
    x.of_res hp h₀]
  · rw [w.cell]; exact .refl _
  rw [w.cell]
  exact x.refines_E h₀

omit w in lemma cap (Y v k l) : k ≤ -frameCap Y v k l v := by simp

lemma bound : w.light.Bound (Y.frameCap v k l) := Global.of_bound _ _

lemma depth : (w.light.view v).Depth k := (w.bound v).mono (cap ..)

lemma beam : (w.light.view v).app w.depth l = eqToHom w.band_eq.symm := by
  rw [←Global.app_read' w.high w.bound v (cap ..)]
  unfold light
  rw [Global.of_app]
  let E := (Y.wire C).dressE (Y.frameCap v k l)
  let B := (Y.wire C).dressB v k l
  let Z := Y.bridge C v k l
  have tri :
      E.cell.Refines Z.cell ∧ B.cell.Refines Z.cell ∧
      (Y.wide C).read v l w.high (cap ..) ≫ B.res Z = E.res Z ∧ IsIso (B.res Z) :=
    w.valid.wire.dress_triangle v l w.high (cap ..)
  have iso := tri.2.2.2
  have b : B.res Z = eqToHom w.band_eq ≫ F.lampDress.res Z := by
    suffices ∀ e : B.raw = F.lampDress.raw,
        B.res Z = eqToHom e ≫ F.lampDress.res Z from this _
    unfold B Sheet.lampDress
    rw [w.valid.pane_dress w.pane, ←w.shape]
    have h : Lit Y C := ⟨w.valid, by rw [←w.pane,leaves_pane], w.scalar⟩
    intro
    exact h.hub_bridge v k l
  erw [←cancel_mono (B.res Z), Category.assoc, tri.2.2.1,b,
    eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  exact F.valid_lampDress.res_comp (w.valid.dressE w.high) (w.valid.bridge ..)
    (by rw [w.cell]; exact .refl _) tri.1

/-- Feed by the literal identification with the pane band,
followed by band restriction. -/
lemma feed (ha : P3.Raw.Valid C a)
    (r : Restrict Y (F.ribbon a))
    (g : Link C Y (D.ribbon a)) (h : Link C (D.ribbon a) (F.ribbon a))
    (p : ((res C Y (D.ribbon a)).localMap v).Fits 1) :
    Feed a D F v k l
      (eqToHom w.band_eq.symm ≫ ((res C Y (D.ribbon a)).localMap v).app (p.refl k) (p.refl l)) := by
  rw [←w.beam, ←Band.Local.map_app]
  refine feed_of (x := w.light.map (res C Y (D.ribbon a))) (w.depth.map (p.refl k)) _ ?_
  rw [Global.map_map, Sheet.srcShift, g.comp h, w.spark ha r]

end Window

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ}

lemma cast_good {M : Type*} [Category* M] {T : TameSys M} {X Y X' Y' : I → M}
    {f : ∀ i, X i ⟶ Y i} (h : T.GoodMap u f)
    (ex : ∀ i, X' i = X i) (ey : ∀ i, Y i = Y' i) :
    T.GoodMap u (fun i => eqToHom (ex i) ≫ f i ≫ eqToHom (ey i)) := by
  obtain rfl := funext ex
  obtain rfl := funext ey
  simpa

lemma gapped (u : I → ℝ) (X : Ribbon) : Gapped u (fun _ => X) := by
  obtain ⟨M,h⟩ := (X.leaves.finite_toSet.image
    (fun i => |(X.width i - (X.star.spoke i).mass)⁻¹|)).bddAbove
  exact (ExpLin.const _ M).of_le' (fun i => h ⟨_,i.prop,rfl⟩)

lemma feeds {E : Ribbon} (ha : P3.Raw.Valid C a) (he : E.Valid C)
    (fat : E.Fat) (reset : Reset E (D.ribbon a) v.spare)
    {F : I → Sheet C} {k l : I → ℝ}
    (mk : Moderate u k) (ml : Moderate u l)
    (rise : ∀ i, Restrict (D.ribbon a) ((F i).ribbon a))
    (above : ∀ i, Restrict E ((F i).ribbon a))
    (w : ∀ i, Window E.pane (F i) v (k i) (l i)) :
    ∃ f g, C.tame.GoodMap u f ∧ C.tame.GoodMap u g ∧
      ∀ i, g i ≫ f i = 𝟙 _ ∧ Feed a D (F i) v (k i) (l i) (f i) := by
  let X := D.ribbon a
  let Z := E.keep ∅
  let Y := E.pane
  have hz := fat.valid he ∅
  have hx := D.valid ha
  have hy : Y.Valid C := he.pane (fat.passive he)
  have hops : Restrict Y Z := .pane Z
  have act : Restrict Z E := .keep E ∅
  have g := hops.activation_eq hy hz rfl (by simp [Y]) (by simp [Z]) v
  have d := reset.spare_eq he hx
  have e := act.fits hz he v
  let seqi i := ((w i).band_eq.symm.trans (g.B (k i) (l i)))
  let seqo i := d.B (k i) (l i)
  have v' : Moderate u (fun _ => v.sizeR) := .const ..
  have U := Ctrl.const u hz
  have V := Ctrl.const u he
  have sp := (V.fat_epic (fun _ => fat) (gapped ..) (fun _ => ∅)).band U.tame V.frame_tame v' mk ml
  have S := ((restrict_tame U V (fun _ => act)).here.localMap v').app mk ml mk ml
    (fun i => e.refl _) (fun i => e.refl _)
  refine ⟨_,_, cast_good S seqi seqo, cast_good sp (fun i => (seqo i).symm) (fun i => (seqi i).symm),
    fun i => ⟨?_,?_⟩⟩
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      SplitEpi.id_assoc, eqToHom_trans]
  have j := hops.link hy hz
  have p := act.link hz he
  have q := reset.link he hx
  have comp : (res C Y Z).localMap v ≫ (res C Z E).localMap v ≫
      (res C E X).localMap v = (res C Y X).localMap v := by
    rw [p.band_comp q,j.band_comp (p.trans q)]
  have fit : ((res C Y X).localMap v).Fits 1 := by
    rw [←comp]
    exact g.fits.trans (e.trans d.fits)
  erw [←eqToHom_trans_assoc (w i).band_eq.symm (g.B _ _),←g.app,←d.app,
    Band.Hom.app_app,Band.Hom.app_app,Band.Hom.congr_app comp]
  exact (w i).feed ha ((hops.trans act).trans (above i))
    ((j.trans p).trans q) ((rise i).link hx ((F i).valid ha)) fit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace
