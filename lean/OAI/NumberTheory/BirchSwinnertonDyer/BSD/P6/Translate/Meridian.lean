module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Stage.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P4 LegTwist
open scoped Cut

namespace Meridian
variable {C : Context} (W : WX C)
abbrev b := Ctrl.const W.b.u C.R.b
lemma b_nn : 0 ≤ b W := fun _ => C.R.b_pos.le

abbrev X := W.XG (.clear _)

variable (i : W.I) {w : W.α → Wrd W.I} {p q : Cut W.P} {d : W.P}

/-- The marker-cut slot. -/
abbrev slot (i : W.I) (w : W.α → Wrd W.I) (p : Cut W.P) :=
  QSlot (X W w) [pinCut i p]

lemma sub_pin [Subsingleton W.I] (i : W.I) (d : W.P) (p : Cut W.P) :
    (base d : W.T) - (pinCut i p).val = base (d - p.val) := by
  change rectangle (fun _ => d) - rectangle (unitVec i p.val) =
    rectangle (fun _ => d - p.val)
  rw [← map_sub]
  congr 1
  ext1 k
  rw [Subsingleton.elim k i, Pi.sub_apply, unitVec_same]

/-! ## Calibrate scalar slots via width equal to marker mass -/

lemma one_valid : W.Valid 1 := .one _ W.allows

section
attribute [local instance 2000] Preorder.smallCategory

lemma box_law : Rect.BoxLaw 0 W.rectDeck :=
  C.R.cert.win_law W.b (fun i => (W.scalarAxes i).range_subset)

lemma scalar_vanish (i : W.I) (hd : mass d = 0) :
    Concentrated (X W 1) (.base d) ∧ IsZero ((Γ (X W 1)).obj (.base d)) := by
  have h : W.wideRect (fun _ => d) := fun _ => hd.ge
  exact ⟨(W.sound_rect h).conc, (((reps _).map_isZero
    ((box_law W).zero (fun _ => d) i (by simp [hd]))).of_iso (W.rectRep h).iso)⟩

lemma scalar_rep (hd : mass d = b W) :
    Nonempty (RepAt (X W 1) (.base d) (vunit _)) := by
  have hr : mass W.ref = b W := Ctrl.ext (funext fun _ => C.R.mass_ref)
  have h : W.wideRect (fun _ => d) := fun _ => (b_nn W).trans hd.ge
  have k : W.wideRect (fun _ => W.ref) := fun _ => (b_nn W).trans hr.ge
  have : Rect.Flexible W.P := by
    constructor
    intro p hp w hw
    obtain ⟨q,hq,g,u⟩ := PoleSite.fresh hp hw
    exact ⟨q,hq,u,Ctrl.ext (funext fun i => (Pole.apart_iff (hp i) (hq i)).mp (g i))⟩
  obtain ⟨e⟩ : Nonempty (W.rectVP (fun _ => d) ≅ W.rectVP (fun _ => W.ref)) :=
    (box_law W).iso (fun _ => by rw [hd, hr])
  exact ⟨(W.unitRep (.clear _)).pre (((W.rectRep h).post e).iso ≪≫ (W.rectRep k).iso.symm)⟩

end

lemma critical [Subsingleton W.I] (hp : mass p.val = b W) (hd : mass d = b W) :
    Nonempty (RepAt (slot W i 1 p) (.base d) (vunit _)) := by
  have m : mass (d - p.val) = 0 := by rw [map_sub,hd,hp,sub_self]
  have h := scalar_vanish W i m
  rw [← sub_pin W i d p] at h
  have r := W.reg_pin (.clear _) (one_valid W) i p
  have a := (r.ses_sections h.1).isIso_g_iff.mpr h.2
  exact ⟨(scalar_rep W hd).some.pre (@asIso _ _ _ _ _ a).symm⟩

lemma move [Subsingleton W.I] (hw : W.Valid w) (g : apart p.val q.val) :
    Nonempty ((Γ (slot W i w p)).obj (.base (d - q.val)) ≅
              (Γ (slot W i w p)).obj (.base d)) := by
  rw [← sub_pin W i d q]
  have r := QSlot.regular_singleton.mpr (W.reg_pin (.clear _) hw i p)
  have h : SlotAcyclic (RΓ (X W w)) [pinCut i p, pinCut i q] :=
    (W.frameG (.clear _) hw).sliced.cr i g
  have a := ((W.isPMatG (.clear _) hw).toIsSheaf.iso_qslot_iff r).mpr
    (h.subperm (List.Perm.swap ..).subperm) (.base d)
  exact ⟨(sections _ _).mapIso (@asIso _ _ _ _ _ a)⟩

lemma calibrated [Subsingleton W.I] (hp : mass p.val = b W) (hd : b W ≤ mass d) :
    Nonempty (RepAt (slot W i 1 p) (.base d) (vunit _)) := by
  obtain ⟨x,hx,g,m⟩ := PoleSite.fresh p.property (sub_nonneg.mpr hd)
  let q : Cut W.P := ⟨x,hx⟩
  have e : mass (d - q.val) = b W := by
    rw [map_sub,show mass q.val = _ from m,sub_sub_cancel]
  exact ⟨(critical W i hp e).some.pre (move W i (one_valid W) (q := q) g).some.symm⟩

/-! ## Tate at infinity -/

abbrev bw : Cut (Ctrl W.b.u ℝ) := ⟨_,b_nn W⟩

abbrev infinity : Cut W.P := (atlas _).cut false (bw W)
lemma infinity_mass : mass (infinity W).val = b W := (atlas _).mass_ray ..

abbrev positive := Letter.plus Primary.tate

abbrev tate (i : W.I) : W.α → Wrd W.I := fun _ => .ins positive i 0

variable (light : W.b.Light)
include light

lemma tate_valid : W.Valid (tate W i) :=
  .ins light W.allows (by rw [C.full.alphabet]; trivial) (fun _ => i) (.const ..)

lemma betti :
    Nonempty (slot W i (tate W i) (infinity W) ≅ slot W i 1 (infinity W)) := by
  have hw := tate_valid W i light
  have f := Station.Ports.bettiOut (S := W.station) positive i (fun _ => 0) (bw W)
    hw (fun _ => .const _ (C.R.b / Real.exp 0))
  have g := Station.Ports.bettiIn (S := W.station) positive i (fun _ => 0) (bw W)
    hw (fun _ => .const _ (C.R.b / Real.exp 0))
  have h := f.isIso g
    (fun k p l _ => WAtom.bettiIn_out (tate W i k) i ((bw W).atIndex k) p (l i))
    (fun k p l _ => WAtom.bettiOut_in (tate W i k) i ((bw W).atIndex k) p (l i))
  exact ⟨@asIso _ _ _ _ _ h⟩

lemma infinity_rep [Subsingleton W.I] (hd : b W ≤ mass d) :
    Nonempty (RepAt (slot W i (tate W i) (infinity W)) (.base d) (vunit _)) :=
  ⟨(calibrated W i (infinity_mass W) hd).some.pre ((Γiso (betti W i light).some).app _)⟩

omit light

/-! ## Split at wide enough rectangles -/

attribute [local instance] Abelian.hasFiniteBiproducts
  hasBinaryBiproducts_of_finite_biproducts

lemma of_ses {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]
    {x y z : Obj P} {f : x ⟶ y} {g : y ⟶ z} (h : IsSES f g)
    {u v : P} (r : RepBy x u) (s : RepBy z v) :
    Nonempty (RepBy y (u ⊞ v)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (reps P)
  have t := @ShortComplex.ShortExact.splittingOfProjective _ _ _ _ h.shortExact
    (Obj.projective ⟨_,⟨s.iso.symm⟩⟩) _
  exact ⟨⟨t.isoBinaryBiproduct ≪≫ biprod.mapIso r.iso s.iso ≪≫
    ((reps P).mapBiprod _ _).symm⟩⟩

variable [Subsingleton W.I]

lemma high (hw : W.Valid w) (h : W.margins hw 0 i ≤ mass d) :
    Concentrated (X W w) (.base d) := by
  have e : (Set.univ : Set W.I) = {i} := Set.ext (fun j =>
    iff_of_true trivial (Subsingleton.elim _ _))
  have t := (W.flex_ord (.clear _) hw).upper (U := .univ) (D := .base d)
    (by rw [e,Twist.bigOn_singleton]; simpa using h)
  exact concentrated_iff.mpr (by simpa using t)

lemma pin_rep (hw : W.Valid w)
    (h : W.margins hw 0 i ≤ mass (d - p.val)) :
    ∃ T, Nonempty (RepAt (slot W i w p) (.base d) T) := by
  have c := high W i hw h
  rw [← sub_pin W i d p] at c
  have c' := high W i hw (h.trans (mass.monotone' (sub_le_self _ p.property)))
  have r := W.reg_pin (.clear _) hw i p
  obtain ⟨T,⟨e⟩⟩ := ((W.isPMatG (.clear _) hw).qslot (QSlot.regular_singleton.mpr r)).repr
    (r.concentrated c' c)
  exact ⟨T,⟨⟨e.symm⟩⟩⟩

lemma unmarked (hw : W.Valid w) (h : W.margins hw 0 i ≤ mass d) :
    ∃ U, Nonempty (RepAt (X W w) (.base d) U) := by
  obtain ⟨U,⟨e⟩⟩ := (W.isPMatG (.clear _) hw).repr (high W i hw h)
  exact ⟨U,⟨⟨e.symm⟩⟩⟩

lemma divide (hw : W.Valid w)
    (h : W.margins hw 0 i ≤ mass (d - p.val))
    {U T : W.vp}
    (r : Nonempty (RepAt (X W w) (.base (d - p.val)) U))
    (s : Nonempty (RepAt (slot W i w p) (.base d) T)) :
    Nonempty (RepAt (X W w) (.base d) (U ⊞ T)) := by
  have c := high W i hw h
  rw [← sub_pin W i d p] at r c
  exact of_ses ((W.reg_pin (.clear _) hw i p).ses_sections c) r.some s.some

/-! ## Shift the pole against infinity -/

include light

theorem splittings (hp : mass p.val = b W) :
    ∃ (d : ℤ → W.T) (U T : ℤ → W.vp), ∀ j,
      Nonempty (RepAt (slot W i 1 p) (d j) (vunit _)) ∧
      Nonempty (RepAt (slot W i (tate W i) p) (d j) (T j)) ∧
      Nonempty (U j ⊞ vunit _ ≅ U (j - 1) ⊞ T j) := by
  have hw := tate_valid W i light
  let margin := W.margins hw 0 i
  obtain ⟨z,_,_,m⟩ := PoleSite.fresh p.property (le_sup_right (a := margin) (b := 0))
  let q := infinity W
  have mq : mass q.val = b W := infinity_mass W
  let d (j : ℤ) := z + q.val + j • (p.val - q.val)
  have md (j) : mass (d j) = (margin ⊔ 0) + b W := by
    simp [d,m,mq,hp]
  have wide (j) : b W ≤ mass (d j) :=
    (le_add_of_nonneg_left le_sup_right).trans (md j).ge
  have wideP (j) : margin ≤ mass (d j - p.val) := by
    rw [map_sub,md,hp,add_sub_cancel_right]
    exact le_sup_left
  have wideQ (j) : margin ≤ mass (d j - q.val) := by
    rw [map_sub,md,mq,add_sub_cancel_right]
    exact le_sup_left
  choose U u using fun j => unmarked W i hw (wideQ j)
  choose T t using fun j => pin_rep W i hw (wideP j)
  refine ⟨fun j => base (d j),U,T,fun j =>
    ⟨calibrated W i hp (wide j), t j, ?_⟩⟩
  have e : d (j - 1) - q.val = d j - p.val := by
    unfold d
    rw [sub_smul,one_smul]
    abel
  have f := u (j - 1)
  rw [e] at f
  obtain ⟨r⟩ := divide W i hw (wideQ j) (u j) (infinity_rep W i light (wide j))
  obtain ⟨s⟩ := divide W i hw (wideP j) f (t j)
  exact ⟨r.cmp s⟩

end Meridian

namespace Stage
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (X : Stage)

public theorem ledger : Nonempty X.Ledger := by
  let W := X.specWX Bgt.spark.u
  have : Subsingleton W.I := inferInstanceAs (Subsingleton ↥({X.y} : Finset ℝ))
  let m := X.C.tateMarker W.b.u
  let p : Cut W.P := ⟨m.pole,m.nonneg⟩
  have hp : mass p.val = Meridian.b W :=
    Ctrl.ext (funext fun _ => (Pole.mass_eq_width _).trans X.C.tateMarkPole_width)
  obtain ⟨d,U,T,h⟩ := Meridian.splittings W X.yy (Budget.light_basic _) hp
  let P : W.Paint X.Specs := X.specZone.ink _
  let e := Vec.pushIso P.f
  refine ⟨⟨d, fun j => P.f.obj (T j), fun j => P.f.obj (U j),
    fun j => P.rep (h j).2.1.some,
    fun j => (P.rep (h j).1.some).post e.symm, ?_⟩⟩
  intro j
  have := preservesBinaryBiproducts_of_preservesBinaryProducts P.f
  exact ⟨biprod.mapIso (Iso.refl _) e ≪≫ (P.f.mapBiprod _ _).symm ≪≫
    P.f.mapIso (h j).2.2.some ≪≫ P.f.mapBiprod _ _⟩

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
