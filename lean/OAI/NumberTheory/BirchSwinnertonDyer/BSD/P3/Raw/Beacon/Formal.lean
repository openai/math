module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.PanelTags.Display

/-!
# Beacon on formal panels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Beacon
open SharedCat
variable {J : Finset ℝ}

open Opposite Common P4 Wide
variable {C : Context} {X : Subsets J ⥤ Wide (Place ℚ) (Curr C)}
variable (h : Static X)
open Formal

variable (u : TagDesk C)

abbrev marks (q : Panel) (s) := (u.per (X.obj s)).tag q

lemma transfer (q : Panel) {s t} (f : s ⟶ t) :
    (marks (X := X) u q s).Maps (marks u q t)
      ((actual h q ⋙ incl C).map f) :=
  u.panel_maps (q.ready (h.fits f))

abbrev tagged (c : Child) (q : Panel) : Subsets J ⥤ IP C where
  obj s := (marks u q s).child c
  map f := (transfer h u q f).child c
  map_id s := (transfer h u q _).relates.unique (.id _) ((actual h q ⋙ incl C).map_id s) c
  map_comp f g := (transfer h u q _).relates.unique
    ((transfer h u q f).relates.comp (transfer h u q g).relates)
    ((actual h q ⋙ incl C).map_comp f g) c

abbrev inTag {q q'} (x : actual h q ⟶ actual h q')
    (m : ∀ s, (marks u q s).Maps (marks u q' s) ((incl C).map (x.app s))) (c : Child) :
    tagged h u c q ⟶ tagged h u c q' where
  app s := (m s).child c
  naturality s t f :=
    (transfer h u q f).child_sq (m t) (m s) (transfer h u q' f)
      ((Functor.whiskerRight x (incl C)).naturality f) c

def tagInlet (v : Place ℚ) (d : ℝ) :=
  inTag h u (actInlet h v d)
    (fun s => (u.per (X.obj s)).inlet_maps v d)

def tagQuo (S) (v : SPlace ℚ S) :=
  inTag h u (actQuo h S v) (fun s => u.comp_maps (X.obj s) v)

lemma loc_map (S) (v : SPlace ℚ S) (s) :
    (marks u (.mero S) s).Maps (marks u (.laur v.val) s)
      ((incl C).map ((actLoc h S v).app s)) :=
  (u.jump_maps (X.obj s) (Node.toLaur S v.val)).eq
    ((incl C).congr_map (Node.jump_laur _ _))

def tagLoc (S) (v : SPlace ℚ S) :=
  inTag h u (actLoc h S v) (loc_map h u S v)

lemma tagSES (S c) :
    RowSES (fun v => tagLoc h u S v c) (fun v => tagQuo h u S v c) := by
  refine .of_app fun s => ?_
  have e (v : SPlace ℚ S) :
      (tagLoc h u S v c).app s = (u.jump_maps (X.obj s) (Node.toLaur S v.val)).child c :=
    (loc_map h u S v s).child_congr _ ((incl C).congr_map (Node.jump_laur _ _).symm) c
  rw [funext e]
  exact u.principal _ S c

def tagProj v d l :
    tagged h u .f (.jet v d) ⟶ h.B v d l ⋙ incl C where
  app s := (u.per (X.obj s)).proj v d l
  naturality _ _ f :=
    PanelTags.jet_wire ((h.fits f v).refl d) (transfer h u (.jet v d) f)
      ((h.fits f v).refl l)

def tagPost S (a : Range X S) :
    h.E a.val a.property.1 ⋙ incl C ⟶ tagged h u .f (.mero S) where
  app s := (u.per (X.obj s)).post S (a.property.1 s) a.property.2.allowed
  naturality s t f :=
    ((u.per (X.obj s)).mero_wire (u.per (X.obj t)) S (a.property.1 s) a.property.2.allowed
      (X.map f) ((h.fits f).integral _) (transfer h u (.mero S) f)
      (a.property.1 t) a.property.2.allowed ((h.fits f).refl _)).symm

abbrev tagCourse : Course h (incl C) (tagged h u .f) where
  loc S v := tagLoc h u S v .f
  quo S v := tagQuo h u S v .f
  ses S := tagSES h u S .f
  inlet v d := tagInlet h u v d.unop .f
  post := tagPost h u
  proj := tagProj h u
  view _ a v s := (u.per (X.obj s)).observe v.val _ (a.property.1 s) le_rfl
  commute S a v s :=
    (u.per (X.obj s)).loc v.val _ S (a.property.1 s) le_rfl a.property.2.allowed
      (loc_map h u S v s)
  reading _ a v l s := (u.per (X.obj s)).observe_proj v.val _ l (a.property.1 s) le_rfl
  laur v := Reach.of_app fun s =>
    let t := u.per (X.obj s)
    Reach.of_isColimit (t.laurIsColimit v)
      (fun l => inferInstanceAs (Mono (t.inlet v l.unop)))
  mero S := Reach.of_app fun s =>
    let t := u.per (X.obj s)
    (Reach.of_isColimit (t.meroIsColimit S)
      (fun a => inferInstanceAs (Mono (t.post S a.property.1 a.property.2.allowed)))).final
      (Range.openAt s)

section
variable (v : Place ℚ) (d : ℝ)
open Functor

abbrev proMast := mast h v d ⋙ (whiskeringRight _ _ _).obj Pro.const

abbrev tagCone : Cone (proMast h v d ⋙ (whiskeringRight _ _ _).obj Ind.yoneda) :=
  Cone.mk (tagged h u .f (.jet v d)) {
    app l := tagProj h u v d l.unop
    naturality _ _ f := (Category.id_comp _).trans
      (NatTrans.ext (funext fun s =>
        (((u.per (X.obj s)).coneJet v d).w f).symm)) }

def tagCone_limit : IsLimit (tagCone h u v d) :=
  evaluationJointlyReflectsLimits _
    (fun s => (u.per (X.obj s)).jetIsLimit v d)

lemma signal_tagJet (p : Light h) : Signal (tagged h u .f (.jet v d)) :=
  signal_after (D := proMast h v d) Ind.yoneda (fun l => (p.band v d l.unop).map Pro.const)
    (c := tagCone h u v d) (tagCone_limit h u v d)

end

lemma Light.formal {h : Static X} (p : Light h) (q) :
    Signal (tagged h u .f q) :=
  (tagCourse h u).signal p (fun v d => signal_tagJet h u v d p) q

section
variable (q : Panel)

def back :
    tagged h u .b q ⟶ actual h q ⋙ incl C where
  app s := (marks u q s).ba
  naturality _ _ f := (transfer h u q f).ba

def kernelMap : tagged h u .k q ⟶ tagged h u .b q where
  app s := (marks u q s).kb
  naturality _ _ f := (transfer h u q f).kb.symm

def quotientMap : tagged h u .b q ⟶ tagged h u .f q where
  app s := (marks u q s).bf
  naturality _ _ f := (transfer h u q f).bf.symm

lemma kbf : IsSES (kernelMap h u q) (quotientMap h u q) :=
  .of_app (fun s => (marks u q s).ses)

end

/-- On kernels all jets already give Laurent. -/
lemma ker_iso {W : Wide (Place ℚ) (Curr C)} (t : PanelTags W) (v d) :
    IsIso (t.inlet_maps v d).k := by
  obtain ⟨f,e⟩ := (t.laur_k v _).mp (Feeds.refl _) d
  obtain ⟨g,w⟩ := (t.jet_k v d f).mpr (by rw [e]; exact Feeds.refl _)
  refine ⟨g,?_,?_⟩
  · rw [← cancel_mono (t.J v d).ka, ← cancel_mono ((incl C).map ((W.band v).jetι d))]
    erw [Category.id_comp, Category.assoc _ g, w, Category.assoc, e]
    exact (t.inlet_maps v d).ka
  · rw [← cancel_mono (t.L v).ka, Category.id_comp, Category.assoc]
    erw [(t.inlet_maps v d).ka, ← Category.assoc, w]
    exact e

instance (v d) : IsIso (tagInlet h u v d .k) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => ker_iso ..)

lemma k_total (p : Light h) (q)
    (t : ∀ s, IsIso ((back h u q).app s)) :
    Signal (tagged h u .k q) :=
  letI := NatIso.isIso_of_isIso_app (back h u q)
  left (kbf h u q)
    (Signal.iso (asIso (back h u q)) ((p.actual q).map _))
    (p.formal u q)

lemma k_signal (p : Light h) (q) : Signal (tagged h u .k q) := by
  have j v d := k_total h u p (.jet v d) (fun s => (u.per (X.obj s)).jet_b v d)
  cases q with
  | jet => exact j _ _
  | laur v => exact Signal.iso (asIso (tagInlet h u v 0 .k)).symm (j v 0)
  | prin S => exact k_total h u p _ (fun s => (u.per (X.obj s)).prin_b S)
  | mero S =>
    have z : IsZero (tagged h u .k (.mero S)) :=
      IsZero.iff_id_eq_zero _ |>.mpr (NatTrans.ext (funext fun s =>
        ((u.per (X.obj s)).mero_k S).eq_of_tgt ..))
    exact fun n _ => (H n).map_isZero z

lemma Light.child {h : Static X} (p : Light h) (c q) :
    Signal (tagged h u c q) := by
  cases c with
  | f => exact p.formal u q
  | k => exact k_signal h u p q
  | b => exact middle (kbf h u q) (k_signal h u p q) (p.formal u q)

end BSD.P3.Raw.Beacon

end OAI.NumberTheory.BirchSwinnertonDyer
