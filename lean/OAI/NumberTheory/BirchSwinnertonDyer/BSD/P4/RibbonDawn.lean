module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Fluor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlazeWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula

/-!
# Critical activation

The one-leaf error vanishing gives band activation modulo any
mist. By the repetition test it is thus an isomorphism of VP.

Also, the two-leaf vanishing gives generation of high sections:
the two restriction maps from omitting either of two leaves are
jointly surjective, indeed jointly split epic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Critical.Stage

open P2 SharedCat WX _root_.CategoryTheory CategoryTheory Log

attribute [local irreducible] Γ

variable {C : Context} {W : WX C} (S : Stage W)


/-! ## Box descriptions -/

variable (a : W.Cap)

/-- Top twist for this cap. -/
abbrev top := S.base + W.pole S.r a

/-- Section box for a partial activation. -/
@[instance_reducible] def booth (ks : List W.I) : W.Box :=
  ⟨⟨S.w, ks.map S.cut⟩, S.top a⟩

abbrev sectionBox := S.h.wireBox.boxE a
abbrev bandBox (v : W.Plc) (k l : W.Depth) := S.h.wireBox.boxB v k l

lemma booth_eq {T : Stage W} {ks ls : List W.I} (w : S.w = T.w) (ps : ks.map S.cut = ls.map T.cut)
    (t : S.top a = T.top a) :
    S.booth a ks = T.booth a ls :=
  Box.ext w ps t

lemma sectionBox_eq : S.sectionBox a = S.booth a S.l := rfl
lemma pane_base : S.pane.base = S.base := S.pane.h.twist_eq S.h.toSample (fun _ => rfl)

lemma pane_w : S.pane.w = S.w := S.pane.h.w_eq S.h (fun _ => rfl)

lemma pane_top : S.pane.top a = S.top a :=
  congrArg₂ (fun b r => b + W.pole r a) S.pane_base (show S.pane.r = S.r from rfl)

lemma pane_sectionBox : S.pane.sectionBox a = S.booth a [] :=
  (S.pane.sectionBox_eq a).trans (booth_eq _ _ S.pane_w
    ((List.map_nil (f := S.pane.cut)).trans (List.map_nil (f := S.cut)).symm) (S.pane_top a))

variable {ks ls : List W.I}

lemma trim_base (hp : ks.Subperm S.l) : (S.trim hp).base = S.base :=
  (S.trim hp).h.twist_eq S.h.toSample (fun _ => rfl)

lemma trim_w (hp : ks.Subperm S.l) : (S.trim hp).w = S.w :=
  (S.trim hp).h.w_eq S.h (fun _ => rfl)

lemma trim_top (hp : ks.Subperm S.l) : (S.trim hp).top a = S.top a :=
  congrArg₂ (fun b r => b + W.pole r a) (S.trim_base hp) (show (S.trim hp).r = S.r from rfl)

lemma trim_sectionBox (hp : ks.Subperm S.l) :
    (S.trim hp).sectionBox a = S.booth a ks :=
  ((S.trim hp).sectionBox_eq a).trans (booth_eq _ _ (S.trim_w hp) (S.trim_ps hp) (S.trim_top a hp))


lemma booth_same (hp : ks.Perm ls) : (S.booth a ks).Same (S.booth a ls) :=
  ⟨⟨rfl,hp.map _⟩,rfl⟩

lemma booth_ref (hp : ks ⊆ ls) : (S.booth a ks).Refines (S.booth a ls) :=
  .of_subset rfl le_rfl (List.map_subset _ hp)

lemma booth_cons (i) :
    S.booth a (i::ks) = (S.booth a ks).cut (S.cut i) := rfl

variable (v : W.Plc) (k l : W.Depth)

abbrev mark := W.pin S.r v (l-k)

abbrev port (ks : List W.I) :=
  (S.booth (v.single (-k)) ks).cut (S.mark v k l)

lemma port_eq : S.port v k l S.l = S.bandBox v k l := rfl

lemma band_cut :
    S.bandBox v k l = (S.sectionBox (v.single (-k))).cut (S.mark v k l) := rfl

lemma pane_port : S.pane.bandBox v k l = S.port v k l [] :=
  (S.pane.band_cut ..).trans (congrArg₂ Box.cut (S.pane_sectionBox _)
    (congrArg (fun r => W.pin r v (l-k)) (show S.pane.r = S.r from rfl)))

lemma lift_port (ks) : (S.pane.bandBox v k l).Refines (S.port v k l ks) :=
  by
    rw [pane_port]
    exact (S.booth_ref _ (List.nil_subset ks)).cut _

lemma pane_band : (S.pane.bandBox v k l).Refines (S.bandBox v k l) :=
  S.lift_port v k l S.l

lemma blank_port (hp : ks.Subperm S.l) : (S.port v k l ks).Blank :=
  (S.h.records.capturesB v k l).sound.blank.subperm rfl ((List.subperm_cons _).mpr (by
    obtain ⟨_,e,h⟩ := hp; exact ⟨_,e.map _,h.map _⟩))

/-- Activation in a window, modulo any mist. -/
lemma iso_port (m : W.Mist) (hp : ks.Subperm S.l) :
    IsIso ((S.lift_port v k l ks).ray m) := by
  induction ks with
  | nil =>
    apply Box.Refines.ray_iso
    rw [pane_port]
    exact .refl _
  | cons i ks ih =>
    have sub : ks.Subperm (i::ks) := (List.sublist_cons_self ..).subperm
    have r : (S.port v k l ks).Refines (S.port v k l (i::ks)) :=
      (S.booth_ref _ sub.subset).cut _
    refine (S.lift_port v k l ks).ray_trans r (ih (sub.trans hp))
      (r.ray_cut (S.blank_port v k l hp)
        (p := S.cut i) ⟨⟨rfl,.swap ..⟩,rfl⟩ ?_)
    change Vanish (S.fog m) (W.pin S.r v (l-k) :: ks.map S.cut) (S.top _ - (S.cut i).val)
    rw [pin_nail]
    exact (S.strip_pole _).one m hp _


lemma band_iso (m : W.Mist) : IsIso ((S.pane_band v k l).ray m) :=
  S.iso_port v k l m (.refl _)


/-! ## Repetition -/

open Ribbon.Glaze

@[instance_reducible] def step {V : WX C} (s : W.Step V) : Stage V :=
  ⟨_,_,S.h.step s, fun i => S.crit (s.r i)⟩

lemma capB : (S.bandBox v k l).Captures
    (fun i => ((S.X i).wire C).dressB (v i) (k i) (l i)) := S.h.records.capturesB v k l

lemma beam_lifts (f : FitsAt C S.pane.X S.X v) :
    (S.pane.capB v k l).Lifts (S.capB v k l)
      (S.pane_band v k l).hom (fun i => beam C (f i) (k i) (l i)) :=
  fun i => ((S.pane.capB v k l).lifts_res (S.capB ..) _ i).trans
    ((Ribbon.Restrict.pane (S.X i)).res_app (S.pane.h.valid i) (S.h.valid i) ..).symm

lemma crosses [Nonempty W.α] (f : FitsAt C S.pane.X S.X v) :
    Crosses S.pane.h S.h v k l f := by
  let s := W.mistStep
  let T := S.step s
  have m := S.beam_lifts v k l f
  have n := T.beam_lifts (s.plc v) (s.ctrl k) (s.ctrl l) (fun i => f (s.r i))
  have := Box.CapturesG.reflect_iso m.hom
    ((S.pane.h.matchWire_step s T.pane.h).boxB v k l)
    ((S.h.matchWire_step s T.h).boxB v k l)
    n (T.band_iso _ _ _ W.mistReturn)
  exact ⟨asIso m.hom, fun _ => rfl⟩


/-! ## Generation -/

abbrev dress (x) := ((S.X x).wire C).dressE (a x)

variable {a}

abbrev stripe (x : W.α) (ks : List W.I) := W.k x '' {i | i ∈ ks}

variable (a) in
abbrev piece (ks) (x) := (((S.X x).keep (stripe x ks)).wire C).dressE (a x)

variable (hi : S.h.wireBox.High a)
include hi

lemma booth_caps (hp : ks.Subperm S.l) :
    (S.booth a ks).Captures (S.piece a ks) := by
  rw [← S.trim_sectionBox a hp]
  exact (S.trim hp).h.records.capturesE a
    ((show (S.trim hp).h.wireBox.ceil ≤ S.h.wireBox.ceil from
      fun x => Ribbon.ceil_keep_le (S.X x) C (stripe x ks)).trans hi)

lemma booth_top : (S.booth a S.l).Captures (S.dress a) := by
  rw [← sectionBox_eq]
  exact S.h.records.capturesE a hi


omit hi in
lemma booth_same_cons (i) :
    (S.booth a (i::ks)).Same ((S.booth a ks).cut (S.cut i)) := by
  rw [booth_cons]
  exact .refl _

lemma booth_span {i j} (hp : (i::j::ks).Subperm S.l) (x) :
    Span₂ ((S.piece a (j::ks) x).res (S.piece a (i::j::ks) x))
      ((S.piece a (i::ks) x).res (S.piece a (i::j::ks) x)) := by
  have p := (List.sublist_cons_self j ks).subperm
  have u := (List.sublist_cons_self i (j::ks)).subperm
  have v := (List.subperm_cons i).mpr p
  have r := S.booth_ref a u.subset
  have s := S.booth_ref a v.subset
  have c := S.booth_caps hi hp
  refine Box.span_send ((S.booth_caps hi (u.trans hp)).lifts_res c r)
    ((S.booth_caps hi (v.trans hp)).lifts_res c s) ?_ x
  exact r.span s ((S.booth_same_cons i).trans ((S.booth_same_cons j).cut _))
    (S.booth_same_cons j) (S.booth_same_cons i)
    ((S.strip_pole a).two hp) (S.booth_caps hi ((p.trans u).trans hp)).sound c

variable (x : W.α)

@[reassoc]
lemma booth_comp (hp : ks.Subperm S.l) (hu : ls.Subperm ks) :
    (S.piece a ls x).res (S.piece a ks x) ≫ (S.piece a ks x).res (S.dress a x) =
      (S.piece a ls x).res (S.dress a x) := by
  have tk := (S.booth_caps hi hp).sees x
  have tl := (S.booth_caps hi (hu.trans hp)).sees x
  have top := (S.booth_top hi).sees x
  exact tl.valid.res_comp tk.valid top.valid
    (tl.refines tk (S.booth_ref a hu.subset))
    (tk.refines top (S.booth_ref a hp.subset))

lemma generate {M : Raw C.R.A} (f : (S.dress a x).raw ⟶ M)
    (hn : (S.piece a [] x).res (S.dress a x) ≫ f = 0)
    (hs : ∀ i ∈ S.l, (S.piece a [i] x).res (S.dress a x) ≫ f = 0) :
    f = 0 := by
  suffices ∀ ks, ks.Subperm S.l → (S.piece a ks x).res (S.dress a x) ≫ f = 0 by
    have p := (S.booth_caps hi (.refl _)).sees x
    have t := (S.booth_top hi).sees x
    have iso := p.valid.res_isIso t.valid (p.refines t (.refl _)) (t.refines p (.refl _))
    rw [← cancel_epi ((S.piece a S.l x).res (S.dress a x)),this _ (.refl _), Limits.comp_zero]
  intro ks
  induction ks using (measure List.length).wf.induction with
  | _ ks ih =>
    intro hp
    match ks with
    | [] => exact hn
    | [i] => exact hs i (hp.subset List.mem_cons_self)
    | i::j::ks =>
      obtain ⟨l,r,e⟩ := S.booth_span hi hp x
      have u := (List.sublist_cons_self i (j::ks)).subperm
      have v := (List.subperm_cons i).mpr (List.sublist_cons_self j ks).subperm
      rw [← Category.id_comp (_ ≫ f),← e,Preadditive.add_comp,Category.assoc,
        Category.assoc,S.booth_comp_assoc hi x hp u,S.booth_comp_assoc hi x hp v,
        ih _ (by change (j::_).length < _; simp) (u.trans hp),
        ih _ (by change (i::_).length < _; simp) (v.trans hp),
        Limits.comp_zero,Limits.comp_zero,add_zero]


end BSD.P4.Critical.Stage

namespace BSD.P4.Ribbon

open WX _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

abbrev glint (C : Context) (X : Ribbon) (s) (a) :=
  (((X.keep s).wire C).dressE a).res ((X.wire C).dressE a)

private lemma from_stage {W : WX C} (S : BSD.P4.Critical.Stage W)
    {a} (h : S.h.wireBox.High a) (x : W.α) {M : Raw C.R.A}
    (f : ((S.X x).wide C).E (a x) ⟶ M)
    (hn : glint C (S.X x) ∅ (a x) ≫ f = 0)
    (hs : ∀ i ∈ (S.X x).leaves, glint C (S.X x) {i} (a x) ≫ f = 0) :
    f = 0 := by
  let ok (s) := glint C (S.X x) s (a x) ≫ f = 0
  apply S.generate h x f
  · change ok (BSD.P4.Critical.Stage.stripe x [])
    simp [BSD.P4.Critical.Stage.stripe]
    exact hn
  · intro i hi
    change ok (BSD.P4.Critical.Stage.stripe x [i])
    simp [BSD.P4.Critical.Stage.stripe]
    exact hs _ (S.in_star hi x)

theorem Critical.glint {X : Ribbon} (hc : X.Critical) (hx : X.Valid C) {a}
    (ha : (X.wide C).High a) {M : Raw C.R.A} (f : (X.wide C).E a ⟶ M)
    (hn : glint C X ∅ a ≫ f = 0)
    (hs : ∀ i ∈ X.leaves, glint C X {i} a ≫ f = 0) :
    f = 0 := by
  obtain ⟨p,h⟩ := (WX.covers_basis hx.block).lays hx
  exact from_stage ⟨_,_,h,fun _ => hc⟩ (a := .const _ a)
    (fun _ => ha) () f hn hs

theorem luminous (C : Context) : Glaze.Luminous C where
  spine _ _ hx hy r _ := r.res_eq hx hy
  pane hx hc v k l _ f := BSD.P4.Critical.Stage.crosses ⟨_,_,hx,hc⟩ v k l f
  reset hx hy v k l j _ := by
    obtain ⟨_,u⟩ := hx.exists_onB_reset_away hy v.spare j v
      (fun i => (Place.spare_ne _).symm) k l
    exact ⟨u.lifts.hom,fun _ => rfl⟩

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
