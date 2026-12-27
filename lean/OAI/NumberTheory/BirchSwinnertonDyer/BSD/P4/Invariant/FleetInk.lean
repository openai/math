module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.FleetArchive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LaunchInk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SumTame

/-!
# Supported archive

`pmY_ink` verifies coefficientwise support of the twisted star
operations. `blocks_ink` verifies it for the recurrence blocks.
-/

@[expose] public noncomputable section

/-!
## Supported stars
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

variable {R : Realization}

/-- Coordinate choice. -/
abbrev tag (S : Finset Nat.Primes) (X : Calm R) :=
  (X.sea 0).Y (opens S) 0 (arch_mem_opens S)

variable {B : Basin} (c : Cove B)

/-- Star coordinates. -/
abbrev seatTag (U : Entries c.S) (a : c.Test) :=
  tag c.S (B.buoy U.obj (c.bay a))

theorem seat_over (U) (a) : selvage B.toContext (seatTag c U a) :=
  selvage_Y B.toContext _ (frame_over B.toContext _ _ _) _ _ _

variable (U : Entries c.S)

private theorem calm {X Y : Calm B.R}
    (hX : (X.frame 0).Over (block B.toContext)) (hY : (Y.frame 0).Over (block B.toContext))
    {f : X ⟶ Y} (hf : (f.app 0).Over (block B.toContext)) (y : Good Y.toShore) :
    Ink B.toContext (tag c.S X) (tag c.S Y)
      (archYMap (opens c.S) 0 0 (arch_mem_opens _) f.carry) := by
  rw [archY_eq _ _ _ _ y (f.rep 0)]
  exact .litMap (calm_Y_over B.toContext hX hY hf _ _ _)

private theorem allPlaces {a b : c.Test}
    (f : (B.buoy U.obj (c.bay a)).toShore ⟶ (B.buoy U.obj (c.bay b)).toShore)
    (h : ∀ v, Ink B.toContext (deckL c U.obj v a) (deckL c U.obj v b) (archLMap v f)) :
    Ink B.toContext (seatTag c U a) (seatTag c U b)
      (archYMap (opens c.S) 0 0 (arch_mem_opens _) f) := by
  rw [archY_sum]
  exact Ink.sum fun v =>
    (Ink.litMap (sec_over _ _ (frame_over _ _ _ _) _ _ _ v)).comp
      ((h v).comp (.litMap (proj_over _ _ (frame_over _ _ _ _) _ _ _ v)))

theorem cut_ink (a : c.Test) (s) :
    Ink B.toContext (seatTag c U a) (seatTag c U a) ((c.pondY U).cut a s) :=
  allPlaces c U _ (fun v => pondL_cut_ink c U.obj v a s)

private theorem shrink_ink {a b : c.Test} (h : a.Shrink b) :
    ∃ e : SplitEpi ((c.pondY U).arr h.le),
      Ink B.toContext (seatTag c U b) (seatTag c U a) e.section_ := by
  let sh := h.incl c.domain_le
  let f := B.cArr U.obj sh.le sh.center
  have eq :
      (c.pondY U).arr h.le =
        litYMap (opens c.S) 0 0 (arch_mem_opens _) (f.sea 0) := by
    change archYMap _ _ _ _ ((B.pond U.obj).arr sh.le) = _
    rw [B.pond_arr_fixed _ _ sh.center]
    exact archY_eq _ _ _ _ (c.good U.obj _) (f.rep 0)
  rw [eq]
  obtain ⟨e,he⟩ := shrinkY _ U.obj sh 0 (opens c.S) 0 (arch_mem_opens _)
  exact ⟨e.map (lit _), .litMap he⟩

theorem pondY_ink {a b : c.Test} (e : c.Step a b) :
    Ink B.toContext (seatTag c U a) (seatTag c U b) ((c.pondY U).step e) := by
  rw [c.pondY_step]
  refine allPlaces c U _ fun v => ?_
  rw [← Cove.pondL_step]
  exact pondL_ink c U.obj v e

theorem pmY_ink {a b : c.Test} (e : c.Step a b) :
    PMInk B.toContext (seatTag c U a) (seatTag c U b) ((c.pmY U).step e) := by
  rw [c.pmY_step]
  exact (PMInk.staticMap (pondY_ink c U e)).comp
    (PMInk.exp _ (seat_over c U b) (fun _ => cut_ink c U b _))

theorem pmY_cut_ink (a : c.Test) (s) :
    PMInk B.toContext (seatTag c U a) (seatTag c U a) ((c.pmY U).cut a s) :=
  PMInk.staticMap (cut_ink c U a s)

theorem pmY_shrink_ink {a b : c.Test} (h : a.Shrink b) :
    ∃ e : SplitEpi ((c.pmY U).arr h.le),
      PMInk B.toContext (seatTag c U b) (seatTag c U a) e.section_ := by
  obtain ⟨e,he⟩ := shrink_ink c U h
  erw [(c.keepY U).twist_arr_same _ h.center]
  exact ⟨e.map _, PMInk.staticMap he⟩

theorem pmYCoeff_ink {U V : Entries c.S} (f : U ⟶ V) (a) :
    PMInk B.toContext (seatTag c U a) (seatTag c V a) ((c.pmYCoeff f).app a) :=
  PMInk.staticMap (calm c (frame_over _ _ _ _) (frame_over _ _ _ _)
    (cCoeff_over _ f.hom (c.bay a) _) (c.good V.obj _))

end BSD.P4.Invariant

/-!
## Support for arithmetic compression
-/

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore Rope

section

variable {R : Type} [Ring R] {S : Subring R}

private theorem bandOver {X : Band (Raw R)} {F : X.Frame}
    (h : Band.Frame.Test (Raw.supportSys S) (0 : Unit → ℝ) (fun _ => F)) :
    F.Over S where
  obj := ⟨fun _ _ => h.obj.B (.const ..) (.const ..) (),
          fun hk hl => h.obj.tr (.const ..) (.const ..) (.const ..) (.const ..)
              (fun _ => hk) (fun _ => hl) ()⟩
  split hk hl :=
    let e := h.split (.const ..) (.const ..) (.const ..) (fun _ => hk) (fun _ => hl)
    ⟨e.r (),e.s ()⟩

variable {V : Type} {w : V → ℝ} {X Y : Wide V (Raw R)} {F : X.Frame} {G : Y.Frame}

private theorem frameOver
    (h : Frame.Test (Raw.supportSys S) w (0 : Unit → ℝ) (fun _ => F)) :
    F.Over S where
  band _ := bandOver (h.band (.const ..))
  obj := {
    E ha := h.obj.E (.const ..) (fun _ => ha) ()
    band _ := (bandOver (h.band (.const ..))).obj
    inc ha e := h.obj.inc (.const ..) (.const ..) (fun _ => ha) (fun _ => e) ()
    read _ _ ha hk := h.obj.read (.const ..) (.const ..) (.const ..) (.const ..)
      (fun _ => ha) (fun _ => hk) ()
  }
  bump ha e :=
    let p := h.bump (.const ..) (.const ..) (.const ..) (fun _ => ha) (fun _ => e)
    ⟨p.r (),p.s ()⟩
  detect ha hb e :=
    h.detect (.const ..) (.const ..) (.const ..) (fun _ => ha) (fun _ => hb) (fun _ => e) ()

variable [Nontrivial V]

private theorem id_over (hF : F.Over S) : Wide.Hom.Over (𝟙 X) S :=
  .of_onE hF hF fun _ ha =>
    ⟨_, ha, .id _ le_rfl, by rw [Wide.Hom.onE_id_self]; exact (hF.obj.E ha).id⟩

private theorem sub_over (hF : F.Over S) (hG : G.Over S)
    {f g : X ⟶ Y} (hf : f.Over S) (hg : g.Over S) : Wide.Hom.Over (f - g) S := by
  refine .of_onE hF hG fun a ha => ?_
  obtain ⟨_,hb,u,v⟩ := f.both_high g a
  exact ⟨_, hb, u.sub v, by
    rw [Wide.Hom.onE_sub ha hb u v]
    exact (hf.onE ha hb u).sub (hg.onE ha hb v)⟩

end

private theorem fleet_over (C : Context) {I : Type} [Finite I] (X : I → Calm C.R) (q : ℝ)
    (hx : ∀ i, ((X i).frame q).Over (block C)) :
    ((Calm.fleet X).frame q).Over (block C) ∧
    (∀ i, ((Calm.ι X i).app q).Over (block C)) ∧
    (∀ i, ((Calm.π X i).app q).Over (block C)) := by
  have g := (Shore.family_tame (fun p : Σ _ : Unit, I => (X p.2).toShore) 0).frame
    (.const _ q)
  have h := Frame.Tame.of_over (h := Place.sizeR) (fun p => hx p.2)
    g.here.obj.ceil g.here.obj.floor
  let L (_ : Unit) (i : I) := (X i).frame q
  have c := Moderate.const (0 : Unit → ℝ) (Nat.card I)
  exact ⟨frameOver (Frame.Tame.sum (P := pack C.R) (F := L) c h).here,
    fun i => (MapTame.ι (P := pack C.R) (F := L) c h).over ⟨(),i⟩,
    fun i => (MapTame.π (P := pack C.R) (F := L) c h).over ⟨(),i⟩⟩

private theorem app_sub {R : Realization} {X Y : Calm R} (f g : X ⟶ Y) (q) :
    ((f - g : X ⟶ Y).app q) = f.app q - g.app q := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; rfl

variable (B : Basin) (D : Design) (U : Primary) {n : ℤ}

open Petal.Bud

private lemma resolution_over (a : Petal) (S : AddSubgroup (B.luff D U a ⟶ B.luff D U a))
    (hid : 𝟙 _ ∈ S)
    (mul : ∀ {f g}, f ∈ S → g ∈ S → f ≫ g ∈ S)
    (up' : ∀ {x y : a.Bud} {i} (s : x.Step y i), Calm.π (B.wool D U a) x ≫
      B.insertLeaf D U s.add ≫ Calm.ι (B.wool D U a) y ∈ S)
    (down' : ∀ {x y : a.Bud} {i} (s : x.Step y i) v, Calm.π (B.wool D U a) y ≫
      B.deleteLeaf D U v s.add ≫ Calm.ι (B.wool D U a) x ∈ S) :
    B.wind D U a ∈ S ∧ (∀ v l, B.shield D U a v l ∈ S) ∧ (∀ v, B.sailback D U a v ∈ S) := by
  have wind : B.wind D U a ∈ S :=
    S.sum_mem fun _ _ => S.sum_mem fun x _ => S.zsmul_mem (up' (up x.property)) _
  have lull v j : B.lull D U a v j ∈ S :=
    S.sum_mem fun x _ => S.zsmul_mem (down' (down x.property) v) _
  have shield v l : B.shield D U a v l ∈ S := by
    induction l with
    | nil => exact hid
    | cons j l ih =>
      rw [Basin.shield_cons,Basin.blockWind]
      exact mul ih (S.sub_mem hid (S.add_mem (mul wind (lull v j)) (mul (lull v j) wind)))
  exact ⟨wind,shield,fun v => S.sum_mem fun _ _ => mul (shield _ _) (lull _ _)⟩

private theorem quayTame (i : Center n) (q) :
    Endpoint.Tame (seam B.toContext) Place.sizeR (0 : Unit → ℝ)
      (fun _ => (B.reef D U i).cut q) := by
  let a := Petal.cell n i
  let X := B.wool D U a
  let Y := B.luff D U a
  have h (x : a.Bud) : ((X x).frame q).Over (block B.toContext) :=
    frame_over B.toContext U (B.dot D x.a) q
  obtain ⟨d,ι,π⟩ := fleet_over B.toContext X q h
  let P (f : Y ⟶ Y) := (f.app q).Over (block B.toContext)
  have hid : P (𝟙 _) := id_over d
  have sub {f g} (hf : P f) (hg : P g) : P (f - g) := by
    unfold P; rw [app_sub]; exact sub_over d d hf hg
  have zero : P 0 := by simpa only [sub_self] using sub hid hid
  have neg {f} (hf : P f) : P (-f) := by simpa using sub zero hf
  let S : AddSubgroup (Y ⟶ Y) :=
    { carrier := Set.ofPred P
      zero_mem' := zero
      neg_mem' := neg
      add_mem' := fun {f g} hf hg => show P (f + g) by simpa using sub hf (neg hg) }
  have mul {f g} (hf : f ∈ S) (hg : g ∈ S) : f ≫ g ∈ S :=
    Wide.Hom.Over.comp hf hg d d
  have pack' {x y} {f : X x ⟶ X y} (hf : (f.app q).Over (block B.toContext)) :
      Calm.π X x ≫ f ≫ Calm.ι X y ∈ S :=
    (π x).comp (hf.comp (ι y) (h x) d) d d
  obtain ⟨wind, shield, sail⟩ := resolution_over B D U a S hid mul
    (fun s => pack' (cArr_over B.toContext U (B.graft D s.add).le (B.graft D s.add).center.symm q))
    (fun s v => pack' (cRemove_over B.toContext U _ (B.cover D v s.add) q))
  have weight v : ((B.weight D U v a).app q).Over (block B.toContext) := by
    have e : Calm.ι X a.crown ≫ B.shield D U a v a.leaves.toList ≫ Calm.π X a.crown =
        B.weight D U v a := by
      rw [Basin.shield_all,Category.assoc,Calm.ι_π_self_assoc,Category.assoc,
        Calm.ι_π_self,Category.comp_id]
    rw [← e]
    exact (ι a.crown).comp (Wide.Hom.Over.comp (shield v _) (π a.crown) d (h a.crown))
      (h a.crown) (h a.crown)
  have z : P (B.wind D U a) := wind
  have e : Residual.Row.Tame (seam B.toContext) Place.sizeR (0 : Unit → ℝ)
      (fun _ => (B.reef D U i).row q) :=
    { residual := ⟨fun _ => .const .., fun _ => .const ..,
        fun k => (weight (Design.pay k)).tame⟩
      frame := d.tame
      x := (ι a.crown).tame
      y := (π a.crown).tame
      d := Wide.Hom.Over.tame z
      h := fun k => Wide.Hom.Over.tame (sail (Design.pay k)) }
  exact (e.gybe (pack B.R) (h a.crown).tame).endpoint

private theorem quay_over (q) (i : Center n) :
    ((B.quay D U i).frame q).Over (block B.toContext) :=
  frameOver (quayTame B D U i q).frame.here

theorem hub_over (n q) :
    ((B.hub D U n).frame q).Over (block B.toContext) :=
  (fleet_over B.toContext (B.quay D U) q (quay_over B D U q)).1

theorem give_over (i : Center n) (q) :
    ((B.give D U i).app q).Over (block B.toContext) :=
  ((quayTame B D U i q).proj.over ()).comp
    ((fleet_over B.toContext (B.quay D U) q (quay_over B D U q)).2.1 i)
    (frame_over B.toContext U _ q) (hub_over B D U n q)

theorem haul_over (i : Center n) (k) (q) :
    ((B.haul D U i k).app q).Over (block B.toContext) :=
  ((fleet_over B.toContext (B.quay D U) q (quay_over B D U q)).2.2 i).comp
    (((quayTame B D U i q).incl k).over ())
    (hub_over B D U n q) (frame_over B.toContext U _ q)

end BSD.P4.Invariant

/-!
## Support on a fleet
-/

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore OpenPort P3.Vol

open Rope P3.Paired

section
variable {α : Type*} {E : α → α → Type*} {C : Context} (X : α → L C.R)
variable (hX : ∀ a, selvage C (X a))
variable {step : ∀ {a b}, E a b → (pagePM C (X a) ⟶ pagePM C (X b))}
variable (hs : ∀ {a b} (e : E a b), PMInk C (X a) (X b) (step e))
include hX hs

theorem pmInk_word {a b} (w : Word E a b) :
    PMInk C (X a) (X b) (w.eval (.total (fun a => pagePM C (X a)) step)) := by
  induction w with
  | nil =>
    rw [Word.eval]
    exact PMInk.id (hX _)
  | snoc _ e ih =>
    rw [Word.eval]
    exact ih.comp (hs e)

theorem pmInk_expr {a b} (w : Expr E a b) :
    PMInk C (X a) (X b) (w.eval (.total (fun a => pagePM C (X a)) step)) := by
  induction w using Multiset.induction with
  | empty =>
    rw [Expr.eval_zero]
    exact PMInk.zero
  | cons x _ ih =>
    rw [Expr.eval_cons]
    refine PMInk.add ?_ ih
    have h := pmInk_word X hX hs x.2
    cases x.1
    · exact h.neg
    · exact h

end

variable {B : Basin} (F : Fleet B) (U : Entries F.S)

abbrev mark (a : Test F.P) :=
  seatTag F.cove U (a.rename F.route)

abbrev laneTag (n) :=
  tag F.S (B.hub F.d U.obj n)

theorem mark_over (a) : selvage B.toContext (mark F U a) :=
  seat_over F.cove U _

theorem laneTag_over (n) : selvage B.toContext (laneTag F U n) :=
  selvage_Y _ _ (hub_over _ _ _ _ _) _ _ _

theorem step_ink {a b} (e : Rope.Step F.P a b) :
    PMInk B.toContext (mark F U a) (mark F U b) ((F.sys U).step e) := by
  erw [F.bridge.step]
  exact pmInk_word (seatTag F.cove U) (seat_over _ _) (pmY_ink _ _) _

theorem give_ink (n i) :
    PMInk B.toContext (mark F U (F.P.cell 0 n i)) (laneTag F U n) ((F.lines U).give n i) :=
  PMInk.staticMap <| Ink.litMap (calm_Y_over _
    (frame_over _ _ _ _) (hub_over _ _ _ _ _) (give_over _ _ _ i 0) _ _ _)

theorem take_ink (n i) :
    PMInk B.toContext (laneTag F U n) (mark F U (F.P.cell 0 n i)) ((F.lines U).take n i) :=
  PMInk.staticMap <| Ink.litMap (calm_Y_over _
    (hub_over _ _ _ _ _) (frame_over _ _ _ _) (haul_over _ _ _ i false 0) _ _ _)

theorem laneCoeff_ink {U V : Entries F.S} (f : U ⟶ V) (n) :
    PMInk B.toContext (laneTag F U n) (laneTag F V n) (F.laneCoeff f n) := by
  rw [← Category.id_comp (F.laneCoeff f n), ← (F.full U).total n, Preadditive.sum_comp]
  refine PMInk.sum (fun i => ?_)
  rw [Category.assoc,(F.inter f).give]
  exact (take_ink F U _ _).comp ((pmYCoeff_ink F.cove f _).comp (give_ink F V _ _))

theorem blocks_ink (t : P3.Paired.Tag) (n) :
    PMInk B.toContext (laneTag F U n) (laneTag F U (t.dst n))
      ((F.pair U).blocks.get t n) := by
  rw [(F.realizes U).blocks,Script.blocks, Blocks.add_get]
  refine PMInk.add ?_ ?_
  · cases t with
    | a | b | c => exact .zero
    | p => exact PMInk.id (laneTag_over F U n)
  · rw [Script.perturbation_get]
    refine PMInk.sum fun i => PMInk.sum fun j => (take_ink F U _ _).comp
      ((pmInk_expr _ (mark_over _ _) (step_ink _ _) _).comp (give_ink F U _ _))

end BSD.P4.Invariant

end OAI.NumberTheory.BirchSwinnertonDyer
