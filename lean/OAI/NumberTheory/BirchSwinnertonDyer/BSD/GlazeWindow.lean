module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Glaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonPose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture

/-!
# Window condition giving strict activation on bands

Assume we can lift two key comparisons on bands:

* activation of a fully critical star from its pane (as a VP **iso**);
* reset off the band place in question.

Then we obtain coordinate equality as well as strictness on bands.
The latter uses strictness for hubs (via the pane's record).

All these comparisons are needed even for heavy budgets (for efficient
scalar estimates).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Log

lemma Log.VP.isConcrete_empty {I : Type} [IsEmpty I]
    {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {s : I → Subring R}
    (x : VP L b s) : x.IsConcrete := by
  obtain ⟨p,h⟩ := x.has
  exact show x.Licensed (VP.tautFam x.raw) from (Subsingleton.elim p (VP.tautFam x.raw)) ▸ h

namespace P4.Ribbon.Glaze

open WX
variable {C : Context} {W : WX C} {p q : W.Pose}
variable {X Y : W.α → Ribbon} (hx : p.Lays X) (hy : q.Lays Y)
variable (v : W.Plc) (k l : W.Depth)

abbrev bandVP : W.vp := (hx.records.capturesB v k l).vp


abbrev FitsAt (C : Context) {I : Type} (X Y : I → Ribbon) (v : I → Place ℚ) :=
  ∀ i, ((res C (X i) (Y i)).localMap (v i)).Fits 1

variable (f : FitsAt C X Y v)

def Lift : Prop :=
  ∃ m : bandVP hx v k l ⟶ bandVP hy v k l,
    ∀ i, m.raw i = beam C (f i) (k i) (l i)

def Crosses : Prop :=
  ∃ m : bandVP hx v k l ≅ bandVP hy v k l,
    ∀ i, m.hom.raw i = beam C (f i) (k i) (l i)

section

variable {r : W.Pose} {Z : W.α → Ribbon} {hz : r.Lays Z}
variable {hx hy v k l f} {g : FitsAt C Y Z v} {j : FitsAt C Y X v}

lemma Crosses.comp (a : Crosses hx hy v k l f) (b : Crosses hy hz v k l g)
    (x : ∀ i, Link C (X i) (Y i)) (y : ∀ i, Link C (Y i) (Z i))
    (r : FitsAt C X Z v) :
    Crosses hx hz v k l r := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  refine ⟨m ≪≫ n, fun i => ?_⟩
  rw [Iso.trans_hom,VP.Hom.raw_comp,hm,hn]
  exact beam_comp (x i) (y i) (f i) (g i) (r i) (k i) (l i)


private lemma cancel {m : bandVP hx v k l ⟶ bandVP hy v k l}
    {n : bandVP hy v k l ⟶ bandVP hx v k l}
    (hm : ∀ i, m.raw i = beam C (f i) (k i) (l i))
    (hn : ∀ i, n.raw i = beam C (j i) (k i) (l i))
    (x : ∀ i, Link C (X i) (Y i)) (y : ∀ i, Link C (Y i) (X i)) :
    m ≫ n = 𝟙 _ := by
  refine VP.Hom.ext (fun i => ?_)
  rw [VP.Hom.raw_comp,hm,hn,VP.Hom.raw_id]
  exact Wide.Band.Hom.app_cancel
    (congrArg (fun r => r.localMap (v i)) ((x i).cancel (y i)))
    ((f i).refl (k i)) ((f i).refl (l i)) ((j i).refl _) ((j i).refl _)

lemma Lift.crosses (a : Lift hx hy v k l f) (b : Lift hy hx v k l j)
    (x : ∀ i, Link C (X i) (Y i)) (y : ∀ i, Link C (Y i) (X i)) :
    Crosses hx hy v k l f := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  exact ⟨⟨m,n,cancel hm hn x y,cancel hn hm y x⟩,hm⟩


lemma Crosses.strict (a : Crosses hx hy v k l f)
    (e : ∀ i, ((res C (X i) (Y i)).localMap (v i)).StrictEq)
    (h : (hx.records.capturesB v k l).Strict) :
    (hy.records.capturesB v k l).Strict := by
  obtain ⟨m,hm⟩ := a
  exact VP.Saturated.concrete (hy.records.capturesB v k l).saturated
    (VP.relaxedStrict_of_copy m h (fun i => (e i).B (k i) (l i))
      (fun i => (hm i).trans ((e i).app (k i) (l i))))

lemma Crosses.clear (a : Crosses hx hy v k l f) (i) :
    ∃ _ : IsIso (beam C (f i) (k i) (l i)),
      (beam C (f i) (k i) (l i)).over (C.R.palette.live (W.support i)) ∧
      (inv (beam C (f i) (k i) (l i))).over (C.R.palette.live (W.support i)) := by
  obtain ⟨m,hm⟩ := a
  rw [← hm]
  let s := (VP.eval i).mapIso m
  refine ⟨inferInstanceAs (IsIso s.hom),m.hom.over i,?_⟩
  change (inv s.hom).over _
  rw [IsIso.inv_eq_of_hom_inv_id s.hom_inv_id]
  exact m.inv.over i

end


/-- Two lifting inputs + agreement of wire restrictions. -/
structure Luminous (C : Context) : Prop where
  spine : Spine C
  pane {W : WX C} [Nonempty W.α] {p : W.Pose} {X : W.α → Ribbon}
    (hx : p.Lays X) (hc : ∀ i, (X i).Critical) (v : W.Plc) (k l : W.Depth)
    (hp : ∀ i, (X i).Passive) (f : FitsAt C (fun i => (X i).pane) X v) :
      Crosses (hx.pane hp) hx v k l f
  reset {W : WX C} [Nonempty W.α] {p : W.Pose} {X Y : W.α → Ribbon}
    (hx : p.Lays X) (hy : p.Lays Y) (v : W.Plc) (k l : W.Depth)
    (j : ∀ i, Reset (X i) (Y i) (v i).spare)
    (f : FitsAt C X Y v) :
      Lift hx hy v k l f

namespace Luminous

variable (L : Luminous C)
include L

lemma reset_cross [Nonempty W.α] {hy : p.Lays Y}
    (j : ∀ i, Reset (X i) (Y i) (v i).spare) : Crosses hx hy v k l f :=
  (L.reset hx hy v k l j f).crosses
    (L.reset hy hx v k l (fun i => (j i).symm)
      (fun i => (j i).symm.fits_away (hy.valid i) (hx.valid i) (Place.spare_ne _).symm))
    (fun i => (j i).link (hx.valid i) (hy.valid i))
    (fun i => (j i).symm.link (hy.valid i) (hx.valid i))


lemma mirror_cross [Nonempty W.α] :
    Crosses (hx.mirror v) hx v k l (fun i => mirror_fits (hx.valid i) _) := by
  let ys := hx.adjust v.spare
  let yc := fun i => (X i).critical_adjust (v.spare i)
  let ps := ys.pane (fun i => (yc i).passive (ys.valid i))
  let r := fun i => Restrict.pane ((X i).adjust (v.spare i))
  let j := fun i => (Reset.adjust (X i) (v.spare i)).symm
  exact (L.pane ys yc v k l (fun i => (yc i).passive (ys.valid i))
    (fun i => (r i).fits (ps.valid i) (ys.valid i) _)).comp
    (L.reset_cross ys v k l (fun i => (j i).fits_away (ys.valid i) (hx.valid i)
      (Place.spare_ne _).symm) j)
    (fun i => (r i).link (ps.valid i) (ys.valid i))
    (fun i => (j i).link (ys.valid i) (hx.valid i)) _

lemma clear {X : Ribbon} (hx : X.Valid C) (v : Place ℚ) : Clear hx v := by
  intro k l
  let W := WX.basis hx.block
  have : Nonempty W.α := ⟨()⟩
  obtain ⟨p,h⟩ := (WX.covers_basis hx.block).lays hx
  unfold Context.inBlock
  rw [← WX.support_basis hx.block]
  exact (L.mirror_cross h (.const _ v) (.const _ k) (.const _ l)).clear ()

lemma equality {X : Ribbon} (hx : X.Valid C) (v : Place ℚ) :
    ((res C (X.mirror v) X).localMap v).StrictEq :=
  glazed hx v L.spine (L.clear hx v)


lemma strictB
    (hm : ((hx.mirror v).records.capturesB v k l).Strict) :
    (hx.records.capturesB v k l).Strict := by
  cases isEmpty_or_nonempty W.α
  · exact VP.isConcrete_empty _
  exact (L.mirror_cross hx v k l).strict (fun i => L.equality (hx.valid i) _) hm

end Luminous
end P4.Ribbon.Glaze
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
