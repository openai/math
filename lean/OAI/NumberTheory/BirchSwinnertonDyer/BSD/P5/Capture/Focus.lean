module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RestrictPlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence

/-!
# Reindexing compatibility for the scalar gauges

This largely mirrors
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/BeadRelay.lean`
with our more general pane comparison. We only need reindexing to singleton.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture

open P4 P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
attribute [local irreducible] Γ Γmap

variable {C : Context}

namespace Plane.Ray

section
variable {F : Plane C} (r : F.Ray)
variable {Q : Type*} [Category.{0} Q] [Preadditive Q] [HasVectors Q] [VectorSpan Q]
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]

/-- To compare a target pane rep after transport we can use vectors
from the small-support VP. -/
lemma carry (G : F.W.vp ⥤ Q) [G.Additive] [Vec.Push G] [Vec.SpanPush G]
    {L : TMap F.W.T T} {Y : Sh Unit T (Obj Q)}
    (u : Txn (Obj.change G) L r.box.slot Y)
    {t} (ht : L r.box.d = t)
    (p : RepBy ((Γ Y).obj t) (G.obj r.big))
    (e : ∀ v, u.pt (r.pt r.rep v) = ⟨_, (Vec.push (reps Q) (Vec.push G
      (Vec.push (C.R.enlargeHouse F.b F.W.B) v))).ap p.iso.inv⟩) :
    (r.rep.change G).Rel p (u.appTo ht).hom (𝟙 _) := by
  subst t
  rw [Txn.appTo_rfl,RepBy.Rel,(reps Q).map_id]
  let h := (((Vec.span_univ r.small).push (C.R.enlargeHouse F.b F.W.B)).push G).push (reps Q)
  rw [← Iso.inv_comp_eq,← Category.assoc, ← Iso.eq_comp_inv,Category.id_comp]
  apply h.ext (h.iso p.iso.symm).spanned
  rintro _ ⟨_,⟨_,⟨v,_,rfl⟩,rfl⟩,rfl⟩
  rw [Vec.ap_comp]
  conv_lhs => rw [← Obj.vec_change_reps]
  change Vec.ap _ (Vec.ap ((Obj.change G).map r.rep.iso.inv) _) = _
  rw [Vec.push_ap]
  exact Pt.mk_eq_mk.mp (e v)

end

end Plane.Ray

namespace Plane

variable (F : Plane C) (i : F.α)

abbrev gem : Plane C where
  α := Unit
  b := ⟨0,0⟩
  X _ := F.X i
  solo _ := F.solo i
  ctrl := Ribbon.Ctrl.const _ (F.solo i).valid
  support _ := F.support i
  pool _ := F.pool i

abbrev step : F.W.Step (F.gem i).W := F.W.spotStep i
abbrev pull : F.W.vp ⥤ (F.gem i).W.vp := (F.step i).pullG (.clear _)
abbrev tiny := C.R.SmallHouse F.b F.W.B
abbrev little : F.tiny ⥤ (F.gem i).tiny :=
  VP.pull (fun _ => i) (F.step i).linLe.le (fun _ => le_rfl)

lemma matchWire : (F.step i).MatchWire F.ts.wireBox (F.gem i).ts.wireBox :=
  (F.step i).matchWire_of_shows () (inferInstanceAs (Subsingleton Unit))
    F.ts.shows (F.gem i).ts.shows rfl

namespace Ray
variable {F} (r : F.Ray)

abbrev here : (F.gem i).Ray :=
  ⟨Ctrl.const _ (r.a i),Ctrl.const _ (r.u i)⟩

lemma matchBox : (F.step i).MatchBox r.box (r.here i).box :=
  (F.matchWire i).boxR ..

abbrev pass :=
  (F.step i).slotTxnG r.solid.blank (r.here i).solid.blank (r.matchBox i).toMatchTray

section
variable (k : (F.gem i).W.Probe)

abbrev probe := (F.step i).probe k
abbrev hop := (F.step i).probeTxn k (r.matchBox i).w
abbrev jump := (F.step i).probeSlotTxn r.solid (r.here i).solid (r.matchBox i).toMatchTray k

lemma hop_pt (x : Pt ((probe i k).sense.X 1)) :
    (r.hop i k).pt x = x :=
  Sense.Mirror.eq ((probe i k).sense.grow_self ((F.step i).probe_sub k) x)

lemma jump_vector (v : Vec r.small) :
    (r.jump i k).pt (r.vector (probe i k) v) =
      (r.here i).vector k (Vec.push (F.little i) v) := by
  have h := Through.txn_fp (probe i k).sense.breeze (r.hop i k) k.sense.breeze
    (fun _ _ => r.hop_pt i k _) (r.filed (probe i k)) ((r.here i).filed k)
    ((F.step i).descends_probe r.solid (r.here i).solid (r.matchBox i).toMatchTray k)
    ((probe i k).sampleArch v)
  exact h

lemma push (x : Pt r.box.slot) :
    ((r.here i).test k).pt ((r.pass i).pt x) = (r.jump i k).pt ((r.test (probe i k)).pt x) :=
  ((F.step i).push_slotTxn r.solid (r.here i).solid (r.matchBox i).toMatchTray k).pt x

end

lemma pass_pt (v : Vec r.small) :
    (r.pass i).pt (r.pt r.rep v) =
      (r.here i).pt (r.here i).rep (Vec.push (F.little i) v) := by
  apply (r.here i).solid.scan.ext_pt (r.matchBox i).d
  intro k
  rw [r.push, r.test_pt, (r.here i).test_pt]
  exact r.jump_vector i k v

abbrev secIso := (F.step i).secIso r.solid.blank (r.here i).solid.blank (r.matchBox i)

lemma matches_rep :
    (r.rep.change (F.pull i)).Rel (r.here i).rep (r.secIso i).hom (𝟙 _) :=
  r.carry (F.pull i) (r.pass i) (r.matchBox i).d (r.here i).rep (r.pass_pt i)

end Plane.Ray

open WX

/-- Step compatibility of full and single cap comparison,
by applying step compatibility twice to the defining cospan. -/
private lemma match_ratio
    {W V : WX C} (d : W.Step V) {x y z : W.Box} {x' y' z' : V.Box}
    (hx : x.Blank) (hy : y.Blank) (hz : z.Blank)
    (hx' : x'.Blank) (hy' : y'.Blank) (hz' : z'.Blank)
    (a : d.MatchBox x x') (b : d.MatchBox y y') (c : d.MatchBox z z')
    {f : x.Refines z} {g : y.Refines z}
    {f' : x'.Refines z'} {g' : y'.Refines z'}
    {t : x.sec ≅ y.sec} {t' : x'.sec ≅ y'.sec}
    (eq : t.hom ≫ g.hom = f.hom) (eq' : t'.hom ≫ g'.hom = f'.hom)
    (h : IsIso g'.hom) :
    (d.obsG _).map t.inv ≫ (d.secIso hx hx' a).hom =
      (d.secIso hy hy' b).hom ≫ t'.inv := by
  rw [← cancel_mono t'.hom, Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    ← cancel_mono g'.hom,Category.assoc,Category.assoc,eq']
  change _ = f.sends.hom at eq
  rw [← Skip.square_iff.mp (d.skip_sends hx hz hx' hz' a c f.sends f'.sends),
    ← Skip.square_iff.mp (d.skip_sends hy hz hy' hz' b c g.sends g'.sends),
    ← Functor.map_comp_assoc,← eq,Iso.inv_hom_id_assoc]

namespace Plane.Ray

variable {F : Plane C} (r : F.Ray) (i : F.α)

abbrev B := F.ts.wireBox.boxB F.W.north r.l r.u

lemma matchB : (F.step i).MatchBox r.B (r.here i).B :=
  (F.matchWire i).boxB ..

abbrev bIso :=
  (F.step i).secIso r.capture.sound.blank (r.here i).capture.sound.blank (r.matchB i)

abbrev join := r.a ⊔ F.W.north.single (-r.l)
lemma matchJoin : (F.step i).MatchBox
    (F.ts.wireBox.boxR F.W.north r.join (r.u-r.l))
    ((F.gem i).ts.wireBox.boxR (F.gem i).W.north (r.here i).join ((r.here i).u-(r.here i).l)) :=
  (F.matchWire i).boxR ..

lemma match_ratio_eq :
    (Obj.change (F.pull i)).map r.toBand.inv ≫ (r.secIso i).hom =
      (r.bIso i).hom ≫ (r.here i).toBand.inv :=
  let s := r.here i
  match_ratio (F.step i)
    r.solid.blank r.capture.sound.blank (F.ts.records.valid.blankR _ _ _)
    s.solid.blank s.capture.sound.blank ((F.gem i).ts.records.valid.blankR _ _ _)
    (r.matchBox i) (r.matchB i) (r.matchJoin i)
    (F.ts.records.valid.toBand_sup F.W.north r.u r.start)
    ((F.gem i).ts.records.valid.toBand_sup (F.gem i).W.north s.u s.start)
    ((F.gem i).ts.records.valid.iso_readB (F.gem i).W.north s.u (le_refl s.l))

abbrev cmp := r.capture.stepIso (F.step i) (r.matchB i) (r.here i).capture.sound.blank

lemma angle_spot :
    (F.pull i).map r.angle.hom = (r.cmp i).hom ≫ (r.here i).angle.hom := by
  have l := (r.capture.rep.rel_send r.rep r.toBand.inv).change (F.pull i) |>.comp (r.matches_rep i)
  have j := (r.capture.step_rel (F.step i) (r.matchB i) (r.here i).capture.sound.blank).comp
    ((r.here i).capture.rep.rel_send (r.here i).rep (r.here i).toBand.inv)
  rw [r.match_ratio_eq] at l
  exact (Category.comp_id ((F.pull i).map r.angle.hom)).symm.trans (l.unique j)

lemma raw_focus : (VP.eval i).mapIso r.angle = (VP.eval ()).mapIso (r.here i).angle := by
  apply Iso.ext
  have h := congrArg (fun f => VP.Hom.raw f ()) (r.angle_spot i)
  have e : (r.cmp i).hom.raw () = 𝟙 _ := r.capture.step_raw _ _ _ _
  rw [VP.Hom.raw_comp, e] at h
  exact h.trans (Category.id_comp _)

/-- Good regardless of secondary parameter, since there is also a plane
at that other budget, giving exactly the same comparison. -/
lemma angle_good_any (b : Budget F.α) (hu : b.u = F.b.u) :
    C.R.plot.Good b (VP.matrices r.angle.hom.raw) ∧
    C.R.plot.Good b (VP.matrices r.angle.inv.raw) := by
  let G := { F with b := b, ctrl := hu.symm ▸ F.ctrl }
  let s : G.Ray := ⟨⟨r.a, hu.symm ▸ r.a.controlled⟩,⟨r.u, hu.symm ▸ r.u.controlled⟩⟩
  have eq i : (VP.eval i).mapIso r.angle = (VP.eval i).mapIso s.angle :=
    (r.raw_focus i).trans (s.raw_focus i).symm
  have h : r.angle.hom.raw = s.angle.hom.raw := funext fun i => congrArg Iso.hom (eq i)
  have k : r.angle.inv.raw = s.angle.inv.raw := funext fun i => congrArg Iso.inv (eq i)
  rw [h,k]
  exact s.angle_good

end Plane.Ray

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture
