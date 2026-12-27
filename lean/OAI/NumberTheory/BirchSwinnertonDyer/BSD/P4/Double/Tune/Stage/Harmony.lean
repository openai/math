module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Stage.Role
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch

/-!
# Readings into common markers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Short Log Response

variable {R : Realization} [R.World] {α : Type} {b : Budget α}
variable {N : Model R} {W : α → AxBlock ℝ Ax} (P : Stage N b W)

namespace Stage
open Note

abbrev glass := P.instrument.glass P.high
abbrev dry := P.c.pair.dry

structure Beacon (u : Role) where
  wash : WashAll Set.univ (P.part u) P.dry
  tone (j : α) (p : Nat.Primes) (g : Ax → GQ) (i k) :
    (wash j).hom.op.mat p g i k = (u (P.c j)).tone p g



def center : P.Beacon mix where
  wash j := (P.c.pair.wash j).mono (Set.subset_univ _)
  tone j p g i k := by
    let L := Germ.wipe P.c.positive j
    let R := Germ.wipe P.c.dual j
    change ((L.hom.op.reaxis Plus.fresh).tensor (R.hom.op.reaxis Plus.old)).mat p g i k = _
    rw [WOp.mat_tensor,WOp.mat_reaxis,WOp.mat_reaxis]
    rfl


abbrev openMarker (s) : OpenOn R W (P.marker s) Set.univ :=
  (P.instrument.marked s).armed.openOn R W

abbrev drySlot (s) : (N.station b W).Slot (P.marker s).cuts P.dry :=
  P.instrument.tuned.slot (P.instrument.chamber s)

abbrev dryRig (s) := (P.drySlot s).seatRig (P.marker s) P.high

namespace Beacon
variable {P} {u : Role} (e : P.Beacon u)

def listen (s) : P.mark (P.part u) s ≅ P.mark P.dry s :=
  (P.openMarker s).iso e.wash _

def transmit (s) : P.mark (P.part u) s ≅ P.glass.mark s :=
  e.listen s ≪≫ (P.center.listen s).symm

def read (s) : P.stage u ⟶ P.glass.mark s :=
  P.read (P.part u) s ≫ (e.transmit s).hom

lemma center_read (s) : P.center.read s = P.glass.read s := by
  change P.read (P.part mix) s ≫ (P.center.listen s).hom ≫ (P.center.listen s).inv = _
  rw [Iso.hom_inv_id,Category.comp_id]
  rfl

lemma center_lift (s) : (P.glass.rig s).LIso (P.dryRig s) (P.center.listen s) :=
  OpenOn.lIso_washRig ..


end Beacon

private lemma wash_entry (u : Note Ax) {w : Wrd Ax} [Unique w.ι] {i d}
    (h : u.word.All (WW.Bleaching i d)) (k : WW.Weave (u.word.bleach i d) w)
    (p : Nat.Primes) (g : Ax → GQ) (a b) :
    ((Wash.bleach u.word i d).trans (.weave _ k)).hom.op.mat p g a b = u.tone p g := by
  let : Unique u.word.ι := u.uniq
  let : Unique (u.word.bleach i d).ι := u.uniq
  rw [Wash.trans_hom, Brush.comp_op,WOp.mat_comp,Matrix.mul_apply,Fintype.sum_unique,
      Wash.bleach_hom_mat,WW.bleachMat_all _ _ _ _ _ h]
  change Int.cast (k.mat a default) * _ = _
  rw [k.mat_apply, ite_eq_left (Subsingleton.elim ..), Int.cast_one,one_mul,
    Subsingleton.elim b default]
  unfold tone
  rw [WW.coeff_act]
  apply congrArg (fun m : Matrix u.word.ι u.word.ι ℤ_[p] => m default default)
  refine WW.act_congr fun a l m => ?_
  dsimp only
  rw [show l.1 = i from (h _ _ m).1]

private def singleton (A B : Type) [Unique A] [Unique B] : A ≃ B :=
  ⟨fun _ => default, fun _ => default, fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩


lemma lights {u} (h : P.Bright u) :
    ∃ e : P.Beacon u, ∀ s, P.Timed s →
      (h.ready.markRig s).LIso (P.glass.rig s) (e.transmit s) := by
  obtain ⟨i,d,hu⟩ := h.color
  let c := fun j => P.c j + d
  let dryUnique (j) : Unique (P.dry j).ι := (mix (P.c j)).uniq
  let bleached (j) : Unique (((P.part u j).bleach i (c j)).ι) := (u _).uniq
  let k (j) : WW.Weave ((P.part u j).bleach i (c j)) (P.dry j) :=
    .scalar (hu _).bleach_length rfl (singleton _ _)
  let f (j) := (Wash.bleach _ _ _).trans (.weave _ (k j))
  let e : P.Beacon u := ⟨fun j => (f j).mono (Set.subset_univ _),
    fun j => wash_entry _ (hu _) (k j)⟩
  refine ⟨e,fun s hs => Rig.LIso.trans ?_ (Beacon.center_lift s).symm⟩
  obtain ⟨_,⟨a,ha,rfl⟩,g⟩ := P.guarded hs i
  refine N.catalog.lIso_bleach_weave (N.bleachHas ..)
    (P.c.lin.add (.const _ d)) (P.instrument.marked s).safe g ?_
    (h.ready.markSlot s) (P.drySlot s) k P.high
  use a / Real.exp d
  intro j
  simp [Scale.coe_span,Real.exp_add]
  apply le_of_eq
  field_simp


namespace Beacon
variable {P} {u v : Role} (e : P.Beacon u) (f : P.Beacon v)
variable (r : P.Lane u v) (s : Span b.u) (k : Sonde R b W)

private lemma ballot :
    k.sense.Vote (P.panel.on k) (plate k P.high) (plate k P.high) (r k).op :=
  ⟨((r k).plays.paid.admits (P.pit k).covers).heard,
    add_le_of_nonpos_right (r k).plays.paid.fee⟩

private lemma shelter :
    k.sense.Restr (P.panel.on k) ((P.marker s).on k) :=
  k.sense.restr (by simp [marker,Panel.on_eq,List.subset_cons_of_subset])


private def monitor :=
  ((P.openMarker s k).washIso (e.wash k.i) (plate k P.high)).hom

private lemma conjugate :
    ((ballot r k).res (shelter s k)).hom ≫ f.monitor s k = e.monitor s k := by
  have cv : (Riff.key P.t.edge (P.c k.i)).Covers k.sense (P.panel.on k) := (P.pit k).covers
  have m := P.openMarker s k
  have ac := k.sense.accurate_arch_edge m ⟨0,cv.restr.trans (shelter s k)⟩
    (Set.mem_univ _) (Set.mem_univ _) cv.wf.wf
  let X := m.speaks (e.wash k.i).hom (plate k P.high)
  let Y := m.speaks (f.wash k.i).hom (plate k P.high)
  refine ((Sense.Vote.speaks _ ?_).comp (Y.mono (fun _ => Or.inl))).eq
    (X.mono (fun _ => Or.inl)) ac ?_
  · intro t ht
    rcases (r k).plays.paid.single t ht with rfl|g
    · exact .inl (.inl rfl)
    · exact .inr g
  · intro g hg
    dsimp only [WOp.testMat]
    rw [← Matrix.map_mul]
    congr 1
    ext i j
    let := (v (P.c k.i)).uniq
    rw [Matrix.mul_apply,Fintype.sum_unique,f.tone,e.tone]
    exact (r k).plays.hears _ hg _ _



lemma natural :
    P.run r ≫ f.read s = e.read s := by
  suffices h : P.run r ≫ P.read (P.part v) s ≫ (f.listen s).hom =
      P.read (P.part u) s ≫ (e.listen s).hom from (reassoc_of% h) (P.center.listen s).inv
  funext k
  let a := ballot r k
  have t : ∀ w, QSlot.Step (k.sense.X w) (plate k P.high) (P.panel.on k)
      (plate k P.high) ((P.marker s).on k) :=
    ((P.readStripe s).snd R W).on k
  have h : a.hom ≫ (t (v (P.c k.i)).word).hom ≫ f.monitor s k =
      (t (u (P.c k.i)).word).hom ≫ e.monitor s k := by
    exact ((a.step_assoc (a.res (shelter s k)) (t _) (t _) (f.monitor s k)).symm).trans
      (congrArg (fun x => _ ≫ x) (e.conjugate f r s k))
  have q := congrArg (sections Ax _).map h
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp] at q
  exact q

end Beacon

namespace Bright
variable {P} {u : Role} (h : P.Bright u)

def beacon : P.Beacon u := (P.lights h).choose

abbrev read := h.beacon.read

lemma lit {s} (hs : P.Timed s) :
    (h.ready.markRig s).LIso (P.glass.rig s) (h.beacon.transmit s) :=
  (P.lights h).choose_spec s hs

lemma lsm : (P.box h).LSM (P.glass.rig P.mid) (h.read P.mid) :=
  h.ready.lsm_mid.comp (h.lit P.timed_mid).lsm

lemma lse : (P.box h).LSE (P.glass.rig P.highShort) (h.read P.highShort) :=
  h.ready.lse_short.comp (h.lit P.timed_short).lse

lemma lift {s} (hs : P.Timed s) : (P.box h).Lift (P.glass.rig s) (h.read s) :=
  (h.ready.lift_read s).comp (h.lit hs).hom

lemma natural {v} (g : P.Bright v) (r : P.Lane u v) (s) :
    P.run r ≫ g.read s = h.read s :=
  h.beacon.natural g.beacon r s


lemma lsm_run {v} (g : P.Bright v) (r : P.Lane u v) :
    (P.box h).LSM (P.box g) (P.run r) :=
  Rig.LSM.of_comp' (by rw [h.natural]; exact h.lsm) g.lsm
end Bright

lemma md_read (s) :
    P.mdRun ≫ P.drumOK.read s = P.glass.read s :=
  (P.center.natural P.drumOK.beacon P.MD s).trans (Beacon.center_read s)

lemma bm_read (s) :
    P.bmRun ≫ P.glass.read s = P.bellOK.read s := by
  rw [← Beacon.center_read]
  exact P.bellOK.beacon.natural P.center P.BM s


private lemma assemble {C D I : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {F : C ⥤ D} [F.Additive] [LE I]
    (a : Glass F I) {s m l : I} {h : s ≤ m}
    (r : a.mark m ⟶ a.wire) (ret : a.read m ≫ r = 𝟙 _)
    (rs : (a.rig m).Lift (a.rig s) (r ≫ a.read s))
    (rl : (a.rig m).Lift (a.rig l) (r ≫ a.read l))
    (t : a.mark s ⟶ a.wire) (sec : t ≫ a.read s = 𝟙 _)
    (tl : (a.rig s).Lift (a.rig l) (t ≫ a.read l))
    (clip : (a.rig m).Lift (a.rig s) (a.clip h)) :
    a.Seed h l := by
  refine ⟨r + (a.clip h - r ≫ a.read s) ≫ t, ?_, ?_, ?_⟩
  · rw [Preadditive.comp_add, ret, ← Category.assoc, Preadditive.comp_sub,
      a.read_clip,reassoc_of% ret,sub_self,zero_comp,add_zero]
  · rw [Preadditive.add_comp,Category.assoc,sec,Category.comp_id,add_sub_cancel]
  · rw [Preadditive.add_comp,Category.assoc]
    exact rl.add ((clip.sub rs).comp tl)


lemma projected (f : P.Bridge) :
    ∃ p : P.stage drum ⟶ P.stage mix, P.mdRun ≫ p = 𝟙 _ ∧
      (P.box P.drumOK).Lift (P.box P.drumOK) (p ≫ P.mdRun) := by
  have u := P.bellOK.lsm_run P.chimeOK P.BC
  have v := (P.chimeOK.lsm_run P.drumOK P.CD).lift
  have t : (P.box P.drumOK).Lift (P.box P.chimeOK) f.back :=
    (P.drumOK.lsm_run P.echoOK P.DE).lift.comp f.lift
  obtain ⟨g,k,r⟩ := u.exists_ret
  obtain ⟨p,a,h⟩ := f.retractor g r
  refine ⟨p,a,?_⟩
  rw [h]
  exact (Rig.lift_id _ |>.sub (t.comp v)).add (t.comp (k.comp (u.lift.comp v)))

lemma highSeed (f : P.Bridge) : P.HighSeed := by
  obtain ⟨p,k,h⟩ := P.projected f
  obtain ⟨d,i,r⟩ := P.drumOK.lsm.exists_ret
  obtain ⟨g,j,t⟩ := P.bellOK.lse.exists_sec
  have rp {s} (hs : P.Timed s) :
      (P.glass.rig P.mid).Lift (P.glass.rig s) ((d ≫ p) ≫ P.glass.read s) := by
    rw [Category.assoc,← P.md_read, ← Category.assoc p]
    exact i.comp (h.comp (P.drumOK.lift hs))
  refine assemble P.glass (d ≫ p) ?_ (rp P.timed_short) (rp P.timed_long)
    (g ≫ P.bmRun) ?_ ?_ ?_
  · erw [← P.md_read,Category.assoc,reassoc_of% r,k]
    rfl
  · erw [Category.assoc,P.bm_read,t]
  · erw [Category.assoc,P.bm_read]
    exact j.comp (P.bellOK.lift P.timed_long)
  · dsimp only [glass, Instrument.glass]
    exact P.instrument.tuned.lift ..

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
