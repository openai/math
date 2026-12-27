module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Solo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LegScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.PlainArch

/-!
# The scalar gauges of a unary ribbon

Comparing two gauges for the arch pin: Betti (on the scalar
ribbon) and the underlying arithmetic pane. We have good
comparisons even in heavy budgets thanks to scalarness.

Cf. `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Bead/Scroll/Lantern.lean`,
also used as template, with different
horizons/windows here and using the full-cap convention.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture

open P4 P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
attribute [local irreducible] Γ Γmap

variable {C : Context}

structure Plane (C : Context) where
  α : Type
  b : Budget α
  X : α → Ribbon
  solo : ∀ i, Solo C (X i)
  ctrl : Ribbon.Ctrl C b.u X
  support : α → Set ℝ
  pool (i) : C.model.pool (X i).star.root ⊆ support i

namespace Plane

variable (F : Plane C)

abbrev axis (i : F.α) : Unit ↪ ℝ := ⟨fun _ => (F.X i).star.root, Function.injective_of_subsingleton _⟩

abbrev W : WX C where
  α := F.α
  I := Unit
  b := F.b
  B i := { k := F.axis i, s := F.support i, mem := fun _ => F.pool i (C.model.mem_pool _) }
  allows i := ⟨fun _ => (F.solo i).root, fun _ => F.pool i⟩

abbrev pose : F.W.Pose := ⟨(),[],by simp⟩

lemma positions : F.pose.Fits F.X where
  root _ := rfl
  leaves i := by simp [NodePose.leaves,Ribbon.leaves,(F.solo i).face]

lemma axes (i) : (F.X i).axes C ⊆ F.W.range i := by
  rw [(F.solo i).axes]; exact Set.singleton_subset_iff.mpr ⟨(),rfl⟩

lemma ts : F.pose.Lays (fun i => (F.X i).tag 1) :=
  ⟨⟨F.ctrl.tag (.const ..),.inr (fun _ => rfl),F.axes⟩,F.positions.of_star (fun _ => rfl)⟩

lemma scalar : F.W.Valid (fun _ => 1) := F.ts.valid_word
abbrev scan := F.W.scan F.scalar

attribute [local instance] Vec.pushId in
theorem hasArch : F.scan.HasArch := by
  apply (Plain.hasArch C.R F.b F.W.B).transfer (S := F.scan) F.W.scalar.txn
  · intro k v
    exact (congrArg (F.scan.test k).pt (F.W.scalar.txn_pt v)).trans (F.W.scan_scalar k v)
  · intro s t
    exact ⟨_, (F.W.scalar.rel_π [Scan.archCut s t]).txn⟩
  · intro s t k
    have e : F.W.dial.cut (Scan.archCut s t) = F.W.pin () F.W.north (t-s) := by
      apply Subtype.ext
      rw [WX.coe_pin,WX.pole_apply,Places.uniform_single]
      rfl
    rw [e]
    have h := F.ts.spokes_mark F.scalar F.W.north (t-s)
    exact F.scan.descends h.reg h.regSense k

lemma tp (light : F.b.Light) (P : Primary) (c : ℝ) :
    F.pose.Lays (fun i => (F.X i).prim P c) :=
  ⟨⟨F.ctrl.prim P (.const ..),.inl light,F.axes⟩,F.positions.of_star (fun _ => rfl)⟩

abbrev pole (a : F.W.Cap) := F.W.ref + a.uniform
abbrev level (a : F.W.Cap) := (F.ts.wireBox.boxE a).d

open LegTwist in
lemma level_eq (a : F.W.Cap) : F.level a = F.W.dial.axis (F.pole a) := by
  rw [pole,map_add]
  refine congrArg (· + F.W.dial.axis a.uniform) ?_
  change (rectangle F.ts.base : F.W.T) = unary () F.W.ref
  have e : F.ts.base = fun _ => F.W.ref :=
    funext fun _ => Ctrl.ext (funext fun i => (F.solo i).base _)
  rw [e,rectangle_eq_plain,unary_eq_plain,Twist.unary]
  exact congrArg _ (congrArg _ (funext fun _ => (ite_eq_left rfl).symm))

lemma path (k : F.W.Probe) (a : F.W.Cap) :
    k.tw F.W.dial (F.level a) = STw.path k.p (F.pole a k.i) := by
  rw [F.level_eq]
  exact k.tw_unary ..

structure Ray where
  a : F.W.Cap
  u : F.W.Depth

namespace Ray
variable {F} (r : F.Ray)

abbrev l := -F.W.north.get r.a
abbrev s := r.l - Ctrl.const _ C.R.b
abbrev t := r.u - Ctrl.const _ C.R.b
abbrev z := F.W.pin () F.W.north (r.u - r.l)
abbrev D := F.pole r.a

lemma start : F.W.north.get r.a = -r.l := (neg_neg _).symm

lemma files : F.W.dial.FilesArch r.s r.t r.D r.z where
  aligned i x := by
    change (C.R.ref + Pole.uniform (r.a i)) x.lab = -(-r.a i far - C.R.b)
    simp [Realization.ref,PlaceOver.lab,x.property,Pole.H,Pole.atBase,ratInf,far]
  eq := by
    rw [t,s,sub_sub_sub_cancel_right]
    change F.W.pole _ _ = LegTwist.unary () _
    rw [F.W.pole_apply,Places.uniform_single]
    rfl

variable (k : F.W.Probe)

abbrev cut := (k.tw F.W.dial).cut r.z
abbrev pane : Pane far := .band far (r.s k.i) (r.t k.i)

lemma filed : (r.pane k).Filed (TMap.ofHom (STw.path k.p)) (r.D k.i) (r.cut k) :=
  r.files.filed k

abbrev small := C.R.smallArchVP F.b F.W.B r.s r.t
abbrev big := C.R.archVP F.b F.W.B r.s r.t
abbrev box := F.ts.wireBox.boxR F.W.north r.a (r.u - r.l)

lemma solid : r.box.Solid :=
  F.ts.spokes_mark F.scalar F.W.north _

abbrev pt {d} (p : RepBy ((Γ r.box.slot).obj d) r.big) (v : Vec r.small) :=
  Scan.fromSmall p.iso.inv v

abbrev test := r.solid.test k
abbrev vector (v : Vec r.small) :=
  k.sense.breeze.fp (r.pane k) (r.D k.i) (r.cut k) (k.sampleArch v)

def Matched {d} (p : RepBy ((Γ r.box.slot).obj d) r.big) : Prop :=
  ∀ k v, (r.test k).pt (r.pt p v) = r.vector k v

theorem matchRep : ∃ p : RepBy r.box.sec r.big, r.Matched p := by
  change ∃ p : RepBy ((Γ r.box.slot).obj (F.level r.a)) r.big, r.Matched p
  rw [F.level_eq]
  obtain ⟨i,h⟩ := F.hasArch.arch r.files
  exact ⟨⟨i.symm⟩,h⟩

def rep := r.matchRep.choose

lemma test_pt (v) : (r.test k).pt (r.pt r.rep v) = r.vector k v :=
  r.matchRep.choose_spec k v

abbrev capture := F.ts.records.capturesB F.W.north r.l r.u
abbrev band := r.capture.vp
abbrev toBand := F.ts.records.valid.toBand F.W.north r.a r.l r.u r.start

def angle : r.band ≅ r.big :=
  r.capture.rep.sendIso r.rep r.toBand.symm

lemma angle_good :
    C.R.plot.Good F.b (VP.matrices r.angle.hom.raw) ∧
    C.R.plot.Good F.b (VP.matrices r.angle.inv.raw) :=
  ⟨(VP.good_iff_concrete (F.ts.strictB ..) (C.R.concrete_archVP ..) _).mp r.angle.hom.good,
   (VP.good_iff_concrete (C.R.concrete_archVP ..) (F.ts.strictB ..) _).mp r.angle.inv.good⟩

end Plane.Ray

namespace Plane

variable (F : Plane C) (l : F.b.Light) (P : Primary) (c : ℝ)

abbrev wire := (F.tp l P c).wireBox

abbrev page := (F.wire l P c).boxE

abbrev High := (F.wire l P c).High

lemma high (a) :
    F.High l P c a ↔ ∀ i, (Capstone.active C P c (F.X i)).High (a i) :=
  (F.tp l P c).records.high a

lemma solid (a) : (F.page l P c a).Solid :=
  (F.tp l P c).spokes (F.tp l P c).valid_word

variable {F l P c}

abbrev pageCap {a} (ha : F.High l P c a) :=
  (F.tp l P c).records.capturesE a ha

abbrev pageRep {a} (ha : F.High l P c a) :=
  (pageCap ha).rep

namespace Ray

variable (r : F.Ray) (l P c)

abbrev mark := (F.wire l P c).boxR F.W.north r.a (r.u - r.l)

abbrev payload (j) :=
  F.pose.flashRow P (fun _ => c) (F.W.span (r.u-r.l)) j

abbrev piMark : (F.page l P c r.a).sec ⟶ (r.mark l P c).sec :=
  (Γmap (QSlot.π _ [r.z])).app _

abbrev rayRow (j : P.obj.ι) : (r.mark l P c).sec ⟶ r.box.sec :=
  (F.tp l P c).frostR F.ts F.W.north r.a (r.u-r.l) (r.payload P c j)

variable {l P c} [Nonempty F.W.α]

lemma lifts_ray (ha : F.High l P c r.a) (j) :
    (pageCap ha).Lifts r.capture
      (r.piMark l P c ≫ r.rayRow l P c j ≫ r.toBand.hom)
      (fun i => Capstone.read (F.solo i).valid ((F.high ..).mp ha i) (r.u i) j) := by
  have h := ((F.tp l P c).records.lifts_read F.W.north r.u ha le_rfl).comp
    ((F.tp l P c).onR_betaRow F.ts j r.u r.start).onB.lifts
  rw [(F.tp l P c).records.valid.read_eq _ _ _ le_rfl r.start,
      Category.assoc, WX.WireBox.refinesER_hom] at h
  rw [← Iso.hom_inv_id_assoc ((F.tp l P c).records.valid.toBand F.W.north r.a r.l r.u r.start)
    (r.rayRow l P c j ≫ r.toBand.hom)]
  exact h

lemma raw_ray (ha : F.High l P c r.a) (j i) :
    ((pageRep ha).send r.rep (r.piMark l P c ≫ r.rayRow l P c j)).raw i =
      Capstone.read (F.solo i).valid ((F.high ..).mp ha i) (r.u i) j ≫ r.angle.hom.raw i := by
  have h := (r.lifts_ray ha j).rel.comp (r.capture.rep.rel_send r.rep r.toBand.inv)
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id] at h
  rw [h.send]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Plane.Ray
