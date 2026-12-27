module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reader

/-!
# Reading at the sensors

After identifying the scalar pane, our reading agrees with unary
Betti display at each sensor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture

open P4 P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
attribute [local irreducible] Γ Γmap

variable {C : Context}

namespace Plane

variable {F : Plane C} (k : F.W.Probe)

abbrev change := Obj.change k.change
abbrev eye := C.R.eye k.p k.n

/-- Reading a represented section through a probe identification. -/
def viewer {x : Obj F.W.vp} {A} {y}
    (p : RepBy x A) (iso : (change k).obj x ≅ y) :
    (eye k).obj (A.raw k.i) ≅ k.sense.apply.obj y :=
  (k.sense.applyReps.app (k.change.obj A)).symm ≪≫
    k.sense.apply.mapIso ((p.change k.change).iso.symm ≪≫ iso)

lemma view_square
    {x x' : Obj F.W.vp} {A B} {y y'}
    (p : RepBy x A) (q : RepBy x' B)
    (i : (change k).obj x ≅ y) (j : (change k).obj x' ≅ y')
    (f : x ⟶ x') (g : y ⟶ y')
    (e : (change k).map f ≫ j.hom = i.hom ≫ g) :
    (eye k).map ((p.send q f).raw k.i) ≫ (viewer k q j).hom =
      (viewer k p i).hom ≫ k.sense.apply.map g := by
  have nat := k.sense.applyReps.inv.naturality (k.change.map (p.send q f))
  have e' := ((p.rel_send q f).change k.change).inv_assoc j.hom
  rw [e] at e'
  unfold viewer
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  rw [← Category.assoc]
  refine Eq.trans (congrArg (· ≫ _) nat) ?_
  erw [Category.assoc,Functor.comp_map,← Functor.map_comp,e',
    ← Category.assoc _ i.hom g,Functor.map_comp,Category.assoc]

  rfl

abbrev wirePole (a : F.W.Cap) := F.pole a k.i
abbrev dst (a : F.W.Cap) := STw.path k.p (wirePole k a)

variable {l : F.b.Light} {P : Primary} {c : ℝ}

abbrev word (P : Primary) (c : ℝ) : Wrd Unit := .ins (.plus P) () c
abbrev source (P : Primary) (c : ℝ) (a : F.W.Cap) :=
  k.sense.screen (k.sense.X (word P c)) (wirePole k a)

abbrev probeX (l P c) := (F.W.scan (F.tp l P c).valid_word).test k

abbrev ma (l P c) (a : F.W.Cap) :=
  (probeX k l P c).appTo (F.path k a)

abbrev look {a : F.W.Cap} (ha : F.High l P c a) :
    (eye k).obj ((Capstone.active C P c (F.X k.i)).E (a k.i)) ≅ source k P c a :=
  viewer k (pageRep ha) (ma k l P c a)

namespace Ray
variable (r : F.Ray)

abbrev wherePane := (r.test k).appTo (F.path k r.a)

abbrev atPane :
    RepBy ((Γ (k.sense.slot 1 [r.cut k])).obj (dst k r.a))
      (k.change.obj r.big) :=
  ⟨(k.sense.breeze.flashIso (r.filed k)).symm⟩

lemma good :
    (r.rep.change k.change).Rel (r.atPane k) (r.wherePane k).hom (𝟙 _) := by
  apply r.carry k.change (r.test k) (F.path k r.a)
  intro v
  refine (r.test_pt k v).trans ?_
  unfold vector Through.fp
  rw [Obj.push_toReps]
  rfl

lemma looks :
    k.sense.lit (r.pane k) (wirePole k r.a) (r.cut k) =
    (viewer k r.rep (r.wherePane k)).hom := by
  have h := (r.good k).inv
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at h
  unfold viewer
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  exact congrArg (fun f => (k.sense.applyReps.app _).inv ≫ k.sense.apply.map f) h

variable (l P c)

abbrev pinOp (j) := WOp.readRow (word P c) j ((F.W.span (r.u-r.l)).atIndex k.i)
abbrev col (e) (j) :=
  (((r.pinOp k P c j).eval k.sense [r.cut k]).Γ).app e e (by simp [pinOp])

abbrev cutRead (e) (j) :=
  (Γmap (QSlot.π (k.sense.X (word P c)) [r.cut k])).app e ≫ r.col k P c e j

lemma comm {e} (he : k.tw F.W.dial (F.level r.a) = e) (j) :
    (change k).map (r.piMark l P c ≫ r.rayRow l P c j) ≫ ((r.test k).appTo he).hom =
      ((probeX k l P c).appTo he).hom ≫ r.cutRead k P c e j := by
  let : Nonempty F.W.α := ⟨k.i⟩
  subst e
  rw [Txn.appTo_rfl,Txn.appTo_rfl,Functor.map_comp,Category.assoc]
  have op := (F.tp l P c).flashRow_pin (r.u-r.l) j
  have h : (change k).map (r.rayRow l P c j) ≫ ((r.test k).app _).hom =
      ((op.src.test k).app (F.level r.a)).hom ≫ r.col k P c _ j :=
    (op.rel k).comm _ _ (add_zero _).le
  refine (congrArg ((change k).map (r.piMark l P c) ≫ ·) h).trans ?_
  exact (reassoc_of%
    ((F.W.scan (F.tp l P c).valid_word).natRel_π op.src.reg op.src.regSense k (F.level r.a)))
    (r.col k P c _ j)

abbrev slide := k.sense.slide (word P c) (r.s k.i) (r.t k.i) (wirePole k r.a) (r.cut k)

lemma slide_col (j) :
    r.slide k P c ≫ k.sense.eyeProj _ _ _ j ≫ (viewer k r.rep (r.wherePane k)).hom =
      k.sense.apply.map (r.cutRead k P c (dst k r.a) j) := by
  rw [cutRead,Functor.map_comp, ← r.looks, slide,Sense.slide, Category.assoc]
  exact congrArg (k.sense.screenπ (word P c) _ _ ≫ ·)
    (k.sense.reader_row (word P c) (r.filed k) j ((F.W.span (r.u-r.l)).atIndex k.i))

variable {l P c}

lemma view_ink (ha : F.High l P c r.a) (j) :
    (eye k).map (Capstone.read (F.solo k.i).valid ((F.high ..).mp ha k.i) (r.u k.i) j ≫
      r.angle.hom.raw k.i) =
      (look k ha).hom ≫ r.slide k P c ≫ k.sense.eyeProj _ _ _ j := by
  let : Nonempty F.W.α := ⟨k.i⟩
  rw [← r.raw_ray ha,
    ← cancel_mono (viewer k r.rep (r.wherePane k)).hom]
  erw [Category.assoc,Category.assoc,r.slide_col]
  exact view_square k (pageRep ha) r.rep (ma k l P c r.a) (r.wherePane k) _ _
    (r.comm k l P c (F.path k r.a) j)

end Ray

end Plane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture
