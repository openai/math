module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Fuel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel.Impression
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Workshop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Active


/-! ## Rational flow

For a mask band movement on a point panel, apply the matched-motion theorem
with gauge, then rationalize it along the evaluation at a categorical
probe. This works even for slot sections without width assumptions by
using formal objects throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Loom.Move

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log Panel
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d] {p : Panel C d}
  {L : Loom C}
  (j : L.Move p)

lemma gears : Active j.t.test p.W () := ⟨inferInstanceAs (Subsingleton Unit), j.active⟩

abbrev paired (x y : Wrd d) := Active.Paired j.t.test p.W () (fun _ => x) (fun _ => y)

abbrev hits := Active.Match j.t.test p.W ()

abbrev hitsList := Corners j.hits

abbrev drive := L.drive j.t

abbrev V' := p.dest ⋙ j.V

abbrev F := Obj.change p.dest ⋙ Obj.change j.V

abbrev H := Active.Filter p.W j.t.U () ⋙ Obj.change j.drive.read

abbrev raise (p : Panel C d) := Glaze.Chg.change (Glass.rat C.R) p.W

abbrev riseVP (p : Panel C d) := Glaze.Chg.pushVP (Glass.rat C.R) p.W

abbrev wiring := (VP.eval () ⋙ C.R.gauge j.t.U 0 : House C.R p.W.b p.W.B ⥤ _)

abbrev shunt (p : Panel C d) :=
  riseVP p ⋙ p.dest

abbrev trunk (p : Panel C d) :=
  (VP.eval () : House C.R p.W.b p.W.B ⥤ _) ⋙ Raw.toMatP _

abbrev stem (_p : Panel C d) := MatP.prolong (Glass.rat C.R).map.f

abbrev root (p : Panel C d) := trunk p ⋙ stem p

section

variable {A B S E : Type*} [Ring A] [Ring B] [Ring S]
  [Category* E] [Abelian E] [HasFiniteBiproducts E]
  {D : Type*} [Category* D]
  {i : A →+* S} {k : B →+* S} {F₁ : D ⥤ MatP A} {F₂ : D ⥤ MatP B}

abbrev changeU (i : A →+* S) :
    (MatP.prolong i).obj (MatP.unit A) ≅ MatP.unit S :=
  (MatP.freeProlong i).app _

lemma changeUEval (i : A →+* S) (W : RObj S E) :
    W.evalP.map (changeU i).hom ≫ W.evalPUnit.hom = (W.res i).evalPUnit.hom := by
  change W.evalP.map _ ≫ W.incl _ ≫ _ = _
  rw [RObj.evalP_incl_assoc]
  erw [show (changeU i).hom.f = _ from MatP.freeProlong_hom .., W.eval.map_id, Category.id_comp]
  rfl

def bridge (W : RObj S E) (e : F₁ ⋙ MatP.prolong i ≅ F₂ ⋙ MatP.prolong k) :
    F₁ ⋙ (W.res i).evalP ≅ F₂ ⋙ (W.res k).evalP :=
  Functor.isoWhiskerRight e W.evalP

lemma bridge_at (W : RObj S E) (e : F₁ ⋙ MatP.prolong i ≅ F₂ ⋙ MatP.prolong k)
    (x : D) (f : F₁.obj x ⟶ MatP.unit A) (g : F₂.obj x ⟶ MatP.unit B)
    (h : e.hom.app x ≫ (MatP.prolong k).map g ≫ (changeU k).hom =
      (MatP.prolong i).map f ≫ (changeU i).hom) :
    (bridge W e).hom.app x ≫ (W.res k).evalP.map g ≫ (W.res k).evalPUnit.hom =
      (W.res i).evalP.map f ≫ (W.res i).evalPUnit.hom := by
  erw [← changeUEval i W, ← changeUEval k W]
  change W.evalP.map (e.hom.app x) ≫ W.evalP.map ((MatP.prolong k).map g) ≫
      W.evalP.map (changeU k).hom ≫ W.evalPUnit.hom =
    W.evalP.map ((MatP.prolong i).map f) ≫ W.evalP.map (changeU i).hom ≫ W.evalPUnit.hom
  generalize e.hom.app x = w at h ⊢
  change (MatP.prolong i).obj (F₁.obj x) ⟶ (MatP.prolong k).obj (F₂.obj x) at w
  change w ≫ (MatP.prolong k).map g ≫ (changeU k).hom =
    (MatP.prolong i).map f ≫ (changeU i).hom at h
  simpa only [Functor.map_comp, Category.assoc] using!
    congrArg (fun z ↦ W.evalP.map z ≫ W.evalPUnit.hom) h

end

abbrev snap (p : Panel C d) :
    trunk p ⋙ stem p ≅ shunt p ⋙ p.image :=
  Iso.refl (root p)

abbrev houseOne (p : Panel C d) := vunit (House C.R p.W.b p.W.B)

lemma shunt_p (p : Panel C d) : ((shunt p).obj (houseOne p)).p = 𝟙 _ := by
  refine Mat.hom_ext (Matrix.ext fun a b => Subtype.ext ?_)
  have e := (Mat.prolong (Glass.rat C.R).map.f).map_id (Mat.unit C.R.A)
  have m := congrArg (fun u : Mat.unit C.R.AQ ⟶ Mat.unit C.R.AQ => u.mat a b) e
  cases a; cases b; exact m

open Idempotents

abbrev clasp (p : Panel C d) : (shunt p).obj (houseOne p) ≅ MatP.unit p.R where
  hom := ⟨𝟙 _, by erw [shunt_p, Category.id_comp, Category.id_comp]; rfl⟩
  inv := ⟨𝟙 _, by erw [shunt_p, Category.id_comp, Category.comp_id]⟩
  hom_inv_id := by
    apply Karoubi.hom_ext
    erw [Karoubi.id_f, shunt_p]
    exact Category.id_comp (𝟙 _)
  inv_hom_id := Karoubi.hom_ext _ _ (Category.id_comp (𝟙 _))

lemma clasp_natural (p : Panel C d) :
    (snap p).hom.app (houseOne p) ≫ p.image.map (clasp p).hom ≫ (changeU _).hom =
      (stem p).map (𝟙 _) ≫ (changeU _).hom := by
  erw [show (snap p).hom.app (houseOne p) = 𝟙 _ from rfl, Category.id_comp,
    (stem p).map_id, Category.id_comp]
  apply Karoubi.hom_ext
  erw [Karoubi.comp_f]
  erw [MatP.freeProlong_hom, Category.comp_id]
  exact (Mat.prolong p.R.subtype).map_id _

def jump (L : Loom C) (p : Panel C d) :
    trunk p ⋙ (reduced L.W).evalP ≅ shunt p ⋙ (L.raw p).evalP :=
  bridge L.W (snap p)

lemma jump_unit (L : Loom C) (p : Panel C d) :
    (jump L p).hom.app (houseOne p) ≫ (L.raw p).evalP.map (clasp p).hom ≫
      (L.raw p).evalPUnit.hom = (reduced L.W).evalPUnit.hom := by
  refine (bridge_at L.W (snap p) (houseOne p) (𝟙 _) _ (clasp_natural p)).trans ?_
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

abbrev lower : j.wiring ⋙ j.drive.read ≅ (trunk p ⋙ (reduced L.W).evalP) ⋙ j.a.F :=
  Functor.isoWhiskerLeft (VP.eval ()) j.drive.dial

def link : j.wiring ⋙ j.drive.read ≅ riseVP p ⋙ j.V' :=
  j.lower ≪≫ Functor.isoWhiskerRight (jump L p) j.a.F

section
universe v

variable {P Q R S T : Type*} [Category.{v} P] [Category.{v} Q] [Category.{v} R]
  [Category.{v} S] [Category.{v} T]
  [Preadditive P] [Preadditive Q] [Preadditive R] [Preadditive S] [Preadditive T]
  {A : P ⥤ Q} {B : Q ⥤ T} {X : P ⥤ R} {Y : R ⥤ S} {Z : S ⥤ T}
  [A.Additive] [B.Additive] [X.Additive] [Y.Additive] [Z.Additive]
  (e : A ⋙ B ≅ X ⋙ Y ⋙ Z)

def between : Obj.change A ⋙ Obj.change B ≅ Obj.change X ⋙ Obj.change Y ⋙ Obj.change Z :=
  Obj.changeIso e

end

def connect : j.H ≅ raise p ⋙ j.F := between j.link

abbrev tooth : j.drive.read.obj (j.wiring.obj (houseOne p)) ⟶ j.V.obj (MatP.unit p.R) :=
  j.link.hom.app (houseOne p) ≫ j.V.map (clasp p).hom

lemma tooth_turn :
    j.tooth ≫ j.a.F.map (L.raw p).evalPUnit.hom =
      j.drive.dial.hom.app (Raw.unit _) ≫ j.a.F.map (reduced L.W).evalPUnit.hom := by
  have h := congrArg j.a.F.map (jump_unit L p)
  erw [j.a.F.map_comp, j.a.F.map_comp] at h
  rw [tooth, Category.assoc]
  change (j.drive.dial.hom.app (Raw.unit _) ≫ j.a.F.map ((jump L p).hom.app (houseOne p))) ≫ _ = _
  erw [Category.assoc, ← h]

  rfl

abbrev tug : j.V.obj (MatP.unit p.R) ⟶ j.V.obj (MatP.unit p.R) :=
  (L.deck p).anchorMap j

lemma tooth_wind :
    j.drive.read.map j.t.twirl ≫ j.tooth = j.tooth ≫ j.tug := by
  change _ = _ ≫ j.a.F.map (L.raw p).evalPUnit.hom ≫ _ ≫ j.a.F.map (L.raw p).evalPUnit.inv
  refine (cancel_mono (j.a.F.map (L.raw p).evalPUnit.hom)).mp ?_
  erw [Category.assoc, tooth_turn, j.drive.wind]
  erw [Category.assoc j.tooth, Category.assoc (j.a.F.map (L.raw p).evalPUnit.hom),
    Category.assoc j.a.f, Iso.map_inv_hom_id, Category.comp_id,
    ← Category.assoc j.tooth, tooth_turn, Category.assoc]


variable {x x' y y' : Wrd d} {ps ps' qs qs' : List (Cut (Local d))} {a b i i' k k' : Local d}

abbrev z (p : Panel C d) (x : Wrd d) (ps : List (Cut (Local d))) (i : Local d) :=
  (Γ (p.ZL x ps)).obj i

abbrev beat (p : Panel C d) (x : Wrd d) (ps : List (Cut (Local d))) (i : Local d) :=
  (p.song x ps).obj i

abbrev rise (p : Panel C d) (x : Wrd d) (ps : List (Cut (Local d))) (i : Local d) :
    (raise p).obj (z p x ps i) ≅ beat p x ps i :=
  (p.up x ps).app i

def flip (x : Wrd d) (ps : List (Cut (Local d))) (i : Local d) :
    j.H.obj (z p x ps i) ≅ j.F.obj (beat p x ps i) :=
  j.connect.app (z ..) ≪≫ j.F.mapIso (rise p x ps i)

lemma flip_natural (f₀ : z p x ps i ⟶ z p x' ps' i')
    (f : beat p x ps i ⟶ beat p x' ps' i')
    (h : (raise p).map f₀ ≫ (rise p x' ps' i').hom = (rise p x ps i).hom ≫ f) :
    j.H.map f₀ ≫ (j.flip x' ps' i').hom = (j.flip x ps i).hom ≫ j.F.map f := by
  have sq : CommSq (j.H.map f₀) (j.connect.hom.app _) (j.connect.hom.app _)
      (j.F.map ((raise p).map f₀)) := ⟨j.connect.hom.naturality f₀⟩
  exact (sq.vert_comp ((CommSq.mk h).map j.F)).w

abbrev read := Obj.change j.drive.read
abbrev clear := Active.Filter p.W j.t.U ()

variable (hw : j.paired x y) (hw' : j.paired x' y')

def step (hw : j.paired x y) (h : j.hitsList ps qs i k) :
    j.clear.obj (z p x ps i) ⟶ j.clear.obj (z p y qs k) :=
  ((j.gears.flow.move hw).qslot ps qs).Γ.app i k h

def pulse (hw : j.paired x y) (h : j.hitsList ps qs i k) :
    j.F.obj (beat p x ps i) ⟶ j.F.obj (beat p y qs k) :=
  (j.flip _ _ _).inv ≫ j.read.map (j.step hw h) ≫ (j.flip _ _ _).hom

lemma pass (h : j.hitsList ps qs i k) (h' : j.hitsList ps' qs' i' k')
    {f₀ : z p x ps i ⟶ z p x' ps' i'} {g₀ : z p y qs k ⟶ z p y' qs' k'}
    {f : beat p x ps i ⟶ beat p x' ps' i'} {g : beat p y qs k ⟶ beat p y' qs' k'}
    (hf : (raise p).map f₀ ≫ (rise p _ _ _).hom = (rise p _ _ _).hom ≫ f)
    (hg : (raise p).map g₀ ≫ (rise p _ _ _).hom = (rise p _ _ _).hom ≫ g)
    (he : j.clear.map f₀ ≫ j.step hw' h' = j.step hw h ≫ j.clear.map g₀) :
    j.F.map f ≫ j.pulse hw' h' = j.pulse hw h ≫ j.F.map g := by
  have p₁ := CommSq.mk (j.flip_natural f₀ f hf)
  have p₂ := CommSq.mk (j.flip_natural g₀ g hg)

  exact (p₁.vert_inv.vert_comp (((CommSq.mk he).map j.read).vert_comp p₂)).w

lemma pulse_stamp (h : j.hitsList ps qs i k) (h' : j.hitsList ps qs i' k')
    {f : p.QOp x x' ps a} {g : p.QOp y y' qs b} {r}
    (s : p.Stamp r f) (t : p.Stamp r g)
    (hk : s.key.Parallel t.key)
    (hm : ∀ z, HEq (s.m.mat r z) (t.m.mat r z))
    (ha : i + a ≤ i') (hb : k + b ≤ k') :
    j.F.map (f.Γ.app i i' ha) ≫ j.pulse hw' h' =
      j.pulse hw h ≫ j.F.map (g.Γ.app k k' hb) :=
  j.pass hw hw' h h' (s.prints.comm i i' ha) (t.prints.comm k k' hb)
    (j.gears.coherent.square hw hw' s.horiz t.horiz hk hm h h' ha hb)

lemma pulse_badge (hp : p.Rational)
    (h : j.hitsList ps qs i k) (h' : j.hitsList ps qs i' k')
    {f : p.QOp x x' ps a} {g : p.QOp y y' qs b} (e : p.Badge f g)
    (ha : i + a ≤ i') (hb : k + b ≤ k') :
    j.F.map (f.Γ.app i i' ha) ≫ j.pulse hw' h' =
      j.pulse hw h ≫ j.F.map (g.Γ.app k k' hb) := by
  obtain ⟨n, hn, _, s, t, hk, hm⟩ := e
  have e' := j.pulse_stamp hw hw' h h' s t hk hm ha hb
  have := hp n hn (beat p x ps i)
  apply (cancel_epi (j.F.map (n • 𝟙 (beat p x ps i)))).mp
  simpa only [Sat.Γ_nsmul, Sat.nsmul_app, j.F.map_nsmul, j.F.map_id,
    Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp] using! e'

lemma pulse_play (h : j.hitsList ps qs i k) :
    j.F.map (p.play x ps i) ≫ j.pulse hw h =
      j.pulse hw (qs := []) (Corners.nil h.top) ≫ j.F.map (p.play y qs k) := by
  have π (x : Wrd d) (ps) :=
    up_res (p := p) (x := x) (qs := ps) (Thin.nil.restr _) (Thin.nil.restr _)
  have eq (x : Wrd d) (ps) :
      QSlot.π (p.rX x) ps = QSlot.res _ [] ps (Thin.nil.restr _) :=
    (QSlot.π_res _ [] _ (Thin.nil.restr _)).symm.trans (Category.id_comp _)
  unfold play
  rw [eq, eq]
  exact j.pass hw hw (Corners.nil h.top) h ((π x ps).comm i) ((π y qs).comm k)
    ((j.gears.flow.move hw).res_qslot_Γ _ _ _ _ (Thin.nil.restr _) (Thin.nil.restr _)
      _ _ (Corners.nil h.top) h)

section
variable {R : Type*} [Category* R]
  {X Y Z : R} {f : X ⟶ X} {g : Y ⟶ Y} {u : X ⟶ Y} {v : Y ⟶ Z}

/-- Conjugacy via possibly noniso. -/
def Conj (f : X ⟶ X) (u : X ⟶ Y) (g : Y ⟶ Y) := CommSq f u u g

lemma Conj.symm {u : X ≅ Y} (p : Conj f u.hom g) : Conj g u.inv f := CommSq.vert_inv p

lemma Conj.trans {h : Z ⟶ Z} (p : Conj f u g) (q : Conj g v h) :
    Conj f (u ≫ v) h := CommSq.vert_comp p q

lemma Conj.map {S : Type*} [Category* S] (p : Conj f u g) (F : R ⥤ S) :
    Conj (F.map f) (F.map u) (F.map g) := CommSq.map F p

lemma conj (f : X ⟶ X) (u : Y ≅ X) :
    Conj (u.hom ≫ f ≫ u.inv) u.hom f := ⟨by simp⟩

end

abbrev blank (p : Panel C d) : Local d := LegTwist.base p.W.ref

abbrev pairOne : j.paired 1 1 := Active.paired_one ..
abbrev hitOne : j.hitsList [] [] (blank p) (blank p) :=
  Corners.nil (Active.match_base ..)

abbrev white (p : Panel C d) :
    z p 1 [] (blank p) ≅ (reps _).obj (houseOne p) :=
  (p.W.unitRep (.clear _)).iso

lemma via_aux {R : Type*} [Category* R] {X Y Z : R}
    (u : X ≅ Y) (v : Z ≅ Y)
    {f : X ⟶ X} {g : Y ⟶ Y} {h : Z ⟶ Z}
    (p : Conj h v.hom g)
    (q : Conj h (v.hom ≫ u.inv) f) :
    Conj f u.hom g := by
  have s := p.symm.trans q
  rw [Iso.inv_hom_id_assoc] at s
  exact Conj.symm (u := u.symm) s

lemma step_white :
    Conj (j.step j.pairOne j.hitOne) (j.clear.map (white p).hom)
      ((reps _).map j.t.twirl) := by
  rw [step, Across.qslot_nil_Γ]
  have h := conj j.t.nom (C.R.gaugeUnit j.t.U 0)
  refine via_aux (j.clear.mapIso (white p))
    ((reps _).mapIso (C.R.gaugeUnit j.t.U 0).symm)
    (h.symm.map _) ?_
  exact ⟨j.gears.normal.symm⟩

def pax (p : Panel C d) :
    beat p 1 [] (blank p) ≅ (raise p).obj ((reps _).obj (houseOne p)) :=
  (rise p 1 [] (blank p)).symm ≪≫ (raise p).mapIso (white p)

def chit (p : Panel C d) :
    (Obj.change p.dest).obj (beat p 1 [] (blank p)) ≅ (reps _).obj (MatP.unit p.R) :=
  (Obj.change p.dest).mapIso (pax p) ≪≫ (reps _).mapIso (clasp p)

private lemma guide {P Q R S : Type*} [Category* P] [Category* Q] [Category* R] [Category* S]
    {H : P ⥤ S} {A : P ⥤ Q} {B : Q ⥤ R} {V : R ⥤ S}
    (e : H ⟶ A ⋙ B ⋙ V)
    {z w : P} {x : Q} {y : R}
    (r : A.obj z ≅ x) (f : z ⟶ w) (g : B.obj (A.obj w) ⟶ y)
    {u : H.obj w ⟶ V.obj y} (hu : u = e.app w ≫ V.map g) :
    H.map f ≫ u =
      (e.app z ≫ (B ⋙ V).map r.hom) ≫ V.map (B.map (r.inv ≫ A.map f) ≫ g) := by
  have h : H.map f ≫ e.app w = e.app z ≫ V.map (B.map (A.map f)) := e.naturality _
  rw [hu, ← Category.assoc, h]
  simp only [Functor.comp_map]
  erw [Category.assoc, Category.assoc, ← V.map_comp, ← V.map_comp, ← Category.assoc (B.map _),
    ← B.map_comp, Iso.hom_inv_id_assoc]

lemma tooth_eq :
    (reps _).map j.tooth =
      j.connect.hom.app ((reps _).obj (houseOne p)) ≫ (reps _).map (j.V.map (clasp p).hom) := by
  exact (reps _).map_comp _ _

lemma chit_natural :
    j.H.map (white p).hom ≫ (reps _).map j.tooth =
      (j.flip 1 [] (blank p)).hom ≫ (Obj.change j.V).map (chit p).hom :=
  guide j.connect.hom (rise p 1 [] (blank p)) (white p).hom
    ((reps _).map (clasp p).hom) j.tooth_eq

private lemma via_diag {R : Type*} [Category* R] {W X Y Z : R}
    {f : W ⟶ W} {a : W ⟶ X} {b : X ⟶ Z} {g : X ⟶ X} {h : Z ⟶ Z}
    {u : W ≅ Y} {v : Y ⟶ Z}
    (p : Conj f a g) (q : Conj g b h)
    (e : a ≫ b = u.hom ≫ v) :
    Conj (u.inv ≫ f ≫ u.hom) v h := by
  have t := p.trans q
  rw [e] at t
  have r : Conj (u.inv ≫ f ≫ u.hom) u.inv f := conj _ u.symm
  have s := r.trans t
  rwa [Iso.inv_hom_id_assoc] at s

lemma pulse_unit :
    j.pulse j.pairOne j.hitOne ≫ (Obj.change j.V).map (chit p).hom =
      (Obj.change j.V).map (chit p).hom ≫ (reps _).map j.tug := by
  have q : Conj (j.drive.read.map j.t.twirl) j.tooth j.tug := ⟨j.tooth_wind⟩
  exact CommSq.w (via_diag (u := j.flip 1 [] (blank p)) (j.step_white.map j.read)
    (q.map (reps _)) j.chit_natural)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Loom.Move
