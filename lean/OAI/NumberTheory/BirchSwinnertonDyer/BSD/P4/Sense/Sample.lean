module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iso
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Vector images through sensor changes

A vector in an object gives, on applying, a "ping": arrow from the
ambient unit (`R.Wmod`). We record its value on frame columns
and its behaviour through enlargement or reduction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory Log P2 P3 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I J : Type}
variable (S : Sense R p I) (T : Sense R p J)

abbrev pingUnit : R.Wmod (p.val ^ S.n) ≅ S.apply.obj (vunit _) :=
  S.readUnitIso.symm ≪≫ (S.applyReps.app _).symm

def ping {X : Obj S.P} (v : Vec X) : R.Wmod (p.val ^ S.n) ⟶ S.apply.obj X :=
  S.pingUnit.hom ≫ S.apply.map v.hom

@[reassoc]
lemma ping_ap {X Y} (f : X ⟶ Y) (v : Vec X) :
    S.ping v ≫ S.apply.map f = S.ping (v.ap f) := by
  simp [ping]

section
variable {A A' : Type*} [Ring A] [Ring A']
variable {K : Subring A} {K' : Subring A'}

/-- Canonical column. -/
def peg (X : RawOver K) (i : X.raw.shape) : Vec X :=
  (Raw.col (𝟙 ((RawOver.restrict K).obj X)) i).push (RawOver.unrestrict K)

lemma peg_baseChange (X : RawOver K) (i) (f : A →+* A') (h : ∀ x ∈ K, f x ∈ K') :
    (peg X i).push (RawOver.baseChange f h) = peg ((RawOver.baseChange f h).obj X) i := rfl

end

abbrev pegRead (X : S.P) (i : X.raw.shape) :
    R.Wmod (p.val ^ S.n) ⟶ S.read.obj X :=
  (Raw.evaluateFrame X.raw).incl i

lemma read_peg (X : S.P) (i) :
    S.readUnitIso.inv ≫ S.read.map (peg X i).hom = S.pegRead X i := by
  refine (Raw.evaluateFrame X.raw).proj_ext (fun j => ?_)
  erw [Category.assoc,pegRead,Raw.Frame.incl_proj]
  exact (Raw.evaluateFrame (vunit S.P).raw).incl_map_proj
    (Raw.evaluateFrame X.raw) (peg X i).hom.raw () j

@[reassoc]
lemma ping_peg (X : S.P) (i) :
    S.ping ((peg X i).push (reps _)) =
      S.pegRead X i ≫ (S.applyReps.app X).inv := by
  rw [← S.read_peg, Category.assoc,ping,pingUnit,Iso.trans_hom,Category.assoc]
  change S.readUnitIso.inv ≫ _ = S.readUnitIso.inv ≫ S.read.map _ ≫ S.applyReps.inv.app X
  rw [S.applyReps.inv.naturality]
  rfl

abbrev Wstem := R.Wmod (p.val ^ S.n)

/-- Compatibility with pings. -/
def Channels {F : Obj S.P ⥤ Obj T.P} [Vec.Push F]
    (k : S.apply ⟶ F ⋙ T.apply) (w : S.Wstem ⟶ T.Wstem) : Prop :=
  ∀ X (v : Vec X), S.ping v ≫ k.app X = w ≫ T.ping (v.push F)

lemma channels_of_read
    (F : S.P ⥤ T.P) [F.Additive] [Vec.Push F]
    (k : S.apply ⟶ Obj.change F ⋙ T.apply)
    (w : S.Wstem ⟶ T.Wstem)
    (h : ∀ (X : S.P) (i), S.ping ((peg X i).push (reps _)) ≫ k.app ((reps _).obj X) =
      w ≫ T.ping (((peg X i).push F).push (reps _))) :
    S.Channels T k w := by
  let one := (peg (vunit S.P) ()).push (reps _)
  have p : peg (vunit S.P) () = Vec.one := rfl
  have e : one.hom = 𝟙 _ := by
    change (reps _).map (peg (vunit S.P) ()).hom = _
    rw [p,Vec.hom_one,(reps _).map_id]
    rfl
  intro X v
  have ve : one.ap v.hom = v := Vec.ext (by rw [Vec.hom_ap,e,Category.id_comp])
  rw [← ve, ← S.ping_ap, Category.assoc, k.naturality, ← Category.assoc]
  erw [h (vunit S.P) (),
    ← Vec.push_ap, ← T.ping_ap, Category.assoc, ← Obj.vec_change_reps]
  rfl

section
open Limits RawOver
variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  [IsIdempotentComplete C] {X : C} {A D : Subring (End X)}

/-- Peg-compatible reading change (packaged as a structure to also
help with replay-time definitional equalities). -/
structure Pegged {Y : C} {D : Subring (End Y)}
    (F : RawOver A ⥤ RawOver D) [Vec.Push F]
    (e : evaluate A ≅ F ⋙ evaluate D)
    (w : X ⟶ Y) : Prop where
  sq (Z : RawOver A) (i : Z.raw.shape) : ∃ j,
    (peg Z i).push F = peg (F.obj Z) j ∧
    (evaluateFrame Z).incl i ≫ e.hom.app Z =
      w ≫ (evaluateFrame (F.obj Z)).incl j

def enlargeRead (h : A ≤ D) : evaluate A ≅ RawOver.enlarge h ⋙ evaluate D :=
  Iso.refl _

lemma pegged_enlarge (h : A ≤ D) :
    Pegged (RawOver.enlarge h) (enlargeRead h) (𝟙 X) where
  sq Z i := ⟨i,rfl,(Category.comp_id ((evaluateFrame Z).incl i)).trans (Category.id_comp _).symm⟩

end

section
variable (F : S.P ⥤ T.P) [F.Additive]
    (e : S.read ≅ F ⋙ T.read)

/-- Transport along read compatibility. -/
def readStep : S.apply ≅ Obj.change F ⋙ T.apply :=
  (R.sat.applyIso e) ≪≫ (R.sat.applyChange F T.read).symm

@[reassoc] lemma readStep_reps (X : S.P) :
    (S.applyReps.app X).inv ≫ (S.readStep T F e).hom.app ((reps S.P).obj X) =
      e.hom.app X ≫ (T.applyReps.app (F.obj X)).inv := by
  rw [readStep, Iso.trans_hom, R.sat.applyIso_hom, NatTrans.comp_app]
  erw [Category.comp_id]
  erw [← cancel_epi (S.applyReps.app X).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (T.applyReps.app (F.obj X)).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact R.sat.applyMap_reps e.hom X

lemma channels_step [Vec.Push F] (w : S.Wstem ⟶ T.Wstem)
    (h : Pegged F e w) :
    S.Channels T (S.readStep T F e).hom w := by
  refine S.channels_of_read T _ _ _ (fun X i => ?_)
  obtain ⟨j,hp,hr⟩ := h.sq X i
  erw [S.ping_peg_assoc, hp, T.ping_peg, S.readStep_reps,
    ← Category.assoc, hr, Category.assoc]

end

section
variable {B : AxBlock (Refinement.Axis 0) J} (h : S.B.s ⊆ B.s)

/-- Enlarging doesn't change the reading. -/
def growRead : S.read ≅ S.enlarge h ⋙ (S.withB B).read :=
  enlargeRead (((R.refine p).palettePlus S.n).mono h)

/-- Transported ambient value unchanged on enlarging support. -/
def growApply :
    S.apply ≅ Obj.change (S.enlarge h) ⋙ (S.withB B).apply :=
  S.readStep (S.withB B) (S.enlarge h) (S.growRead h)

lemma channels_grow :
    S.Channels (S.withB B) (S.growApply h).hom (𝟙 _) := by
  apply S.channels_step (S.withB B) (S.enlarge h) (S.growRead h)
  exact pegged_enlarge (((R.refine p).palettePlus S.n).mono h)

end

section
variable {m : ℕ} (h : m ≤ S.n)

private abbrev dvd' := pow_dvd_pow p.val h

private theorem mem' : ∀ x ∈ S.support, R.red (S.dvd' h) x ∈ (S.withN m).support :=
  fun _ => (R.refine p).red_mem h

abbrev redStem : S.Wstem ⟶ (S.withN m).Wstem :=
  R.trans (pow_dvd_pow p.val h)

/-- Reduction transformation in the ambient category. -/
@[no_expose] def redApply :
    S.apply ⟶ Obj.change (S.redOver h) ⋙ (S.withN m).apply :=
  R.applyTrans (pow_dvd_pow p.val h) (S.mem' h)

lemma epi_redApply {X} (hx : (reps _).essImage X) : Epi ((S.redApply h).app X) :=
  (R.isReduction_applyTrans_of_rep _ (S.mem' h) hx).epi

@[reassoc]
private lemma pegRead_red (X : S.P) (i) :
    S.pegRead X i ≫ (R.readTrans _ (S.mem' h)).app X =
    S.redStem h ≫ (S.withN m).pegRead ((S.redOver h).obj X) i :=
  (Raw.evaluateFrame X.raw).incl_transport (R.redFrame _ X.raw)
    (S.redStem h) (R.compatible_redFrame (S.dvd' h) X.raw) i

lemma channels_red :
    S.Channels (S.withN m) (S.redApply h) (S.redStem h) := by
  refine S.channels_of_read (S.withN m) _ _ _ (fun X i => ?_)
  have e : (peg X i).push (S.redOver h) = peg ((S.redOver h).obj X) i := rfl
  erw [S.ping_peg_assoc,e,(S.withN m).ping_peg]
  erw [R.applyTrans_reps_inv _ (S.mem' h) X, S.pegRead_red_assoc h]
  rfl

end

/-! ## Channel on sections -/

variable [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {X : Sh I (STw p I) (Obj S.P)} {Y : Sh J (STw p J) (Obj T.P)}
variable {F : Obj S.P ⥤ Obj T.P} (κ : S.apply ⟶ F ⋙ T.apply)
variable {τ : TMap (STw p I) (STw p J)} (t : Txn F τ X Y)
variable {d d'} (e : τ d = d')

abbrev applyStep (A : Obj S.P) : S.apply.obj A ⟶ T.apply.obj (F.obj A) := κ.app A

/-- Transporting sections under sensor change. -/
def playTxn : S.apply.obj ((Γ X).obj d) ⟶ T.apply.obj ((Γ Y).obj d') :=
  S.applyStep T κ _ ≫ T.apply.map ((t.app d).hom ≫ (Γ Y).map (eqToHom e))

lemma playTxn_epi [hp : Epi (κ.app ((Γ X).obj d))] : Epi (S.playTxn T κ t e) := by
  have : Epi (S.applyStep T κ ((Γ X).obj d)) := hp
  unfold playTxn
  infer_instance

@[reassoc] lemma playTxn_ping [Vec.Push F]
    {w} (hk : S.Channels T κ w)
    (v : Vec ((Γ X).obj d)) (u : Vec ((Γ Y).obj d'))
    (h : t.pt ⟨d,v⟩ = ⟨d',u⟩) :
    S.ping v ≫ S.playTxn T κ t e = w ≫ T.ping u := by
  subst d'
  have : t.vec v = u := Pt.mk_eq_mk.mp h
  have q : S.ping v ≫ S.applyStep T κ _ = w ≫ T.ping (v.push F) := hk _ _
  rw [← this, playTxn, eqToHom_refl, (Γ Y).map_id, Category.comp_id, ← Category.assoc,
    q, Category.assoc, ping_ap]
  rfl

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
@[reassoc]
lemma applyStep_map {A B} (f : A ⟶ B) :
    S.apply.map f ≫ S.applyStep T κ B =
    S.applyStep T κ A ≫ T.apply.map (F.map f) := κ.naturality f

@[reassoc]
lemma playTxn_π {ps qs} (h : t.Descends ps qs) :
    S.apply.map ((Γmap (QSlot.π X ps)).app d) ≫ S.playTxn T κ (t.qslot h) e =
    S.playTxn T κ t e ≫ T.apply.map ((Γmap (QSlot.π Y qs)).app d') := by
  subst d'
  simp only [playTxn, eqToHom_refl, (Γ Y).map_id, (Γ (QSlot Y qs)).map_id, Category.comp_id]
  rw [applyStep_map_assoc, Category.assoc, ← T.apply.map_comp, ← T.apply.map_comp, t.natRel_π h]

end BSD.P4.Sense

/-!
# Sampling the arch slot

We formulate compatibility across a sensor transaction (including
cut image) in terms of sample points of the slot. A sample point
is obtained by taking a vector of a pane and reading through
`breeze`, then inserting along a column.
-/

namespace BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory Limits Log P2 P3 SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S T : Sense R p Unit)
variable (w v : Wrd Unit)
variable (s t : ℝ) (D : Pole) (z : Cut (STw p Unit))

attribute [local instance_reducible] TMap.ofHom

abbrev paneObj := (AP s t).obj (R.sWire S.dir)

abbrev Samples := w.ι × (S.paneObj s t).raw.shape

abbrev panePt (i : (S.paneObj s t).raw.shape) : Pt (S.slot 1 [z]) :=
  S.breeze.fp (AP s t) D z (peg (S.paneObj s t) i)

abbrev samplePt (i : S.Samples w s t) : Pt (S.slot w [z]) :=
  (S.panePt s t D z i.2).ap (S.prismC [z] w () i.1)

abbrev samplePing (i : S.Samples w s t) : S.Wstem ⟶ S.screen (S.slot w [z]) D :=
  S.ping (S.samplePt w s t D z i).val

abbrev eyePeg (X : Raw R.A) (i : X.shape) : S.Wstem ⟶ (R.eye p S.n).obj X :=
  (R.evalFrame _ X).incl i

abbrev sampleEye (i : S.Samples w s t) : S.Wstem ⟶ S.eyeL w.ι s t :=
  S.eyePeg _ i.2 ≫ S.eyeIncl _ s t i.1

@[reassoc]
lemma eyePeg_watch (X : RawOver (R.palette {S.dir})) (i) :
    S.eyePeg X.raw i ≫ (S.watchIso X).hom =
    S.ping ((peg X i).push (Obj.toReps S.breezeOver)) :=
  (S.ping_peg (S.breezeOver.obj X) i).symm

@[reassoc]
lemma panePeg_lit (i : (S.paneObj s t).raw.shape) :
    S.eyePeg (S.paneObj s t).raw i ≫ S.lit (AP s t) D z =
    S.ping (S.panePt s t D z i).val := by
  rw [lit, S.eyePeg_watch_assoc, S.ping_ap]
  rfl

lemma sampleEye_ext {X} {f g : S.eyeL w.ι s t ⟶ X}
    (h : ∀ i, S.sampleEye w s t i ≫ f = S.sampleEye w s t i ≫ g) :
    f = g := by
  apply S.eyeIncl_ext
  intro j
  apply (R.evalFrame _ _).incl_ext
  intro k
  have hh := h (j,k)
  rw [sampleEye, Category.assoc, Category.assoc] at hh
  exact hh

variable {s t D z} (h : STw.Files p (AP s t) D z)
include h

@[reassoc]
lemma samplePing_reader (i : S.Samples w s t) :
    S.samplePing w s t D z i ≫ S.reader w s t D z =
    S.sampleEye w s t i := by
  rw [sampleEye, ← S.prismC_reader w h, S.panePeg_lit_assoc]
  exact (S.ping_ap_assoc ((Γmap (S.prismC [z] w () i.1)).app _)
    (S.panePt s t D z i.2).val _).symm

lemma samplePing_ext {X} {f g : S.screen (S.slot w [z]) D ⟶ X}
    (k : ∀ i, S.samplePing w s t D z i ≫ f = S.samplePing w s t D z i ≫ g) :
    f = g := by
  have := S.isIso_reader_impl w h
  rw [← cancel_epi (inv (S.reader w s t D z))]
  apply S.sampleEye_ext
  intro i
  rw [← S.samplePing_reader w h, Category.assoc, Category.assoc,
    IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  exact k i

omit h

variable (s t D z)

/-- Plate at the sensor. -/
abbrev imprint : Subobject (S.eyeL w.ι s t) := imageSubobject (S.slide w s t D z)

variable {S T w v s t D z}

/-- Detect imprint transfer using samples. -/
lemma imprint_push
    (h : STw.Files p (AP s t) D z)
    {F : Obj S.P ⥤ Obj T.P} [Vec.Push F]
    {κ : S.apply ⟶ F ⋙ T.apply} {l : S.Wstem ⟶ T.Wstem}
    (hc : S.Channels T κ l)
    {τ : TMap (STw p Unit) (STw p Unit)}
    (A : Txn F τ (S.X w) (T.X v)) (d : A.Descends [z] [z])
    (e : τ (STw.path p D) = STw.path p D)
    (f : S.eyeL w.ι s t ⟶ T.eyeL v.ι s t)
    (epi : Epi (κ.app ((Γ (S.X w)).obj (STw.path p D))))
    (k : ∀ i, ∃ j, S.sampleEye w s t i ≫ f = l ≫ T.sampleEye v s t j ∧
          (A.qslot d).pt (S.samplePt w s t D z i) = T.samplePt v s t D z j) :
    (S.imprint w s t D z).push f = T.imprint v s t D z := by
  have slot : S.reader w s t D z ≫ f =
      S.playTxn T κ (A.qslot d) e ≫ T.reader v s t D z := by
    apply S.samplePing_ext w h
    intro i
    obtain ⟨j,fact,pt⟩ := k i
    have m : S.samplePing w s t D z i ≫ S.playTxn T κ (A.qslot d) e =
        l ≫ T.samplePing v s t D z j :=
      S.playTxn_ping T κ (A.qslot d) e hc _ _ pt
    rw [← Category.assoc, S.samplePing_reader w h, fact, ← Category.assoc _ (S.playTxn ..), m,
      Category.assoc,T.samplePing_reader v h]
  have img : S.slide w s t D z ≫ f = S.playTxn T κ A e ≫ T.slide v s t D z := by
    rw [slide,Category.assoc,slot,slide]
    exact S.playTxn_π_assoc T κ A e d _
  have := S.playTxn_epi T κ A e
  rw [imprint, ← Subobject.image_comp, img, Subobject.image_comp_epi]

section Reduction
variable (S w s t)

abbrev eyeRed {m} (k : m ≤ S.n) : R.eye p S.n ⟶ R.eye p m :=
  R.eval.map (CoeffMod.cast (pow_dvd_pow p.val k))

lemma sampleEye_red {m} (k : m ≤ S.n) (i) :
    S.sampleEye w s t i ≫ (S.eyeRed k).app _ =
    S.redStem k ≫ (S.withN m).sampleEye w s t i := by
  rw [sampleEye, Category.assoc, eyeIncl, (S.eyeRed k).naturality]
  erw [eyePeg, R.eval_incl_map_assoc]
  rfl

end Reduction

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
