module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Evaluate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Evaluation on module coefficients

Evaluation of raw matrices on the reference label groups;
comparison on boxes.
-/

namespace BSD.P2.Realization

open P3 Log Box

variable (R : Realization)
variable {D E F : R.Rect} {X Y : Raw R.A} {M N : ModuleCat ℤ}

@[instance_reducible]
def evalFrame (M : ModuleCat ℤ) (X : Raw R.A) : Raw.Frame (R.act M) X where
  __ := Raw.evaluateFrame ((Raw.baseChange (R.act M)).obj X)

/-- Evaluation using module coefficients. -/
@[instance_reducible]
def eval : ModuleCat.{0} ℤ ⥤ Raw R.A ⥤ R.sat.RAb where
  obj M := { obj := fun X => (Raw.evaluate _).obj ((Raw.baseChange (R.act M)).obj X)
             map := fun f => (Raw.evaluate _).map ((Raw.baseChange (R.act M)).map f)
             map_id := (Raw.Frame.functor (R.evalFrame M)).map_id
             map_comp := (Raw.Frame.functor (R.evalFrame M)).map_comp }
  map {M N} f :=
    { app := fun X => (R.evalFrame M X).transport (R.evalFrame N X) (R.coeff.map f)
      naturality := fun _ _ g => (Raw.Frame.natTrans (R.evalFrame M) (R.evalFrame N)
        (R.coeff.map f) (fun _ => (R.act_naturality _ f).symm)).naturality g }
  map_id M := NatTrans.ext (funext fun X => by
    change (R.evalFrame M X).transport (R.evalFrame M X) (R.coeff.map (𝟙 M)) = _
    rw [R.coeff.map_id,Raw.Frame.transport_id]; rfl)
  map_comp {M N T} f g := NatTrans.ext (funext fun X => by
    change (R.evalFrame M X).transport (R.evalFrame T X) (R.coeff.map (f ≫ g)) = _
    rw [R.coeff.map_comp,Raw.Frame.transport_comp _ (R.evalFrame N X)
      _ _ _ (fun _ _ => (R.act_naturality _ _).symm)]
    rfl)

lemma eval_cyc (m : ℕ) :
    R.eval.obj (CoeffMod.cyc m) = Raw.baseChange (R.reduce m) ⋙ Raw.evaluate _ := rfl

lemma eval_functor (M : ModuleCat ℤ) :
    R.eval.obj M = Raw.Frame.functor (R.evalFrame M) := rfl

lemma eval_obj (M : ModuleCat ℤ) :
    R.eval.obj M = Raw.baseChange (R.act M) ⋙ Raw.evaluate _ := rfl

instance (M : ModuleCat ℤ) : (R.eval.obj M).Additive := by rw [eval_obj]; infer_instance

abbrev Wire (D : R.Rect) := R.eval.flip.obj (R.rectW.obj D)

lemma eval_map_app (f : M ⟶ N) (X) :
    (R.eval.map f).app X =
      (R.evalFrame M X).transport (R.evalFrame N X) (R.coeff.map f) := rfl

@[reassoc]
lemma eval_incl_map (f : M ⟶ N) (i : X.shape) :
    (R.evalFrame M X).incl i ≫ (R.eval.map f).app X =
      R.coeff.map f ≫ (R.evalFrame N X).incl i :=
  Raw.Frame.incl_transport _ _ _ (fun _ _ => (R.act_naturality _ _).symm) _

@[reassoc]
lemma eval_map_proj (f : M ⟶ N) (i : X.shape) :
    (R.eval.map f).app X ≫ (R.evalFrame N X).proj i =
      (R.evalFrame M X).proj i ≫ R.coeff.map f :=
  Raw.Frame.transport_proj _ _ _ (fun _ _ => (R.act_naturality _ _).symm) _

instance : R.eval.Additive where
  map_add {M N} f g := NatTrans.ext (funext fun X =>
    (R.evalFrame M X).incl_ext fun i => by
      change _ = _ ≫ ((R.eval.map f).app X + (R.eval.map g).app X)
      rw [R.eval_incl_map,Preadditive.comp_add,R.eval_incl_map,
        R.eval_incl_map,R.coeff.map_add,Preadditive.add_comp])

instance (X : Raw R.A) : (R.eval.flip.obj X).Additive where
  map_add {_ _} f g := NatTrans.congr_app (R.eval.map_add (f := f) (g := g)) X

instance : R.eval.flip.Additive where
  map_add := NatTrans.ext (funext fun M => (R.eval.obj M).map_add)

def evalUnit (M : ModuleCat ℤ) :
    (R.eval.obj M).obj (Raw.unit R.A) ≅ R.coeff.obj M :=
  (R.evalFrame M _).unitIso

@[reassoc]
lemma evalUnit_natural (f : M ⟶ N) :
    (R.eval.map f).app (Raw.unit R.A) ≫ (R.evalUnit N).hom =
      (R.evalUnit M).hom ≫ R.coeff.map f :=
  R.eval_map_proj (X := Raw.unit _) f ()

@[reassoc]
lemma evalUnit_scalar (M : ModuleCat ℤ) (a : R.A) :
    (R.eval.obj M).map (Raw.scalar R.A a) ≫ (R.evalUnit M).hom =
      (R.evalUnit M).hom ≫ (R.act M a).coeHom :=
  (R.evalFrame M _).unitIso_scalar _

def evalUnitIso : R.eval.flip.obj (Raw.unit R.A) ≅ R.coeff :=
  NatIso.ofComponents R.evalUnit R.evalUnit_natural

def evalIncl (X : Raw R.A) (i : X.shape) : R.coeff ⟶ R.eval.flip.obj X where
  app M := (R.evalFrame M X).incl i
  naturality _ _ f := (R.eval_incl_map f i).symm

def evalProj (X : Raw R.A) (i : X.shape) : R.eval.flip.obj X ⟶ R.coeff where
  app M := (R.evalFrame M X).proj i
  naturality _ _ f := R.eval_map_proj f i

lemma eval_total (X : Raw R.A) :
    ∑ i, R.evalProj X i ≫ R.evalIncl X i = 𝟙 _ :=
  NatTrans.ext (funext fun M => by
    simp
    exact (R.evalFrame M X).total)

/-- Variable-coefficient frame. -/
@[instance_reducible]
def evalCoeffFrame (X : Raw R.A) : Raw.Frame R.actCoeff X where
  obj := R.eval.flip.obj X
  incl := R.evalIncl X
  proj := R.evalProj X
  incl_proj _ _ := NatTrans.ext (funext fun M => (R.evalFrame M X).incl_proj _ _)
  total := R.eval_total X

@[reassoc]
lemma evalIncl_map_evalProj (f : X ⟶ Y) (i j) :
    R.evalIncl X i ≫ R.eval.flip.map f ≫ R.evalProj Y j =
      (R.actCoeff (f.matrix j i)).coeHom :=
  NatTrans.ext (funext fun M =>
    (R.evalFrame M X).incl_map_proj (R.evalFrame M Y) f i j)

lemma evalCoeffFrame_map (f : X ⟶ Y) :
    (R.evalCoeffFrame X).map (R.evalCoeffFrame Y) f = R.eval.flip.map f :=
  (R.evalCoeffFrame X).entry_ext (R.evalCoeffFrame Y) fun _ _ =>
    (Raw.Frame.incl_map_proj ..).trans (R.evalIncl_map_evalProj ..).symm

/-! ## Comparison with rectangular labels -/

@[instance_reducible]
def labelAction (M : ModuleCat ℤ) : R.rep.Action (R.labelDiagram M) where
  act := R.act M
  loop := R.act_loop M

/-- Rectangle comparison. -/
def evalRect (M : ModuleCat ℤ) (D : R.Rect) :
    (R.eval.obj M).obj (R.rectW.obj D) ≅ (R.label D).obj M :=
  (R.labelAction M).compare (R.evalFrame M) D

@[reassoc]
lemma incl_evalRect (M : ModuleCat ℤ) (i : D.Index) :
    (R.evalFrame M (R.rectW.obj D)).incl i ≫ (R.evalRect M D).hom =
      d (R.labelDiagram M) D i :=
  (R.labelAction M).incl_compare (R.evalFrame M) D i

@[reassoc]
lemma evalRect_c (M : ModuleCat ℤ) (i : D.Index) :
    (R.evalRect M D).hom ≫ c (R.labelDiagram M) D i =
      (R.evalFrame M (R.rectW.obj D)).proj i :=
  (R.labelAction M).compare_c (R.evalFrame M) D i

@[reassoc]
lemma evalRect_read (M : ModuleCat ℤ) (f : R.rectW.obj D ⟶ R.rectW.obj E) :
    (R.eval.obj M).map f ≫ (R.evalRect M E).hom =
      (R.evalRect M D).hom ≫ (R.labelAction M).read f :=
  ((R.labelAction M).compare_read (R.evalFrame M) f).symm

@[reassoc]
lemma evalRect_inc (M : ModuleCat ℤ) (h : D ≤ E) :
    (R.eval.obj M).map (inc R.rectW h) ≫ (R.evalRect M E).hom =
      (R.evalRect M D).hom ≫ inc (R.labelDiagram M) h := by
  rw [R.evalRect_read, Rep.Action.read_inc]

@[reassoc]
lemma evalRect_eval (M : ModuleCat ℤ) {u : Route ℝ Pole} (h : u.Valid D E) :
    (R.eval.obj M).map (h.eval R.rectW) ≫ (R.evalRect M E).hom =
      (R.evalRect M D).hom ≫ h.eval (R.labelDiagram M) := by
  rw [R.evalRect_read, Rep.Action.read_eval]

@[reassoc]
lemma evalRect_unit (M : ModuleCat ℤ) :
    (R.eval.obj M).map R.rep.unit.hom ≫ (R.evalRect M base).hom =
      (R.evalUnit M).hom :=
  (R.labelAction M).compare_unit (R.evalFrame M)

@[reassoc]
lemma evalRect_natural (f : M ⟶ N) (D : R.Rect) :
    (R.eval.map f).app (R.rectW.obj D) ≫ (R.evalRect N D).hom =
      (R.evalRect M D).hom ≫ (R.label D).map f :=
  ((R.labelAction M).compare_natural (R.evalFrame M) (R.labelAction N) (R.evalFrame N)
    (R.labelNat f) (fun _ => (R.act_naturality _ f).symm) D).symm

def wireIso (D : R.Rect) : R.Wire D ≅ R.label D :=
  NatIso.ofComponents (fun M => R.evalRect M D) (fun f => R.evalRect_natural f D)

def evalRectIso (M : ModuleCat ℤ) :
    (R.rectW ⋙ R.eval.obj M) ≅ R.labelDiagram M :=
  NatIso.ofComponents (R.evalRect M) (fun f => R.evalRect_inc M f.le)

def wireDiagramIso :
    (R.rectW ⋙ R.eval.flip) ≅ R.labelFunctor :=
  NatIso.ofComponents R.wireIso (fun f =>
    NatTrans.ext (funext fun M => R.evalRect_inc M f.le))

/-- Interpretation of raw box arrows on the entire coefficient functor. -/
def readLabel (f : R.rectW.obj D ⟶ R.rectW.obj E) :
    R.label D ⟶ R.label E where
  app M := (R.labelAction M).read f
  naturality M N g := ((R.labelAction M).read_natural (R.labelAction N)
    (R.labelNat g) f (fun _ _ => (R.act_naturality _ g).symm)).symm

lemma readLabel_app (f : R.rectW.obj D ⟶ R.rectW.obj E) (M : ModuleCat ℤ) :
    (R.readLabel f).app M = (R.labelAction M).read f := rfl

@[reassoc]
lemma wireIso_readLabel (f : R.rectW.obj D ⟶ R.rectW.obj E) :
    R.eval.flip.map f ≫ (R.wireIso E).hom = (R.wireIso D).hom ≫ R.readLabel f :=
  NatTrans.ext (funext fun M => R.evalRect_read M f)

@[simp]
lemma readLabel_eval {u : Route ℝ Pole} (h : u.Valid D E) :
    R.readLabel (h.eval R.rectW) = R.labelEval h :=
  NatTrans.ext (funext fun M => (R.labelAction M).read_eval h)

/-! ## Exactness and colimits -/

section
open Preadditive

variable {C D' : Type*} [Category C] [Category D'] [Preadditive D']
variable {G H : C ⥤ D'} {I : Type*} [Fintype I] {J : Type*} [Category J]
variable (a : I → (G ⟶ H)) (b : I → (H ⟶ G))
variable (h : ∀ c, ∑ i, (b i).app c ≫ (a i).app c = 𝟙 _)

include h

set_option backward.isDefEq.respectTransparency false
private lemma preservesLimit_of_frame (K : J ⥤ C) [PreservesLimit K G] :
    PreservesLimit K H where
  preserves {c} hc := by
    let l := isLimitOfPreserves G hc
    let p (s : Cone (K ⋙ H)) (i : I) :=
      (Cone.postcompose (Functor.whiskerLeft K (b i))).obj s
    refine ⟨⟨fun s => ∑ i, l.lift (p s i) ≫ (a i).app c.pt, fun s j => ?_, fun s m hm => ?_⟩⟩
    · change (∑ i, _) ≫ H.map _ = _
      rw [sum_comp]
      refine Eq.trans (Finset.sum_congr rfl (g := fun i => s.π.app j ≫
        (b i).app (K.obj j) ≫ (a i).app _) fun i _ => ?_) ?_
      · rw [Category.assoc, ← (a i).naturality, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (l.fac (p s i) j)
      · rw [← comp_sum, h]; exact Category.comp_id (s.π.app j)
    · have w i : m ≫ (b i).app c.pt = l.lift (p s i) :=
        l.uniq (p s i) (m ≫ (b i).app c.pt) (fun j => by
          change _ ≫ G.map _ = s.π.app j ≫ _
          rw [Category.assoc, ← (b i).naturality, ← Category.assoc, ← hm]; rfl)
      simp_rw [← w, Category.assoc, ← comp_sum, h]
      exact (Category.comp_id m).symm

private lemma preservesColimit_of_frame (K : J ⥤ C) [PreservesColimit K G] :
    PreservesColimit K H where
  preserves {c} hc := by
    let l := isColimitOfPreserves G hc
    let p (s : Cocone (K ⋙ H)) (i : I) :=
      (Cocone.precompose (Functor.whiskerLeft K (a i))).obj s
    refine ⟨⟨fun s => ∑ i, (b i).app c.pt ≫ l.desc (p s i), fun s j => ?_, fun s m hm => ?_⟩⟩
    · change H.map _ ≫ (∑ i, _) = _
      rw [comp_sum]
      refine Eq.trans (Finset.sum_congr rfl (g := fun i =>
        ((b i).app (K.obj j) ≫ (a i).app _) ≫ s.ι.app j) fun i _ => ?_) ?_
      · rw [(b i).naturality_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (l.fac (p s i) j)
      · rw [← sum_comp, h]; exact Category.id_comp (s.ι.app j)
    · have w i : (a i).app c.pt ≫ m = l.desc (p s i) :=
        l.uniq (p s i) ((a i).app c.pt ≫ m) (fun j => by
          change G.map _ ≫ _ = _ ≫ s.ι.app j
          rw [(a i).naturality_assoc, ← hm]; rfl)
      simp_rw [← w, ← Category.assoc, ← sum_comp, h]
      exact (Category.id_comp m).symm

end

instance (X : Raw R.A) : PreservesFiniteLimits (R.eval.flip.obj X) :=
  ⟨fun _ => ⟨fun {K} => preservesLimit_of_frame (R.evalIncl X) (R.evalProj X)
    (fun M => (R.evalFrame M X).total) K⟩⟩

private lemma isLeftAdjoint {C : Type*} [Category.{0} C] [Preadditive C]
    (F : ModuleCat.{0} ℤ ⥤ C) [F.Additive] [PreservesColimitsOfSize.{0,0} F] :
    F.IsLeftAdjoint := by
  let G (Y : C) := ModuleCat.of ℤ (F.obj EW.Z ⟶ Y)
  let e (T : ModuleCat ℤ) (Y : C) : (F.obj T ⟶ Y) ≃ (T ⟶ G Y) :=
    ((EW.homEquiv F).trans (@EW.homAdd T (G Y))).toEquiv
  refine (Adjunction.adjunctionOfEquivRight e (fun _ _ _ f g => ?_)).isLeftAdjoint
  ext x
  exact EW.gen_map_assoc F x f g

instance (X : Raw R.A) : (R.eval.flip.obj X).IsLeftAdjoint :=
  have : PreservesColimitsOfSize.{0,0} (R.eval.flip.obj X) :=
    ⟨⟨fun {K} => preservesColimit_of_frame (R.evalIncl X) (R.evalProj X)
      (fun M => (R.evalFrame M X).total) K⟩⟩
  isLeftAdjoint _

instance : PreservesFiniteLimits R.eval :=
  ⟨fun J => preservesLimitsOfShape_of_evaluation _ _ fun X => by
    change PreservesLimitsOfShape J (R.eval.flip.obj X)
    infer_instance⟩

universe u v in
instance : PreservesColimitsOfSize.{u,v} R.eval :=
  preservesColimits_of_evaluation _ fun X => by
    change PreservesColimitsOfSize.{u,v} (R.eval.flip.obj X)
    infer_instance

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
