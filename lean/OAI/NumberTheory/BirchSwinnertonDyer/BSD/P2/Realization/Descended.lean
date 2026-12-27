module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Descended arrows

Criterion that a rectW arrow is recorded by one profinite program
on the pre-saturation rectangles.
-/

namespace BSD.P2.Realization
open Probe Stone P3 P3.CoeffMod Log

variable (R : Realization)
variable {D E F : R.Rect}

abbrev readMod (f : R.rectW.obj D ⟶ R.rectW.obj E) (m : ℕ) :=
  (R.readLabel f).app (cyc m)

/-- Output in ambient classes. -/
def readOut (f : R.rectW.obj D ⟶ R.rectW.obj E) (m : ℕ) :
    (R.label D).obj (cyc m) ⟶ R.q.up.W (ZMod m) :=
  R.readMod f m ≫ R.embed E (cyc m)

@[reassoc]
lemma readOut_cast (f : R.rectW.obj D ⟶ R.rectW.obj E) {m n : ℕ} (h : m ∣ n) :
    R.readOut f n ≫ R.q.up.push (CoeffMod.cast h).hom.toAddMonoidHom =
      (R.label D).map (CoeffMod.cast h) ≫ R.readOut f m := by
  rw [readOut, Category.assoc, ← label_embed, ← Category.assoc,
    readMod, ← (R.readLabel f).naturality, Category.assoc]
  rfl

variable {f f' : R.rectW.obj D ⟶ R.rectW.obj E}

lemma readMod_joint (h : ∀ (m : ℕ) [NeZero m], R.readMod f m = R.readMod f' m) :
    f = f' := by
  apply Proj.Hom.ext_matrix
  ext j i
  apply R.reduce_joint (fun m => m+1) (fun k => ⟨k, Nat.lt_succ_self k⟩)
  intro n
  let σ := R.labelAction (cyc (n+1))
  apply End.coeHom_injective
  exact ((σ.read_eq_iff f _).mp (h (n+1)) j i).trans (σ.read_entry f' i j)

lemma readOut_joint (h : ∀ (m : ℕ) [NeZero m], R.readOut f m = R.readOut f' m) :
    f = f' := R.readMod_joint (fun m _ => (cancel_mono (R.embed E (cyc m))).mp (h m))

open Privacy Preadditive

/-- Panel typing of readMod. -/
abbrev readPanel (f : R.rectW.obj D ⟶ R.rectW.obj E) (m : ℕ) :
    (R.rect D).up.panel R.q.up m ⟶ (R.rect E).up.panel R.q.up m :=
  R.readMod f m

@[reassoc]
lemma readPanel_cast (f : R.rectW.obj D ⟶ R.rectW.obj E) {m n : ℕ} (h : m ∣ n) :
    (R.rect D).up.pCast R.q.up h ≫ R.readPanel f m =
      R.readPanel f n ≫ (R.rect E).up.pCast R.q.up h :=
  (R.readLabel f).naturality (CoeffMod.cast h)

abbrev rectProgram (D E : R.Rect) :=
  Program R.q (R.rect D) (R.rect E)

def Descended (f : R.rectW.obj D ⟶ R.rectW.obj E) : Prop :=
  ∀ (m : ℕ) [NeZero m], ∃ g, Scans g (R.readPanel f m)

def Transcribes (f : R.rectW.obj D ⟶ R.rectW.obj E) (p : R.rectProgram D E) : Prop :=
  ∀ (m : ℕ) [NeZero m], Scans (p.op m) (R.readPanel f m)

variable {R}

lemma Descended.program (h : R.Descended f) : ∃ p, R.Transcribes f p := by
  choose g k using h
  refine ⟨⟨g,?_⟩, fun m _ => k m⟩
  intro m n _ _ d
  apply R.P.diagStar.map_injective
  rw [Functor.map_comp,Functor.map_comp,← cancel_epi ((R.rect D).pStar R.q n).hom,
    ← Category.assoc,k,Category.assoc,pStar_cast,pStar_cast_assoc,k,readPanel_cast_assoc]

lemma Transcribes.descended {p} (h : R.Transcribes f p) : R.Descended f :=
  fun m _ => ⟨_,h m⟩

lemma Transcribes.unique {p} (h : R.Transcribes f p) (k : R.Transcribes f' p) : f = f' :=
  R.readMod_joint fun m _ => (h m).unique (k m)

variable (R)

section
variable (m : ℕ)
variable (f f')

lemma readPanel_comp (g : R.rectW.obj E ⟶ R.rectW.obj F) :
    R.readPanel (f ≫ g) m = R.readPanel f m ≫ R.readPanel g m :=
  Box.Rep.Action.read_comp ..

lemma readPanel_id :
    R.readPanel (𝟙 (R.rectW.obj D)) m = 𝟙 _ :=
  Box.Rep.Action.read_id ..

lemma readPanel_zero :
    R.readPanel (0 : R.rectW.obj D ⟶ R.rectW.obj E) m = 0 :=
  Box.Rep.Action.read_zero ..

lemma readPanel_add : R.readPanel (f+f') m = R.readPanel f m + R.readPanel f' m :=
  Box.Rep.Action.read_add ..

lemma readPanel_inc (h : D ≤ E) :
    R.readPanel (Box.inc R.rectW h) m ≫ (R.rect E).up.pInc R.q.up m =
      (R.rect D).up.pInc R.q.up m := by
  erw [readPanel,readMod,readLabel_app,(R.labelAction _).read_inc h]
  exact R.labelDiagram_embed (cyc m) h.hom

end

lemma descended_inc (h : D ≤ E) : R.Descended (Box.inc R.rectW h) := by
  intro m _
  let i : (R.rect D).panel R.q m ⟶ (R.rect E).panel R.q m :=
    Subobject.ofLE _ _ (group_mono (R.rect_mono h))
  have e : i ≫ (R.rect E).pInc R.q m = (R.rect D).pInc R.q m :=
    Subobject.ofLE_arrow ..
  refine ⟨i,?_⟩
  rw [Scans,← cancel_mono (R.P.diagStar.map ((R.rect E).pInc R.q m)),Category.assoc,
    ← Functor.map_comp,e,pStar_inc,Category.assoc,pStar_inc,← Category.assoc,readPanel_inc]

lemma descended_id : R.Descended (𝟙 (R.rectW.obj D)) := by
  simpa using R.descended_inc (le_refl D)

lemma descended_zero : R.Descended (0 : R.rectW.obj D ⟶ R.rectW.obj E) :=
  fun m _ => ⟨0,by simp [Scans, readPanel_zero]⟩

variable {R}

lemma Descended.comp {g : R.rectW.obj E ⟶ R.rectW.obj F}
    (h : R.Descended f) (k : R.Descended g) : R.Descended (f ≫ g) := by
  intro m _
  obtain ⟨a,u⟩ := h m
  obtain ⟨b,v⟩ := k m
  refine ⟨a ≫ b,?_⟩
  rw [Scans,Functor.map_comp,← Category.assoc,u,Category.assoc,v,readPanel_comp,Category.assoc]

lemma Descended.add (h : R.Descended f) (k : R.Descended f') : R.Descended (f+f') := by
  intro m _
  obtain ⟨a,u⟩ := h m
  obtain ⟨b,v⟩ := k m
  exact ⟨a+b, by rw [Scans,Functor.map_add,comp_add,u,v,readPanel_add,add_comp]⟩

lemma Descended.neg (h : R.Descended f) : R.Descended (-f) := by
  intro m _
  obtain ⟨a,u⟩ := h m
  have e := R.readPanel_add (-f) f m
  rw [neg_add_cancel,readPanel_zero] at e
  exact ⟨-a, by rw [Scans,Functor.map_neg,comp_neg,u,eq_neg_of_add_eq_zero_left e.symm,neg_comp]⟩

lemma Descended.sub (h : R.Descended f) (k : R.Descended f') : R.Descended (f-f') :=
  by rw [sub_eq_add_neg]; exact h.add k.neg

open P2.Rect

private lemma reflect_duo {C C' : Type*} [Category* C] [Category* C']
    [Preadditive C] [Preadditive C']
    (F : C ⥤ C') [F.Additive] [F.ReflectsIsomorphisms] {X Y Z : C} [HasBinaryBiproduct X Y]
    {a : X ⟶ Z} {b : Y ⟶ Z} (h : Duo (F.map a) (F.map b)) : Duo a b := by
  have k := (duo_biprod X Y).map F
  have : IsIso (F.map (biprod.desc a b)) := by
    refine ⟨h.desc (F.map biprod.inl) (F.map biprod.inr), k.desc_ext ?_ ?_, h.desc_ext ?_ ?_⟩
    · rw [← Functor.map_comp_assoc,biprod.inl_desc]; simp
    · rw [← Functor.map_comp_assoc,biprod.inr_desc]; simp
    · simp; rw [← Functor.map_comp,biprod.inl_desc]
    · simp; rw [← Functor.map_comp,biprod.inr_desc]
  exact duo_iff.mpr (isIso_of_reflects_iso _ F)

variable {a : R.rectW.obj D ⟶ R.rectW.obj F} {b : R.rectW.obj E ⟶ R.rectW.obj F}

lemma readPanel_duo (h : Duo a b) (m : ℕ) : Duo (R.readPanel a m) (R.readPanel b m) := by
  obtain ⟨p,q,u,v,w,x,y⟩ := h
  exact ⟨R.readPanel p m,R.readPanel q m,by rw [← readPanel_comp,u,readPanel_id],
    by rw [← readPanel_comp,v,readPanel_zero],by rw [← readPanel_comp,w,readPanel_zero],
    by rw [← readPanel_comp,x,readPanel_id],
    by rw [← readPanel_comp,← readPanel_comp,← readPanel_add,y,readPanel_id]⟩

lemma descended_of_duo {G : R.Rect} {f : R.rectW.obj F ⟶ R.rectW.obj G}
    (h : Duo a b) (u : R.Descended a) (v : R.Descended b)
    (x : R.Descended (a ≫ f)) (y : R.Descended (b ≫ f)) :
    R.Descended f := by
  intro m _
  obtain ⟨A,s⟩ := u m
  obtain ⟨B,t⟩ := v m
  obtain ⟨X,p⟩ := x m
  obtain ⟨Y,q⟩ := y m
  have d := readPanel_duo h m
  have L : Duo A B := by
    apply reflect_duo R.P.diagStar
    exact d.of_iso ((R.rect D).pStar R.q m).inv ((R.rect E).pStar R.q m).inv
      ((R.rect F).pStar R.q m).inv (by rw [Iso.eq_inv_comp,← Category.assoc,s]; simp)
      (by rw [Iso.eq_inv_comp,← Category.assoc,t]; simp)
  refine ⟨L.desc X Y,d.desc_ext ?_ ?_⟩
  · rw [← Category.assoc,← s,Category.assoc,← Functor.map_comp]
    simp; rw [p,readPanel_comp,Category.assoc]
  · rw [← Category.assoc,← t,Category.assoc,← Functor.map_comp]
    simp; rw [q,readPanel_comp,Category.assoc]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
