module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SplitDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Ribbon.RibbonPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.FactLift

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.Stone.Privacy
open P3.Zoom RAb Subobject

variable {P : Probe.{0}} {B : P.Stone} {q S T : B.Privacy}
variable {m : ℕ} [NeZero m]

def AmbientScan (x : S.panel q m ⟶ q.W (ZMod m))
    (y : S.up.panel q.up m ⟶ q.up.W (ZMod m)) : Prop :=
  (S.pStar q m).hom ≫ P.diagStar.map x = y ≫ q.intoDiag m

lemma Scans.out {x : S.panel q m ⟶ T.panel q m}
    {y : S.up.panel q.up m ⟶ T.up.panel q.up m} (h : Scans x y) :
    AmbientScan (x ≫ T.pInc q m) (y ≫ T.up.pInc q.up m) := by
  rw [AmbientScan,Functor.map_comp,← Category.assoc,h,Category.assoc,pStar_inc,Category.assoc]

def Matches (A : Subobject (q.W (ZMod m))) (B : Subobject (q.up.W (ZMod m))) : Prop :=
  B.part.image (q.intoDiag m) = transfer fun _ => A.part

lemma matches_group :
    Matches (T.group q (ZMod m)) (T.up.group q.up (ZMod m)) :=
  group_image_intoStar ..

variable {A A' : Subobject (q.W (ZMod m))} {C C' : Subobject (q.up.W (ZMod m))}

omit [NeZero m] in
lemma Matches.le_iff (h : Matches A C) (k : Matches A' C') : A ≤ A' ↔ C ≤ C' := by
  rw [← part_le_iff,← le_diagStar,← h, ← k,Part.image_le_image_iff,part_le_iff]

omit [NeZero m] in
lemma Matches.sup (h : Matches A C) (k : Matches A' C') :
    Matches (A ⊔ A') (C ⊔ C') := by
  rw [Matches,part_sup,Part.image_add,h,k,part_sup]
  exact (Part.star_add ..).symm

variable {x x' : S.panel q m ⟶ q.W (ZMod m)} {y y' : S.up.panel q.up m ⟶ q.up.W (ZMod m)}

lemma AmbientScan.range (h : AmbientScan x y) :
    Matches (imageSubobject x) (imageSubobject y) := by
  rw [Matches,part_image,← Part.image_comp,← h,Part.image_comp,Part.image_top,
    transfer,part_image,Part.star_image,Part.star_top]
  rfl

lemma AmbientScan.sub (h : AmbientScan x y) (h' : AmbientScan x' y') :
    AmbientScan (x-x') (y-y') := by
  rw [AmbientScan,Functor.map_sub,Preadditive.comp_sub,h,h',Preadditive.sub_comp]

lemma le_of_up (h : S.up ≤ T.up) : S ≤ T := by
  rw [← group_le_group (M := ZMod 2) le_rfl, matches_group.le_iff matches_group]
  exact group_mono h

lemma eq_of_up (h : S.up = T.up) : S = T := le_antisymm (le_of_up h.le) (le_of_up h.ge)

end BSD.Probe.Stone.Privacy

namespace BSD.P2.Realization
open Probe Stone Privacy Box

variable (R : Realization) {D E : R.Rect} {U T : R.B.Privacy}

def TraceOf (f : R.rectW.obj D ⟶ R.rectW.obj E) (r : Ribbon R.q (R.rect D)) : Prop :=
  ∀ (m : ℕ) [NeZero m], AmbientScan (r.out m) (R.readOut f m)

lemma traceOf_inc (l : D ≤ E) : R.TraceOf (inc R.rectW l) (Ribbon.start ..) := by
  intro m _
  rw [readOut_inc]
  exact pStar_inc ..

variable {R} {g f : R.rectW.obj D ⟶ R.rectW.obj E}
  {r : Ribbon R.q (R.rect D)}

lemma traceOf_program (h : r.Ends (R.rect E)) (k : R.Transcribes f h.program) :
    R.TraceOf f r := by
  intro m _
  rw [← h.program_inc]
  exact (k m).out

lemma SplitWitness.separated (w : R.SplitWitness D E g U T) : U ⊓ T = R.q :=
  eq_of_up (by rw [up_inf,w.apart])

lemma SplitWitness.resolves (w : R.SplitWitness D E g U T) (h : R.TraceOf g r) :
    r.Resolves U T :=
  ⟨w.separated, fun m _ =>
    ((h m).range.le_iff (matches_group.sup matches_group)).mpr (w.range m)⟩

lemma trace_dispatch (d : r.Resolves U T) (hg : R.TraceOf g r) (hf : R.TraceOf f d.left) :
    R.Dispatch D E g f U T :=
  ⟨fun m _ => ((hf m).range.le_iff matches_group).mp (d.first m),
   fun m _ => (((hg m).sub (hf m)).range.le_iff matches_group).mp (d.second m)⟩

lemma trace_compile {n : ℕ} {c : ℝ} (h : r.Price n c) (k : r.Ends (R.rect E)) :
    ∃ f : R.rectW.obj D ⟶ R.rectW.obj E, R.TraceOf f r ∧ R.Descended f := by
  obtain ⟨f,x,_⟩ := R.compile (h.program k (R.q_le_rect E))
  exact ⟨f,traceOf_program _ x,x.descended⟩

lemma SplitWitness.exists_dispatch {l : D ≤ E}
    (w : R.SplitWitness D E (inc R.rectW l) U T) :
    ∃ f, R.Dispatch D E (inc R.rectW l) f U T ∧ R.Descended f := by
  obtain ⟨_,vu⟩ := (R.rect_width E).exists_of_le w.left
  have d := w.resolves (R.traceOf_inc l)
  obtain ⟨f,x,y⟩ := trace_compile ((Ribbon.price_start ..).split d (.inl vu))
    (d.first.mono w.left)
  exact ⟨_,trace_dispatch d (R.traceOf_inc l) x,y⟩


/-! Additional trace utilities -/

lemma TraceOf.unique (h : R.TraceOf f r) (k : R.TraceOf g r) : f = g :=
  R.readOut_joint fun m _ => (cancel_mono (R.q.intoDiag m)).mp ((h m).symm.trans (k m))

lemma traceOf_inc_iff {F} (l : E ≤ F) :
    R.TraceOf (f ≫ inc R.rectW l) r ↔ R.TraceOf f r := by
  have h (m) : R.readOut (f ≫ inc R.rectW l) m = R.readOut f m := by
    change R.readPanel _ m ≫ (R.rect F).up.pInc R.q.up m = _
    rw [readPanel_comp,Category.assoc,readPanel_inc]; rfl
  simp [TraceOf,h]

lemma TraceOf.add {s} (hf : R.TraceOf f r) (hg : R.TraceOf g s) :
    R.TraceOf (f+g) (r.add s) := by
  intro m _
  have e : R.readOut (f+g) m = R.readOut f m + R.readOut g m := by
    change R.readPanel _ m ≫ (R.rect E).up.pInc R.q.up m = _
    rw [readPanel_add,Preadditive.add_comp]; rfl
  dsimp only [Ribbon.add]
  rw [AmbientScan, Functor.map_add, Preadditive.comp_add,hf m,hg m,e,Preadditive.add_comp]

lemma TraceOf.neg (hf : R.TraceOf f r) : R.TraceOf (-f) r.neg := by
  intro m _
  have a := R.readPanel_add (-f) f m
  rw [neg_add_cancel,readPanel_zero] at a
  have e : R.readOut (-f) m = -R.readOut f m := by
    change R.readPanel _ m ≫ (R.rect E).up.pInc R.q.up m = _
    rw [eq_neg_of_add_eq_zero_left a.symm,Preadditive.neg_comp]; rfl
  dsimp only [Ribbon.neg]
  rw [AmbientScan,Functor.map_neg,Preadditive.comp_neg,hf m,e,Preadditive.neg_comp]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
