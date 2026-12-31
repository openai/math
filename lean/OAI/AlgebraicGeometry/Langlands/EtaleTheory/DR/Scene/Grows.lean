module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Badge

/-! Criteria for local analysis of blowup. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene

open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K : Type} [Field K] {Y Z : Over (spec K)} {d : ℕ}
variable {S : Scene Y} {s : Stamp S.B.left} {I : QIdeal Y.left}

structure ProperCenter (S : Scene Y) (s : Stamp S.B.left) (I : QIdeal Y.left) : Prop where
  defines : I.Defines S.i.left
  ideal : s.ideal = I.pull S.π.left

lemma ProperCenter.pull {T : Scene Z} {f : Z ⟶ Y}
    (h : ProperCenter S s I) (c : Cart S T f) :
    ProperCenter T (s.pull c.b.left) (I.pull f.left) :=
  ⟨h.defines.pull c.center.flip, by
    rw [Stamp.ideal_pull,h.ideal,← QIdeal.pull_comp,← c.total.w, QIdeal.pull_comp]⟩

lemma badge_off (h : ProperCenter S s ⊤) (a : Smooth Y.hom) (i : IsIso S.π.left) :
    Badge S d s := by
  refine ⟨⟨?_,Durable.iso i⟩,fun x => False.elim ?_⟩
  · rw [h.ideal,pull_top,← Over.w S.π]
    exact Spark.top ((OpenImm.of_isIso _).etale.smooth.comp a)
  · have e := (h.defines.lift S.i.left).mp ⟨𝟙 _,Category.id_comp _⟩
    rw [pull_top] at e
    induction x using Pt.inductionOn with
    | point A y p =>
      have k : (⊤ : Ideal A) = ⊥ := congrArg (fun I => I.val y) e
      exact p.isPrime.ne_top (top_unique (le_trans k.le bot_le))


lemma center_pb {T : Scene Z} {f : Z ⟶ Y}
    (h : I.Defines S.i.left) (k : (I.pull f.left).Defines T.i.left) :
    ∃ x, IsPullback T.i.left x f.left S.i.left := by
  obtain ⟨x,w⟩ := (h.lift (T.i.left ≫ f.left)).mpr
    ((k.lift T.i.left).mp ⟨𝟙 _,Category.id_comp _⟩)
  have a := h.mono
  have b := k.mono
  refine ⟨x,IsPullback.mk' w.symm (fun _ _ _ e _ => (cancel_mono _).mp e) ?_⟩
  intro U p q e
  obtain ⟨u,hu⟩ := (k.lift p).mpr ((h.lift (p ≫ f.left)).mp ⟨q,e.symm⟩)
  exact ⟨u,hu,(cancel_mono S.i.left).mp (by
    rw [Category.assoc,w,← Category.assoc,hu,e])⟩

lemma badge_of_pb [Entree] [CartierAPI] [Grass.API] {f : Y ⟶ Over.mk (Model.base K d)}
    (h : ProperCenter S s ((Model.center K d).pull f.left)) (a : Smooth f.left)
    {t} (k : IsPullback S.π.left t f.left (Model.scene K d).π.left) :
    Badge S d s := by
  obtain ⟨x,c⟩ := center_pb (S:=Model.scene K d) (Model.defines K d) h.defines
  refine badge_model ⟨Over.homMk x ?_,Over.homMk t ?_,c,k⟩ a ?_

  · rw [← Over.w (Model.scene K d).i,← Category.assoc,← c.w,
        Category.assoc,Over.w,Over.w]
  · rw [← Over.w (Model.scene K d).π,← Category.assoc,← k.w,
        Category.assoc,Over.w,Over.w]
  · rw [h.ideal,Rose.ideal_stamp]
    have u := congrArg (Model.center K d).pull k.w
    exact u

def Grows (S : Scene Y) (s : Stamp S.B.left) (d : ℕ) (f : Z ⟶ Y) : Prop :=
  ∃ (T : Scene Z) (c : Cart S T f), Badge T d (s.pull c.b.left)

lemma bond' [Entree] (r : Representable S.B.hom)
    (h : ∀ y, ∃ (Z : Over (spec K)) (f : Z ⟶ Y),
      OpenImm f.left ∧ y ∈ Set.range (ptMap f.left) ∧ Grows S s d f) : Bond S d s := by
  apply bond r
  intro y
  obtain ⟨Z,f,a,b,T,c,k⟩ := h y
  exact ⟨Z,f,T,c,a,b,k⟩

lemma grows_total (f : Z ⟶ Y) {B : Spc} {t : B ⟶ Z.left} {b}
    (h : ProperCenter S s I) (p : IsPullback t b f.left S.π.left)
    (P : ∀ {A : Spc}, (A ⟶ Z.left) → Prop) (v : P t)
    (l : ∀ {T : Scene Z} {u}, ProperCenter T u (I.pull f.left) →
      P T.π.left → Badge T d u) :
    Grows S s d f := by
  let r : Over.mk (t ≫ Z.hom) ⟶ Z := Over.homMk t rfl
  let rb : Over.mk (t ≫ Z.hom) ⟶ S.B := Over.homMk b (by
    change b ≫ S.B.hom = t ≫ _
    rw [← Over.w S.π,← Category.assoc,← p.w,Category.assoc,Over.w])
  obtain ⟨X,i,x,a⟩ := MVI.pull f S.i
  obtain ⟨E,j,w,k⟩ := MVI.pull r i
  let T : Scene Z := ⟨X,_,E,i,r,j,w,k⟩
  let c : Cart S T f := ⟨x,rb,a,p⟩
  exact ⟨T,c,l (h.pull c) v⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
