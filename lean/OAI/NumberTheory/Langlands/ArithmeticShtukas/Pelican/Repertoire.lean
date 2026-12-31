module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Keel
public import OAI.NumberTheory.Langlands.DG.SeqBind
import OAI.NumberTheory.Langlands.DG.SeqChange

/-!
# Repertoires

Recording script presentability with prescribed cell restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG Carousel DG.Brand DG.seq

set_option backward.isDefEq.lazyProjDelta false

variable {X Y : DGCat.{0}} [Stable X] [Stable Y] {P : Price X.triCat} {Q : Price Y.triCat}

variable {R : DGCat.{0}} [Stable R]

structure Program (P : Price X.triCat) (S : Diag seq R → Prop) (j : Enh R X) : Prop where
  complete : P.DirectComplete
  pres : Presents S j
  strong : ∀ W, S W → P.StrongSeq (j.comp W)

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

def Repertoire (P : Price X.triCat) (a : r ⥤ X.Obj) : Prop :=
  ∃ S j, Program P S j ∧ cells j = a

omit [Stable X] [Stable Y] in
lemma cells_post (F : Enh X Y) (j : Enh (cpx r) X) :
    cells (F.comp j) = cells j ⋙ F.h := by
  rw [cells,DGCat.Obj.comp_h]
  rfl

variable {S : Diag seq R → Prop} {j : Enh R X}

namespace Program

lemma route [RoofLaw] (h : Program P S j) : Route S j :=
  Pelican.route h.pres

lemma fill (h : Program P S j) {F : Enh X Y} (b : P.MapBounded Q F.h) :
    Fill Q S j F :=
  fun W w _ _ c => (((h.strong W w).finite.conv_iff h.complete).mpr c).comp b

omit [Stable X] [Stable Y] in
private lemma whiskObj {K : Shape} (T : Diag K (seq ⤇ X)) (F : Enh X Y) :
    (whisk Y T).obj F = (F.post seq).comp T := by
  unfold whisk
  rw [Functor.comp_obj]
  rfl

lemma post (h : Program P S j) (c : Q.DirectComplete)
    (F : Enh X Y) [F.h.Full] [F.h.EssSurj]
    (b : P.MapBounded Q F.h) :
    Program Q S (F.comp j) where
  complete := c
  strong W w := by rw [DGCat.Obj.comp_assoc]; exact (h.strong W w).comp h.complete b
  pres := by
    obtain ⟨k,r,o⟩ := h.pres.cone
    let T := (F.post seq).comp k.Y
    have z : ∃ u : perform S (F.comp j) ⟶ T, ∀ x, IsColim (atV u x) := by
      unfold T
      rw [← perform_comp, ← whiskObj, ← whiskObj]
      exact ⟨(whiskNat Y k.u).app F, k.whisk_colim ((h.fill b).realizes c)⟩
    obtain ⟨u,t⟩ := z
    refine ⟨h.pres.stable,h.pres.stops,⟨T,u,t⟩,?_⟩
    have w : (vertZero Y).enh.comp T = F.comp k.apex := by
      rw [← DGCat.Obj.comp_assoc,vertZero_post,DGCat.Obj.comp_assoc]
      rfl

    rw [ScriptCone.apex, w, DGCat.Obj.comp_h]
    refine ⟨fun _ _ f => ?_,inferInstance⟩
    obtain ⟨g,rfl⟩ := F.h.map_surjective f
    obtain ⟨_,_,_,a,e⟩ := r g
    exact ⟨_,_,_,F.h.map_isIso _,(F.h.map_comp _ _).symm.trans (congrArg F.h.map e)⟩

omit [Stable X] in
private lemma isoComp {A B C : Diag seq X} {u : B ⟶ C} (h : IsColim u)
    (f : A ⟶ B) [IsIso f] : IsColim (f ≫ u) :=
  IsColim.square h (asIso f).symm (Iso.refl _) (by simp)

lemma via (h : Program P S j) {j' : Enh R X} (e : j ≅ j') :
    Program P S j' where
  complete := h.complete
  strong W w := (Price.stable_strongSeq h.complete).via_iso
    ((W.pre X).h.mapIso e) (h.strong W w)
  pres := by
    obtain ⟨k,u,f⟩ := h.pres.cone
    let m : perform S j ≅ perform S j' := by
      unfold perform
      rw [← whiskObj, ← whiskObj]
      exact (whisk X (inputs S).enh).mapIso e
    have p (x) : IsColim (atV (m.inv ≫ k.u) x) := by
      rw [atV_comp]
      exact isoComp (k.colim x) _
    let k' : ScriptCone S j' := ⟨k.Y,_,p⟩
    refine ⟨h.pres.stable,h.pres.stops,k',?_⟩
    have eq : k'.apex = k.apex := by unfold ScriptCone.apex; rfl
    rw [eq]
    exact ⟨u,f⟩

end Program

namespace Repertoire

variable {a : r ⥤ X.Obj}

lemma additive (h : Repertoire P a) : a.Additive := by
  obtain ⟨_,_,_,rfl⟩ := h
  infer_instance

lemma post (h : Repertoire P a) (c : Q.DirectComplete)
    (F : Enh X Y) [F.h.Full] [F.h.EssSurj]
    (b : P.MapBounded Q F.h) :
    Repertoire Q (a ⋙ F.h) := by
  obtain ⟨_,_,g,rfl⟩ := h
  exact ⟨_,_,g.post c F b,cells_post ..⟩


lemma via [MoritaLaw] (h : Repertoire P a) {a' : r ⥤ X.Obj} (e : a ≅ a')
    (n : ∀ x y, X.NoNeg (a'.obj x) (a'.obj y)) :
    Repertoire P a' := by
  obtain ⟨S,j,g,rfl⟩ := h
  have := CategoryTheory.Functor.additive_of_iso e
  obtain ⟨j',rfl⟩ := cpx.enhance a' n
  obtain ⟨u,_⟩ := (cpx.control _).lift_iso (F := j) (G := j')
    (fun x y => (n x y).of_iso (e.app x).symm (Iso.refl _)) e
  exact ⟨_,_,g.via u,rfl⟩

variable [RoofLaw]

lemma ties (h : Repertoire P a) (c : Q.DirectComplete)
    {F G : Enh X Y} (f : P.MapBounded Q F.h) (g : P.MapBounded Q G.h)
    (n : ∀ x y, Y.NoNeg (F.ob (a.obj x)) (G.ob (a.obj y))) :
    Ties a F G := by
  obtain ⟨_,_,t,rfl⟩ := h
  exact (t.route.up Y).ties ((t.fill f).realizes c) ((t.fill g).realizes c) (cpx.control Y) n

end Repertoire
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
