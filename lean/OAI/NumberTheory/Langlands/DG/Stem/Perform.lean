module
import OAI.NumberTheory.Langlands.DG.PostH

public import OAI.NumberTheory.Langlands.DG.Stem.Pair
public import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
# Performing a diagram of operators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


section

variable {K : Shape} {C : DGCat.{0}} {D : DGCat.{0}}
variable (w : (K ⤇ (C ⇉ D)).Obj)

def play : (C ⇉ (K ⤇ D)).Obj :=
  (swapDiag K C.bar D).obj w

lemma play_arm {j k} {a : K.edge j k} (h : K.Arrow a) (X) :
    ((play w).ob X).arm h = atV (w.arm h) X := by
  have t : (play w).ob X = ((vert (K := C.bar) D X).post K).obj w :=
    congrArg (fun f => Strict.obj f w) (vert_swap K C.bar D X)
  have e : ((play w).ob X).arm h ≍ (((vert (K := C.bar) D X).post K).obj w).arm h := by rw [t]
  exact (eq_of_heq e).trans ((vert (K := C.bar) D X).post_arm _ _)

lemma play_map {X Y} (f : X ⟶ Y) (k : K.Obj) :
    atV ((play w).h.map f) k = (w.ob k).h.map f := by
  have t : ((vert D k).post C.bar).obj (play w) = w.ob k :=
    congrArg (fun g => Strict.obj g w) (post_vert_swap K C.bar D k)
  have e : (((vert D k).post C.bar).obj (play w)).h.map f ≍ (w.ob k).h.map f := by rw [t]
  refine Eq.trans ?_ (eq_of_heq e)
  exact ((vert D k).post_h_map (play w) f).symm

end

variable {I : Type} {l : Filter I} {K : Shape} {A B : I → DGCat.{0}}
variable [∀ i, Stable (A i)] [∀ i, Stable (B i)] [RoofLaw]

abbrev studio (l : Filter I) (A B : I → DGCat.{0}) :=
  Stem l (fun i => A i ⇉ B i)

variable (w : (K ⤇ studio l A B).Obj)

def perform : (Stem l A ⇉ (K ⤇ Stem l B)).Obj :=
  play ((Stem.eval l A B).comp w)

def check (k : K.Obj) (X : (Stem l A).Obj) (i) :
    ((perform w).ob X).ob k i ⟶ (w.ob k i).ob (X i) :=
  (reads l A B).step (w.ob k) X i

lemma check_iso (k : K.Obj) (X) : ∀ᶠ i in l, IsIso (check w k X i) :=
  (reads l A B).iso _ _

lemma perform_map (k : K.Obj) {X Y} (f : X ⟶ Y) :
    ∀ᶠ i in l, year (atV ((perform w).h.map f) k) i ≫ check w k Y i =
      check w k X i ≫ (w.ob k i).h.map (year f i) := by
  unfold perform
  rw [play_map]
  exact (reads l A B).right (w.ob k) f
-- Speed through nested category defeq.
set_option backward.isDefEq.lazyProjDelta false in

lemma perform_arm {j k} {a : K.edge j k} (h : K.Arrow a) (X) :
    ∀ᶠ i in l, year (((perform w).ob X).arm h) i ≫ check w k X i =
      check w j X i ≫ atV (year (w.arm h) i) (X i) := by
  unfold perform
  rw [play_arm, Obj.comp_arm]
  filter_upwards [(reads l A B).left (w.arm h) X] with i e
  rw [Director.l_self] at e
  exact e

end OAI.NumberTheory.Langlands.DG.Stem
