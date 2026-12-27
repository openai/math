module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Wrap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Represented

/-!
# Scored diagrams

A score lets us play an existing diagram V in B as sensed, and play a lifted transformation there when sensing is faithful.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2

variable {B : Type*} [Category* B] [Preadditive B]
variable {C D : Type*} [Category* C] [Category* D]
variable {S : B ⥤ C} {Q : B ⥤ D}
variable {x y z : C}

namespace Rig

variable [Abelian C]

structure LSES (u : Rig S x) (v : Rig S y) (w : Rig S z)
    (i : x ⟶ y) (p : y ⟶ z) : Prop where
  ses : IsSES i p
  lsm : u.LSM v i
  lse : v.LSE w p

variable {u : Rig S x} {v : Rig S y} {w : Rig S z} {i : x ⟶ y} {p : y ⟶ z}
variable [S.Additive]

lemma LSES.split (h : u.LSES v w i p) :
    ∃ r s, v.Lift u r ∧ w.Lift v s ∧ i ≫ r = 𝟙 _ ∧ s ≫ p = 𝟙 _ ∧
      r ≫ i + p ≫ s = 𝟙 _ := by
  obtain ⟨s,hs,es⟩ := h.lse.exists_sec
  let a := 𝟙 y - p ≫ s
  have e : a ≫ p = 0 := by simp [a, Preadditive.sub_comp, es]
  refine ⟨h.ses.lift a e,s,
    h.lsm.lift_of_comp (by rw [IsSES.lift_f]; exact v.lift_id.sub (h.lse.lift.comp hs)),
    hs,?_,es,by rw [IsSES.lift_f,sub_add_cancel]⟩
  have := h.ses.mono
  rw [← cancel_mono i, Category.assoc, IsSES.lift_f]
  simp [a, Preadditive.comp_sub, h.ses.zero_assoc]

lemma LSES.finger [Abelian D] [Q.Additive] (h : u.LSES v w i p) [S.Faithful]
    {f g} (ef : u.ap v f = i) (eg : v.ap w g = p) :
    IsSES (Q.map f) (Q.map g) := by
  obtain ⟨_,_,⟨r,rfl⟩,⟨s,rfl⟩,er,es,e⟩ := h.split
  have z : Q.map f ≫ Q.map g = 0 := by
    rw [← Q.map_comp, ← Q.map_zero]
    exact congrArg _ (u.ap_injective w (by rw [ap_zero, ap_comp u v w, ef, eg, h.ses.zero]))
  suffices Nonempty ((ShortComplex.mk _ _ z).Splitting) from this.some.shortExact.ses
  refine ⟨Q.map r,Q.map s,?_,?_,?_⟩
  · change Q.map f ≫ _ = 𝟙 (Q.obj _)
    rw [← Q.map_comp, ← Q.map_id]
    exact congrArg _ (u.ap_injective u (by rw [ap_id, ap_comp u v u, ef, er]))
  · change _ ≫ Q.map g = 𝟙 (Q.obj _)
    rw [← Q.map_comp, ← Q.map_id]
    exact congrArg _ (w.ap_injective w (by rw [ap_id, ap_comp w v w, eg, es]))
  · change _ ≫ Q.map f + Q.map g ≫ _ = 𝟙 (Q.obj _)
    rw [← Q.map_comp, ← Q.map_comp, ← Q.map_add, ← Q.map_id]
    exact congrArg _ (v.ap_injective v (by rw [ap_id, ap_add, ap_comp v u v, ap_comp v w v, ef, eg, e]))

end Rig

variable {J : Type*} [Category* J]

structure Played (S : B ⥤ C) (V : J ⥤ B) (X : J → C) where
  iso (j) : S.obj (V.obj j) ≅ X j


namespace Played
variable {V W V' K : J ⥤ B} {X Y X' Z : J → C}

abbrev dot (t : Played S V X) (j) : Rig S (X j) :=
  ⟨_, t.iso j⟩

def hop (t : Played S V X) {i j} (l : i ⟶ j) : X i ⟶ X j :=
  (t.dot i).ap (t.dot j) (V.map l)

abbrev pre {I : Type*} [Category* I] (t : Played S V X) (r : I ⥤ J) :
    Played S (r ⋙ V) (X ∘ r.obj) :=
  ⟨fun _ => t.iso _⟩

structure Line (t : Played S V X) (u : Played S W Y) (f : ∀ j, X j ⟶ Y j) : Prop where
  lift (j) : (t.dot j).Lift (u.dot j) (f j)
  nat {i j} (l : i ⟶ j) : t.hop l ≫ f j = f i ≫ u.hop l

variable {t : Played S V X} {u : Played S W Y}
variable {f : ∀ j, X j ⟶ Y j}

def Line.go [S.Faithful] (h : t.Line u f) :
    (V ⋙ Q) ⟶ (W ⋙ Q) where
  app j := Q.map (h.lift j).pick
  naturality i j l := by
    change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
    rw [← Q.map_comp, ← Q.map_comp]
    refine congrArg _ ((t.dot i).ap_injective (u.dot j) ?_)
    rw [Rig.ap_comp (t.dot i) (t.dot j), Rig.ap_comp (t.dot i) (u.dot i),
      Rig.Lift.ap_pick, Rig.Lift.ap_pick]
    exact h.nat l

lemma wrap [Abelian C] [Abelian D] [S.Additive] [Q.Additive]
    {s : Played S V' X'} {z : Played S K Z}
    [S.Faithful]
    {g : ∀ j, Y j ⟶ X' j} {p : ∀ j, X' j ⟶ Z j}
    (hf : t.Line u f) (hg : u.Line s g) (hp : s.Line z p)
    (ses : ∀ j, (t.dot j).LSES (s.dot j) (z.dot j) (f j ≫ g j) (p j)) :
    Factor.Wrap (V ⋙ Q) (W ⋙ Q) (V' ⋙ Q) (K ⋙ Q) := by
  refine ⟨hf.go (Q := Q),hg.go (Q := Q),hp.go (Q := Q),.of_app (fun j => ?_)⟩
  change IsSES (Q.map _ ≫ Q.map _) (Q.map _)
  rw [← Q.map_comp]
  exact (ses j).finger
    (by rw [Rig.ap_comp _ (u.dot j), Rig.Lift.ap_pick, Rig.Lift.ap_pick])
    (hp.lift j).ap_pick

end Played
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
