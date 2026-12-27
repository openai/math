module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SamePush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.SpectatorRepVec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SkipRep

/-!
# Vector equations along skips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat _root_.CategoryTheory CategoryTheory

attribute [local instance] Vec.pushId Vec.pushComp

namespace Skip

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasVectors C] [HasVectors D] [HasVectors E]
variable {X X' : C} {Y Y' : D} {Z : E}

/-- Transport of a vector along a skip over a pointed functor. -/
def Travel (s : Skip X Y) (F : C ⥤ D) [Vec.Push F] (v : Vec X) (w : Vec Y) : Prop :=
  ∃ a : F.obj X ⟶ Y, s = mk F a ∧ (Vec.push F v).ap a = w

variable {s t : Skip X Y} {u : Skip Y Z}
variable {F G : C ⥤ D} {H : D ⥤ E} [Vec.Push F] [Vec.Push G] [Vec.Push H]
variable {v : Vec X} {w w' : Vec Y} {z : Vec Z}

lemma Travel.base (h : s.Travel F v w) : s.base = F := by
  obtain ⟨_,rfl,_⟩ := h; rfl

lemma Travel.same (h : s.Travel F v w) (e : Vec.SamePush F G) : s.Travel G v w := by
  cases e; exact h

lemma Travel.seq (h : s.Travel F v w) (k : u.Travel H w z) :
    (s ≫ₛ u).Travel (F ⋙ H) v z := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  refine ⟨H.map a ≫ b, rfl, ?_⟩
  rw [Vec.push_comp]
  exact (Vec.ap_comp _ _ _).trans (congrArg _ (Vec.push_ap H _ a))

lemma travel_iff {a : F.obj X ⟶ Y} :
    (mk F a).Travel F v w ↔ (Vec.push F v).ap a = w := by
  simp [Travel]

lemma travel (a : F.obj X ⟶ Y) (v : Vec X) :
    (mk F a).Travel F v ((Vec.push F v).ap a) :=
  travel_iff.mpr rfl

lemma Travel.eq (h : s.Travel F v w) (k : s.Travel F v w') : w = w' := by
  obtain ⟨_,rfl,rfl⟩ := h
  exact travel_iff.mp k

lemma Travel.congr (h : s.Travel F v w) (k : t.Travel F v w') (e : s = t) : w = w' := by
  cases e; exact h.eq k

lemma Travel.compare (h : s.Travel F v w) (k : t.Travel G v w')
    (p : Vec.SamePush F G) (e : s = t) : w = w' :=
  (h.same p).congr k e

lemma travel_here (a : X ⟶ X') (v : Vec X) :
    (here a).Travel (𝟭 C) v (v.ap a) :=
  travel (F := 𝟭 C) a v

lemma Travel.ap (h : s.Travel F v w) (b : Y ⟶ Y') :
    (s ≫ₛ here b).Travel F v (w.ap b) :=
  (h.seq (travel_here b w)).same (.comp_id _)

lemma Travel.pre {v' : Vec X'} {a : X' ⟶ X}
    (h : s.Travel F (v'.ap a) w) :
    (here a ≫ₛ s).Travel F v' w :=
  ((travel_here ..).seq h).same (.id_comp _)

end Skip

section
open Skip
universe h
variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
    [Preadditive P] [Preadditive Q]
    [HasVectors P] [HasVectors Q]
variable {X : Obj P} {x x' : P} {y : Q}
variable (F : P ⥤ Q) [F.Additive] [Vec.Push F]

lemma RepBy.travel (r : RepBy X x) (v) :
    r.skip.Travel (𝟭 _) v (Vec.push (reps P) (r.vec v)) := by
  rw [r.push_vec]
  exact travel_here ..

lemma RepBy.travel_ray (r : RepBy ((Obj.change F).obj X) y) (v) :
    (r.ray F).Travel (Obj.change F) v (Vec.push (reps Q) (r.vec (Vec.push (Obj.change F) v))) :=
  travel_iff.mpr (r.push_vec _).symm

lemma Skip.travel_rep (a : F.obj x ⟶ y) (v : Vec x) :
    (repSkip F a).Travel (Obj.change F) (Vec.push (reps P) v)
      (Vec.push (reps Q) ((Vec.push F v).ap a)) := by
  apply travel_iff.mpr
  rw [Obj.vec_change_reps]
  exact Vec.push_ap _ _ _

lemma Skip.travel_rep_id (v : Vec x) :
    (repSkip F (𝟙 _)).Travel (Obj.change F) (Vec.push (reps P) v)
      (Vec.push (reps Q) (Vec.push F v)) := by
  simpa only [Vec.ap_id] using travel_rep F (𝟙 _) v

lemma Skip.Travel.rep_ap {C : Type*} [Category* C] [HasVectors C]
    {G : C ⥤ Obj P} [Vec.Push G]
    {Z : C} {s : Skip Z ((reps P).obj x)} {v w}
    (h : s.Travel G v (Vec.push (reps P) w)) (a : x ⟶ x') :
    (s ≫ₛ here ((reps P).map a)).Travel G v (Vec.push (reps P) (w.ap a)) := by
  simpa only [Vec.push_ap] using h.ap ((reps P).map a)

end

namespace Txn
open Skip

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D]
variable [Abelian C] [Abelian D] [HasVectors C] [HasVectors D]
variable {F : C ⥤ D} [Vec.Push F] {τ : TMap T U}
variable {X : Sh I T C} {Y : Sh J U D} {x : T} {y : U}
variable (S : Txn F τ X Y) (e : τ x = y) (v : Vec ((Γ X).obj x))

def vecTo : Vec ((Γ Y).obj y) :=
  (Vec.push F v).ap (S.appTo e).hom

lemma travel : (S.skip e).Travel F v (S.vecTo e v) :=
  Skip.travel _ _

lemma vecTo_rfl : S.vecTo rfl v = S.vec v := by
  unfold vecTo; rw [S.appTo_rfl]; rfl

lemma pt_vecTo : (⟨y, S.vecTo e v⟩ : Pt Y) = S.pt ⟨x,v⟩ := by
  subst y; rw [vecTo_rfl]; rfl

end Txn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
