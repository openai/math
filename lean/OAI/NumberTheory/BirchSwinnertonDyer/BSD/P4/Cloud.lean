module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DawnGlassGlass

/-!
# Playing to K
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory

namespace Played

variable {J : Type*} [Category* J]
variable {P C : Type*} [Category* P] [Preadditive P] [Category* C]
variable {S : Obj P ⥤ C} {V : J ⥤ Obj P} {x : J → C} (t : Played S V x)

abbrev TrueRep : Prop := ∀ j, (t.dot j).Represented

variable (h : t.TrueRep)

@[instance_reducible]
def ground (h : t.TrueRep) : J ⥤ P where
  obj j := ((t.dot j).extract (h j)).rep
  map {i j} l := (reps P).preimage (((t.dot i).extractIso (h i)).hom ≫ V.map l ≫
    ((t.dot j).extractIso (h j)).inv)
  map_id j := (reps P).map_injective (by simp)
  map_comp _ _ := (reps P).map_injective (by simp)

def isoGround : t.ground h ⋙ reps P ≅ V :=
  NatIso.ofComponents (fun j => (t.dot j).extractIso (h j))
    (by intros; simp [ground])

lemma ground_hop {i j} (l : i ⟶ j) :
    ((t.dot i).extract (h i)).ap ((t.dot j).extract (h j)) ((t.ground h).map l) = t.hop l := by
  simp [hop,Rig.ap,Rig.extract,Rig.extractIso,ground,Rig.pre,Rig.change]

end Played

universe u v

variable {R : Realization} [R.World]
variable {α I : Type} {a : Budget α}
variable {A : α → AxBlock ℝ I}

abbrev House.rise (A : α → AxBlock ℝ I) :=
  Obj.change (House.pull (R := R) A Prod.fst a.linLe_bump.le)

-- Alias for instance transparency with `fun` vs composition.
def Dawn.unfolds {H : Horizon.{u,v} R} (T : Dawn H) (a : Budget α) (A : α → AxBlock ℝ I) :
    House R a.bump (fun i => A i.1) ⥤ T.K a A := T.grows a A

namespace Played
variable {J : Type*} [Category* J]

section
variable {V : J ⥤ Obj (House R a A)}
variable {X : J → Seen R a A} (t : Played (saw R a A) V X)

@[instance_reducible] def rise :
    Played (saw R a.bump (fun i => A i.1)) (V ⋙ House.rise A)
      (fun j => (Seen.pull a.bump Prod.fst).obj (X j)) where
  iso j := ((t.dot j).pull Prod.fst a.linLe_bump.le).iso

lemma TrueRep.rise (k : t.TrueRep) : t.rise.TrueRep :=
  fun j => (k j).pull _ _

lemma rise_dot (j) :
    t.rise.dot j = (t.dot j).pull Prod.fst a.linLe_bump.le := rfl

lemma rise_hop {i j} (l : i ⟶ j) :
    t.rise.hop l = (Seen.pull a.bump Prod.fst).map (t.hop l) :=
  Rig.ap_pull (u := t.dot i) (v := t.dot j) _ _ (V.map l)

variable {I₁ I₃ : Type} {B : α → AxBlock ℝ I₁} {D : α → AxBlock ℝ I₃}
variable (h : ∀ i, Forked (B i).s (A i).s (D i).s)
variable {Y : Seen R a B} {y : Rig (saw R a B) Y} (hy : y.Represented)

@[instance_reducible] def tensor (y : Rig (saw R a B) Y) :
    Played (saw R a D) (V ⋙ (House.tensor h).day.left y.rep)
      (fun j => (Seen.tensor h).obj Y (X j)) where
  iso j := (y.tensor (tensorSquare h) (t.dot j)).iso

lemma TrueRep.tensor (k : t.TrueRep) (hy : y.Represented) : (t.tensor h y).TrueRep :=
  fun j => hy.tensor (tensorSquare h) (v := t.dot j) (k j)

lemma tensor_dot (j) :
    (t.tensor h y).dot j = y.tensor (tensorSquare h) (t.dot j) := rfl

lemma tensor_hop {i j} (l : i ⟶ j) :
    (t.tensor h y).hop l = ((Seen.tensor h).left Y).map (t.hop l) :=
  (Rig.ap_tensor (u := y) (v := t.dot i) (v' := t.dot j) (tensorSquare h)
    (𝟙 y.rep) (V.map l)).trans (by rw [Rig.ap_id]; rfl)

end

variable {H : Horizon.{u,v} R} (T : Dawn H)
    {W : J ⥤ Obj (House R a.bump (fun i => A i.1))}
    {X : J → Seen R a.bump (fun i => A i.1)} (t : Played (saw R ..) W X)
    (k : t.TrueRep)

abbrev hi :=
  t.ground k ⋙ T.unfolds a A

@[instance_reducible]
def glass :
    Played (T.hear a A) (t.hi T k)
      (fun j => (H.haze a (fun i => A i.1)).obj (X j)) :=
  ⟨fun j => (T.glass (t.dot j) (k j)).iso⟩

lemma glass_hop {i j} (l : i ⟶ j) :
    (t.glass T k).hop l = (H.haze a _).map (t.hop l) :=
  (T.ap_glass (k i) (k j) _).trans (congrArg _ (t.ground_hop k l))

def groundGlass [Preadditive (T.K a A)] [(T.unfolds a A).Additive] :
    t.hi T k ⋙ reps _ ≅ W ⋙ Obj.change (T.unfolds a A) :=
  Functor.associator .. ≪≫
    Functor.isoWhiskerLeft _ (Obj.changeReps (T.unfolds a A)).symm ≪≫
    (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight (t.isoGround k) _

end Played
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
